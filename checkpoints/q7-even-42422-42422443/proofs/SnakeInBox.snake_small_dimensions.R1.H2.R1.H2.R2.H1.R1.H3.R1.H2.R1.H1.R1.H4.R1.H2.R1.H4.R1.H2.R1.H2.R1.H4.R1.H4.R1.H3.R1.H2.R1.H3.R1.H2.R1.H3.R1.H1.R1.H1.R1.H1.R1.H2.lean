import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36561 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 7748515291257270468616) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1117005968225271886) (lf 8707908129171172032550) (lf 1035923583015338118)) (node (lf 16175079631) (lf 918834384642424876) (lf 16175079631) (lf 16175079631)) (node (lf 16175194347) (lf 1004396185324437524) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3309923) (lf 945857082320945164) (lf 2885787659)) (node (lf 63225610002451) (lf 1134992876326060056) (lf 9002956965054864048184) (lf 63225610002451)) (node (lf 9076798002144061472918) (lf 1116998268757737524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555110105316) (lf 122606687322150) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 85771907383428) (lf 112163272884248) (lf 9002812830075578630164) (lf 85771907383428)) (node (lf 12886417590) (lf 1008919572671741976) (lf 12886417590) (lf 12886417590)) (node (lf 53332555800609) (lf 9150593972437638709312) (lf 53332555800609) (lf 53332555800609)) (node (lf 16846250203) (lf 1044942872669577284) (lf 16846250203) (lf 16846250203))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 8560090981101837107236) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 837765192095219752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 860280996443275272) (lf 16577781959) (lf 16577781959)) (node (lf 17248821441) (lf 1099005860212703327) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1062924286098636808) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 702640709391581200) (lf 8707836073776157229098) (lf 90068884478223274941366282)) (node (lf 63227757748243) (lf 15033172012) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657395039200723052) (lf 1044940126843371540) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 81000834017453136196747268) (lf 3539313) (lf 945866977925742604) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 100059182366744) (lf 7969939303522319876164) (lf 64325255864357)) (node (lf 136354476007638) (lf 1080977167783411764) (lf 136354476007638) (lf 136354476007638)) (node (lf 9150697582724241866934) (lf 1044940128319766570) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963870385950048390) (lf 13087506460) (lf 9002893894868871446548) (lf 963870385950048390)) (node (lf 138001260044443) (lf 918820090991181852) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 138552290541646) (lf 1925349) (lf 1925349)) (node (lf 17249050861) (lf 1062972120894373958) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214830097) (lf 878304194132918326) (lf 8560172045895129923620) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 918834384642424872) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 1062924286098661384) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195149) (lf 1062924286097981448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 747687700647411724) (lf 13221798021)) (node (lf 1433647) (lf 837748699420852240) (lf 9002902918560800620594) (lf 1433647)) (node (lf 7852499027) (lf 1008926169741606956) (lf 7852499027) (lf 7852499027)) (node (lf 1990771) (lf 882810541331480612) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3473789) (lf 1099005860212703244) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 117653515960344) (lf 8707809067571555745862) (lf 135802102669463)) (node (lf 1126021967331803290) (lf 117659958689846) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775554777) (lf 1062954527366152242) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 112163272884264) (lf 9002983966861419020308) (lf 6107389979)) (node (lf 516143) (lf 8855301932278463594524) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 8265069198701746569292) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 1004421478253002834) (lf 2105567) (lf 2105567))) (node (node (lf 319523) (lf 963877535123947578) (lf 8560262117887677497380) (lf 319523)) (node (lf 51132458688581) (lf 15033172008) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 105015708942348) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 7748371176069194350600) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 1044926379994693644) (lf 7305658333200028598407)) (node (lf 12953444497) (lf 123154966773776) (lf 7969876246530466807864) (lf 12953444497)) (node (lf 48934106587207) (lf 9150512897748741242926) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 1044940127917113380) (lf 16309182643) (lf 16309182643))) (node (node (lf 10134659219) (lf 10939924496) (lf 7748380189865518874644) (lf 10134659219)) (node (lf 35737953558553) (lf 981890277923356696) (lf 972892974407680082) (lf 35737953558553)) (node (lf 68725987057693) (lf 112163071557696) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1099000916973879352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164980977407000588) (lf 105564055535660) (lf 9002758795676143108132) (lf 10478164980977407000588)) (node (lf 581699) (lf 95660598984744) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 9150593986731289870426) (lf 15906676901) (lf 15906676901)) (node (lf 8658067521) (lf 1062972122102333528) (lf 8658067521) (lf 8658067521))) (node (node (lf 11074289796) (lf 16107462768) (lf 8560118003799113007142) (lf 11074289796)) (node (lf 1695823) (lf 95661001654316) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 122610042732556) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162411) (lf 8707628889501600137224) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 891787499184635912) (lf 1335429)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 9002812842170206535722) (lf 22542605918217)) (node (lf 15101173905) (lf 918836583665713196) (lf 15101173905) (lf 15101173905)) (node (lf 16040943823) (lf 882786897200971796) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3309929) (lf 1062950674377408524) (lf 13624270987)) (node (lf 837769598262853778) (lf 100059182333976) (lf 9002983986652628320312) (lf 837769598262853778)) (node (lf 8120901719) (lf 14362001460) (lf 8120901719) (lf 8120901719)) (node (lf 7986896983) (lf 1098983323579875366) (lf 7986896983) (lf 7986896983))) (node (node (lf 10470203524) (lf 119859854393368) (lf 7748461254658811691028) (lf 10470203524)) (node (lf 16644571321) (lf 1117015860944044056) (lf 16644571321) (lf 16644571321)) (node (lf 12987084341976450695200) (lf 113263388508236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 1062972120760156228) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 105564055535668) (lf 7305739405685070168100) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 105557411659816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 882810539452432392) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 1099008066416705644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9003074032256896827400) (lf 4630585349)) (node (lf 837765199679471754) (lf 79167790317584) (lf 9003056036550084984874) (lf 837765199679471754)) (node (lf 133605092909203) (lf 963882476215304236) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194349) (lf 1062930883168428052) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 3408249) (lf 1062960569982205964) (lf 5301985295)) (node (lf 11363716797751741415444) (lf 117653515894808) (lf 972885277826285636) (lf 11363716797751741415444)) (node (lf 1794139) (lf 1135026961187029044) (lf 1794139) (lf 1794139)) (node (lf 66528440295481) (lf 860288695843356722) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 48929945329673) (lf 1008895937198424092) (lf 7748542319452104507412) (lf 48929945329673)) (node (lf 16980074653) (lf 10469408796) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 136353804124246) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887))) (node (node (lf 4362346521) (lf 927841589735833654) (lf 8707755005684329529380) (lf 4362346521)) (node (lf 120410416455883) (lf 12482723880) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880548) (lf 81370235961356) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375377) (lf 6789068426640514777096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 891802890870751244) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 927820693310439440) (lf 8560235103986494619698) (lf 11142328850567594852390)) (node (lf 7852417045) (lf 1135030259721961516) (lf 7852417045) (lf 7852417045)) (node (lf 7986896947) (lf 891802892548751396) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 6567779561946705330196) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 136347495333912) (lf 9003056051943247773766) (lf 135801968320663)) (node (lf 68725987057755) (lf 8265060179407863906358) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 1098976173398679602) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698127515) (lf 123156241842216) (lf 8707908119275567382548) (lf 14698127515)) (node (lf 1564847) (lf 117658213859356) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 9298140910026889052236) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 1044957723190165586) (lf 2056415) (lf 2056415))) (node (node (lf 1368227) (lf 12886237248) (lf 1062939679261425700) (lf 1368227)) (node (lf 51132458688525) (lf 963882476215304232) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 107758515421196) (lf 15772246187) (lf 15772246187)) (node (lf 3359007) (lf 8707601867903835865096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 891806189405683724) (lf 22541666230281)) (node (lf 12886327440) (lf 8265069165716397735952) (lf 9002893914660080746552) (lf 12886327440)) (node (lf 119311441748167) (lf 12214255668) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 1062972118612672548) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 6789167512429386874900) (lf 12013723795)) (node (lf 66524279136281) (lf 1135012667535654936) (lf 1098993765584699474) (lf 66524279136281)) (node (lf 68725718491165) (lf 131954281152576) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854496202495295672) (lf 909834889686761540) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 87971467575444) (lf 113260637044780) (lf 7305676355290286866468) (lf 87971467575444)) (node (lf 1630403) (lf 105557411594280) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 9298276029010826690656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8657969249) (lf 127550328922204) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 16913031292) (lf 8560172046994641551398) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1008901980485435436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 127550328922124) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440941) (lf 8707664918298619166728) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8707773004689676255240) (lf 1335431)) (node (lf 57727112241161) (lf 1080987066810892384) (lf 8560118005998136262698) (lf 57727112241161)) (node (lf 123159128408208) (lf 981890277923356716) (lf 123159128408208) (lf 123159128408208)) (node (lf 16040714415) (lf 909808494965243924) (lf 16040714415) (lf 16040714415))) (node (node (lf 909820593553129611) (lf 3342701) (lf 972885277557686284) (lf 909820593553129611)) (node (lf 8929061901273685835922) (lf 112155286634520) (lf 8707908139066776682552) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 16643981364) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 882810541734133802) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 138551552344088) (lf 8707691946493453205524) (lf 5838675991)) (node (lf 12550824107) (lf 85765396955164) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564909216) (lf 131955086458956) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14020102025499227553884) (lf 909835989198389318) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1826971) (lf 113262784528436) (lf 828752497564123172) (lf 1826971)) (node (lf 963883583311200390) (lf 117653515960360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 909832137216704520) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3318163) (lf 765686706262343688) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 882786895388639244) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9664004112) (lf 828760194145517618) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 1117004865827602476) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 860278799299035172) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 3506553) (lf 1098993765584617484) (lf 13892722831)) (node (lf 65424633258007) (lf 138546786959384) (lf 1062957271447470148) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 102266795671606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 909832140035276850) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84626873552489231146975240) (lf 107214061027368) (lf 7969939277134040809492) (lf 84626873552489231146975240)) (node (lf 138551351525532) (lf 1008892084880834588) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990891) (lf 136354072559706) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 122609103241290) (lf 1007727) (lf 1007727))) (node (node (lf 6510092321) (lf 1008913531129298998) (lf 8560199067492894195748) (lf 6510092321)) (node (lf 120410282221707) (lf 927847081589604392) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 122606552645644) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 8707529810309797806088) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 90166127788044) (lf 10134560903)) (node (lf 11745452175) (lf 1134986279256490000) (lf 9002983983354093436978) (lf 11745452175)) (node (lf 7852466245) (lf 102266258800686) (lf 7852466245) (lf 7852466245)) (node (lf 16577896691) (lf 945846088077295652) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187977) (lf 10939293740) (lf 7748371182666264117268) (lf 1187977)) (node (lf 9076653869361651826838) (lf 963870381587218456) (lf 8560262138778398425162) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 112162668904506) (lf 6241869853) (lf 6241869853)) (node (lf 136905641238745) (lf 972882535221231672) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698373275) (lf 138549404860456) (lf 6567788577942053109796) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 136349911810076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 8043744299713359953998) (lf 7852564517) (lf 7852564517)) (node (lf 2023615) (lf 1099000918718709842) (lf 2023615) (lf 2023615))) (node (node (lf 29140078370853) (lf 13691543628) (lf 9003074047650059616292) (lf 29140078370853)) (node (lf 59928551661581) (lf 1117004865827602472) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712109) (lf 111063492804620) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178789) (lf 6789149491433807593480) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79174032212100) (lf 3473761) (lf 1098971775351734284) (lf 79174032212100)) (node (lf 131954281660560) (lf 85765396856856) (lf 9002902921859335503928) (lf 131954281660560)) (node (lf 119311441649815) (lf 12482723892) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 860280998456541222) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161436819) (lf 10939105304) (lf 6789203541226405904404) (lf 14161436819)) (node (lf 31339638497305) (lf 15033171992) (lf 1062968266563747928) (lf 31339638497305)) (node (lf 778331) (lf 8855355995265201438784) (lf 778331) (lf 778331)) (node (lf 8389615675) (lf 945863680263340100) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 131952334995500) (lf 8560054952304818077732) (lf 778273)) (node (lf 11953940561512599404548) (lf 117653515894824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 107764958093380) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 129757338239068) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628540203047) (lf 1080976073842098252) (lf 9002920926362240368678) (lf 56628540203047)) (node (lf 16040714439) (lf 105557411659820) (lf 16040714439) (lf 16040714439)) (node (lf 1080994218402152652) (lf 129757338238988) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359023) (lf 7453313342881852227592) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 972852292477452296) (lf 1597579)) (node (lf 57728185999369) (lf 79167521751056) (lf 8707746001783609655338) (lf 57728185999369)) (node (lf 131956429389968) (lf 13690830892) (lf 131956429389968) (lf 131956429389968)) (node (lf 70926084186217) (lf 972858889748545556) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42334217805837) (lf 3441009) (lf 1098986069003108364) (lf 42334217805837)) (node (lf 29140480991253) (lf 131948911853592) (lf 909834883042984004) (lf 29140480991253)) (node (lf 66526963769369) (lf 1080976068271767604) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 1004411579963850794) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 107212853116956) (lf 7969876226739257507860) (lf 14429642899)) (node (lf 16845856939) (lf 918820090991149084) (lf 16845856939) (lf 16845856939)) (node (lf 942187) (lf 119860592590926) (lf 942187) (lf 942187)) (node (lf 16980599029) (lf 122608834805830) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564815) (lf 138546787024931) (lf 7453367401470543560740) (lf 1564815)) (node (lf 1663051) (lf 138546787024936) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 122604674056200) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211529) (lf 945830694041518088) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 81370034634764) (lf 11074084997)) (node (lf 59926403915789) (lf 9664036880) (lf 882803389674061874) (lf 59926403915789)) (node (lf 5973368901) (lf 1135020364117164076) (lf 5973368901) (lf 5973368901)) (node (lf 17248952553) (lf 1004396186398179364) (lf 17248952553) (lf 17248952553))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 127550328897548) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 105557411659800) (lf 9003074065242245660740) (lf 101717107957911)) (node (lf 138003407790235) (lf 8265006136212335362102) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643491687329514818043960) (lf 105015306584114) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054252200188107194376) (lf 105564055535656) (lf 9002956945263654748180) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 100066027552796) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819)) (node (lf 115457138689183988937637950) (lf 1062960569982378058) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 918841538850160698) (lf 8560235096289913225252) (lf 12953329809)) (node (lf 8634004080183119200394) (lf 13690830888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 122606955347980) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 6567779555349635563528) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 765703198936973324) (lf 13355835527)) (node (lf 16040452239) (lf 8265006115321614434320) (lf 9003056040948131495986) (lf 16040452239)) (node (lf 6241689621) (lf 131953073193006) (lf 6241689621) (lf 6241689621)) (node (lf 16577880275) (lf 1004421475165995044) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 89619861667856) (lf 8707601874500905631764) (lf 5570207763)) (node (lf 31339772813353) (lf 1135007169977434136) (lf 1098989367538188362) (lf 31339772813353)) (node (lf 8389402717) (lf 136351925076026) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185273) (lf 1044940129259290680) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 13086654508) (lf 7969741127546529169444) (lf 10477894764999764770828)) (node (lf 2105537) (lf 8265069172313467502620) (lf 2105537) (lf 2105537)) (node (lf 15638241477) (lf 9150566962934502342742) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 1044953873624399960) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044227608610) (lf 14631329882) (lf 6789203551122010554406) (lf 88255274414894044227608610)) (node (lf 15906480331) (lf 1008926169741606952) (lf 15906480331) (lf 15906480331)) (node (lf 62129722466349) (lf 115455096930316) (lf 62129722466349) (lf 62129722466349)) (node (lf 3326245) (lf 8707610875103090622472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9664798854) (lf 3162467) (lf 1062947375842476044) (lf 9664798854)) (node (lf 63225610018867) (lf 981870486713761816) (lf 9002920936257845018680) (lf 63225610018867)) (node (lf 135804116164759) (lf 918839882200645684) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 882810541465698342) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946361877) (lf 102265520603160) (lf 7969795161945964691476) (lf 1946361877)) (node (lf 66524816023593) (lf 963882476215304216) (lf 1062977062656868444) (lf 66524816023593)) (node (lf 1827035) (lf 8855401031261475225664) (lf 1827035) (lf 1827035)) (node (lf 16980599019) (lf 1004421477313478724) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 878304193596047406) (lf 7305712384087305895972) (lf 188431)) (node (lf 1026932878448541828) (lf 136347495268392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 666607518017028104) (lf 15638257863) (lf 15638257863)) (node (lf 17249018081) (lf 1062977068226936936) (lf 17249018081) (lf 17249018081))) (node (node (lf 100617059360903) (lf 981897979403911246) (lf 8707836071577133973542) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 123151745187884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 738671709124853780) (lf 1957999) (lf 1957999)) (node (lf 3506479) (lf 8560117987306438590472) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 882780299929878536) (lf 1106053)) (node (lf 1035927981061849222) (lf 1135020366734786638) (lf 9003056034351061729318) (lf 1035927981061849222)) (node (lf 15101190289) (lf 963870381587218476) (lf 15101190289) (lf 15101190289)) (node (lf 16175194343) (lf 1004400583371014164) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3342691) (lf 972878680487821324) (lf 5033271307)) (node (lf 63225878437907) (lf 2953117720) (lf 972878680756518968) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 1135012667535654964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1044940128051331110) (lf 2023543) (lf 2023543))) (node (node (lf 10470203538) (lf 113262784528408) (lf 7231952420594004721684) (lf 10470203538)) (node (lf 136352328261814) (lf 1008926169741606936) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695256) (lf 9298167925027583557696) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846119099) (lf 1044957722250641476) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 8707664933691781955620) (lf 1319063)) (node (lf 12027664488512300269574) (lf 11677319208) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1004396184519131144) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 1099005867393450088) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1098953083654471688) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 702640710196887568) (lf 1062942977796309034) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 16107044908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723048) (lf 1044916484390510612) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3252619) (lf 972888576092618764) (lf 1171471)) (node (lf 64325255864341) (lf 105557411594264) (lf 945863680062013508) (lf 64325255864341)) (node (lf 16644776150) (lf 1135020364117164084) (lf 16644776150) (lf 16644776150)) (node (lf 2039929) (lf 1044957720505810986) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 918841536836894748) (lf 891794096254402580) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1008892084880769052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 119861129461846) (lf 1990885) (lf 1990885)) (node (lf 16980549869) (lf 1098987173548294214) (lf 16980549869) (lf 16980549869))) (node (node (lf 4362346525) (lf 878307492667850806) (lf 8707745998485074772004) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 1008906378532012072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 1062972116733624328) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244301) (lf 1098953083653816328) (lf 3244301) (lf 3244301)))) (node (node (node (lf 882795696851320965) (lf 3342667) (lf 801730896981164044) (lf 882795696851320965)) (node (lf 25841409253391) (lf 864770297587728400) (lf 7748542335944778924082) (lf 25841409253391)) (node (lf 6241804309) (lf 1135026961187029036) (lf 6241804309) (lf 6241804309)) (node (lf 7852679251) (lf 882795693293994020) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 1099008059235991564) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 119852807651352) (lf 972886377337913414) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 123157516910646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 1062972119552196658) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 117660831105064) (lf 1044916484390486036) (lf 10537361555)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 8265105227498765598796) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 115455097012306) (lf 2105535) (lf 2105535))) (node (node (lf 352291) (lf 981891933633462330) (lf 8707836070477622345764) (lf 352291)) (node (lf 59928551710789) (lf 16107044904) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 101161445556236) (lf 16040943787) (lf 16040943787)) (node (lf 3473693) (lf 7969732104954111623176) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1062940778772611084) (lf 1122313)) (node (lf 16174817455) (lf 131951059927056) (lf 882806688208945208) (lf 16174817455)) (node (lf 65426915254343) (lf 8265105211006091182126) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1044925280483532836) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 13087408144) (lf 747678908178284564) (lf 10403094675)) (node (lf 66524816023607) (lf 1008911876090232856) (lf 9002984000946279481426) (lf 66524816023607)) (node (lf 8389369933) (lf 113262583201856) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812229816) (lf 891820491177246788) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164982626875768844) (lf 1335340) (lf 6567806592340562624548) (lf 10478164982626875768844)) (node (lf 614467) (lf 3490021416) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9298167939321234718810) (lf 16443547845) (lf 16443547845)) (node (lf 8658034801) (lf 1098997069152944216) (lf 8658034801) (lf 8658034801))) (node (node (lf 15302172834) (lf 16107044931) (lf 8707691956389057855526) (lf 15302172834)) (node (lf 61028197556295) (lf 819750793317302316) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 6376095756) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 6789203534629336137736) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 8707754990291166740488) (lf 1597573)) (node (lf 57727112241189) (lf 1117010368419266646) (lf 7231952432688632627242) (lf 57727112241189)) (node (lf 16174915729) (lf 12885426220) (lf 16174915729) (lf 16174915729)) (node (lf 16040943791) (lf 1004410478975811604) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476885643) (lf 3178861) (lf 1098979471933243404) (lf 11476885643)) (node (lf 1089973376620322978) (lf 102258474024984) (lf 1044936275599786040) (lf 1089973376620322978)) (node (lf 5973401625) (lf 14630469684) (lf 5973401625) (lf 5973401625)) (node (lf 7986667575) (lf 1098969576328912934) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 123156241842200) (lf 7969822183543728963604) (lf 1237015)) (node (lf 1531963) (lf 1135030259721961496) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450662432) (lf 117661435084876) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852675792889672658419804) (lf 1098986074036666436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269911) (lf 1597492) (lf 7453313358275015016484) (lf 1269911)) (node (lf 127008023109831) (lf 426024) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 882780300131205128) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227907) (lf 666607512983797768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 738671705165299724) (lf 1409392645)) (node (lf 1053944579064422562) (lf 79168327188496) (lf 9003074050948594499626) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 981896874993221676) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194345) (lf 1062972117538930708) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 3424633) (lf 1098989367538040844) (lf 9731956875)) (node (lf 1499191) (lf 119852807585816) (lf 8707836088069808390212) (lf 1499191)) (node (lf 51133398278219) (lf 1080987063388209204) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 882810542271004722) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846101) (lf 1008913529384468508) (lf 909808494763917332) (lf 48932092846101)) (node (lf 16980123805) (lf 918820090991247388) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 138552827412566) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 972888583004946506) (lf 1056879) (lf 1056879))) (node (node (lf 6509830169) (lf 927848737836482614) (lf 9002902910864219226148) (lf 6509830169)) (node (lf 129206509478091) (lf 1008908577555300392) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 122605478772748) (lf 1925227) (lf 1925227)) (node (lf 3408145) (lf 7231790284410349322248) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 909817289648668684) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 981863889644191760) (lf 9002956961756329164850) (lf 11142328850567594852366)) (node (lf 6241853509) (lf 819750793317351470) (lf 6241853509) (lf 6241853509)) (node (lf 8255332435) (lf 909832139095752740) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956873) (lf 3473791) (lf 6789140490831622602772) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 138546787024920) (lf 945866978596896842) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 9150503894947532996662) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 882810542673657912) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 123158389325864) (lf 9003056024455457079316) (lf 12550627475)) (node (lf 1581121) (lf 119857237147676) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 1062964973599031378) (lf 2056383) (lf 2056383))) (node (node (lf 1400995) (lf 13087801408) (lf 1098968476817260580) (lf 1400995)) (node (lf 59928551710733) (lf 981896874993221672) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 122608700391436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473695) (lf 9002749773083725561864) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9739988966106397196292) (lf 3375457) (lf 972870983906312204) (lf 9739988966106397196292)) (node (lf 16107700398) (lf 8265105194513416765456) (lf 7969885253729721565240) (lf 16107700398)) (node (lf 135804250415315) (lf 918834384642424884) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389599349) (lf 1098983323445657636) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 8560054943508725055508) (lf 14161207443)) (node (lf 35737953542185) (lf 13690830872) (lf 8707908153360427843666) (lf 35737953542185)) (node (lf 105181121531399715726917660) (lf 136352327729216) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056315) (lf 909834883244310596) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 117658683621420) (lf 7748398213060121411620) (lf 270363)) (node (lf 1663171) (lf 360488) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455)) (node (lf 8657969217) (lf 127558314950748) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239724216359) (lf 963882483530252364) (lf 9002893904764476096550) (lf 30239724216359)) (node (lf 13893198023) (lf 1135002771930857516) (lf 13893198023) (lf 13893198023)) (node (lf 139104127590605) (lf 127558314950668) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457325) (lf 9002812823478508863496) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 9002920909869565952008) (lf 1597575)) (node (lf 31338833158153) (lf 1135030262339436640) (lf 8707691958588081111082) (lf 31338833158153)) (node (lf 131955221430416) (lf 1008911876090232876) (lf 131955221430416) (lf 131955221430416)) (node (lf 8855513644349823500462) (lf 945837291984273428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 3285391) (lf 107758314094604) (lf 24740957921293)) (node (lf 31339638579237) (lf 113254932480024) (lf 9003056044246666379320) (lf 31339638579237)) (node (lf 8120967257) (lf 16912449588) (lf 8120967257) (lf 8120967257)) (node (lf 16712130775) (lf 882798991828877354) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659603) (lf 107212853018652) (lf 9002839851673342902292) (lf 5838659603)) (node (lf 12550824091) (lf 819740897712603164) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 136353133035596) (lf 843877) (lf 843877)) (node (lf 14020088513050675347548) (lf 909835982755938374) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237135) (lf 117660831105076) (lf 8560118002699601379364) (lf 1237135)) (node (lf 1035941177349128326) (lf 119852807651368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 909801897895477256) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 828737101985054728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 909808493555515404) (lf 4630683653)) (node (lf 24741897609229) (lf 918813493921382416) (lf 8560118010396182773810) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 963883575726948396) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175177961) (lf 747687704472633380) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 3539321) (lf 118753430536204) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 11677319192) (lf 1098986069003305028) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 7527109351664846848054) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943320) (lf 1004418177570586674) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210772) (lf 13086654504) (lf 945837291782946836) (lf 84628054252200188107210772)) (node (lf 138551351525532) (lf 1080949679992504348) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925315) (lf 138553095848026) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 1044946177043005514) (lf 1007711) (lf 1007711))) (node (node (lf 10805813393) (lf 1135014320695902262) (lf 8707773020082839044132) (lf 10805813393)) (node (lf 129207314800843) (lf 1008911876090232872) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 105014500835340) (lf 7449960491) (lf 7449960491)) (node (lf 3522833) (lf 9002677715489687502856) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 1044925280483049484) (lf 11208302727)) (node (lf 16040452267) (lf 100065222246416) (lf 1044932977064902706) (lf 16040452267)) (node (lf 5973254165) (lf 112161863598126) (lf 5973254165) (lf 5973254165)) (node (lf 16846332147) (lf 1004418176631062564) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319057) (lf 1597475) (lf 7969732111551181389844) (lf 1319057)) (node (lf 9076653868811560468630) (lf 1008906378532012056) (lf 8707836091368343273546) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 113262180548666) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238713) (lf 1004421476508172344) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043618171440365453450) (lf 138551552344104) (lf 6789149506826970382372) (lf 8043618171440365453450)) (node (lf 1441222253865320480) (lf 138548935098396) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6778560549) (lf 8265105228598277226574) (lf 6778560549) (lf 6778560549)) (node (lf 1958111) (lf 118760074346584) (lf 1958111) (lf 1958111))) (node (node (lf 29139809902597) (lf 13691805772) (lf 6789167522324991524902) (lf 29139809902597)) (node (lf 59929625468941) (lf 1135019264605519912) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662957) (lf 111057050353676) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195173) (lf 7969741112153366380552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 828760191729549324) (lf 79174032212100)) (node (lf 16107700368) (lf 864776894657298456) (lf 7969903268128231079992) (lf 16107700368)) (node (lf 135804250415255) (lf 1080966172666970164) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028083) (lf 1004396186532397094) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 107214061027352) (lf 7231925398996240449556) (lf 1220629)) (node (lf 66524279119913) (lf 16107044888) (lf 1098997064119582808) (lf 66524279119913)) (node (lf 778327) (lf 9150503900445091135552) (lf 778327) (lf 778327)) (node (lf 8255332411) (lf 1004418178778546244) (lf 8255332411) (lf 8255332411))) (node (node (lf 221207) (lf 136350381572140) (lf 9002776810074652622884) (lf 221207)) (node (lf 125907840311429) (lf 119852807585832) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 127558314950719) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 134148203970623) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811120685952419553314) (lf 1117004870861127756) (lf 8560235097389424853030) (lf 88859811120685952419553314)) (node (lf 13893165199) (lf 426028) (lf 13893165199) (lf 13893165199)) (node (lf 1135039063399416012) (lf 134153237331980) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3408175) (lf 7748461248061741924360) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335443) (lf 3473729) (lf 8560262102494514708488) (lf 1335443)) (node (lf 1400875) (lf 864770297587499024) (lf 8707755008982864412714) (lf 1400875)) (node (lf 1728595) (lf 13825065004) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 1004421474092253204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 972886377069330444) (lf 80999653353768227677749252)) (node (lf 64324987412517) (lf 136347495235608) (lf 8560199085085080240196) (lf 64324987412517)) (node (lf 136904298930391) (lf 1135019264605519924) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 1004418177033715754) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 878301993364799516) (lf 882786896999645204) (lf 12282159239)) (node (lf 16845856923) (lf 1008892084880736284) (lf 16845856923) (lf 16845856923)) (node (lf 942115) (lf 123159127523406) (lf 942115) (lf 942115)) (node (lf 16980599021) (lf 1044943978019749958) (lf 16980599021) (lf 16980599021))) (node (node (lf 1826959) (lf 138546787147828) (lf 7748515306650433257508) (lf 1826959)) (node (lf 50033081294923) (lf 837769590141796392) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 1044940126038065160) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 972852292208394248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 1044916484389896204) (lf 13221568645)) (node (lf 1351139264859291684) (lf 918813493921415184) (lf 9002893911361545863218) (lf 1351139264859291684)) (node (lf 7852466259) (lf 981902372551442476) (lf 7852466259) (lf 7852466259)) (node (lf 17248952553) (lf 860285396368900132) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 3391869) (lf 129749620588556) (lf 1187857)) (node (lf 135802102669491) (lf 426008) (lf 7969903275824812474438) (lf 135802102669491)) (node (lf 1126021967331868874) (lf 8855301946572114755638) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 113643749955258445145505848) (lf 122607492628530) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 1335336) (lf 972858889547218964) (lf 1269787)) (node (lf 532543) (lf 105563585773596) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 136355548954736) (lf 1597603) (lf 1597603)) (node (lf 2105595) (lf 1062972121162809418) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 927843788759089210) (lf 8707809048879858073636) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 13825065000) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 105015306240012) (lf 16846266603) (lf 16846266603)) (node (lf 3473689) (lf 6789140484234552836104) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 828753594659684364) (lf 11208417415)) (node (lf 96218744414351) (lf 112159850332176) (lf 9003074055346641010738) (lf 96218744414351)) (node (lf 7852498965) (lf 136351119769646) (lf 7852498965) (lf 7852498965)) (node (lf 16577880243) (lf 105014367060004) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 89619861700624) (lf 9002749779680795328532) (lf 3422773267)) (node (lf 31339772813337) (lf 12482723864) (lf 8707908148962381332554) (lf 31339772813337)) (node (lf 6510321693) (lf 8265060181606887161914) (lf 6510321693) (lf 6510321693)) (node (lf 141303956054201) (lf 1044957721445335096) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127537679366701088780) (lf 100066497314860) (lf 747687704271306788) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 8265123215508996046876) (lf 12953526433) (lf 12953526433)) (node (lf 15638241445) (lf 8855446079352376918102) (lf 15638241445) (lf 15638241445)) (node (lf 8658067577) (lf 1044957723592818776) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274378863047984037892) (lf 15033720928) (lf 9002812839971183280166) (lf 88255274378863047984037892)) (node (lf 130305886871749) (lf 1080987063388209192) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 122609640030220) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162407) (lf 9002758780282980319240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9664798852) (lf 3195235) (lf 1098976173398310924) (lf 9664798852)) (node (lf 32439150206995) (lf 1008892084880637976) (lf 7969939296925250109496) (lf 32439150206995)) (node (lf 9076798002144061571270) (lf 927847081589604404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555110105330) (lf 882796792805621798) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3556974613) (lf 107215269134360) (lf 801722103706828820) (lf 3556974613)) (node (lf 66524816023577) (lf 981896874993221656) (lf 1099005860212703324) (lf 66524816023577)) (node (lf 1827031) (lf 8265123235300205346880) (lf 1827031) (lf 1827031)) (node (lf 16980599003) (lf 107758515617860) (lf 16980599003) (lf 16980599003))) (node (node (lf 516119) (lf 11678277678) (lf 7748434241857140441124) (lf 516119)) (node (lf 125357547602052) (lf 138546786959400) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 1004384089891045384) (lf 15638257831) (lf 15638257831)) (node (lf 17249018049) (lf 1062977062656868447) (lf 17249018049) (lf 17249018049))) (node (node (lf 127005875364007) (lf 981897981551394894) (lf 9002983976757023670310) (lf 127005875364007)) (node (lf 15101190349) (lf 837769590141796396) (lf 15101190349) (lf 15101190349)) (node (lf 7584211023) (lf 1004392886789505044) (lf 7584211023) (lf 7584211023)) (node (lf 3522863) (lf 8707691939896383438856) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 1138821) (lf 3359031) (lf 8707745983091911983112) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 9003074048749571244070) (lf 8486322024707295297670)) (node (lf 16174932113) (lf 1116992771199516716) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 1004403881905946644) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 3178857) (lf 101161244229644) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 95660598951960) (lf 8560262128882793775160) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 13690830900) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 1062954526560845862) (lf 8121147479) (lf 8121147479))) (node (node (lf 10000416900) (lf 117658683621400) (lf 7305739396888977145876) (lf 10000416900)) (node (lf 136352328261814) (lf 1135026961187029016) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 9150666030031676768320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9298289549712696230074) (lf 1062957277017636932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 107214597963828) (lf 9002812838871671652388) (lf 1319055)) (node (lf 12027736546106338197510) (lf 100059182432296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 860285394489851912) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 1099008064269221996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 102816082649227) (lf 7084252365015470014480) (lf 1098971775352143914) (lf 102816082649227)) (node (lf 133605361377491) (lf 16643981356) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200706664) (lf 1044957719029415956) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3277175) (lf 111056849027084) (lf 3154255887)) (node (lf 64324987297813) (lf 360472) (lf 8560235113882099269700) (lf 64324987297813)) (node (lf 136354476007638) (lf 1008926169741606964) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393785) (lf 1062972119015325738) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 48929945346057) (lf 963877533110681628) (lf 8707754996888236507156) (lf 48929945346057)) (node (lf 12953542813) (lf 95667980976156) (lf 12953542813) (lf 12953542813)) (node (lf 1876163) (lf 123159664394326) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 1098987168514957382) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830173) (lf 13087719478) (lf 9002893903664964468772) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 1080963973643681832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 1098953083654496264) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293453) (lf 6051198663690790535176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3457357) (lf 828752495148040204) (lf 1105927)) (node (lf 61026049810471) (lf 9664102416) (lf 8707773027779420438578) (lf 61026049810471)) (node (lf 7852417093) (lf 1080987063388209196) (lf 7852417093) (lf 7852417093)) (node (lf 7852679219) (lf 1004410480049553444) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 6125057704176870785044) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 123151745187864) (lf 1062958370959097926) (lf 135801968418983)) (node (lf 6510321755) (lf 131953610063926) (lf 6510321755) (lf 6510321755)) (node (lf 136905775456473) (lf 1098976173398417458) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361547) (lf 119857706909736) (lf 1062930883168403476) (lf 10537361547)) (node (lf 1564859) (lf 112160655638556) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 9298122895628379537484) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 122609640112210) (lf 2056439) (lf 2056439))) (node (node (lf 417827) (lf 1008908582051905594) (lf 9002983975657512042532) (lf 417827)) (node (lf 42336231399437) (lf 16643981352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 122607894986764) (lf 16846250187) (lf 16846250187)) (node (lf 3490077) (lf 738665111853760520) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164743) (lf 3178845) (lf 828755793682972684) (lf 22541666164743)) (node (lf 16174669969) (lf 136349106503696) (lf 8560172056890246201400) (lf 16174669969)) (node (lf 103367511432038939215151126) (lf 837769590141796404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867123) (lf 1044957720103157796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 918841536031588368) (lf 9002758786880050085908) (lf 12013707411)) (node (lf 31339772715033) (lf 1080969471201902616) (lf 1044950569250947154) (lf 31339772715033)) (node (lf 6241755165) (lf 117660629778496) (lf 6241755165) (lf 6241755165)) (node (lf 9187586568371679461560) (lf 891820484734795844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361557) (lf 1597484) (lf 6789167521225479897124) (lf 10537361557)) (node (lf 680003) (lf 100059182366760) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9150666047623862812768) (lf 16443547813) (lf 16443547813)) (node (lf 8658034785) (lf 1099000919121363032) (lf 8658034785) (lf 8658034785))) (node (node (lf 125355399856260) (lf 16107724912) (lf 9002839861568947552294) (lf 125355399856260)) (node (lf 43435743043599) (lf 837765192095219756) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 14966030348) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375405) (lf 801715506637062152) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7969903241739952013320) (lf 1138823)) (node (lf 31338833174537) (lf 1008926176385433690) (lf 7969822195638356869162) (lf 31338833174537)) (node (lf 16175079569) (lf 918839882200645676) (lf 16175079569) (lf 16175079569)) (node (lf 16040911055) (lf 891794096455729172) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 3244397) (lf 909834881834975244) (lf 13624369291)) (node (lf 1089971177395601554) (lf 105557411561496) (lf 1062950674377703480) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 15033172020) (lf 66526963769431) (lf 66526963769431)) (node (lf 113038991888536552793096246) (lf 860285396771553322) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1677910035) (lf 123158389325848) (lf 828743701471100948) (lf 1677910035)) (node (lf 11585104751532957909018) (lf 1135043453861691416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821465) (lf 119860458373196) (lf 17248821465) (lf 17248821465)) (node (lf 14020102025499227619436) (lf 1098986069003329604) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269903) (lf 112163272884276) (lf 7748461263454904713252) (lf 1269903)) (node (lf 118211393151111) (lf 112155286732840) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 1004410478170505224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3252619) (lf 738665108095467528) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 765693303332175884) (lf 2483134469)) (node (lf 1053937981793255562) (lf 819734300642836496) (lf 7231952437086679138354) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 1008918473160097836) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 1098983322371915796) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3449251) (lf 115454895603724) (lf 9731956871)) (node (lf 31339772796967) (lf 123151745122328) (lf 9002983993249698086980) (lf 31339772796967)) (node (lf 50033349713947) (lf 1135030259721961524) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 1004410480989077554) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48930482233353) (lf 1135014318951071772) (lf 8707773011286746021908) (lf 48930482233353)) (node (lf 12886425756) (lf 927827290380206108) (lf 12886425756) (lf 12886425756)) (node (lf 1892547) (lf 123159932829786) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 972888576562495562) (lf 1056863) (lf 1056863))) (node (node (lf 4362346513) (lf 981891933365026870) (lf 7969903257133114802212) (lf 4362346513)) (node (lf 113813212455051) (lf 12885426216) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 105014366601228) (lf 8255283307) (lf 8255283307)) (node (lf 3440913) (lf 7748299118475156291592) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 945846087204503564) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1008885487811067920) (lf 972875382221635634) (lf 11142328850567594819598)) (node (lf 7852499033) (lf 11677368366) (lf 7852499033) (lf 7852499033)) (node (lf 8255332403) (lf 909817291058266148) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187983) (lf 3506559) (lf 7231862348601457147924) (lf 1187983)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9002956974950468698186) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 8265123229802647207990) (lf 6241869901) (lf 6241869901)) (node (lf 141303956283609) (lf 882806688410271800) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111123) (lf 131954482479144) (lf 9003074038853966594068) (lf 14698111123)) (node (lf 1441187619047669792) (lf 123155772080156) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7315693605) (lf 9150593979034708475980) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 1062964968028889170) (lf 2023663) (lf 2023663))) (node (node (lf 1466531) (lf 927847087293972544) (lf 8707908128071660404772) (lf 1466531)) (node (lf 59929625468997) (lf 1008918473160097832) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 108864469516300) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 6272640657369000624136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 93464662720524) (lf 9740061023700435124228)) (node (lf 16107552912) (lf 85764591550488) (lf 891813887463702584) (lf 16107552912)) (node (lf 119311441748119) (lf 1008906378532012084) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 1098968476817285156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 107212852920344) (lf 8707628896098669903892) (lf 12013756563)) (node (lf 35737953542169) (lf 13825064984) (lf 9003056058540317540434) (lf 35737953542169)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911)) (node (lf 8389615731) (lf 1004413780731969604) (lf 8389615731) (lf 8389615731))) (node (node (lf 270359) (lf 119857706909740) (lf 7969759141945038684196) (lf 270359)) (node (lf 1728707) (lf 112155286667304) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 122605479125012) (lf 7986815079) (lf 7986815079)) (node (lf 8657838145) (lf 129755190755420) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628003282983) (lf 981896882039767116) (lf 8560181054193896308774) (lf 56628003282983)) (node (lf 16040714443) (lf 100059182432300) (lf 16040714443) (lf 16040714443)) (node (lf 9298240007368016167116) (lf 129755190755340) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506477) (lf 7231952413996934955016) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 945830694713180168) (lf 1204363)) (node (lf 57728185999397) (lf 1135043458626453624) (lf 9002839863767970807850) (lf 57728185999397)) (node (lf 1080987069697327248) (lf 1116998268757737516) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1974385) (lf 1004418175557320724) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3375473) (lf 1044942872669356044) (lf 42333143965709)) (node (lf 31339638579221) (lf 117653515862040) (lf 9003074058645175894072) (lf 31339638579221)) (node (lf 6510288921) (lf 981896874993221684) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 1004410480452206634) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 89620667007004) (lf 7453367392674450538516) (lf 5838921751)) (node (lf 16845856947) (lf 864776894657396764) (lf 16845856947) (lf 16845856947)) (node (lf 876647) (lf 138552156323916) (lf 876647) (lf 876647)) (node (lf 14020102025498824900700) (lf 108864469696582) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1564823) (lf 119859854393396) (lf 8707691955289546227748) (lf 1564823)) (node (lf 1035945575395639430) (lf 123151745187880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004648) (lf 105012488011784) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3416479) (lf 882780298318807048) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 945837291111350284) (lf 4630814725)) (node (lf 59926403964965) (lf 1008885487810969616) (lf 8707691962986127622194) (lf 59926403964965)) (node (lf 8929206034056095482002) (lf 981897974504865836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952557) (lf 860280998322323492) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 3187075) (lf 1044953867785797644) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 100059182432280) (lf 8707908145663846449220) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 105565330604086) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 972882534818578482) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252196339615170568) (lf 107214597963816) (lf 8560235087493820203028) (lf 84628054252196339615170568)) (node (lf 16912957596) (lf 1134992876326256668) (lf 16912957596) (lf 16912957596)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 1044946171204460618) (lf 974959) (lf 974959))) (node (node (lf 12953329821) (lf 864793393975787578) (lf 7969939285930133831716) (lf 12953329821)) (node (lf 8634058124478226456770) (lf 1080969471201902632) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266859) (lf 91265840758796) (lf 8255266859) (lf 8255266859)) (node (lf 3375385) (lf 6125057697579801018376) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 1062939679260966924) (lf 13355786375)) (node (lf 11745419407) (lf 102264245534736) (lf 1098976173398655026) (lf 11745419407)) (node (lf 7852466197) (lf 113261375242286) (lf 7852466197) (lf 7852466197)) (node (lf 16443662547) (lf 972882533879054372) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 107212047581200) (lf 738671708923527188) (lf 1204243)) (node (lf 1515577) (lf 1080963973643681816) (lf 1044946171204436042) (lf 1515577)) (node (lf 68725718605853) (lf 123157785346106) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641107641) (lf 105015709237304) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 10939170860) (lf 7231871364596804927524) (lf 1286173)) (node (lf 1581241) (lf 8043699236229295472668) (lf 1581241) (lf 1581241)) (node (lf 15906709733) (lf 8265123242996786741326) (lf 15906709733) (lf 15906709733)) (node (lf 1958079) (lf 118753631895640) (lf 1958079) (lf 1958079))) (node (node (lf 55528894308389) (lf 13826023502) (lf 8560054953404329705510) (lf 55528894308389)) (node (lf 12249124504285601153092) (lf 1008919572671741992) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 122609103093772) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227941) (lf 747672311108517896) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79174032212100) (lf 3514795) (lf 882803388063301644) (lf 79174032212100)) (node (lf 1466419) (lf 10469212184) (lf 909828285973217336) (lf 1466419)) (node (lf 135804116164807) (lf 1135009369000722484) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 860285396503117862) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29138736029715) (lf 13086654488) (lf 7305712375291212873748) (lf 29138736029715)) (node (lf 66524279119897) (lf 16643981336) (lf 8707908156658962727000) (lf 66524279119897)) (node (lf 778319) (lf 9298077853035035983936) (lf 778319) (lf 778319)) (node (lf 8255135803) (lf 972885284470063172) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 138549404860460) (lf 6789203550022498926628) (lf 221199)) (node (lf 125358017388738) (lf 123151745122344) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040927463) (lf 105012487356424) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 134148203995228) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811084653856798556166) (lf 1135019269370642508) (lf 9002956955159259398182) (lf 88859811084653856798556166)) (node (lf 16040714383) (lf 112155286732844) (lf 16040714383) (lf 16040714383)) (node (lf 1135037413930598604) (lf 134148203995148) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440943) (lf 7969822176946659196936) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597587) (lf 3506497) (lf 8707836055084459556872) (lf 1597587)) (node (lf 32438747504683) (lf 9663873040) (lf 8560235099588448108586) (lf 32438747504683)) (node (lf 6107619411) (lf 14362001452) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132323242088) (lf 81370236551188) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 108857825738764) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 138546786926616) (lf 8707773037675025088580) (lf 64324987412501)) (node (lf 136354476007638) (lf 981897974504865844) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577781943) (lf 972882534281707562) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 878304192388087836) (lf 8560172037099036901396) (lf 14429642887)) (node (lf 102816351084699) (lf 85765396987932) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 131955220676686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 1062958376529264710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 138551552344116) (lf 7969876235535350530084) (lf 8191210140627507527822)) (node (lf 58829174317131) (lf 864791188308672552) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803301) (lf 1044957718224109576) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 74772964802568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 1062930883167813644) (lf 11074183301)) (node (lf 1351139264859291660) (lf 1008885487811002384) (lf 7748524321546269409330) (lf 1351139264859291660)) (node (lf 5973368853) (lf 1008923970718318636) (lf 5973368853) (lf 5973368853)) (node (lf 1974505) (lf 1004400584444756004) (lf 1974505) (lf 1974505))) (node (node (lf 9346855575561) (lf 3416479) (lf 134148203970572) (lf 9346855575561)) (node (lf 101717107859607) (lf 112155286732824) (lf 909835982554611782) (lf 101717107859607)) (node (lf 999919527894007962) (lf 9150449851752004452406) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 113643749955257345633878072) (lf 1044940128856637490) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 548904) (lf 8560262109091584475156) (lf 3959660571)) (node (lf 516155) (lf 8043645193033766928412) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 138554572243056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105591) (lf 1098989367538212938) (lf 2105591) (lf 2105591))) (node (node (lf 15101075617) (lf 927848738104918074) (lf 9002956954059747770404) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 14362001448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 97862910623756) (lf 15906726091) (lf 15906726091)) (node (lf 3490073) (lf 7231862342004387381256) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 972868784883023884) (lf 13355901063)) (node (lf 131403384938639) (lf 117657408552976) (lf 7453367412465659838520) (lf 131403384938639)) (node (lf 7852302357) (lf 138550143057966) (lf 7852302357) (lf 7852302357)) (node (lf 16846315731) (lf 90166329573412) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570256915) (lf 878297594512916496) (lf 6789149498030877360148) (lf 5570256915)) (node (lf 66524279136309) (lf 12885426200) (lf 9003056054142271029322) (lf 66524279136309)) (node (lf 68725987057741) (lf 8265105217603160948794) (lf 68725987057741) (lf 68725987057741)) (node (lf 136904835801273) (lf 1062954527768805432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164982626875818004) (lf 102265520603180) (lf 8560036937906308562980) (lf 10478164982626875818004)) (node (lf 1597507) (lf 9298140883638609985564) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 9298167937122211463254) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 1062968272133914712) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274414891845003001860) (lf 15033983072) (lf 7231952430489609371686) (lf 88255274414891845003001860)) (node (lf 15906480325) (lf 1135030259721961512) (lf 15906480325) (lf 15906480325)) (node (lf 110016824881924623630630988) (lf 118760074313740) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309863) (lf 6789167505832317108232) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3228003) (lf 882806686598234124) (lf 1138699)) (node (lf 63225878454323) (lf 1080949679992307736) (lf 945857082992246840) (lf 63225878454323)) (node (lf 8191327264458147414166) (lf 1008911876090232884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136355885498596) (lf 1004410480183771174) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3557007381) (lf 1597464) (lf 8560090972305744085012) (lf 3557007381)) (node (lf 66524279021593) (lf 1008918473160097816) (lf 1099008059235991644) (lf 66524279021593)) (node (lf 1827023) (lf 8855419045659984740416) (lf 1827023) (lf 1827023)) (node (lf 16980598971) (lf 122608700588100) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 13087653934) (lf 7969795170742057713700) (lf 778263)) (node (lf 1026932878448541828) (lf 95661001654312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 860277697908342792) (lf 16040911047) (lf 16040911047)) (node (lf 17248952545) (lf 1062977070374420584) (lf 17248952545) (lf 17248952545))) (node (node (lf 819750800901554310) (lf 1008919577168183374) (lf 1044926379995136038) (lf 819750800901554310)) (node (lf 16174932173) (lf 864791188308672556) (lf 16174932173) (lf 16174932173)) (node (lf 7584210991) (lf 860278798225293332) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 9002839845076273135624) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1204357) (lf 3424567) (lf 9002893888271801679880) (lf 1204357)) (node (lf 31338833174565) (lf 981902379597906006) (lf 801734198334734378) (lf 31338833174565)) (node (lf 16175079629) (lf 12482723884) (lf 16175079629) (lf 16175079629)) (node (lf 16175194287) (lf 882810540257738772) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3211625) (lf 1044936275599491084) (lf 11476787339)) (node (lf 102816619585683) (lf 3489988632) (lf 8707836081472738623544) (lf 102816619585683)) (node (lf 6510288983) (lf 13825065012) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 1062972118746890278) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 117660831105048) (lf 7453313349478921994260) (lf 85771907383428)) (node (lf 136352328261814) (lf 1080987063388209176) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095537184) (lf 9298239982621621616704) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2072701) (lf 1062957271447494724) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 107214866432052) (lf 7231952429390097743908) (lf 1564833)) (node (lf 12027736550504384708614) (lf 102258474123304) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 860288693024784392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195139) (lf 1099008059235991647) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 9003056017858387312648) (lf 2483101701)) (node (lf 129204361715851) (lf 85771570872336) (lf 8707908131370195288106) (lf 129204361715851)) (node (lf 120410953375891) (lf 16912449580) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 1062954525352886292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 3375481) (lf 1044946171204288524) (lf 5301739535)) (node (lf 11363716797751741530132) (lf 112155286667288) (lf 9002956971651933814852) (lf 11363716797751741530132)) (node (lf 16644833497) (lf 1080983764853276724) (lf 16644833497) (lf 16644833497)) (node (lf 66528440295513) (lf 1099000916034355242) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 31337759285257) (lf 981891931620196380) (lf 9002902902068126203924) (lf 31337759285257)) (node (lf 16980123835) (lf 864776894657495068) (lf 16980123835) (lf 16980123835)) (node (lf 1876131) (lf 131955757547606) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 945866978798223434) (lf 1056891) (lf 1056891))) (node (node (lf 2214797329) (lf 918841538581725238) (lf 7969885242734605287460) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 1135007169977434152) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355549880550) (lf 105013292728332) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326221) (lf 6567707497755597504520) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 882795691481792524) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 918813493921480720) (lf 9002920932959310135346) (lf 11142112669538808283150)) (node (lf 5570600981) (lf 1117015860944044076) (lf 5570600981) (lf 5570600981)) (node (lf 7986896979) (lf 891817740586237988) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 6272631656766815633428) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 131948911951896) (lf 1098987168514932806) (lf 135801968418967)) (node (lf 53332555817037) (lf 136351656640566) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 1098983324385181746) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 119859854393384) (lf 1098959680724238356) (lf 12550643867)) (node (lf 1564855) (lf 113260167282716) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 8265123241897275113548) (lf 7047258149) (lf 7047258149)) (node (lf 2056431) (lf 1044950575089516626) (lf 2056431) (lf 2056431))) (node (node (lf 1351843) (lf 1008913531397734458) (lf 1044925280483508260) (lf 1351843)) (node (lf 59929625469003) (lf 16912449576) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 107764957872140) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 8560027915313891016712) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 882798990016725004) (lf 22541666164741)) (node (lf 16174817425) (lf 138548129792016) (lf 8707746009480191049784) (lf 16174817425)) (node (lf 103367511432038939215052822) (lf 864791188308672564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121131123) (lf 1062954526426628132) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161191059) (lf 927831143100301328) (lf 6567806583544469602324) (lf 14161191059)) (node (lf 66524279136297) (lf 1116998268757737496) (lf 1062964968028864594) (lf 66524279136297)) (node (lf 8389369885) (lf 123158187999296) (lf 8389369885) (lf 8389369885)) (node (lf 9445854497302006923448) (lf 1004411581708681284) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805813397) (lf 112163272884268) (lf 7231889378995314442276) (lf 10805813397)) (node (lf 1614019) (lf 102258474057768) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 9298240000213807661152) (lf 15369543845) (lf 15369543845)) (node (lf 8658034753) (lf 127556167467100) (lf 8658034753) (lf 8658034753))) (node (node (lf 125355399856260) (lf 16644595832) (lf 7748515307749944885286) (lf 125355399856260)) (node (lf 12322920488879339945998) (lf 11677319212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091621) (lf 127556167467020) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391789) (lf 8560090965708674318344) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 8560199052099731406856) (lf 1204359)) (node (lf 57728185999399) (lf 1135026965952036954) (lf 828755796099006506) (lf 57728185999399)) (node (lf 131956429406412) (lf 963875879145439276) (lf 131956429406412) (lf 131956429406412)) (node (lf 16040911023) (lf 1004411578487455764) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 3309933) (lf 945863679390810124) (lf 13624500363)) (node (lf 1089973376418857106) (lf 327704) (lf 1098979471933538360) (lf 1089973376418857106)) (node (lf 53332287348761) (lf 16107044916) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 860288695306485802) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 136352529055768) (lf 8560117993903508357140) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 85764860084252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272225) (lf 123158993305676) (lf 15101272225) (lf 15101272225)) (node (lf 14020102025499227619420) (lf 1099000917779185732) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564827) (lf 113260637044788) (lf 7969822192339821985828) (lf 1564827)) (node (lf 1035945575865442498) (lf 113254932578344) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044900) (lf 891817738707189768) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293443) (lf 747672307484426248) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 828743699054886924) (lf 4630618117)) (node (lf 1053944578863022218) (lf 864770297587630096) (lf 7969822200036403380274) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1080976068271767596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974511) (lf 1099000914557960212) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 3473785) (lf 1044950569250865164) (lf 11745239183)) (node (lf 31339772796951) (lf 136347495268376) (lf 1044942872669552708) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 1135039055815114804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 891817741525762098) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846089) (lf 10939105320) (lf 9002920916466635718676) (lf 48932092846089)) (node (lf 16913006778) (lf 981870486713958428) (lf 16913006778) (lf 16913006778)) (node (lf 1892515) (lf 131956025983066) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 111057050501194) (lf 1007735) (lf 1007735))) (node (node (lf 6509830161) (lf 1008906383028650038) (lf 909817290856939556) (lf 6509830161)) (node (lf 129207314784459) (lf 918839882200645672) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 90166329114636) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 666607517815701512) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 972867685371379724) (lf 9597689991)) (node (lf 11745452199) (lf 1080943082922737680) (lf 8707836078174203740210) (lf 11745452199)) (node (lf 6241853461) (lf 918829986595897390) (lf 6241853461) (lf 6241853461)) (node (lf 7718199347) (lf 1004413778584485924) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 3539327) (lf 7305649324896429572116) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 12214255640) (lf 972888576361168970) (lf 9076653869361651925142)) (node (lf 8389369947) (lf 105565599039546) (lf 8389369947) (lf 8389369947)) (node (lf 141303956283577) (lf 1004418177973239864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 136352529055784) (lf 6272640672762163413028) (lf 14698111115)) (node (lf 1441222253865320504) (lf 131951865233436) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549)) (node (lf 2023647) (lf 1062972121699680338) (lf 2023647) (lf 2023647))) (node (node (lf 1351717) (lf 1008911880586788928) (lf 9003056033251550101540) (lf 1351717)) (node (lf 51132458639373) (lf 1080976068271767592) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 108858027065356) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522847) (lf 6567788562548890320904) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098481635332) (lf 3440993) (lf 1044928579017981964) (lf 9740061028098481635332)) (node (lf 131954281660560) (lf 85764859985944) (lf 8707755016679445807160) (lf 131954281660560)) (node (lf 135804250415303) (lf 1116992771199516724) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 1099000915631702052) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 13086556184) (lf 9002776801278559600660) (lf 14161240211)) (node (lf 66524816023605) (lf 14362001432) (lf 9003074072938827055186) (lf 66524816023605)) (node (lf 794719) (lf 8265060184905422045248) (lf 794719) (lf 794719)) (node (lf 8389615707) (lf 945863686705791044) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 123156241842220) (lf 765702102780821540) (lf 270351)) (node (lf 1613893) (lf 113254932512808) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 105014367084580) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 129749620613212) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724199943) (lf 1008918479804039244) (lf 7969903258232626429990) (lf 30239724199943)) (node (lf 13893197967) (lf 102258474123308) (lf 13893197967) (lf 13893197967)) (node (lf 1135039063399416036) (lf 129749620613132) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522861) (lf 7305739390291907379208) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 9002956938666584981512) (lf 1335435)) (node (lf 57727112224777) (lf 702640708586242064) (lf 8560172049193664806954) (lf 57727112224777)) (node (lf 131956429406352) (lf 1135012667535654956) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 972882532805312532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 3408241) (lf 1062957271447273484) (lf 42334217707533)) (node (lf 64325255864371) (lf 123151745089560) (lf 7969903274725300846660) (lf 64325255864371)) (node (lf 8120901657) (lf 1008918473160097844) (lf 8120901657) (lf 8120901657)) (node (lf 16577880279) (lf 891817740988891178) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 107212853051420) (lf 7748515297854340235284) (lf 12282159251)) (node (lf 12550758555) (lf 10469310492) (lf 12550758555) (lf 12550758555)) (node (lf 942183) (lf 117661569302606) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 108858027245638) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826967) (lf 123156241842228) (lf 9002839860469435924516) (lf 1826967)) (node (lf 8486466157489704943750) (lf 131948911951912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 74773166784520) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178761) (lf 909801896485683208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 972858889278226444) (lf 10000343173)) (node (lf 59926403964941) (lf 79168327221264) (lf 9002839868166017318962) (lf 59926403964941)) (node (lf 6241853523) (lf 1008919572671741996) (lf 6241853523) (lf 6241853523)) (node (lf 1974509) (lf 765702102982148132) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3219847) (lf 1062968266563715084) (lf 13892968591)) (node (lf 101717107957927) (lf 102258474123288) (lf 9003056050843736145988) (lf 101717107957927)) (node (lf 138003407855771) (lf 7527136373262611120182) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 1004421476105519154) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210760) (lf 107214866432040) (lf 8707809040083765051412) (lf 84628054252200188107210760)) (node (lf 16913006748) (lf 7084369465202851627036) (lf 16913006748) (lf 16913006748)) (node (lf 1990851) (lf 136354475212896) (lf 1990851) (lf 1990851)) (node (lf 909407) (lf 1062960575552520266) (lf 909407) (lf 909407))) (node (node (lf 15100813469) (lf 13087752250) (lf 945846087875969060) (lf 15100813469)) (node (lf 8043708269824413548682) (lf 1135012667535654952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 105014769303564) (lf 7181262891) (lf 7181262891)) (node (lf 3408153) (lf 6272631650169745866760) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1098968476816801804) (lf 11208351879)) (node (lf 16040452263) (lf 105562780467216) (lf 8707908135768241799218) (lf 16040452263)) (node (lf 7852499013) (lf 123156980039726) (lf 7852499013) (lf 7852499013)) (node (lf 16443662515) (lf 972867685841567780) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 878287698908119056) (lf 8560027921910960783380) (lf 3422724115)) (node (lf 35737953558581) (lf 1116992771199516696) (lf 1062960569982353482) (lf 35737953558581)) (node (lf 6510321741) (lf 131953878499386) (lf 6510321741) (lf 6510321741)) (node (lf 141303956185305) (lf 122607895281720) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 4496719916) (lf 7305658340891777351716) (lf 51129237020685)) (node (lf 1581217) (lf 8265060165114212745244) (lf 1581217) (lf 1581217)) (node (lf 16443580645) (lf 8265123247394833252438) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 122610042765400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88253503491431971867082756) (lf 14362894422) (lf 8707628905994274553894) (lf 88253503491431971867082756)) (node (lf 13758980293) (lf 1008923970718318632) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930605) (lf 115461539381260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 8560036922513145774088) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9195012228) (lf 3539297) (lf 97862709297164) (lf 9195012228)) (node (lf 32439284441139) (lf 918820090991050776) (lf 8707773031077955321912) (lf 32439284441139)) (node (lf 118211661586583) (lf 12885426228) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 860288695038050342) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29139004497941) (lf 107214597963800) (lf 7748434233061047418900) (lf 29139004497941)) (node (lf 35737953443865) (lf 16912449560) (lf 9003074076237361938520) (lf 35737953443865)) (node (lf 1843423) (lf 8265069192104676802624) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 972885278027612228) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 878301994572759086) (lf 7231925407792333471780) (lf 778267)) (node (lf 112163408068740) (lf 131948911886376) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577798375) (lf 74773166129160) (lf 16577798375) (lf 16577798375)) (node (lf 17249018097) (lf 134155384815708) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811120682653817520134) (lf 963883583041880142) (lf 8560262118987189125158) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 119852807651372) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399366860) (lf 134155384815628) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3457327) (lf 828737104401334280) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 1044909887320719368) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1008885487810838544) (lf 8707809052178392956970) (lf 58827831894059)) (node (lf 63228026216531) (lf 14630469676) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657386792662171752) (lf 122605479362580) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 1062958370958917644) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 3490021400) (lf 9002920942854914785348) (lf 31339638464533)) (node (lf 15034163414) (lf 1008919572671742004) (lf 15034163414) (lf 15034163414)) (node (lf 16577650871) (lf 122606955757610) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 10940022812) (lf 8707745989688981749780) (lf 14429905047)) (node (lf 138001260109979) (lf 10469343260) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 136353267253326) (lf 1892581) (lf 1892581)) (node (lf 17249050869) (lf 1062958370959122502) (lf 17249050869) (lf 17249050869))) (node (node (lf 2214830105) (lf 837769597188259894) (lf 882795693092667428) (lf 2214830105)) (node (lf 43435877294091) (lf 12214255656) (lf 43435877294091) (lf 43435877294091)) (node (lf 1117024664621465828) (lf 1062954524547579912) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178765) (lf 1044909887320064008) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 1098959680723648524) (lf 13221666949)) (node (lf 1351139264859242508) (lf 783705503489703952) (lf 891810588928819250) (lf 1351139264859242508)) (node (lf 6241804357) (lf 1117010363385823276) (lf 6241804357) (lf 6241804357)) (node (lf 2105585) (lf 860288694903832612) (lf 2105585) (lf 2105585))) (node (node (lf 18143082815497) (lf 3441021) (lf 1062977062656868364) (lf 18143082815497)) (node (lf 135802102669479) (lf 113254932578328) (lf 945864779573641286) (lf 135802102669479)) (node (lf 1126021967331868826) (lf 112162400469046) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905775554793) (lf 1044957721042681906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 1597480) (lf 8707836061681529323540) (lf 6107144219)) (node (lf 516151) (lf 8265006121918684200988) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 138555109113976) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 972892981051457618) (lf 2105583) (lf 2105583))) (node (node (lf 303139) (lf 963872585778118714) (lf 972867685640241188) (lf 303139)) (node (lf 1679437) (lf 14630469672) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 122607492284428) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 7453223270889304653832) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 91265639432204) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 119856431841296) (lf 7748515317645549535288) (lf 8781505959233624260750)) (node (lf 1761367) (lf 8265060175009817395246) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 122606553104420) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570453523) (lf 878304191582781456) (lf 7231871355800711905300) (lf 5570453523)) (node (lf 35737953558569) (lf 918839882200645656) (lf 9003074068540780544074) (lf 35737953558569)) (node (lf 53332555702301) (lf 8265123232001670463546) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360920) (lf 1098983324787834936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164982626875817996) (lf 107214866432044) (lf 8707610890496253411364) (lf 10478164982626875817996)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 8855446081551400173658) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 1062968266563772504) (lf 8658067553) (lf 8658067553))) (node (node (lf 88255274414894044026257412) (lf 16107044899) (lf 7969822193439333613606) (lf 88255274414894044026257412)) (node (lf 129756131049668) (lf 1135039055815114792) (lf 129756131049668) (lf 129756131049668)) (node (lf 110016382146554406048989228) (lf 118753631862796) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3326247) (lf 8560054936911655288840) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1812045835) (lf 3260771) (lf 909828284765110284) (lf 1812045835)) (node (lf 32439284424723) (lf 1116978477548142616) (lf 8707809059874974351416) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 1080969471201902644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754148) (lf 909818390569893926) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 112161125400600) (lf 8707664924895688933396) (lf 85771907383428)) (node (lf 136902151184567) (lf 1117004865827602456) (lf 9003074085033454960744) (lf 136902151184567)) (node (lf 1843297) (lf 8855446067257749012544) (lf 1843297) (lf 1843297)) (node (lf 16846315739) (lf 1044942878508122180) (lf 16846315739) (lf 16846315739))) (node (node (lf 778255) (lf 927848737299611694) (lf 801730899799851044) (lf 778255)) (node (lf 1630279) (lf 819750793317302312) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 860278797419986952) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 1099005865245966440) (lf 17248952513) (lf 17248952513))) (node (node (lf 1035927981531652258) (lf 1008919579315667022) (lf 1062940778773053478) (lf 1035927981531652258)) (node (lf 13893214353) (lf 12214255660) (lf 13893214353) (lf 13893214353)) (node (lf 7449731119) (lf 1004393986301149204) (lf 7449731119) (lf 7449731119)) (node (lf 3309875) (lf 7453367386077380771848) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p36561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1494290936b24c2159c2af918f250e0f5c1dc9083042e08e498487d10f0a20b49c55385a71e1f529b5d341270520e63b8851b8df61c9228cc15501fd0dde9a0928906ee4daa1d6c21726110dde03e8ff52106008c047920d26fa4d04944853f0ace157c8c79287042e16c498487d50f1a223494181db8e120f4c2f0407da6824a2429385250a46147c76881db001a005403e83770a2e146428d86430c8a49ec917939b24c2159c2af918f250e4dcc41c9273011e4834841802d270a1f443c287db0fc2088c1d6830b23be0a4410582ab03ee0134935839508ee11d4168483983b64e6c41c9260a7370dbc9cd939ea7434d3c411539fa682076c00285890a4e07842b4539d87824a0a1bbc377250e4e6e9a092890abe4daa1bbd34125120ddc8c7856726d74dac93053998a4a147c1c9537f838607149bf920c86ef17340ed93410b12073c2b4883906ed4e5e44588b510f10dde2c485cd2682073c2b49373251214fc9399083005a0ddc8ef83ad0fc21e143e89385272a0a6c91743ad83b649cc047920d0b624dcc0df807d001a149c28f8221048208021bbc1db210600b4047920d0b6216242e69341039e15a49b981bf001a001429f85250a3e15c410593090fa21e1443c851d06c249ac1c983ad06ed4dd61b185af0a39076e0ed910b26824a2422d928283b74d0494481db0a4e14949ba92610076007c073927b08824a0a9cac1bf005a08e40ef53898b5e177a9bad34125124dd401b845d22154dd60ed93412512149c292801f08ba442c22280e724f5076e293800303c2076c8c7802d2105076e9ba805323be076c9309389231e000c29381e0a6ff4dfc917539386e217849c8c827271f228c446538980a6477c0e0800f26824a2429f85270a46082c0ee829b245e4de61478311241a4db484141db83824d04944853f0a4e14842b3855f231e4a1c10581db03ba08d414d939124194dd602a926b008a003c9bc926126ea4e1e2b3918ea6eb003c022805524d64de4930855f250e1f443c288790fb6014c8ef81c10ade0d849a092890a7e149c291820b03ee0aac9ba920d0b621474322828d245d4de63e88785105a15bc1b0934125121494291838708be1114218927aa6eb1484293805524d615bc02991df0fa21e143ed80450382082c0fa824104594d062ae9287271e4d042b2918f0ac6498401a81bf0aba4a1c29f85270a4a147c7688ed32726077c984820b042e477c7fa805326ea080c100920d04aa4e248858299245e0b0c9bc801f01da4e1c0ce53798b620d7c29f85270a46001c147908306160f44040822306e24de43f053898a4e149401b9388a72715948c7855d26e64a1a9c8c22f062248ba9bac5270a3e082c9ba53418aca463c2b19261006a0d7c2ae92870a7e4e341b88565231e1574943937300fa00342b19261006a06fc29f85270a3e208c41487850f221f843eb93090416477c100824f04824d04906538f8fae1e444148565231e158c930803506be14fc1b8938d879a4a0a9c5c3e107d649ac2b7804907094e2600f80e1270f033c03953858ab24a140df853f0a4e1494291851f1da23b4c9b393092216085c105803f01ca3fd48ef828f051a014c16182010626007c059819d02ce03fa9c1d36b25114e0634f811f059d4dfe293852306220a3a9bec23704664a1c2b0918ea6f7034403a5379916a208a9bbc70925054dd68ef824f04014dce11c90829073157c94385af06c6159c8c78563251214fc291807d0032005484183cb04724a0c384935b11161e1441c83a7095212ac219927aa6e300340028074a6df20e445a87d0a6db00bc0e182330aa6076a9b5c45725054da632f8703051d4d9e2a882a503bd4d9634f811f08fd4d8e35f86cb0ead22c63de88751161042637d84be8207156c0f1407b8212001c081407980f6000c03c53618b3e4d7e36286d70ead038e1b580e2a6bb15ec15e805b04054d6e2d783c70bc1038e2e4808f0771038607180e103394d662ca934ba6961f6a988c4fd0c220fe23efc1cd26211e4e3c987dea6af1f7441ac86910694d564648894a6a722d441c535186ce0df29a7c78510594d36416934b916a2212422c89d10894cce1b39332a69322d43f05347802a041a9a2c36706ed4d0e1aa8308a68316c4110533f8ade0e1299ec789110d4cee31885a2905f1e2441753398ab64c9299bc5e1266b20e445a888aa667158c1be53318c7a168a3cac7950f820562997c36707ba0de2996c1c703c14cae072810690831e44420532986ce0dea993c8b50fb54c960e381e6a647039c083532181924c7e43887af913a1eba2fbc119023a007a2f9c5f70a4217ca98ec11b022e007a98dc6fb029212fa98cc0a5018d4c5e02f8202a62b0cec1a94cbd810e0944118468181ca0a3233dc6810a4619ea566d315197a0bd416e8acc997b4c5465e82db15cd4c5617782d705da2b5a12dc1c904b608a2989d313086e112c92f5313a4c210fc93d531181ca195c146525da4ba498c1e29274a4bb0f241e7925ca61f05140a483baa61b4c3493b83d124b94c361e583c524cd4c2e22b843f25014c260df81da9ac3015c02d819c9ab3356424984891aad35666b084871ab14c1e21c844b22654c1698293070046009c8155307a60a3e940168f8aa60b009401580311f194c0e98190b7079e4bc2981c3d1079a42ca980c1b106a1) (ReplayFast.packedGroup 6 0xa2a147c1cd051d08c60e5823087270da41c9438f86d20e3a1c8c36907210ee61b583b887770dac1dd443386da10ca23dc4fb08f511f627d847c8a2313dc28844c389f2130a25fc4f9097d12f627c84bc898313e4260530f86d64c3a1cbc369072d502e1b6940aa7eb072c9fa453b8a765062a2ec56527654d9627d9364911b07344465381868e4e029aec1c926b9516e01f9332a8b322f445d870ea8af04cca2ac86f0f7322b43dc42018b0a0802a29c4d928355086295867890b321d442c4807915a201a0f2c1fd03fe000c28f81e4a1bf437ca10545184a2021c116544f8b0615ec370544d829e042212ec75704ba06721cbc05f0b0a0e5a05ac0b50166007aa25c00b0a4a4c92a00c52d00264e2a8f3c4ef0eda141a870d0e1087611542289116a1c34384224844522314386898845d254132d665a90e1151e0b845cf50e185ee500265acadd196a0b945d6443186da10c286fd0df21c211748f350df8892111486f544989b6506aa23c1a3027a0572a22c4492545510e22e8449254951062aa85a4a87f1d9424984db286a50f60d2887702ba1f1e41087c6a83706c4a0d543b82821bd420e84aea80b50148cd90cd0886467a285c4ef0a150dee01d837aa87315ec2d254378c06180429e48ab915a22aaa1ac4ef034a136c28354338af61682a18c053285f00dc038542d849e08aaa15c561264950a612b862d04d542ae1e183d121554f7e2b393dea84f4484956843d254d50968a392b3088e4ba2a11c73d0e8a1c92218c6610861508687291f5088e47aa218c0f10861507e57a806914c950763b8926b281214f2a0dc4ef0eda141c9bb9314a83314b4009820286fb01041be541781ce10caa0ac00b002601c2a09d4092819504600780709cb3396472f540f89f613dc2504e599ca610dc72c540d80a6080aa05c4f909f610b2a04c5830afe1d5aa03c36d01ce10c2a02d40521a210fc86a540588b2111c8db526b8ee249aaa01c36d0861500656782df15b94ffe444879b90d21e6a9fec03700ed4fee1b4857907254fe60e4857b03fd4d5631187f1a6aa1fc29fbc0a504994fd62e4808f045d4fce3ad866d0e1d079e0e3856503cd4fc62a28594a7df183c305853ca7db070c0408222a153296c5a2809318314296248848f1a6d4236846812f025240ba846d083024e40da637cc6f211a424c1e190baa11b31bc84683c1212d42361e38c6e99030fb41de4c6fa15242941e6908c98cf2b349f68c8118ce0bec6374c8185c20ba464053ed959a2b2455a82e315714fae3a2873b0dcd4fa61e483c525614f9e0e18085044520a64348828a7cb18ec3168756a7c71b5403d867b06560c229f0c55d0e4619e29efc0412649408e80a9023088a400a9eec3cd079e3e829edd3db08b6110c80b53dba02a112481153d98a5214ac38253d78a42148c38253178b0a4c5a9eac0fd02b94f4e2aa857b272d4f463a587470e8a07ec169819304bd4f3e2498506a79b17f41a080a504954f2e45d88bd112d0d4e3af833b03620d4a9e4c5fd0bae18829e3c76106a14f1627787690a114f0e2a685b1038602049ca822127834d243e853bfa72e1dbc3ab53bd86d213f427d8396a7771b1c36c8756a773097c04480b707714ede04282208ffb22d43fe53b5a76a175c2ec8d4ea76b30b42ea8c48a767071c01e81e4a76314f433985eca75f03c421a42b3867e0aca9d6c37710494c0619d9300a75700a41b842018392017c12b8200a75305240a283b6a74f20549d2c8c90fe14e8e277850902b64e7e43687c1917a1f029a0c68726814e763b484ef0bf60fa4311939ba6aa21229cbc6f90dee14f29c5c1c904014c5e0e49316a70f155c36985a0a70705d4062537f8bfa07ac126537d8aaa16f42f8537989de06c4980850926ef2074439c87510e54dd619f82df26014d0619f81eb0bfa09340bc82b4a4e71bd40a0830ca4d718043ab48b789f20d14381875686f300fc1bc488d8cc203c4146482d8ca214f4348867c8fc314749cb85e08fb7151c0ee47998ae601341c3479184121e36984878980da1e163e98377916e1e6203ec07d250a15649308557270507869b9918e80fb01f47fa81e1231e085c416853f0f0a157c943937326121f543c6888d06ee49cc9a0928926ee4d6c941478580fa3fd40f0918f042e06fc4169341251214fc293852324c21e140ee82a50536442c91780e526f11e1603e8ff524c220b41bb927306c614fc3eb879110524e741b84665837e1f4444281dd0cde16520f0c07d1fea159c930882d06ee49cc1b1853f0ac24a1c1e18371104e1e3444688250f121e6441187850fc21f6c2d786650bba18540f091df038215c4108804703ea01b4443c241017609b20f0c52703c2000c9be466580fa3fd42b39261105a0ddc93983630a7e158494383c306e220943c4888710461e1443c858926821b94944938723be4e2c007805f26fe49ac2b793750cca19a4648538b8a7e4d04944807d1fea20b41bb92730ac24a1c2b3926106c60f0c1b888230f0a21e44128789110e4e1c8ef87e126f94e1e0e0857104224dd43328594a6fb158494385af0a4e147c0f08201000e0904127937f21064834041937d04411ba637e87568dcb1ba439e86e4905b00a4013938724c10dde1bb85250a4220b41af836124c249ac1eb83eb07714dae3b88724905b0ddc03e8ff50a7e)) (q (ReplayFast.packedGroup 6 0x547e1cd951d8bfe0f9aa8dc65b0ead54662ff824aaa2f08dc31055158b2a544e99e87d2aa23191443c550f903a21cc285550d8b8e08c2a85c0a50bfa1ecaa84d4770189541e05280c4aa0b13843af8508aa0716fc11555018ac64ca2a7fc76129fb4c5438894fb9126205aa7cc1ad012e5362a7bc21d061d53d60a494b0a85b06c4a1654f3a90a1882a78c50b28aa04daa74c09329d1535e3b594d6a9df05d4a6c54ed8fb220aaa75d31f0a1553a6052821d018a4f34a73d3a50f51539637a839b0961538e1a89483026d538698e82d0a9bf02a41f454dd8e06130aa6dc0f9026552660d2809328c6526443881750f5e0312a4bc5fb292d536698a949f0189535ea5394d5a9161882409c5d50eba13a409f86ef07361c4440984b08f7f21743df54d382a21302462c7c7118953460a086f5061d41ae835823924411f0e3e180c4a99f15eca66c0532715532e1d484bca9931d7c26e85db298f51ac28454c582d60c3aa61c57b271553062af8374a97f044409b54bd8ec24c52a5dc56103c552e60a484c0a96f16141ca54b5827e1354a59c6ef0961204e40988c2a9630ea426054af8a9a08e49ca94ada70a1782a4cc1a52931526ea4d83e6a94b1d74a529462a9031bc446785fd043a22549d2880b2902092aa55c3a92953054438184c08c4b03e40ae461f8c4a1cac30f54a78346528aa52c86d10e2224c44d94a0a9471dac98a54a18e221cc4310549f8f622072a4ec76d2629526e1cc83dea933518c9cf815ea85b1db4a165497814e0f9aa4ac7af018d524e2ab85a4a923226c311548f827a057aa46c6fb0981522e40f88a0a91302642ec823ea67300e499c548782ba1f043db5485a8f2142aa41c7bd103952060ba830ea8ff04fc377841d095d51f62fd8622a8f71424a3cc873113d51de42487a8a8eb034403c54738bfe0932a06c57b281951c606487c38f5e1f0aa37d3cb0e2151b6283946b8e2251a6449886ca8cf4c7c063543b800e500aa16d315103a21cc2845427807a4ce2a0ec1110265504e3c7886aa64301a404980c880a306bc04b93210a11013e027805103394fde00087cca7d31fbc46253d38aaa16829c1d38302bd4f3e9909462a793060444047b3818a18843d988a0a78f1554a1953c3814e031a9dcc03926594ede07893b18cc20a3a9d5c003001e041a9d1c1c9283919962a7866484bb0d2412e4c8186d632029c9c55d27614de61af9392a6eb0724a095367834a4e8a9a0c36b27714cfe17393408f23009c3c85319a1c2509a935c765279d233e3ae93c883b715240ed48cd86764de2465c4f1287523261e593e8918f1be493548bd839250b245dc34127ed22d60e493d2915b0cec9e348a584724f0a451c35f275522762db93b690eb0d8499f486980624d9a3edc1bf0fb521863b6937483af06fc0eb424b8682092a111c1c3044508860e18220904306b498c450989de14221c0c36107010e1e1b08386856b0cfc15a41f7838207da0f9c1c103e507d60e081f4849b0d0412642478682091a1d2c363074909261a0824883bb06fc0ee41d9837e07620efc1bf03bd0a160e2828486a30cec1a8434f86760d3a1a6c33b06990dc61af837087070d841c1438586c20e121c4c3610711108e1b28422896313c425843e789ea0f9a3e4c8210f91207e410881e8ff720843fd47ef90421fba3d9c8210f65060643a81808f8b21d43e2484f90ea213a409c87510c11ec643a87b08f7b21d43de47d990261f623d3c8130f4d1e76409879c800321a400047a590d21e9244dc89d1135213644e884c8fef22743fb47eb913a1faa401c8ad1005215e4568856912722f445d485f917a217a406c8bd10191f9e45e87e690ff232443f478f91921e3a42ec8c910b9214e464885290932324424480b9192202a402c8c910091a36449868c90cf224c433483d914620f23d1c8a30f4521e645a88788f0722d43c14851916a214239cc8cb0e71220e46787389103233439c487f918e1ce2346c8a50d19147643f851c90fb21f428e487b90f6147243cc8790a391f3e441851c8f9b220428e41818f9a06023e5c7cb03011f263e781808f1f1f240c040018f1e00023c5c78b00011e1e3c380008f071e0c000546587d60ef2186c33d06190c3e19e830e895f13c4257446589e61192233c4f308cd0fa627a83e887470d8c1d143a786c60e9a1d0c3630741141e27785068a0713bc281450589de1412983c453260d51460e59450a89b13e4a2651e78362479a1bdc36706f5042627c8108a81b0724a06437d86ce0df2a0bc36d282d518e0d793c4a6031db498053e78b6e4f9a9d4c36b27514ebe33093aea72b15349ca5369839a4da2939c33d24e5040e0e381028f330d843cc437986ce0de2997c559265d51862ac9328a8bf00f49965419807e4d1212fc34904bd078e0e381e287f313f41fc4229839608a2116c1cb045908ae0e5822a897713e425d437586ce0dd21dec36b07790ede1b583b6876b0dac1da4681839a1a02166c34705990b461a382d085a70d1c169442d86da10b2191c3450645080e0e4820283ff07240ff420583920812117c1cb045d096e043825a997b072c65e4289839a0a22146c1cd051910d61b68434885f0db421741fd839207f21cac3690729120e27d8482890313ec240447f89f611fa165c34705950b3e1a382ce85230734148428b839a) (q (ReplayFast.packedGroup 6 0xbd435183051db937466e8964f1e6e0f146f6564f868a0d247c2c5c9011e08c26e8c3d107863e140478dd09f0b0d141a482289e473c2c7918e6b1f0a00d4024856f2c9e228c1e88df2ac9f0d1c1a1882b104a1e743ec933d00de1f6c2ca82f50d460c1476f564d8ade01240e285b1046a4c243e887d70fa64d3c43c879b2c974cf443a83870c9e1934324806f0b2616542fd95c50ec62164440563780720d1c1a496372c93147c0ff5647804e0a6c3ed56458b6221e2b21d631007159060019350ac7f16dc1d2563d8a520ee2b1bd637007154562a395150fb51e163c29308ac7713d405481808f0f20bc3c3563987c202ec30a8412ac6f0d1c1a49351000607f2b1ac0010fad58ce1a383490b0a017c1025631868e0d249fc562f8a520034102562d8a9a077c9c2935aac57157c1ee8378ac5304bc037562781061f5c3d280a0ac4b0fac07156238ade0e02b10c0830141587e31985f2ac3b0d842b78878ac370f441b856198caa19dab0bc5570da219dc29585a4ac2b15641ba5613868a0d1cb08c0f10cc20a42b07c5bd0bd9583601f9460910757cc04f47fb8ff6220ab05c3450692540aaffc657051557de04080a0abe71e8c3ea4e89868e0d0c36a83049d0b0d141a1832e9cef1a8c1824e758ade39c602483869c6315bc9f84db388d2501a625c0e7020900e66258e752be600e2625ce771c620d1c1a18039052657da01cc347069200e4625834518ca39dc7188bed043a39c411585bf1d0a08e46d94e79868a0d0c2f080a10e0e05541984e77aaa24f7c73c8e891cee57faafdc345068e0a2c1448523000e4c9273bce89068a0d1c1a19575007a57ec73a9325052e156c73b95f9abf20c0ab04c56306f5581e0688268abeb1c8c197553d8c7a09aa01cc34706860c0401c4e83817654f26bfc55906f500e673b80391c6257d410a82131d0635fc1a4834301a2580631e8270abfb1954a0b55f5abea2e2a6fecdfd05be0b9455c4dfd950e0b845c44039abea0d0cb00945d0aca37f499280391afe5814afe8e76ac0b0d1cb01c343060158069ef8e792bea3a24afd95ff88ba37f2afec127150e0b7c55c55fb9d120d1c1a1803d264a156c74195f919220c0c3568e76abf31d0c1a3875106860c0437055f5abea0d141a38343199e0b5cafbc3011ced57ce1a283472be557d61a2834704ee39d4af9c28b051255d42918657000e37f49928e89054a38c2af8c3470692014c0fe55c589225712af7c33d0de221faaf6c805102953660d694d8abd753b498444298a560e4c2148482aa37197ca8d55e9812a06840af55e781525472af2c3d12231578e0ba80c6aa0b1324377875f034a55b4a8255e180de1e140ee55df8356577609987b910de142aaedc1510e0612faab7c75f2add57663bc95ceabaf527c1a855d58de20c32ae9c69d05a557463af84c90a11573e0db8510ab9b1db4ae455cb835e54faae4c1af0a15571e345811505695716088868508c91f3e3ec87ceab87186c44d8738ab832a742eb8a98ab7f51a438a55bd90de21c4455889b0d761cd430d53b58bf61882357c6af276a3112addc7310c3556e6174810f0d0e0ad2357d3b51ace176c6a546ab8d564a4435792fe8d571aac3589294a14b2bc48528d24ab6f124c57a547d8b1a51f2adac5d70e2956ce08f84829503132454055b18dde531aad7c1ab026d56b6ad68d2909322bbaad6c48d091e2bd2ad5c6850d6d300e087811118054b5e63788c925320f4496b55a981de03ac0ce55a7a5a642dc1e292aaab4b00ec03b5303a6064aa2a78c76503561264a7855a3868a051c0ce55a182920ebc260556b822a55aaacfc16701c1567601f8104ab330c3cacc9314a93b06c410e86f502825274acdc30f2b33203440b555baab60dc2acbc5bf045956569d3824aab2706c4a4e559190160c3aac7c6570cf954be09f84d127a916a643f952e8b4f169c28f85a8a70706843d887c527055636a829533a63e03123c7d5330189048e0d784ef018e1ea43d7878f10e2048c2855471a8e20562a09c4ef091e0444a09850aaaff55fc0a68288ab17157433c5589808e07daabfc88d2afe0a2aac3c0b7082556162e3822eab0703dc0cf815cab030694a8247118dde1c429b4c28f26d2198425f557f8cbe12faabec74526d20b3aabdc117059555e613b9272aaef227c310557581ca0a22ab9c11f090155c626c94a4aadf141cab6d4690e1d531e3af94c6aac70db41b584bca79b08749e69563061d55ae34582b2aad30ec40a784c0aacf19c407e9146aacb23140af5563901a1fcaa52c5d729495586462870eaabf0cf4405878f061a042c13a82ceaabb027c3d3882aaab71654aacd33d1049555e01d9344aaab1ee440c8350a9631beca5855538a4214c433e55518aca078aa69c22d04521724a69554fa65a078c002852104595426a8483e6aa9b155c33e415b81f2056aaa5d31f2a0d552642f886caa8f037c9fb5545834e01a40635543a62a057caa0c7c5103954fe05380c4aa7b1854138553b90a621ac285537f8bfa4dfc3f88620aa73050c0a2801eaa6f1954a035535833a0b0c12f55338f5e1f2a425c85f109554c6424952f912a1882a2ac50b28aa04e2a96c3df0ac619f2a8bc5fd014a21ac43893a50f5e226c9e69517018954ae05095298bc2549e3d38890aa4b1d84a7c552390920f9aa90c6970ead) (ReplayFast.packedGroup 6 0x153411c8ccf11763ccc0418cd30fa21f5c3ea93530f4a4e3c1d380a10bc213547b34cd3ac86333c0e282390a9a00e4b198f1b0092009c1b081bf032a0d1c3a8834926124e5410981ff1e6e3b64295856b1d7a0a6c14c8f7f1c423a2424094071e8e193caa348bbac86379cb278ea12c8607146cd80270472153414083bf199e22ec98483470426580c76c48bb81021f443eb87d526921e949c78221013e177c2f085fd0eba4d5445d4ccf8b6216bc750964f1e65071601c95f1038a3b7c6be80231b5931462b78592850736240248ee2838b54241408edf1c820f741a2834900720d1c0ff852903fa003411895091dbe38d414080452c863984b198e471c8236b40408f371c7607141b0856b077e1d540cc8e670a8216c411b83d707f2578430a840b080e177c1418c50996307fc28f81fd00064ca2141c283111531461a2834706920d0c52a8ba9199e32c46288cd519a617fc45d93a710c10a0e3c1828310f13b7e76f8038aa13590c01c95091dbe3982a84c0391dbe0d2401c834703fe07f42b580450a8a0a041df95f106e2209499e83431afa542471f95e10c2a39dc2c755e186920d0c1355509904a4cf4415879d068e0d0c10c8f1100de4fc417d8b9ca9db1954a014f159e2a0772140c0392c620a027b6c6d10b3d3d2e04080831d22593c7744f1d85420772140c0391dbe0a02788c219005220ac412879d267a01bc17493f09dbf0d1c1a49649068e0d240fe800326493aa61a28347069239ae115962f04510a06b1b82811cb7396c2a385451c81396e77f85531cc10a06b1b803905020d241a1863704d5392e29485ec9bfb157433b85310bd9374608895ab116322c40994d9f8c2a164a6c7cdfd170935be024806e90f71ab464846798062049c10995e08ccf14c433c45cf810258d2148cf370b9e38ec3338e3f0c9a0a42333c34506860a5cafa8e6a8b9f173c33382930c9a21ea659c003001e041243dc2911dbd1f36391867e8ccf3cdc3268ec68ccb57c46c2464d868a0d0cafa45cf9e6e198c14d82a11d520a461a383432bf10a0614882811e6e173c3268e6105363af2326cf370cc60d1c1a1864d1c760a5cafc8e3e8c9b3cdcb19834706920a6c7a58eae8b9f390414d8eaa850358cc1a4834305023b8c77f8e410ade57c46c48049042e009c0ee87d70fa61e6c6e84591aa261642140c2912c66193432286650502391c78e85cf042e35bcb238f110fae0f0c41488a28b9f58cc78e8e5b10f6363c2d8964f1d2d0a0614084571ed90a06332856f0c8a07141af8345068e0d242e795f11afa012401481fd03fe003429482311c6a16c414087cd1c9620d46cf83b88b9f19141a283470692173c10b81fd03fe57c443d800d0a5216c41188d808ccb39847bc95f11b36379c1e8939529da228a326c64d1e6e3af2326cf372a11173e01a81bf0ade0d7c0ee86650fae1f4c414933d06e238c42c986670b9e21e2148c345068e0d243268cb32a12593400782910a5607fab26c347069207f2b25c049024e01baa84d633068e0d247558eaf1c763d2e76081fd1e9614a401a83450692003402982311b0a3a3410b8e83046a4c227a5c347069207fa79bc345068e0d24791c28b051214ac00782049b6f0d141a38f0b2bfe3aaa659c345068e3dfcaff8ebc8c9b0d141a38349038a193477f8e611ef20d7caf88d9b1bce0f44451882310561f649ca8cb303fa07fc00685290ad608c443c85b11d41367e1f0838490eb020404f464d8c9a36dc43a8d95abe2362243ac8751b2357c46cf48759cb621d26c7d5f11b2121d601a95f110ea4d3c4118371079a365243dce5b06be3cdc0e2887b105e21d6b198347069207f40ff95f1008a00342948d8f1b220ee41f088749cb700d41af8f37038a0e641e185af1cb63c8c6598edd0f993cdeb198347069215ac2b7820500a6363a72dc74b068a1d541a383491cb614a42e58205001a08a2791c3c3006a077c78ac7d71dbb20a41b84cb3868a0d1c13e82791965396e1a28349046a08ac6e6d5f11b0136de32695f11af91936b198345068e0d24326821703fa07fc7208e471cce011400685290ad600a41188e350502392c1dc83e110ea4d3c4118edc850316c41af81c5068a0d1c1e1808506e2208c43c878305060a04659464dac663c8c3268ee31c8e3c7401a8d6f1e220f0c1b8882b0fb24c2411c8dcc9adf00d4b19964f1d2e08d498487d71052228c1e68f148c9b0ce46db8e411ade399c72d864d1c95396e014856f00920d840e283c30b5e0dc4411882b104a4d3c43c879d2c9519360148d6f0ade01241b081c50672593c71a85b11e6e22243e685930b2a193c32686490ec6185c44088591cb60dc4411882b269e1e741c395c500dd3cde4148edd9146396e1e68e5a9d0700a43eb882911460f441e18edc9b6f15bc0248361038a1d2c19c818f004e36dc6b88f051d0659343e88e91269e593c1c38ee908be16bc43c86410c9e3bbc260842c9d074c2411c8dc69b6f389c6db88a29c4f009c2b7804906920d0c41588250f3a374699e806d1d06164a6dbc0271ba2389c1e883c31dba4c2411a8db69dbb15bc02487d10fae1f4c9a7879b267a21d4037806d0b26069c05386172a11389e2b780491dba4d3c1c3845f1eda116421f8e272a6e3d2a6f6d36d1bd93b76013856f00920d1c1a187970fa2221403787db0b2a)))) (q (q (ReplayFast.packedGroup 6 0x3946f5828f06223a8c1198aad155613245584a819ed65424540945d29dd2a0627b84f91502546473285651bd6055c9d98e24aa33550c76d55099ed65424a8c5543853e01ec712551989ee13e46f5807b1c4a29e60ab8a7b098a29e2a84cf6b09ee13e43918f7d29de51746f58e6529fb08e455684c5155553be0c4819102d152de0549518a9231d243a086630e4a0a847718e64a70b069496485089dbb3b744475355815217fcaca533789ee13f42075027a04e0d42964d4790c4548a61aa8272a24b1dac1a75027a922206a7d3c0bb082d3dfe02993fc9ef30adc1804f6789f613e479b4f478caa502a79bc0e7085d3cce1b693ae9e370a940ee4ee38ac24eca76fc4f909fa3b062de83b49d7b01541c84eb98ee6573a758c4e9012a06843ae94ef2a853abe3b086ef29f93aa602f94b6950329e45408a7a9d431ddc37346e98ee21ba274bd5590b253a36ad494029d0701340fa4d9581060f246ca4e79847221a2733c2331fc1396e72d829b053a3e9272dcfa7054a3ee26f9c03b08364f6c6f94e478a6208ba6f9c03f007637ca71dc02106e9388637d84ba9bdb16fc2fa48518b7e17c228bc6370be103762de83b8808317241dd40218076010401f8021000e001420d85630abe0dcc2ac80dd27b6108e00280070042037421185168b9f093c9c545178892110c85e4423800a001c01080dd088611248e58005000e008406e84230892110c97e4423800a001c01080dd08861124211853f0a2e085c010823926121f549c787d70f4a1f449a992d9095316bc1e583a51c4212a228bc217004214fc11c93090fa24d3c290800507720f846f384490886369c963442381b2148c290853f0a3e0d9497f91cf2182409c11c85cf084512a604183cb013d108e0018e3b272a1f444289327037e0364010800506ca37b490180470f060204041922925ba0eec2548e47048207d428b857308464b2422f83949c8f00141164ded800637b271dc209240637b69c58241049e229491440dd9bda452c220914280ff0d9406e807f0f05389e2538e350eee1d5a6f6cded1be73ecc2208fae9bdb148c290853f1be6389c6f68e3b21b644bc10b823907724c241f087d1269e379c1f591269c77148429f844121aa38ec220912a9c770ee410b823926121f449a783e11bce11041f591229c6b129c349849e9bdb453486c912d1bda0ee43e883e1269e379c1f591249c4f389c8a68441228937b610b8ded2c8e43fa713ce2721b6110486a4e27879616bc041821704724c243e887d70faa4d4c3d2938f074a027c710d6390bbd37ce81f8441207137b6984823321da0c4414743a5810616bc1d24de78ade01241c24dd78b6208dc9f64dcd8ae256226ddc56f0b290e961e583a48b9f06fc010800705320a7c6dd925925260adc14792030622082402392290b9e4c226ddc299051a49626d6c69f2b65369e290851f07d60e4c6c8c00d0771361604185af07964cdc1d24d75805a009c7ca42818072081c1058ecb05023bfa6b8c5570caa1b4433e4ccf868a0d0c1964be58346550a45dc55d0cfd1e4e40f88b28ccb1d9c35b88b3103e0d421f2c76706a10ce65f281eb16cd0a463c9882a84e316c42ef4113822609c2140c34706861b7418342719b4e584c6eb8271089237ca138c345068e57fa0e2c6d30605044e1a283472ae9036e1a4834304e100e601c8f370226036c6dd41139aea19946c280db038a22ec2a38281007258cc08982912c9e0f646c88eaf1d823aac7468e8326d90a4606d80391e6e3ac2089cd75038a19940138d8501b622ec2a380392c66044c6c88eaf1d823aac741828384724c22089c08306c635d40e28665004e018c6c280db1176151c0e781bf2c8600e4b1983390b9a0a443ed87d10fae1f4c9a7879b10524cf46678eab1dc635c414196130ade0e1c1c28d6f0f0601b42c985951dde044c2fd83e5034e03743b181812aed35d60e28665004e361406d88bb0a8e0a041df83dd07ae36447608dbb1d623ae411c85af01064c243e887d70faa4d4c3d2938f1ae9366e2d881da9b2b12ac1d34d8581b622ec0e28039042e57c479b8d848ccb00e406d86651b233cdc01c4d81a70a177a6bac3a71963028426a935a81b700e406d8347069232c2669c0030a3e4ca242dc06d27fe164a06dc03901b6216c66980391d5207141198dcc90b7071406d80391d5208c445d85471b36333a118cdc704663a4206dcd75038a22ec2a381bf007258cc19c823100c6085c98487d10fae1f4c9a7879b10524cf46678d711dc6371c14183610ade35bc7a5838700da16540d381110f0602f406d80df0f92216cae242319aea071445d854705020efc01c8345068e0d246ca8d9103fa07fcaf88cd3001a14a46c4823106e2360441588270b6202043d3938f1cf136566ba81c51176151c14083bf0fae20a41b88d95007136460e288bb0a8e073cb21803903be0a446c84d9b90561f6401c8ea91aea071445d8547039e590cb1982171c4e1f6c74b8291046a37b26bac0392be20714013802d1ae9334eaf88d74917700e4af8964311763de46cd96431bce334c0e29643007208cc7548ea09b37590c0e281cf05020f7472d4cd3ac8622ec7bc81c51b36009c0e7803919a60a440ef4cd3ac860a043eb8829199e0f7477f4ccf838a009c14083bf06e122eeb218de7038a366c0138281077e) (ReplayFast.packedGroup 6 0xb42a384f909fa1e7c3e89309075a082c6d18e87006e50c405d887501360efc0aa9347076d090e1b2934910f24fb4327864306163b0c6f58f888097360c6588ea32c5e58c4352858b0cd213f427d83991ada57d470a82431bfe0e5c70785b1010200b42a381bf09da012c10a82171c0a35ec029888b06ca4d2443c82210c9e090470182b703f9012e1b285b10a8e06fc98487d10fa64d249a78879267a088432586470b26185c30c87390fee213412695e700960e12121c3650b6202040168547037e13ec27684f909fa082c98487d10fa64d2443c933d0442192c32385930486091430c8739109a547461a841f18651e4602387909117387c1e985b1005a151c3cf888b1ce657da334c58b1b0632c4352836b09f613e49d78ee31c060efc33483d71c1519a6afa802d0a8e0d7c1b885b1037e208c415934910f21f646eb827d2729162e6c185b119623a8cb179631005a1a942a384f709f213f42c58ee3076e0ed4002800d002a14a429093bd111e3a5414183ad041619a41bc8d8d0bbe185420a8371017620ac3d388749d2b16c427b84fd0fae1f543d2938f10ea551c2ef488f87a20de40168547037e3b9caca8ef306c2223c3e88283075a082c6c6488f8b624d2443c8dd70c9e190c1858ead1bd63c3a334c88f0f4a1464afb458b877e360c6588ea32c5e58c401686a50a8e162cafb87a70f4a20ac3eb8283075a082c1b883d71b19162e658962f1b060efc2d88ea32c6200b4352854709ee13f41eb8e950bbe178430a858b0fae1e947d388748b1716c40168547037e0a0c9ca83ad042a082c2c58d8d06be0dc4411934910f2375c376827d0cd204f418682a71006203a74ac02d0a8e223c44888290fb20a0c1d6820b06e23632739c4e70bc1360e6588ea32c5e38047518ea50d4a58c47538547037e13e427e8e951dc60edc1da8e9b001a16ac29485210a620d949de8e990ade360c3e887d510f24e3c3218e730bc158ce383867e9d2b3a8c1eb8e9f1d2a10fc7b38e9a9d4f0f4c74f4e738e0e19fc7534d83805a151c14183ad0416360c7bf8e72ac6308e41198ea4ac5f2c146584f038aba3c0ab09c35504e617a419b5603a6a60e9273ec037282204126c6cd8d1efe39f2afcc571008e08440fa43ad8a8e0eb2af0c54726113c8679083971d0d550e2df822ea3cf06c43b6835126ee479a658ccb12a86387c9d9d3b32bc157d627d84fd0ae215bc6ff83971c1d57867178e1f08ae382a9d9ce2f2766110470a55439962550c5618f672bc210dc2268f50abc33d942208f40ab87151410b8594ab67029c0d794eba9d6031aacac4fb09fa15c42b78e7d072e3b9aaa1ccb12a8555de0688416aa8f02ec30a84149d7b366475e8f18aa873ddc7b38f45158610ec7ab4eed9dda0f7477e4eed9ece11147a24edb9d020e5c78c4cb18d4a3d1c76d8f7d19623d1477e84391dd93e0e39185ee9ddb2b0c7ab4e65a6a6208c1b84cb19dda39947c1843f19613d6e27b84f909a2551a658cf47005e15141e4808309ee13e41b8882b104e1e9c6588f4f1eb6550c050954789b6351a7c1c3c91e8e13dc27c8ef30956351c26c8d490e463c24615945d04723912732ceed0792020c1ef95431cca3be621f843715863be2732cf471de63d6c2a2802f1cca3e0aaa1c3c901063d1c25584d11de63d6c2a29479805e3e0e05087a710560dc27adc55d28ba394c1198e9b0e4618dc7a4c5bf0bdd3ca6a3c86209ddb3d1c7948f31087e3bb2781c6570f9932c641e87a31961399627b84f91cc93b6e70f8f471c2a10dc5618e1a9ccb136c6204e258a8e00b40ef4cb1a71e32c26cec0e5051d32c604185af1b2a0e9c658823928ba394a658c08319611a967c18e651e06158c3528f6b1c491a967c18e651e06158c3528edb1eb604a41bd8d9c9db739947818f830d4a13dc27d96090942367436a81271db539967c18f471cca3d22a8cc04d0ae60e127c1cf8309ee13ecaa18e2508aa5462aa1cf8309ee13ec7b38f490876546624f8f5aaa1308dcafb54fd822206ac247875f2923515c283540b8a4208ba9d9c4fb09f210bca0580070a464ca29d8c6d5281d3df62b18f6b807e4ca275ec4fb09fa3af2799c355066d366e11b8d9a9dc713ec27c84fd076e0ed400a8ebf8a6210d2751c4f909fa023c2e483bc9ccb10fc7b54deb81ca35ce32b828e960b0f6476f4ac987ae2afa561c4f709f6127a55fc4f909fa0edc1da8ab7800a14849a846a58d4a3dac26c8f6b09ee13e42678b0294f30c4419746a59ed613dc27c86a5160a131458546a58d4a38947b584f70312064427c8deb02d229e2555c4fb09f23cca352c6a500f52a06188832c8d4b1d243a086a51cca3b8ca2e87248d4b2a0475f8deb06560ca435282d51ed613dc27c8aab05363e0c39194fd1ef92aae27b84f9158a2b0c55b8ab9153e050437a876d036208ccacd835095030ca47b580e5051e4ec432b8f4908823e0a3a7c0e502091a9654087490e822aac392874f0dc23e0c76d8f6b1ae613dc7518ac90d4a2b143b28abe9d470a8ca488e24957f173427684f909fa2b0c55f84cb098e29c455e83290bd22adc56386f50bf6570a555cf6b09ee3a8c7b584f709f24eca540ca8115554ece58184d916093a8e26284cf16152aae7b584f709f22b142628ac295033b6c7b584f709f254245408e65053e0a4c7128ebf0cae)) (q (ReplayFast.packedGroup 6 0x3e407d8b32963b03e407d8b1ca30350f428450cf85fe1b8251ac1ab034e28d2761cec3219e46048e74e03a73e380ab21c58d2c851f860248e750fc201b20b6c16d2ce15ace386872f0d6d460614e82a523015ac6193828ead5f125c69d56ad83663a6ab21c1ab2c855aae08c84329e4300540a28f20a91f026426f81a5291d5aa626084bb029a500ab53d483120d119e34284669153224c45456a58ed2142a86bc7690a05433e76190d69dc73b8c86742b5900e0ad2b51c0f702c154562b79514ad430384090569f893233aab21c7692c86142ab4ec0ed03395a6e071930da61a422483e83c320fd403e812900f07963e7a0a5c151029610ca6b6d0291ada3ec2b4cc027075a01243c45697823e0b42b4ac49b0dcd5a4e01a81dcad230efc209568f804e00b47d055eb806a57aa741c5731d0545468a88c3ea93721cc427850b02de526ab46c0ed2cd55a2e42f8816ad1356a421955ebabd65692b31c02d10ea5596af99308a6df1b74b314711827e55943884e5b8dba169a0b6c1cf1cb63ecc14c8fea82c74dbc1d3416182c205ac0b1413980624c2209ac13902da04d2b43c0fd287d51a60b9815ca0f30a6c83c51ab89c25604a3495b4a2f30a7486350cfa356433c14e9178ad0b468c82a83c523655a0e5c59681951e03dc58b567f8bae33d2b3ec5d70bb23452b3dc151064559e602f938aacef1b5418456758bae17645e95673808e59129a5c5712bf24d2c2c956719cb63f2aaf6c767035257b2b37c15102920cd2b36c05d08e20e52b35c313051d56de24a95b6acd306ac24c8687021e1d94285886f0f72201c45582b302660a7435b5667a23a3b9c8a556658eb619b435b53c98d0e043c9e456638daa15a2b30c76503561264285565f9032200c1545655acaa301416b8c14acbb0bb45b4448d955a1234554565b85ea2d8a8a8c499092230f2862d0c5053a454261fcaaf188e123c61f48358fba20d43cc565183625942b2cc8072b8d57b6adc95ed06a1595e18b822eaca706a4b29565585ba0bbc5fe565389325942457d63b115d59463b6950faa1e4c02b27d3ff00d9593635692f6ac9719b494a5649ab5210d2b23c6d5094d5916014806d275b4eb4451564390e258ee44d861aa33320a4ab9504ba09646641e59046a0970f441e1904aac734ae496f83c5218558de074828c909b00a402395f9109a01b2b19cb77179e176c5ef562f848257e274bce9706e10a46ab982912bf157c6006822caab71514aad4e8d9e8e3a326e8c4911ba151560d59454a82706aca09532183424c82640c5c119014de62a59378ab631324ad84679853e19e2adac75d2b69559e2739566a6eb57c49ba534186924d02753c0ed1d4d38062468e00850700b41414d838062360a7c1c55d1f051ba61a286e89cf306fc73c55f5868258eaa8fc0a92a3d53960a094e4a8ff1344a3f41e5838e0792935c4ef24d556962a995a4aab308dcaac43ad804e0eb27adc4e51eb537361088dcc9aeb00d46ba489d834652f20e1c1c3113921a60df8868ab7f03cc320531b89f24c6aad2c03506e156561978337028e0c8aab9c5451145556604095558b620882aa3c0e1020d54ee01b810480ab01549fe551d8d3e55caa18c5750aee1d5a2e7c57b0b9d0ace34382b2a7c356fcac053cf829212fa9e0c29f05463f2a9dec52d0a4a167a9d7c05d072143f60c5818302d110a60078119085143d62e083bc9f4f15f41c94f8980b206727abcd39092a2bda790c10502d13b9e22b845d22853b8e771829b0532449a771d0f5054a4902761cec324b20a9487e4ec385360a648a54ead8072082c1038ed89d4f06440c78ea5aa360a3a74dc4fd01620672483c1a90265241648289070a79285e0d181ad0352285a74cc49509b644ea74ace9501fa03e455c4e9594e603ec5934e87883a134489942a784ee0a9a304c6090a7923363b688cc9ce7175c3ae86209c57029c2fd83e89c1f06f43c085109c171cfc3a387249c0b1dbc36f4e03834a057a1bec56706f938063b281ab2a7657126dcc2a5053a38f2121cac31e8e090c6f08f410b12012c2218f56848736e42c4824301e637fe0258de48487162461982429b7310dc7a385891bb630cc0254dab853e2d8a6d1c55d0b7e3e0a6c6c853114d360e14f81dc9af715749f087230a6217ba6b6c1bf10d24f0444e4c33958630ca658cde7186b20d43eb4c3398663d1c61a8f7708aa3d5a61ac45b089e3d92619cc33089e110c7a04c339e8a10f47ab4b05804a592a54acf47089e110c5618f40911f2a5c2438a94911704a4547487d842e591a426d3270f2d1f362ae87cc8fc31e7441b473980a65692334c2b70515193e6dc8ea31ba9192e0d793ce8c8f070c2a096448c83517c121461785da555409942459e7612ac7a742439b56012e6588b050c2e32c470f804b1c5e115c320404b8d4a090c30b8cb11d4638040258dfb1c3e0914320cac91c1509162b283d30b6208dcafa8541005e09149bc86412c65185e0258cb128be397c30b8ac91c89185e7b3843f1ca5162eaac93f089db55641b8424587a200bc1af85b1046e070c43e87e10f46139cafb4243809638aca2f8e68809732c4352962f1b06012c715824504863d9c7a7424589f613f42b8856f1e41090e27c84fd037e151c7519631048a090c2d5841f877a0e1600a8005020909160408ea32c62) (q (ReplayFast.packedGroup 6 0x2e7abcecbad178a0bec5474bd789162f5abcdc3c52bd55e662ad85a2af2f464c11a9210af2b459411b9044aeab3e448b6975523a95e4e5d688cd17813e3e7cf820f1f1d5e465e88baf05c62e82bc7d78f204a083c7ec578f84320834900578daf1e4654bc68fc8af1f5e3cbc682071fb15e3e7fd820923c55e36109820d22bd484e8ca90890466484a8b6c23922d95e2e80d8fd304163f0ab5bc1a501f25adabaac2372ef13e46bc58f90a2db0824baa506ba0d645b411b904eaf1708dc11c8fb6af13488485b823323855dcebb99201239a08248125773aee63f241058fd8aee7085cbb9563fac7e528ab9cc34d2c7f522cb9c4085810a58fabc3c43d089e4ba2bc2c455089a10ec899544da89a0372bc1c457087e405a7eacfd51f8a082c80f5781a0a60824830577f842608248f2577d841a45829fbc04d27ed5dee7c7820b1f3d5de682982112081456e8e3821122b55dde8db90d50892472abbaca9117a20bec5d75773a2be08448e6576da206444c22291089f8f45747eb8fc71f6a083c7dd4fd7aeda08541038fd6aedb5db47fc515daee60864106821322b95dcebb891530422464abb8c21704124782bb7c57f04ae4e2abb6c20b1fa12136108884ca5035db422e844725015db6934844924bd5dae8f1823523a53eaebb58fab1f5a11147d9576baed611742239016aed7401c2249000a343111c8de478984121e228aad1a122aa08447de4fdf9fbe082c7e65769a336433422491a49c07069470157678aea5d962aa85a2aec73fd48c7820923bd5d86692848b15e15d7e5ed941b17695d7667082f715d55d6e8ef928504223fd2baccbad2ca22f02babcbc51782126454751d5a3aa084410b914ea3ab45c410491d49f233e4411a8f8caeab08d482c57538466489a733cfa11cce3f223c4c0470f1141ae11a906aaea315342a091c0ae9f434c093918e8f13009c3c481dca95b08e4a5657278cc25c9aba6c5532cc554a62d88237010254a404f574b9fba08d47dd5749a41608d48c3570595d6125c6894a7b94f65c12964c76925912bee07c8afaae8f4a4411c919291630ba44585743ae863532b87c7692e1d5d163b481ab29e55c16b899704ae87125c57e5741ab5210bab87c5d929e534a6b878497091634a2b9fc1b103522bc2b9ed133088a446ab9dc5472cc55be6adb96f915e159ae2a995ea91f759ac17d88faae731dac3104249843a0922b9bd6f92b6e2b8ab9ac76929e53a6607c8e9882b7067c0ad573383625cc63b6850b26ee564a30ec76b0c3a5cbea4594a2acc708ccb314a7bae2606a40d18a7aa5af200c153529d87ea02e2637c5c107da0ed2159c2b302e60c32464cc6f25ae23241e983cf25395cb69db8dacab5701340fb462589ce18923c9c7932b5528960d4819f14495cae2dc85ec8e17224c385572781e210ca3c2c78500dd5be624b96f8acd723ec17188f68eab0f041e790a68ea71d543a9874d05a60674b93966aae53047c25157278eaa1d4c074969cae4b4a4484383d124c95c8e3b58350ae4319f4392571f878a447ab8ed1d12e37436414e9182ae33195c1464cff8eca1d9c67f5717853643fa056c0ad00c11e36013878cae2b33a469d82fb15e55c4e0d881a5035629cab88cc93191a1324645570f95de122457a570d8cda3232b85c4d119f55c26a8e90a4ae0f15f41c756ef83761442ad6c51f2ddd4296ad690a4998304440878cc0ae0b2b8c0cf8b3eaddf1484309554183465bbcaa08158ae0717041dc570181da0c4c14456ff8b8608b2b7ec08b03395bee97b82a123855be624a8d36a8d30beca3456e985f6125cb7456f7801a0e4ab5bc49509b65adab6ac5c3045551a607c84d128d150fe0888685092e0bd4b6a49a39c0205cc07c943e91f723ec17489a2adeb125455256f392ca258c29e54918ebe5242b78c5750b455bbe0d18350addb14ac2988612add703dca34c19f28d20d42b74c0f90352139c4569469903220743dc87c528d122c6087868711615b9e1768c9082bb05740ac83c92bcd4e8e3aa87470ea61d34a1b93a303960734b7156e5859e0b3408d938aadc75b8c16948c589ce231281bd037155e125462353f38eb64fca457c7630cda175445786b4a7e706949f953d5827a4f52a48c1ab092a03ec26c9490adc7062c19156e18b7217bab6fc1c9039a0b32a34d46902654fce270866d27e6141ab6ec5b90be15b6e0138789075918263068608adb31d6c33586b6adaf309424b8aa4a71b4a1c9c69260adab03ec33788b0ada70b5cb2855e588fe11ec08e8392a8af0db41b4847aa2fb0a748be4e01892a06ac07c945728692c7624a81111c0256ac22495dc94df2c7454f80fd14dd40de24b849315591ca632a867c8d7b44fcaf290368d731af439486b8ad9b1d7cb6656d1829205a2b67c66b0e1d5b3626e8502a7e721bc43688ab11261adc39793f29c07380c28256cb87a64242b55c4812d5611eab64c0870459212ea72884b2a3d231638788c502b95b1e3388c90ad8b138c3388714aca70becb2956a381325a8ab59c66d2d655b0eb6182fb05de2a7ab61caa305ea2fc22b3c5670aca4ae20b0c09901ee137c0b056c181f20582458c8b10d6d5afe188822aad7b176c2748161118a1c52b5dc7650a155ae604a8b1ead6f515c28256b5823e0b4a9f0c7650cda4f82b38c11508c94f8627093e0a87b) (ReplayFast.packedGroup 6 0x1a9406b87388f173aec01f8deb0cae041c194867e8d4b00b40ee81bf09ee13f4000878b0fae1e8c1d6809f0176190c35247398ac63dac70f428583ba154caf58c330412084c7408ed70af618f49c341dd83ba090c1428de48c8718f420b428583ba155c11c82331ee23a7c39186311e9107760ee8e9f046637920eecf771d463cc46ff8de50472020c7b881dd08ba3bf20eec5bf054a00c406b8ea31e620d8c3218551037e13ec27e87fd0fa2077475e8e81072e22f478c82850ffe000402487391b313af610582090d4a4cbc6cc47fd9d463cc41b187fd0f060a1445e8e81009a011c75e428586160c441428eba9bff3ddc6ff86a525ae15542df8e1f0c663bb42f855139ece3d1296bcf71047237926ffc5891bfd492e2aa86330bdd035e06c80d7249530ce6198dfe8c871914321924b9d762aac7a248a78ec2175cc0194d4900b2014880844521ed201622e84472495200613184128567151c10b83ad2a2636ea153c2dd04ee1a1c378875b0cda0acc40088a711720a9cb32844f0e1d0ace402880b0565203e96b880eb0d759e405b981eab7756ec3865869899e232a3dfc4d12a5e1efc465485f8d2611ea42ac85f10a9619e1a4860f0ead614e0a79852b0cb02241dc58638dfe61242605861a69e0e02c2fc70f29f60f92c2ecb4d15e203dc646585b8aba17b2c2cc6ff0a7a0ecc26058578ca619549e7556189ce558431258558ac60dd2c24c36b0aba6122c29c14d003d6136c25984ca9bb092c3ab44c38df6130a380c15129b91bfe37f87010a794d1e0029346b0a3093cb3c584f88ae3d52c26ce1d08aa3d52c25c44d08b63862c24c5bd0a7939960178e653075611e3148756b08b5edc6a353358a5217c22eec5af07424cd42ee58438d261b7a78ec2151e3961066c28671272960fe61a9622b07713d4278983ab07b003ca0143a189ea13c42d783a0ac4713d427996229b0708546c1583b81060e8ac1cd34f1ce960de0248382b06b16bc1d3532f80764cbac19c02300d960c641b934f0fb222141d685d918a13c462b8804710463c44c17d3272b1160b62fd84db27095f1605497c4b05719cc33a8608b0530d1c34a87568083023c020581f80be607ac13c6930dc135866b08204a2ef45dc152829b21e56096a0c8168ad73025cb5c5823a0a20a6c83b5821957601a4522581f8b0a0e4ac0ec69b0901561618c9584a2ef433414e9176b037546c1455819962e01a453a4a15ad8e2854337899cb02f451488f83c122595b1e33596c68cb3197432c8756b02b11048cd51b7888a46da86ac45708ba4352c09c57b040560465758a5b00d22ee2c07c6530ca21d5ac06c781037a128c2884793835a1d9c3c98350b0170684049815eb013159433f58078dfa0c8aab6c75f09b219c43789473aada140a769c0a928e53b467698ed10339543e3b581b12a1d6016348868f0a79600e398870cabaf06b4aeb58018d0a124435d57ff835a01a4aebd5d7018d119e088849108cd520ea419722ab931da4ae457fd8ede1c92bfdc7632b9221bc43888ab11361acc39a8622aff340ac14e9042a2f345e48b157f78ce63812bfac347060e319c7568e3e9eb300e472a820b1eb15fce91792890536463abf8c1d1047d5fbe23b805d07295fb63498480afd7147c29195e52d5610cc0078392afd30e3cb8397e78b021d5abf2d4310b3d5c8629085312e415f8e98d86fb2a6e1c92bc4c43f08ae4bb2b90c6f92e41510ebc494432ccd5f860e4825eafbf4fd412f57dd880e09cabedc1ad2c7d5f660d69314a5bb4b7497d84ab25d91fc62fe86210fe20932be2c5ff2bce5f1412657d7899e107497447fb89ea0d042ff87fb04995f56aeb80c4915322a438657d39d52097abe8d2af08864a92333c55d0cce17babe7c65508595e26bc492b6af9b17ecb1f57cb8bf653524b1c96312ca007abe4ce0f04e55f1e28f85290bdd1c460d080930e2156662e283b48b3b16ec2f7424b8b3a166c9cb416b843a1dac2fe816b049605bc0ba959882d71fcc9d2880d102a0c3c0b594a2af8b213c3fc5355a6aa564a121c2430d4953563b594d5069d5f0e2bc85a2af83155429485bb27761682b1ad63503ad4e163b49384af7f116422390ac9edb15d47b657bd87da038abddc2f705be2b4abdcc7690ebe341a59ec4db098a2cf2512c1a7144933fe3b18cfe8acf15842b354df8bfe537a214c69708510a0e2a68282af6f1beca5c56978d3e5a5ab3cc5852cf1568638095a0a6ff0d049bf5535869254d2bdac6110c0a09aabd6c2f718195e46bc897b52f5a33cabdac2df05f2332abd6c2e7196d5d9e08f849ea5934b24b52515187e23e9a313c6272ecd30fe69a8d2f09962d3a246cc3f22a21232bbad7752f6a5eb467957b585f20bf456f57b384724592bd8d2a921660f1496757afa3ca082c8cb57ad85ee2bfa8b3c5750ab2168a554c487092a2aa2833d067047208dc8b35067a0ce08d482357ab8b820ed2ba9d1cd2ea642fabd4c5750c255e9e98c90e108a610e489c437b8abe0deabd2c13729060d32bcac08d096a054a78ac553006a3c52847c449211d5e26976844722954686bc491a121b55e26222845d21a141ae8359788a3fb5e54909515baeaa5dca86bc7631ba13ca63b48f2921ad3f567ea915b042e08248fe57a3ae7e5ce2bd0c57f03fd51ee3b4947b0c415e7e5d68bc505c6))))) (q (q (q (ReplayFast.packedGroup 6 0x46926ffd2951bfe422a3c1c0471d3d1086127808e86cb01241b2934f0f06108473a4e9f841a58a2211c3d108460f4c91c4e9dad7228e2748c0cf26e13a169ff85949cab08dc5b545c987d6607a047c08f0b9208b270bc6590865377604483ef076d333e1048282989f14ac291859e97df18f42d3442387a6108c87d83bf28312f866d383eb26a2000c002963d0725255e1f5839288470efc2118007268919362b1867e88472f8432683d3189e2fbc32683bf01e60f2c2e6961508460dd429083bf06fa369c9a2800500420ee492483e112ad108e031837d24860dd4c2a842326892fbe1df837d280649342348bef2c2a494a5f7c5412806117c5f7917e989f0f4c22a83bf30aa49525f7d23f042e60c473a4be1877e148c1ba49578a8245ec91e82173062379a326c3bf07a6555c7f244c789b623320f8d49f018507660d080952a150716b96938083331dbc31594dc832b1484298867e830f085cb4c40a19bba07647ae84c71d3a02040f88e550472333c01681870fae1e9405083d31ea5061e0f88e5503b23d7401c81950332061c0c7834706863b2c1418f63040e3d640e28ed0898f07647ae81f11caa08e4016854d1d7a333c1a2834906863e14795832f01060f2c383952a83e3385c9ef80d883b3385c06c81d927be39520ecc64d1c2e03641a48f631d2207640f883dd189d07c67b18e9103b21544b058e9d00720d1c1a483431d563a145fa8bed0bd207ac1378ddd0176598a0eccf531ec63a442a8960b1d3a00e40e083450e86061c1a3851117c23aac5fc8bef12ae2fb4263821f03e207ac5fb81d92afe1f44a888eb497c3582c74e83491d3e2f82765ce9127293af61a283490b6216bc74e8f851e553a461a283471d213aaeb058e9d1d3f08cc6ee4e179c2e3d743268e9f1ec5385e6ee802f07a2385c74e854b1d56333e0aa8cce9d5708dc1a283432bee1e9c44881dd0e0e0cba70bc349068a3e147558e1708b23d4a75dc187031e05a2755ce9f1ec61d2c0c784c11ea657f421f8f3e9d3f115c7a94e91854a0a6c70b95751d693a0627d95208f2b1e543d545ed8a4617b2737cb0d09d229fa0b7c2552715032607081048187030c0b780c88f930cfc08787c897cb1d8409f84d517c912c628495490961397ea53813d2b3537ee04c85db047d36e66fd8db91cdd2e6e114822b002a2e6a720d827093e1b9270fc51f0a5619fa703c1ff03fa14a4af84dff846e48526f2c6370be5371e05b86592d1136de11480872df93666a7380c69b130bfc632c6950dcd30ce3b495172b912fee0d094e897c74a04bb64b9b8a5214c414796e497032e0464882fd17192e0617882f517a12406b938dac91ff240447f801e96c34e042514ac9883a571250fc5bd077527ce56f8cb705b631e24f8d6a103391ffe29a85270be91ff62928537128227cc4f889f513da1634335867725b91e8e0e7917724760a64890478b8a9615142a792fe8e7300b40ef95f301351a96930927b088e442a2d0c52f0a4e1682320c5350a4e17b219cc5290a42167a140c1cb2fc109fea8e96792d2d08c61a381172d3a07be34a82ce8227419c90c91a30466425a06cc6411c820d1c19c82311b8e3d2c016827f1c0e044c7558db7054a03645f6411380720d1c14c811303de2fb213fc6411c82371c0168f4b04620ce401c8345068e55d4755811303de2fb414996051d9507be0e0827f04ee07ac0f789572c69044e1a3834917c209dc5f140d9868e0d14b088eef0c82390406c8281087a3bd206cc347068a584477783650c82390401c8113005a3d2c06c81c10692075c3e8878303de2d8219cc6a500720d141a48339046308c46e346a5868a0d1c5fd823102261a9475542318c82390411c82312c163c12352c347068a2fec3208e4118ca0a6c7858dc70c9a08e4782464186860d243a195fb1d5600e4b028ecb055a1ce41a283470ea21a94134826b2a7a2e6c5b2821d1d22582caa88f0508161b8432097908e731ce4afd8eaa8e731ce49dc8d888e7300e41a2834906861e2c39c8b808f171e2c01c8349068609dc135863d1dfe08445be478b80720d1c1a4834316fe1ce6108826b0c7a3bfa352c039041a083c6c493391dfd19061a293f51dd20f2c6e345e18ae2164a1bcc6d129250a160d481ad143d07762d885e081af549cafb40d581aa397c1bc864103ba3bf406b8447050a3dda321c6d109390de606a81031cbd0a167a38f4483bb03549ef8e5e81bf07049fb40d5986618f427e80d51b3213dcabb40d788ba1114a898e1e81ab379406a8f7701ae3cc461980df1dfa0f5c2ac84f909fa0edc002935081bf3a8c74f80810aa200b40ee80df050a0efc1e88edf1ee10a16aae88a281bf13f461984f70c85035e06a8f770aa2379401681dd09ee13f41cc808301ae30cc10482131d023b5c2bd80df1dfa0f14451882b0f4e027c05080bb02aa18f420a961307bd037e2ac933081af020c1b180df005a07740df84f709fa4c2414287d10fae3bf43c187a501ae387c025855906f2190e05d864286f3027c1df837881ab037c06a428583ba154cbcd40df89f613f402380491db503566f284f709fa03541df80df1e620f2c7b88637081d037e1df8edf1ee20f445648efc81ab379439c8f311d463a7c04082851dfa158c7a38f4506ca1a9406a80d701be1e2c70f47399bca0d8c04182851dfa) (ReplayFast.packedGroup 6 0xf848bb484b80320c2c00e84af02aa054c4ec84d3028213c4a9084f7067a004c200840d1ea60d0c13181bd0172067408588e929ca212c43188dd0f8e57a2474c8e92a1625fa7a9c40113962754269839b29ca218c3e3944701e644aa257c9d9099a12ba465c0a729f112be25789cb06562482459c3bf0a4a14cc1b3836b1ea512be4f38767069627640a086f52a4228241b4836d12423ae4abb8863116648fc46584af0216275c6d688fb2ac620643dc92250892241c47e556393ce1d9cab1557793ce1d9c1a5836906da207c2518dad11f6558e1a881a911f948fe4f3876706962764504836906da218c45988cb13ae36b424188fb0d061adc3318305247d552e0d49722a2570d9c1b5836d25324b2c223912aaa6706bc75a80972a955486253919c93031074b3849778bf617f44c0924312ed281e1b4836d0d0a1a1c503522594121adc34389a4a1cf28241b3836b244a25f44a790e713c948965048eb510ee207cac9853aa40f01cc89249038bfa17ec47992431205439e2f483de91af067c0d388d69867431c873829b21dd27de903829b2449253e0d78c32921f0bbc980490586d60db443f95ef0dde54ca477c90f129e0bd447748f78a6e1494299852d06d20db43428687120a36b447b490f9362243c17988f493630bc417e8c9093570da41b686850d0e26c24c0c36906da26ac6d689f692ef0da41b689771b5a2602060c0a50181259e1b4836d0d0a1a1c4b3519d94124672503ca071b5a26b293dd41b13951c2e385886c941349ec50455118ef21442505c43d2545282624285370a4a14cc29695212a22241450495632bb2282aab1d511124a14cc29685250a6e241400e836700160db408080f9260e446cab0c437222d282e24b8a0aaa4313fc29b85250a6614b4a90849512095576207841901620fe2aa4c7612bad54ee19d83410a76260aa99ca0d0e02271aa95c76b0c45549e20189d4aa23122c47e527b890a49eca8888fcaa43121c245890caa27029ca4a4f45827e3d12a88c49713cd16de8cb92150466422a111c083046616dc111550b8342029404a878ea9d306443ab54e78c6e09caa6ec5532d25505634a82cca52f0344a0a5253a4a657223e7c1bf0a9a16bc3e781dea33b4494068941522494246ad3919d252e0f2c84850a3af62428c94b83c92121529e917829b251146761e1919ca36b009c2a68d812611428e1e083cf214546761e890a2a24b0d9c4c5944b224a529c8ce5125a8965374a73898b224a23f4178893ea24b0db4a2591b5088a512c8c7836d236a262c1aa89cb088e0aa449f880329d220644719593224a277420689e4a9d301a447e54e79f8653764c594a7927e07444b2549f8aa64c229c8c54b046e177c9c888a2a75b4eb403754938e8a1cec37154578ae656aaa21c34b04e550f61b3836d21c24ab49fbd141088e4b8a9e4c5fd2e1d130e1b5836d09854ef624297a6a6ef06bca998508a6a3067c4ce8a152ac114ee29d826113954ce61b3836b07bd4cbe19588eca5bb0dac1b689b70e0227628c5d779042e5e024d8c9b11b5a28223e4c9eb0f9236b44d349438b1a4e1229dc53b11c5245e8e5829924a914ee4e5853b122d25062fd96428a7743ec29b801d0a4a14cc296944b04c60d5419585ef064a0d64382828f0ffa419c29d85a30a6e149433f90fb304e250c00e836706d654ec1ef88c91f8e25024a1c36706da50145f1944312860a8410a89328ffb0cac29285330bde43ec3fe494386ce0db4a028be3288608544a989472fae250a3fec36706d60db43fe517f834e4f223fec3df11924ef43fe4917922e272a4b3c91b1b5a249248bc263122e259c29285330bdd245e4b3924328964b5c2e68537003a0dac1b687232d620d5496e89171226249c48c81d122fe4cbc8c684ab23154cbe17888eca2ff472c8bf829723214b764b292dd13154c46c1190bca5bb024c0d089d5014e03143d587e72fe224fa96bc36b06da3882940c5fb2e69259e1b3836b06da0f7c46489411246512c4b38093131a0744828904d087e411a93dc69328ad494e43887af2b954926349849b28ad490e308836906d602dc1fc523f86ce0db4931927d088a4a3a91ec36706da468a91cd2e5088e450a90cc36906d618141fc51a3a5c24aa422292f2a2f71db4ae693772fb145de00e836700160dac1b689d513b213341cd92cb2532111c082912aa1f70524ab14a0f89c6133450747b38b9a1eca869c0b72621425e6b993b701da0422833c2ff0d2a0d1c16782cd032e046cbb78756a0971a54166944f2dc93f9695194c125cd197632e842c9f0b412cb424f778aba17c27b8c7570966385a7b1cc8d09322aea7aed66f06364f627acc2ef2ca13d4e2f888c89e972ea41538bc69e8b069426591809e7f13840d294c69e631dbc24f86e697c30f5c5f047a3a2ee1e8a5cec2ed05b62e72795c5b90b761d5a78cc499021e0ba4ad74bd389b22f4a785d14121a60a6c87c4a7da87a29f407e8ac69e0b46748da844721a53bfe32a84329dfb1d3439f86e69deb19cc33a853c9ddf593497a4d898ef63622776d121089a446a23fc69308fd3ba6041809e9dbf00cc1b840ab816202ac1dc4edb8a8a15c474b4e3b9c764d1276bc1a509961422765c5d909be51ea75ed3a12b493ad60d796ba9d572dac51c806915493a7e34f96b48b17162cab947a38f46)) (q (ReplayFast.packedGroup 6 0x254a0afc99d123226544c9819f027e51fc43187c70c49041e29b894b0a4a19fc00e800b020214ec00983670a5a0db4146820521be041c16d82ad1232201407c90f2820f14dc00e828d1296149433f800b020226cc48d89850ce203e48808293264a436a039c6ef06da0dac1f1870100e6041c35981ab13ce1d940af8a09003a0d9c0058369098604044b3867724d621bc3dc880711561aec35b90e1094236b448d95b91e320844489407393ce1acc3b2810700e60764504870f286a4b5c43789c310ae1e4c70082e9159227023c9c10703b2043c08889c08e1f279c3598765020e1c3c17d89a28e1f252c03946ef820e279c17e82f512651ace0af807325ae283408381d9138e279c504832912561acc3b394688d67057c03981d91296271a343c66f05de1e4a33bc677098a136c493467792561344506433f80524eb2083c107003a004c00c800b11fe130c19f89210cee102c4f2467787fe27542fd89e702be27740ec92dd09a2250c49f433f867e130e0af807303b2279c50483290656261c4e38f5913950cfe19f807302be24ac0ec891d25ae249c2628a09064e49ea19fc15f020e279c1b3836d067e27bc4af88e509a21d9409f84c30126424cbdf93668987257c09f810702be25644f744af864e09ba19fc33f13fd0f8e0ec89b6867f04fc0af807313ce277447190e712b1057e47e833f06d20db40af8dad00e6041c0ec89e7141210244dc895f134e0ca408782e91246067c07c84d1027e521c099433f80e6041c0ec89e7003a004c00c836700160dac4e988e3136e101c45981a7065227944b185fb014e24843b183df01261eca0afc10711ba274a039c9e900e6133c4ff407380e61bbc4ff40738a6e149433b89e70cd6057c7b984c3095e0cfc1f1875b09ea0da41b6870f117221fc342868700e636b44d24073820e2824009800b094627ac892840900e50cfe1b492c682bf279c335875b02be12bc27a81d914120dac1b689c72a7626ac3808a0d0dde1c3c45f88b911562414b6c85ff13061ff429d415f93d2057c29d8a0928a5057e50489e713d213640af886d112621bc4558a150eca0cfc46f96d8867f0da41b6833f1b5a212c50489e713d213640af886d112621bc4558a150eca13fc29b85250cee237c35994011266083c25091fa91bf1cbc387433f9412279c4f484d902be21bc45581d9067e268434396d905ce24da19fca0913ce27a426c815f10de22ac4398765095e13d41b5836d0e02237c19f86872db20b8c173853b11de2204377894691df17fc49848df86da0dac3808a0913ce27a426c815f10da224c50a876511be26b2425ca0913ce27a426c815f10ee207c43788ab142a07641b5836d121e272c42588ef13421c044d69505064a246a477c68705ba5b62425c4ff06d20db46d685370a4a19dc504801d00161284082943c895f279c42584af13ba27a40ec88ef25b9257e08381d906d60db44dc870113d923be50489e709b2057c43688930eca237e377870e895f041c25748b387f627520afc7650a05041e08385370a4a057c459867d098522ce1b3836b06da4a6422292ca909719ac4f444c386d64b62083c1d9020e130c1cd92dc898722cc20089d482bf076426684e510964b5c4e18329124d041e083898d25ae212a083c1d906d60db40838701138e237c1b6836b0e02076498d891d034a130c09d89e70eca2824281886d0f820db41b58701123a257c04c815e91bf14dc2928677094e23ba083c9dd020e237c1df85250a660d9c1b585f51191237e50488b3243206341b492430a6e007400c853306ce0dac1b688df0dfa08b4191828d11ea428a46fc8b3080a490c0ec89e71412237c4bc953312bd23d66d6849c820f23d4503810713f523ee34382e30d6d041e4f38765141214dc2928367020e19dc502866b0dde23ec959410783b226f44f38537003a14941b3800b06da19f44c8866f0652041a503c39b13ff076496e48f5941a0e6c4ff484b877e212c27188f5125927d692e908493830da41b689c11b5a26824acc9e72d0e25624c6c4d7099a28324bfd2af212a0f2494d494b864e272a47dc4dd07861c2cb6648f7ac7242ac94f83cb213123be504923c91d343ec49047fd85f2252a0ecc7fd11d2138c4f3866b077e14dc29281d90cee14cc1b3836b25b24acc1e185f525f91ff64f388e90a6e14940ec867706d20db447790fb0ffa27b433588f71b5a5f5c4f548f78ffa23da46ac1a711611ff64bf88ef08120da41b688dd1b5a101c87d89e711d223543fe89ca91ab1bc41a588fb131a06b40d488d4931b19ac3ad8a0906a2617c40c84cf1156281cb6c48ef91de24824bfc9dd13ce23a43ad86f1141219ac26c947291ef279c47489a7054e263242ac98110aa61a246ec40911b923d687d8a0e91df07644f484e713ce19ac0ec875b0de21c3c46187c5117e22ac09e8a0911ea560c47788f70d6d23d69a888f4820f041ca1248e983b227a2425c4e509ce27d20ecd2d703b11f26277836906da504c3e441d9aa420764425840913a5212e42588dd9412004c00584a3240d212ea90833d13b21bd40ec884b13a6101c0a084f113ce0da41b68dad11fa279447189a50ec617ec053917e895f12bc4ea484b93aa0764a9084af87f6274a0ecd521095e212c46e95272d22490c4f3836706d623242e689e512fa238c3b181d891bb) (q (ReplayFast.packedGroup 6 0x478c948820b2329005e00b8409020121560d482f70039040600b801100124dec20381c70a4e072429788550b46040449d4855afba005a3dac1c70396130a1f3c5390a4e14d429796f28677029c3da42af835a5c8a156c0090a4e4ca200bc97b109607240e589d110fe2154131860704be028c0c688e10a6a005c1dc82ad0022002415789611272025c31e807511bd0abe29a8017077206b4157892f012e549406289510f521ebca468849103625141cd97d90e560f9a157c011001201d429c81c70a4e14d40e4852f039618dc31e8860855b07340e481cb11ce25a44e681ad012e0ab419d95250f521ebc501880b10365234c0389f9137613c40a086f52fb21e3c1868767069a0abc50082d5282a26a246fc1c7039223768c5977b1f19235e82d904504123e4a469c19304bd22e60d697cc90ab21fc42a48b3814e549243fc2650a6a149c2f8852f01a2168c49d8863838e14e42938535039214bc0e58861aee65d54b7948559096104a429c2f72ffd212e05b861105011a2e3458854904317ec0d8963e900b03dc03481348ffb1d742eb870c8f8f09dc3e347c9834e01a409847c7839a071c16c81d122e9041e0a881068f6f182c12f47b58ece575a38ac1ab092a142a389c7150e4e1c4a0ccc00b03311ece30897028e1f06c4380c5fb00391ace108821722b1119ec008d8d08cd1896127826a8b0f2b1c2eb8aca8a771b0436687568a6f34e45a684d51a5914ce22c844724f914b62b8854704161652292c74d0e7e1b7a283c6910b0d12b68709319277a4fda21dc03b00e90f8e7f290ad07964b2a1b6c45108764a8a1b5c44d089610dc953436989a2139c26d8d6286631c0c1984367834a068c0d08a58820f07340e58703064501de253951c80e7099c183401d8ed6409a00cd37b1f8d004e0d49483120d002e4c58077141201cc1b3890d0ed2002c0d288ed0026140c87d84c51211004e0398367121a002c0d28a0912ca041cb2889cb00ee14ec47988711136233c997891080170d9c03b8073121a28244b28769120600740098019001653ccb8785cd267223fa1b3c96500ee28241b381ab2d4a21dc3b4836902f205cc0bd810f022225dca79970f0b9a4ce43e443698356282408380fb2bb90d9e4ee8073a33a01cc1b3924906da0da21b3c4090a4a01dc30a89650a6617c4005801d020a0d9c1b588fd13a603ec2ec9816873b1da4aef436da1f6002c00e8105020e01cc1b3836d13ae23f44ec80fb083a442488b91330daa115c89c436980e62484005801d020a49240838a0906da275c47e811111ae03dc743813313b24b743db92d707c61f0431289e882030d547e3407793ca040449f807706d2041c03989a511c6101413289d512fa02a42ff81eb049a1fd49d28807102a571c43089d7249227721b4c9cb04ce238a080c077020226921aec79327850406504800b002602ec03a9125127e0d7403b852d0406041c03983691fa207ac4be853b0202512c35943699412002c00980bb00ea4494296820300e614dc00e85250daa040429d897d03d60a34992898b1fb63ed414d8fce820328240058013017601d40838073003a0d9c1b68507035a277492488fd13ae330409b868b1f561ed4080885321f626044ec436589ae23321aec06300ee12b41ae89e5002614b41018265020e007400c8533001624fc4d2897d03d6512c4b1822d1f8e454c319976a86bb12b45048063224a004c03b852d040601cc1b486d50dba279449f88fd134a0994033806512fa07ac1ae91ed042e512c8ab435d93ca09944be840513aa0d7420589d286bb01dc4d281eb11a60d9c1ae839d23d2150c1b2439d80ee26940f5836d0a9e0d9422291f286cb07ac08380730d4615bc2c788851da64d3c3fa9659070d0d7603986a306ba0d9c1b5836d23e247d490191eb073a0e7c2b785450b1e22141b28878895b1ecc47e407780e61c0400582ff06d20db46d68a09002601dc89286dd11fa27944c5852500164c944e5870f080a09943e380190a6608b4a0081a9020e0074009800b06d60db449f89d712c625f44ea91d50222074410e834d25ba207440a95f5274a3b4c10891b9095a46c23e3c1a9020e28244eb81112f491c3e4e581a9020e282438788190f721ecc09b811113ad1ece4718069127d1c3e4e581a90e1d1e4e3d7881b06991c3e083834c8e032794380870f00e61ecc0ec940124860da41b68dad127e23f44eb81110f251ece0858193243224fc47e879383521e4c03488e28f27041c50481370f761ebc4ea93c311c51c3e03986950eee4674387863d0dc11c3e005801300ee512c03986d104ca50047e3893e8e0301cc4e5877b0a761a5429b801d0a4a14b494b96e52d621c0431e867f0dc11c06a2594010a4a14b44a685a31f8d1bbeba58ffa8d770fe420b467789b64f52283c8e3035a28243b6850b0a0e21c44ea87af248620844be4107820e23f2156c0970189041e08382d50a6e00741478677055a01cc34a852d0a765b92359c6d11f8d19de33b893305b624d233bc2f105ca2612283c0a729d5130e7c88e6687c7050409e88e913b1041e08382ad85ee0bb449941d98d2a0b42083c9cb064a041a0afc75f0a0d041e00e800b0202252c1b6836b0e0214dc29283690cfe041c6d6815f01f60bc40ec892d124e2494338841d2271076600e800b020214dc292867f2ace) (ReplayFast.packedGroup 6 0x1ffa23ec697023211f24b3c0932b192596822908b053641ca4b1c2a521e1258634986e292bf458c11b918292bb08dc8e8493b8222185a008c0111275256e89d9307223525662ea973892ab39dc2ca4599821e04442cc49538f82602a4a8c5570cfd25362aa85ee92972aa4556848b1879017602e8f888e2313543884949812a4e0a4a3c82d02d12516062872b2a461ea24a1c3fd04e524fe200840304e524e62fd85d92c7d203e4079578926f05e409b493589f24d8ca118756926713245df44b1827e0694258469788f6547434b828c9263004449c452f8a5e15ec2bc8061003d24b60e2981f2d2d24ae0d28eca92431d3439f86e0923703ec176848b02225a9c1a64915890e5cca41ac03f1895166641a94568b2f15ec2d145138b32144c2cb457d8afa5f9a478d3571d05002e0058ef491b7002cc3148d18016616237fc00b0dfd22d60059852905b002ca9c424b8016092a3ffc00b3009182600594e08bef002cc1545a5801618222d0c00b27dd14f6005943688cf002c45a432380164efa10fc00b2725074e005882c820f002c9cb40ff80164c72038c00b0bed007e005801e8037002c29e4019aff2415a004c01b00120412008c0110032005c120895505b201c4135826912c2074c1968915020e068c4b680df869a1ffc40e4071802200644aa82d901be14e40e6852703920d5448d91d904ee0a6c4ae91e5064e19fa008c0df0032073400881c90012256c4aa89210646505447882f1043e03fc46d807100d23f4210fc01912e6037c00b8241039225c413585a10b1a0d548f041eda21e082c86540df802e07ac00c81cd0022071c29381c90a5e00244ad89551242505419188f11362037c07f80710b4a3f1a07fc1d301fd037e00b81eb12b60c8c4ae81c9039a50544b988f11d3e25ac46881ed038e072c4b885a10b1a1d8c9089233210e464c233821f0102037a07fc01911e226c44b989550036002407f832d122a099c07b89710b42163488747ff8f8a1ffa493c2350472416248dc017038e07240f582d922a51ed6820892d22bd006649589210032005c1208011001201c41368633038e0724bc6892703961ed448d820d125f4104496c237229d24ae00c8017048254f41338527003214bc2d14929843a4592191c017048207340e4852f03960c8a493c1c70392072cbc68235124e0824109976a924f07240e58fdd040e3f32492d1d70466418a490c01704820d54134801704820d5449081d304d5248e8ea8fdf1f6d2486005801704820d541358539039a149c0e4891d06120cb419b869527460b4c0cb86e88033006400b824106aa09ac0e381c903962484baa86372ee5248600b824106aa581a48ec355060100660e48011038e002400c491b838e072c8fe432385965b940c5874506452466bb59152922700e4730820f1c7d24460c794e88cef069433b436d889a0db2487c5fd2a5524363bd906692170f147324909841a3c42483c5471e3924162ab8f6c9037206c7eb4903806a527a47fc5471b050a160d8828491fb1a3cbfb48f98eda5ee205ac00b0482005c05a48f38eb65aca477c1ab163923b60d2918091d70264b5e48e98eca268a473c2ed2dd5239610b96da91c71954746481b84265dc2406c4552f0d1ffe0d1952e8f8f0b84af6427d85ea59a20e9c27d03a6071c0e481cb08161ffc31e80d122b509f60e9897504fa099c4b084d9285909f6206896e84f70ad440c41d3802e074c13d821d07cd09ee13d8405081a0734194832b002e07244da89c5137606c42ff80a911c607ac4cf8e9f137e5cc424788f884f70cac40d41d38656005c120826906520cac00b840d080a074c13e827b12c24d544b4427b86560ca4206840503a609f400b81c70392072c0e8914f03d609ea13ec017138a273c4fe82eb296e1fcc9d2880d102a1f1c1a68727298909ee20281b30ee20cac4e481cd0652005c0e49593102a205c9d287e7296e08ec4dd89a90b9a527474f89f902925f8c0b441d3802e265c4c49355131d037e0ea81d304fa09ec06f481b9036005a28bc5270a6a145a471d593274e093246cc5fd2c7d212e0d293c49037090413447c7a62a564c46c40a3805e57da03ac63d04d9005e00b897b1096028c4fe8075139e098447580a712de252427a81cd03920d5440d832b064e24a44cb89c5012604f40d0833d0f8e1e3c4d7810b0595206e051801700ea273c1aa897b04c225bc4a48263142200440e385270a6a07240048a130bde175c038978c80eb239400b80a3039225ec40d8265129218f44718011038e072c00480752ea9239600b80a3039225ec40d8265129218f431b8011038e002403a97729037005c0518a11288603444a4881b11b306a4485481b8ed6005c4bd884b014627f42fd88e3038e07240e594a32c7e206cbaa889b11b1238e00b896f014714e429385350a5e5bcc051897b04c227244bd80a32b26206c44d876d036224ec05782810bf2034413288e30c462782471c5f9038e07240e585892eaa58fc4f04863841a4562051c0a3139225ec131886291c3436414a918291b3162431140a381462382431c84b002e105a051d593103a1ec40d8897b0392072c30386370c7a097c05188d9018e218c49d48d98022002446c88db10c601d43da486380c6218a470c01712f6212c20b48dfb00e0cb243fc0a72bad21862fd97388203)))) (q (q (ReplayFast.packedGroup 6 0x59545f68bf105c70b8c6484abf9ec63242555c8b5097d2aa637f84ba952b076416885770b3d29663698308942b1d2c2604a138aa200c478d4a118a9a15448a64a0d805a55945064a0f8b7e5afa506c02d1dd128263a887430dc5058e2d7816292d725ac861499f933e0a32503c4b9140927be4f78a07213e08cc90d4a07846a08e4834462d8c5a5bc2502c5c5077912de25b891094070c841174a018dfe13024ffc6fb02a51d26041874893fb3c2c152829924a127ee19686e9066d27e6822919102ae432a1d8c3b1097927c614c829f245d27be82491a9046e45a24f6d16f20a208dc8e449eb89c213245a549e997e631dc6458c4d18e2527464642498bfa09224f3c1b3132d27962aa97c293c31dcc28849dd816a097a4ecc05b00ae0672037c0490432049c012806e93af0c740ce49d593aa275c89c8457222d275e21f844122412756b9e914693a7125ca6d49d1811606724e7c695219d27364e68c231832175461349cdacfa34442ed8d3c8b3b0ee41db85c5097d119e2aa84670b3918d62ae88bb032a194432986350bdd0ce62ae87230c66492c2ce96e113120ce202ec05d1397272c09781292195272e7dd812b1f490176ba78fc28097012c02e457d809615f231ac04b0c69066602581988a77012c29d49c98096606a4e3c04b1e5527160258f709387012c70b49c1809627c2064c04b019126fe025935e937b012c6db49bb8096619a118c04b046126e60259740936f012c75249b580965f9232cc04b0cb126ce025980e935f012cbf449ad809635824d5c04b2f8126a60259828934f012caa349a5809650c24d1c04b27c91ba602586e89343012c713499f8096546a4cec04b2b3d265e02595a2932b012cad44993809654d2027c04b009d0976025825c918f012c463498f809650224c6c04b26e9262e02593ba8647012c191498980964d8a4c3c04b26c1038602580e08eaf012c3ab419d809606724c2c75b2d9d037e0d180de92ef012c32c9648911f223c24a8bd692eb012c02e8392922b1de424d98429107220c7124749a72a00b444147418a56148c2d1464f8fa64cf46284643aec213ee243849515dd13e6672848f15b913de295867c895708e41e8966a81ab000c9c5404b8096035221bc2e905ce35ba20ec23503b90da616d8cb8848b091417882eb15b9091654782ed1759066e1958272832f3afc1de418988c23492025c19709ee13ec0c48443086e066c02586430ac63dac70d404b831210dc221804b158637820cdcef90313065c7a3818903363bcc22c807b1c29090e48495728337065c7a3856303363dac70a419b952a065e3a087490336065c392419b831213dc27c8369033613142678b5e833713e427b836916ba13645ad41978486065c7b3819b08b64eca0cdc9751c5e11640cd424392ea110421f819b87ba3c3a0cbc9751ea2115c1ee8ef2832317ec3b49531292d06260c4819102d2065c7b380f30096376c22082431bed065e0cb819b09b2131427c8d32832f3d9c079841d09ee13e40cb8329033656fc0258ddb086e11046f08df70e464ec41228dc50c9e32920cdcf67083a066c21b8441087e12acb068f0f0da2503a255cde11eca1c8ca2e8f61047239620cdcf67083a376c0cd8f41089a3d44391945d1e9e08e4729419b9ece25dca0741979ece03cc27b8197095632b46ed804b03363b3c48a8f6728ba2544729865705263aca4bbc6d1122b58347a884571de5066e27d84f71aba26244c68f410dba35a20cbcf6701e6107427b84f9099e3294338819b064a337c4bb8915032e0bfcaba8ccd17b2262c13b81d11c7925de7b3864f12ee3d4421f960d1e1d25de7b3945d0cf637ac3688e5905263acc21b8eb68c9f03ccadf804b1b6237dc1498deb1b7d066e27c84f7099e329467d89850ec213e427b84cf194a19c47b380f3122a065c0cd843712ed066e27d84f909ee355c079893b1605065e0cd8197031206447678dc51dc210dc02586d11da11076a77864f09ee03cc7b38987065610745fc8c131bb6012c4c78ecf13230bac5ba498f89ee13ec61e898d188e1b4c36e8f51089a3d024c6c4890cde3d049d88f50930f261c267864f09ee31224c4c4fb09ee3574244844d1ad21b4c7a849878c9e13dc27c8c40930b0bac5ec49779bb63d44369804a927706a449d491589ee13ec27c8d590cf612847b2464f89f21364262864f122a310c1958c108c9f13ec27c8c3a883b13dc27d84f9187a107462044ab89ee13ec27c8d5d083a358a122c4ab048a3a8cb188e69046e38e2122c245047225da255cdf11b62376c11a84ab0c9d25de72784ab1ca525d64bb897509ee343a4c1d5530e4925d627c8977130a25d44c489871316260c27d84f91ece2aacbe78db8931706240c881032b7e05a24c3c98712e926262628c2b03a22f2a4c3c189032260924c2c4c51929260e729843f1c892606243849515f125f626c84c51a9125d64bb84f912ea136c2628b5492f714c429185f092ef4cdc31b897692f3315c26e8c5c92ef25dc4bc8df107923cea4bcc3d3078e37524bbcabf12ee3c241e98dca92ef0f341e78df092eb13dc27c8f5b16ae13345ad4973892650d24b8d34506ea000c9cc44fd8c2213f41a48dc692df0854109900e92273ab448946358c6a611a4b6d71b054a5c5a4b5d03d054a41524b4d0c3046648aa34bc5e50bd6) (q (ReplayFast.packedGroup 6 0x5544197891d132e22dc4d4812b2b324124021894b182e03cc851897d181d418e34a891ca0b35ca40ce4c1798262ab461e8bf9123706a448d4c0fa3ce303c55194fd182d28560c78a14a093062c04880fea0832a3c5e38b9f17162f04819c10f2921409e7fb928b042e46427efc75f28d913b62a284ed0b1d3d1e1978f4712393f5e54b8bb305c22e8a7e8c31b066605249eb4fcf89b6135c58c45f58a6217d202ec63700b93f36019902a95cf26c47e682eb05e62b9a7e6cc9105fa0be455c442b885604225a9d20b20fa08cc8c349eb868a067229bc53713d6136c5a94925924a457a7dbc235047241ba7c8d6090dc1216e108885a81ab078c996851f01a93dce28f9420916b154c104967280c3018445a4f598b8e08aa7a0d26720fa08dc9054a9b9eb6130c109820d125e5e324f4d01d0426470a190cf931f7608e47fd405d9536099431e805d06421a543bb840d0816101406880cd04ce18bc06989e927be078c99685210aca001436f86e1077212147ac49e98eee26a426183471ee612147b3915b1dc23d6c7a086d5056e0af40ce831b065a05940a489e903a227b400c83d32e393dce34a86e70dbe0b5438c8f91065e0cdc8ad82bd132d2a6e190805d0eee09943178ecf13510c861338f73090a0c840f1932d080a102c002852107724f7c2068f59090a32d454d4f738642078c2b2863d00ba1b94133830086430c84068863d04ce130c7b983011eb53ed61dc88c89f232ee47c4cbad06ca2f027b9cee11ee32e2c7b0cbad05ae2e7a190c05d0eee1034202821b01a218f4132826701a63d8418083209ec32eb45e08bbb26aa2e0a770c21904265d4c672d053046e45c25abc2291ac226f24d7cbdd2e662eda1c9c04b16ae0672039cbd7304e26ba02ec40d08161014132826700ba4f7c03981e3265a147c2908003000a0e4c9c583b919ca3b827acc2d511923d02672c30919c93b8672990912eea3d0254dd30d1e8101ce54d8267081a01cc2538c672df22f469069287046e420a54dc05d04ca553a02ec0d30c7e18bc133863d019a0344132840d081610147ac805d1536129c8354a9b9ca65d5cc0f915a80bb0174095c12b068e3b3c18b8ee093af3a7cc0f951c85834294729981f1d3d04ae1a3822b137a171c160405d81c62f4455b812b094a42947a997751ec20172095c34713ad01767a99419153604ac02e8f6c95372a6c543405da11a08e402e4a9b951a0bbc54d4f6d9f8608e47cd4f6192de3d3e8e082191f852f46071834717a23d3c4ebc11f13ae4e027a7c4a5214a4244bba8f5297a3038c1a38f4f045608a44de8e530a52003408f938b094a3f1c8488bd09eb3099c7ac83031ec13d960ff8f6503f93d9e5d6973317813d9628f96409ec72f34b998bae9ec3319c7add2131eb608dcbd94f5ba08a08d48324f5981a618fc133863d01a20994206830306425e7c1819757094e3d4e0f0928686433f1c4898f511cd60c847594ab784562adc1144f519f8e244c4c781fe97a32a445e68bd12ca62eba7a7c22b045214a4b7b41218d2604827a3c11f132d3d0667096511a1d3cee04596568b97172c00d4f2b934a168a78ec5551ddd3c6e2aa85f09acf1d943ad8d669e3311548a34f118aaa4f4cbe387210e3626d2787c5d72b613c2e3a6873f0dc53c2670583229df315e4c0e4ee98e8a3ba26abcd5713793bd63ff86de9de71c8c2ae8eef938e17ba767c5c71d9d3ba62e58698945b1c0cb3d4a19945a0b6c50c4d61801a3582770c19d05830b043ab4ed1a7023aa2767c31904553b2e32c9402939f1dec4e74ebf8ef6513a75bc9b30cfa147c3504eb393b207f2756c1b302d13a963a2831505a526b64c789ac9d4716744644e97ad5210b2746c6990ead3a063a28315059d39de02b8202853b465c8ba829d219539a6193932d03c60014a054e6786120b42732c52b280536c68ca8db1222139863b789a8988f4cb40f18003188d396650c82e11459394e24297089c9f263c1014e45857e1d5a23ec88d08f938f622c89d49c73275422e942486d331f41b48ae29c5f3a0434d801a9657138459549fd9e1627f48be91c49c4f129c70dd827093d17d629185f49c2f1364a634e158946143c239819c825f002c490412b825e3ec4095901c9c031aac7774df7a11241fc1e390849be3111c22e90b09bc319646edc99528053756818903f088a40d26e5d71f2259371e818903d078640ca6e2cdc508b2116c9344dc5a4c611749474dbf88ae443222ac45308aa113c9594db98afa0e4a34ed10d251e112493e46998d3a1a6400d4db78b8a1d5a6d8c299246936363b187651a691b3e36186cf0ead360e22e845b2561358600a81209abb11cc3ab4b5f933a059c0b28b5e9ab30c5c04595429aaf0c5c0ce44f989f2339a6a4c71b0e421d5a699c6c90db61d5a67dc46f0ead3396b4b84a499bf17d437b801a999b1ffc3704cb98132025c5134c4b8d2a1b82624c5611e91311e28f820298871ab485e4c3b96ba17ba097c12f024e44fa608d295251a116c8884bd9840620b407f819c97af1d1439d86e0979718546284b5f8242067258ec56f16392d763ff832296b7157c1ee85f096af11c41c84b1d8a8a3a5a42dc0470ae2216a581c0e5003d2be657c90550a82414a57cc5470a9a42fa0a3c1b3028e05a254acd730516045c54a4acb8ede2b2608387249587) (ReplayFast.packedGroup 6 0x2a4c54685d7036217ec30e4bed953e2d8c1728bec98d331a455d82e51715482e905924d8eee09ca905cf0b29261b8c4d4869305bd47ee2d38abf24064a128f0d0a3051d3ca690591fb23c13596b3a9632986713747944ad793620bcc56b426bae460d4467f8d6484d309a402e826a93eb30cc4fa8299054a4822776c69524b9282e926913b053246fa4add30712b6113cab0495ba60e282c4ad44559dda115292ec5a124b9453e298914ea49f33ac2c68ce8a343470c89f8299249d430e8d097688bd317a41395079a18641e482a526b86320cba92ed233064529de07e80fb14ed494615c83130339492638c89a48e871d443a186dea4870d1c851957a9dd31d3477442e799220b9c6488b8505d22a1a896c28f2dda26da851c0e921453d2e89685f29c731d443a186e69a9b2e7c7a58bc493ab38e44ea845b1a9948fe3bc87730cf531963bc8c64a47b0c241808779233b1a5436f5179931e5332548cb81152141fe3a887430dc127d68bc9172878349744fa919d078241fa173c2fd05cd44565c582f5151d372e5b58c250b1a308a5cec2f11739371e6e38dcb07960f4488a52358aba271c38b85eea46707ec283522b9b6e0ed2912cb892ca22e5290dcc8d2ca231da247cc8d1576123c64452198e3219fa909cad31b5912de25b906ea4172fc454f82f716c5481ea5493b693d75c6432b80ed81da03a44f5828aa40732445c5858d191d47f66db83ba95af0b6456b51fb85e20bac55151f596f2596c54151338ede1b82773d6671dce44ca1a7c775069d47ce33f91f1adda26ca6dbc5c11b6d47b650290f5135147ae07b8134a3d317042e28d32a3cf22ac44988f2a3c359745414c6d98da09148678c76a3b339841804e9980f63a628ebc71922d147564d48e4e9303260468751b98f721f2255ac9a906010b9e1738ab4a3631dec4b04e4b8a3e392a8ced25d20f945de01a91769dcf599c773845925f5464e39894fe999b1dbc666518ba2fe3c6a8c1c18507f13a361a38e8ca30326ac78d4b69954e5eb45b649d393a62da28bfc5290a42168a8bed75d17712ff610a951485bf13e444797bb05ee0b7c2438ad093a7274c5fe82e515453f360178fcca2ef00b40189030a2df52a419951698e8a1cec36f515b98622a9c60696531859455e21f92e29deb1dbc77a51538bfa5d128a7c5230bdd38c69a68e30a2732ee4689858d1a212b9e573979ca2674adc22d92aea25b157438e89c70be144ae28f93348bdb14c42f65109800e5042343c76110fd12c626584b089131224343506787a2442220ec54d083923ee3b388fa9acf197c83343b18ec6359a0a7c14f076125ce3b289728bcf148c21945e38bce178c892c0110035263e0f4898ea233160c3ab43e3877e0f8a88bc7632b7944262d893908c2f06a430b48ef8eca23ba87dc76328f943c61a197f4935716e44d54f1984224d2a776c44b1e31115687884551dd943c695492ad08b64462873d0e7220610f492f45cb8022172a78cc4511e31439e21c845322112e8616d8ba0a1c304f4ac150df85d60bc457450cf85ee2aea855c62b0c722442681cd0309c633ba71ec2cf2dbe03fa6a6c4431c7a4a9a665c00d271531b61228b8a95a719840a593b685970b2c16881cd0d311826b6f860885c72b4c6368c6b05c631e2636cc6d19965b4c6794c6d85de0b7465b4ad39a9a325c1778cee86d30da4170c2e1158a0b5c56942e185c20bb463650a381da067284fcfed07a23fea849c3cb24e9424600c83d3079646ba214c28908520a2a846c75b0cda1ad2554c6591551172e29e85ca8e930f2c3a44cf589b233d256fc1ab15bd305626e8c148ff702a43fd4f97a11a3e5c1e18fa0a11b0f441e2901083d7316c0f58cc69c73509471c944513a941be4ca89c2982b1d7ca3596cc8e171d7c3858508819f5b0c55796e71829032e06780cb033938be71787569deb1ffc77a87170ead419e18a828aa0c727649c54f51862a26da4f3c33713ce0cba70dc4852a3a252a3fdc6f10ff5274e17b82df1541244eb7a8c208d670dfca6f440d9366553217cc2eb05f232421a7c6fb0ead099e0cf89d284cb5e2c35991f7041247020ccc767069d04ae61697331819017631e863f01a618bc06680d1081a04ac133826500ba2dac0cc9063206e10120ccd06712261a544d486e10e32194c19b832f116e0662489ce1b12263f1c7a88eb303fe2f5c38c831b27b205241994e1baaa2386a833c6e51d424facaa886951ea1237e46f83369afb00e4833820d040e35f2834c6570a79419e01c8d87041238fa832d18f250a085c7fa4883805a220a831d063182a0bdc557506385f20bf45514fd1a1160f4c9474b6996d22a0c1708b649e8f084c1038fd2982f302cb998c20981f07a40ff898f8072263a095c26702560c2247ec2d5081504ae20682d504ce0174205812a83330d1c24f811f033a050cb4689c31d3e59e46d6412b825601741f3891d068e1a540cc8e0511fa1c6433a853d1cc1102e2428405880a3082095c40b04ce0c240958267066d04ae095877704ce06cc3178c0f0d9250641ba81691fa224423e7c3630f9d051e0a3832e981f18f40958777123a1a54c2a86de8257099c19b8267036604ac20680cd1e8e127a4bed3a911911016b288c0a825706cc068826704ca01742068405019a18bc31e8f470eee0b541f390630dbe))) (q (ReplayFast.packedGroup 6 0x11ea0c4ca8f178206ac3b2943e824b0784aa882eb024a2dac0c4891320c9062609282eb12a207842ab9551024a2dac17585a30af624ca092c2eb0d460784aa881891dfa4fac71c81f50c2a01743bb8ea1002226a4092807d1fea463c83292850ffe06fc5c5893d151e2e7c2a385130b5628d444284fb1e3215c4120887904d209e491787df1392442c1929680824b3a84349868327d63bf43bb89a900ba223c2478fc70b3607440f484f91f761184142834d00d2049440c82b514a507d60c482eb0d460784aa883531fea463c8329285151e2f045e181ab03ea13ec3bd975889f7477c5c58e3927d63bf437389a90d262e7c5de8cc12b8e4754404800f0f7a5c644f8813283eb009c29680470ae2221444493270f3607d44a7806c86a71b8c1a981d1174d0d4e0c481e12aa23f1c175866306a62bc457984610ef61dbc56e8af7260253ec4534461957638e49f58efd0dce26cc4d491d5131e1a4c56781ff262e003c577824f23125c642309175231a09dc21a8a2d15b50d4e0f0955105d63eec0c4866300d204b409484951a6a3234530835319ce1dacb2f835083130bac0f0863d2aa221dc35f86cb0aae5bc43a085a30af615e45368d7d0ffa269446b818915e22bcc2eb8af70df65aac27d41898af246244e5885f2a6e12540c4918c90bf15e435f86cb0aae3be442f81192bfa19fc4e297b700f5235e11c88d694db5544371887694131a4c750495180ba3aac4898ff49267244cbb148778d7e1b2c2ab80a1231e18b44c49373250e18cc91a4863864626cc4a8433986860d2413442eb83c255441758a0910ee31b42cd8339150d166e3bb8fc727d636241318c0e867307841758a0918da554443b8339002235f42ab859b12662aec5228c6900d2218c80c86ff04965c42504c2eb141229b4543cbf3150b0bc45524a0998da36245048c6894db07841758011174e24ce63695511afa0b641788acf14da24cc4314a6d8aae55446be96f10e82168c3fe8af3131215ec2eb941515ee1bf454a4a099b122a82499c6530496254219cd5511afa0174636877b06a6155c35f96f106721d5c5ef8bf286a73f1c9f58352867331b4130877b00ba55446be85570d7e5bc42d183390eae15ec7678a9a90ef24cc7a38213042a21dc80d49339f86086410691c122b221de2ab85968ffb35f42ab86cb0d7e5bc42d187570af648d4bc643538ef636241308c0e85d7078433186e301420bac0088c6d14622dac5c58a8f178206bc16d8b9f1b12155c1a9859b10c6092c3fe8bc690c7155c4c4906912191ff637586ff126655ba1a9c5570b12198cb7887410b462f0c4c4857b0dd650547b68a950dfa2f1a175c05d0dc60bac5b18b95150e2e5c0d587692d4a21c443b889b103e1ff477e93eb06a62e647308d8f06563a64588435380ba2e5c467835316fa09845c447fd80ba2e5c2c4861f0c4617642fd8b8d07fe2e3a175c6e303c2198c5048efd27d6218c1758a970ffa2a747308a8905ae2a341958a6d00f6136c07e913a8ffb017454c91ab2e6629b4546832504c22a2ca408a8485d74fac77e866305da0b6c17587fd05b639845ce832b1d322c4a175c2eb17651ff616d82ed00ba06ac3fe8d8904c22a4c5d28ad516fd1ff65da8bb72d4a175c436973511261cc43fe4f6d8bae1ff49e5861e97bf155c02e85a30af61d042c39415062a2a52504c0a10d7e1b2c02e85572de21d5c3a0921885d736245d141e185d628240f096f913d301f40f1906528725d8a0f0d75716d60784943863700fa078c8c79289014247ec15294a7221603948418233241a3d2450783110e42094c4db41e1aeae2dac03e81e303c126c64d889e895ab17f4b9a4a0985d628244d8c9b115aa2aea54fd1f513622abc1798a9e95ab26c41798af494130bac4f4d11517890bae78586e514122b5417589e925123fd494186e50206463c50494932ffa4a1c3848bdf00ba4dcc7554bdf80fa168c2bd89a52ec61dec5ef8bdd2a1e2eda4f4c6e514123c2c56a89e899071dec92649e993d22e9e6468495157527a64f4891295b33fdc3848ffa93d30bac37194932ffa1b9408181d1232e46448ca87091ead268e2ac97c28dc72a3c24a8bc085d71b945048f0b15aa1b8ca498f0b10c61b9408197fd05d62e2c4f48f6d042647148df870919250baea4997fd0dc60bac78588630dca040cb7d89a303a20bc48e291bf0e122bda4d1c6e529263c2c50489a30ef626a450cca8f05b62e7a4d1c27313461a545ce8a191fae45ec5464ad58c662b62371c2eb1e16524c93a8f0b2926482c3bd86e313521a4c4478aa185e20b6456742eba9263c2c4318a090dca017456a8ad92ffa0baa431cf290ef626a45f685878b0e0bc416c8aa08b0f2a0c16d8b6485d73c2c3728a0900ba2b64081949305d6497443189e90b0e0bdc64185d718fd218e5ca973317110bae02e86e50206162478594932df60bac3bd89a904c24fe454981d110c63f0a549ca9305b65702549cba50bae2e9a175c05d065e2a4c17882eb21be175c5724a9380ba35941ff906b15260c44312941517392b5656a8f292362252a56ad4931e161b94504805d15b22b5493acc6d24bb1dec4d48c6895b345fc2aa85ef0b4615de2bb8d4895ab1b9402e81031e16524cbfe82450ef61b8c4d482610d264fe444782f105b25e3456a85d715b12a4e54e8a99152e) (q (ReplayFast.packedGroup 6 0x338452d8d131a16122464249d1810e274216cc2d915152d9607289b68ffb1ff485444618d265a5219dcb6508c20cec19c862f0efa0494a0a81d9135203a47a84b73868a576c9154b71871e0e442948d9096cb26c419d47bb91922ee219dc63716de2d94230833b00ba60445b88a5b15d610043dd81a72a2634225b8c05d14b62bac0d3827b3022121424d94bf1a151ff665c8e9c867711845b284010c7a2dbc02e8bb918320cec7e38b7d0ff90cee52d98111a26342419d8ce096cb101c23049c588d62712519cb6516f62d9c5b9868b16e11186230863d01421ddc51942e1ae660b825d2c00f0172428a58ccba3172a0b6c54b4461824a18f4050877708c228cea0a81d90d2a045c3708d73062a18bc4d449198c021ba2230c4612aa22c62230c6370c7a028413d84610c020ce451986ef8e3214ea230c4610c7a3f1c5ce975904c64c340478f5b16ea2d945418b6320662dea230c63d1f8e2e74bac80a10c7a09ec3bb8e2704c60284351863d08c209ec7e386c10c5e2a245b58bd1174a1bbc2c585711231118623080d88c0300443008603025d118601c8d871db208442304b198c7a0284519c7771c8125764ae8b19012628ca517ce59145d057e0d7815e83bf16c40ef4c0587a2400a478c8f12a3101860c5818d00c1300e6e291031b7e444a5efd09f1f252f46bcb92908143129c0504b818326412256bcbd117022b5c5714b8185ea0bb46804b6f96de2e041e783d125192e0684483cd21092bfe37e832c95232e045488abd05e62bfa3fecb770ffa08dc3de4bd1992231f417d8ac495af0bbc58442e785d22b5c1734ba78bb61bc460a4ba5ae92499a5cec48504f52b4616b8ad097135d0c24a849315fd2dfe9328fed042e461a5bbcffb23c608449484b6fa4ce498c1e9907c8f8f2bac65f8ce10f8e344a0efc54d1b02077a550cffd054a3ea250cc6590859235e46b82a1052e3ee246bcfeb05263f2a431d22d230e0a6c934427f80060e5213dc27f04f60284be48b7710c509fe31b827b96de09fc050827b0ef2319470796ef1d56274c1398ffb1fee3e4c20383d3183109ee13f8b6b04f64f7c5b7827f2dae123a2cdc00f11ad0b6616c8bf284f7166c5b7827f01422dfc1398b7714321de463286e713a61a0c3498c1915425c945b58c23154a302c5ff8211180609ecaa54b778812028250ccb6f0b3609fcb6b8a9f143129b67e38b6a8b3702845b7805d04fe3aac2cd8a6d18ca3a844e986931fea2a942458c1c94db09fc02e8a6c8b3709fc02e80a116de3aac2038aa117121b94aa8859b16d52dbe0508b6f17dd2c865bb8b7b0baa2db2550cf93213e3062536ceab019e5b5c7fa4a3b947630a45908c2b17ea30243dfc1a10f7d09fe53680a104fe1de47078637154129b6050827f173a1b945368e0f0ac61de4b778273080e0dd2536c27f173a1b94aa8827f01421de45368b7f154129b613f80a1173a319420384011c1e09a465a8a6d1eb65a6c5dc4b9d814209fc5b7c77916fe18f4550d6ef04e5253e2048272921328c45d68bbb11722f0a13fc0a104fe383c31b82730812218eb7787730be50a465188093162d09fe1488b7f04fe2b9c5e8427f96fe0a4413f945f2aa24f7c57388631e810a4613f93df17de2a8448482690482093c573829092132a8413f93df17de39a45be954f0482093c148894f12112a8613f93df01422dbc5ce8b7f04e6189420180e315412e769ef80a10802038c5be8269049e2a86694969718ce2a825bec2632a9d2dbe5be80a084ff2fbc13f81f516de41aa13fc27f1ea62e265738b7f9c1e02825bec409080e5f22484c90916f32f0c2eb8bc684ff09fc5b7ca8f092e2f1213fcbef1f8e09fc6944813978e204c5df4b13931e418a587d747210d11e623c8dda8b03607c2c04adba1460a32550d30d2e0929b65368fc695331844be990d2952b19ec38c8eb70ead2a4e97891bf047242ca4fbc23313ed2a2e5bc8b6505ba2d8a544c3591d9e1d5a536c24f03e928d651a8f9294a745ac82682372375089e113825e946b421c10b904485b30bcc16c8c049443184486980b72fbd28666e5928493d308448f142eb96ea0bac5bb44b7896e06724e5c3dd29811606b4b838f275e1604168495d8132025c5104951abf221343ee80972331242697a901d255642dc8fc85451212025c42649099212228a148cff5250a4e34930829123bd253ebad8951129e3f4a49ec61112792546107820d2035253e10c820d23ed0ba61748a8e891f41947a78215091d24f605b825e85d32e7c1748bc48f7b1ef47c78219041a418213fc24f04fe24ca0fac1f51eb524ce1278e068d431d5c2be86a091af00340a989d8914f1a64166488f8ab6165a43bd05712ba45ca431c45108a6444a42fcaf30b1a2bd2404d11121d208dc81747fda4223f7410891d28f7b421c7c9821120b51c4657985d715ed0b26b3f8cf084b70d641ab8ecf1cd65b5412d87570592355a2d5c2730b5609a2328c5d71a7116ae066825e8a5b0ce478844fb8bae1d74388448f8426406a23dc55d12f619f2230c5710b150d4e12996fe85d72c3cc168b6e856b43741048fa884f35dfc8cb41f59dc2130a0f0c6cb0d7e218a0c4c16513b104966348aa11431028609289b103c20494b7c89e917162f1403e8189177a028438f867a8143028433e852b0ca219544d995e507e2) (ReplayFast.packedGroup 6 0x2802660cbf3184e2ffc1538c0695df11b46ed411599822bbc08a8acea373146c5028724a36f593c2ca50e7865609a2862cc93191e175464250c38e5e1ad2352d0e70d493e5e2a694ad05051b4e36984f7270d3e460b68ec3042e08448628d909bfb2734bb94df18a565a34ae94cf5989e55324bfc66f1a25244665282131b1d1c5e7cb8cf48d9b35fc7c8460d9a621634697421f8d9a1b044e3821f1bfa183438b853a8eab37c43aa897e89730fb4046c08d097224427d5cfab21853dc67b89758a1af1b6c36483f91a66023486b4cd38722334c1c751b1940a0f7a8d5cb1716a216345a750afa5ca42bc1e992eaa15301742d380bb227242bc90e92e525da42a49754fff9eb6339410782150f69240648093808e272c5c5dd8bc3175a2dac7ff8bb8847b1c4c9f4823ca34b3ec410b90d881231c8404851a380ba169a8cfd5ad2de1466613083272a05463e93185332219462667497331a69461e04683b8a2f73f1c3dd409183d200e44e38090a04f1b442d34c6598ca409a8bad551008512e625c83ba81231c8438d8d4904ae02428b9c76f182913de28f84f6a1af12e48fe4e478df65aa2722d2132701326e12b8e44863b022c18e8e4723c11d46b858b3e89071d442414adba1462b6a3c5c78b19364adc2a492b4993715042a192b896632de45b54b2b96562cc486b4b2b99362cac64b4adb95b65bb41a25099a1322f028b5c2e91eb524ae5c18b1717862f044958b6aa2c312ec38d966ea2af3aa412f893d2e0d44ee84f9758832f065c84a90bf079a42e20cbc197256a0f3c97c419787a60f4495740ef81de065a88cc7450e7648d20cbc08d096a065a88bc35504d125ae119823512d5445686f91cd0a92473a86fc5470a8615048e84fe99fd23f2414d9028a1af2cd426f8caca17b4b7c8d9829b248942a6384952893ef4c444fb89eca13f4264b28924ea13334dc7dbc58d1a693396ba98fb719c941c62af8850a00b0f4ca944fb79f6e5d4a495c5fd1255204e5dd8bc3162e204c5dc4fff834624e27cacbdb179a17545ee48d3846a41c21dac75f0a1502ce1a3922b076e0ed415f80b283f714a40fd95d3045e234a7c5cfb107a23e2a681c02f1f1533d68028fff07963e5223ed51d08f9267e67a8d02868b0d144cf4eef86723bba847c2ff1239420e32c86a0a0ff18dc9145069945a0aec45b4a17942e29ca6a9c44324bd26ee27784f309ea354a005c00b0ffe26ea832c6951701418e21c90d0a0c307fcbd093d922312cc626e84e9166131e663c88cd192d0bee17d8c909a03340465684e3192d340626b84d919350db61b68d0098cb319480f82151f893eae1098faa9bfb37f4c2d86cd0d82271a4bec3bf12f91156242845492b712144ad47498c1e48ca215c2390e9105360a6842a876313fc1d844618c7a396a1a7c77908c1089e1a1834e816702cc1134a07811a281a581c1cd1605410609290409c2b385471a4bd983922f62751c3bf1d4524d63b7893480e741fc03948db8aba236a700c2d51c014126a8183271e9106260c48523280d01c60c5819300e140ce34c8b80a04740e485e84492159406e1a98756a00f4c2c9344ed9a70212825c0cb81059d3ade6c78eb71db20db2801c09516d92656b93842d08663a7c12a8994863f184405b831ea003024c5fa4fdf812e288a7e9c25904dd2dfe5bf90268ea31cf43a84b7f96fe0f3c51a4ca5994a408a17dcb2705f629c27dcc8072ad52aa63b5835110a620640bc91b8942b14ac50a8aa8922f245c8a3443b80a610ea6b5d31721a635aa526ca2309be29324d6cd672e0226b27c7d68d02d13db689d92f308924b820c4cf370292062225bc46d08d612da7a8c2bb062a1d5a1a2c3450511018603084be9e9f07e41804f478e623f7a791cbc7178a2e2c5e093e1162d12b621684ac9e331d8c3104e4b81ce27122f6c5ed1c961574c24972b07f13be615b8f2283fb47c433e4189a80e3cdc2958a00820b07a40fe803903124eaa06ec08901b903fe1c2810501fe0394169431f863e24440ce42238fa24d241114d6bacf207f4bd0805707f10ec61d8875f0ed235aa048c0910ead3b862b8982e9d8351347604edd89360c2272cc2ff094d38e60d390d68123263c3094071812201c218fc19d063e478232ec6fb0cb9363e71c8d8f1cb13b6610b8ca49d6f408c71c82171a013a7624d83909cd70334ac34e418cb2501a1b6d7891c810dae1b5836c9cb360548d24e41a54a110495b4e39a39646dc8cf4d01a5f64abc22292e4994b5e0c8008441200d0dae1b58ca508ae3402652c36b22ae4ab264acca5192a131464b4d819b025c8a1b6d1a306da4acc21c92e89c0f163430f4df1a55e42e41e292d499eb135c67a4bb197622e8e0d59280821f2e8c54b8bdb1766043c0094dd5829212f235dc3d90d7537162c69116994b135c2668ca49b7f03bcbca4d919f96473c10891609b1f115c21f91bc9b0f02540614d81a916187a3a8c7450e9a1d4471740ed81da0a326bec93d262e434a680c441254132e67c6821920a5177e76e85de93ff07fc4c786fd03d200e40ff81fd1d66263c006800f13fd31a69ee900507a63e52632c2130432471a60ad4230dc12f4e1fe838e9407022c5014bd197a62f325becdd51be2423c84c4b23947a02545914967835e259a148c29116d52a2e134862f04bd0de692483788913)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c20483d7265205a487e80112f6e000c003818f1b723bfc502893b0ddd281625189830905267601c8eb90a1e19ba4c1c5290a42554c564497f940e05a2186c30d01ba00e475c850f0ee625fc209816907be063c0a28149077a46e48f4955292ff10241958939061a037401c8eb90a1e05a44be8ce115d63b7448d8d0a861b0cac19480dd00723ae4287816921fa04ec0a4897d12fe102449c8cd119c234446848aeb1a1a17ec17681a92a961bd400e8815101655e41868cbf04ea07bc89c497f80723ae42878169029205140c780dd0ee6104c1ef83bd21ea46e429085310dde19f249dc6730d05203e49684a28d231554795466f9e7605a206ec039139618dc391832b01ba5edc75c866f081217a2341c5a104dd19be4bd850f02d2050c2e0c43313a90c8e201840101ba00e43b98eb906561c6c191818f1ab209bc1dbd0d3127a184467d8ea88647143c0b440dd80723ae428785bd07b24c3c0b44039864600e41ec85bd261e3ae428787730c6e0edc194832b0e364fd480a826f12f603741f783ed127a26740ce875713b2048470a40dd81ba3b0420fcaef03390ede191803907b216f42018385077100e675c832301b61dcc01c840908060e141db83b90df65f8c29085310e4a126c33e40db87ae506201cc3231d72143c3b981650072036c195862f07da17047e9841f033a4c6c23697e281b70c8c3b98eb90cde4c6c72597e280731dcc3a5803901b61c940f48e891cfa0cea337c16506461dcc75c866f28461bbcaa9841f07de3852337c7570cde0e14502466f8a1e0fec1f78e6123f911ee37b872486473ae4287832308f619bc1958165060a0d1c06690588cdf11ec2018eb909360c8cbdb8f3728be418ca0c832b0dba1b54a3a89391d6e2ef4547891b1759172e5758dbb19c111ee191847b27c63ae223dc323196650bc1c2906306525064a2f847b0df208bc38d88c918326044261447b8ee641fc392432388f618dc191447ba0c60c8c4bd83291b3a172c75c8b6106520c8c83185cb0656517c75c94192f6e03cc2428c6707820e1423d866f2a8616dc4bf8c848b970c8c83185cb0bc718c48c545cb8646418c3918eb909360caca0c80f3090a1dcc37086950d221a3c2f18cb507820452191ceb90ee61a0c0048385065224ec60a86c10cea172c11782290a52170c1a483228b971dcc341893b182a1c6475c90632832232433986751966126c195945f090a203c20086010b960e444c78506901f03cc407493b9d721a0c1c2800909360caca2f9063283203cc24287730da21c948bb824b1192203e8be8f5b18522a9c5fa8c0d127630ba341d45f20c65064bdb88c906520cac75c84850ee603cc1c297750cde3d6cac28983045d19bebba8c31154e2fd46068c2b18121d9c33781a909e2050437a880f06a2185c3328c01102a05e4341955ea1e316046d64115990a344408a8aeb238a3382831c409080e066a4a7c32b129d3b560169627167922e660d8c0b147222e46114e61800a03226e0c0d920fe03648e9447988f20672630c1a1012651c24bac5fb0bfa31821b5c4030e2503663a1835501b215742aa874306120c048b485251cc20cda06cd0630e86418c31b8dc10be60ffc1ec910b0176157c2ae85550a46147c06c81b306120c048b494b91daa25d4a8e842d06d53b560c5818d13cd3706885855d0aaa1c846e08301233a0c226e0d0630e87034413d40d98abe15842ae8555068e03643a1960b21e2319c1828ed51b81442e83180d1219b0d5413d50638c6e09cc1aa91d29ad317f44678f191ad121ee8859141227a1b9443d443d887a114c831443da33610f486651f9911a576cabf5177ab0a5ff2816c0932fe140ae30396e09e3718c478d41219352048280dc61104dd104602e8078881f1044207417b90e205e4a4a4123a9e251540bc817302f6048a4acc5fb12b13f363b4948521f530ee2de8f76935726ac61d42cdadbe0b3432b801a9d1f561480d4cab9356253256fd02d207a08d48154ad1a2ee3f32487d72f121d2b065688ac0836306c467781a915f906c60d88ade960f32ac1768b069c7f33bc57e82ed192d370606c8dc11c7e5d347474fd79fae4c0a76acdc1079e3b528fbd39b2bcd47d6989926324fa10e4941508386aa444a7ebd0832d964aaa087cfd7021d477e98f80c2a3a701e413d5083879e0f3485b49578af2255a824c6d90c72169a6f6c7570576272259ec02d26111e1601387848cb329940498b50886b18dc42886591bda18dc428872313aa37b46ac948d0e421c6c2df960b03962cf46a48e8d086a1a5c841801521a6565a32cc61120920ffc13744358cb238bc21a4ded9bda0ff47a4441180ba10428e8c24f2a9d405631b80da89030e2c2404df39be64052683c2bf03fd13465df84d1162d0b2616485db1a0d473e8ab8e84a17b2d1c0548b249acb346c0548c569643359459050798e2e085c7c24dbba38a344263ec06d27fe36ea562d079079242f249dc76b12752ae655c8ac5035231f28e5c5c7045924e649c8bf2967b1c8438d85e51c5d1d4659e87509a0f17646834ab9835606c455c51c79846306cbe58c0aa38b1dac30b431d85720c740ce493980ba31dc6428abb191e321c0d489389d0b27bc67284c30ade012403690df1d0946ee4f78ce50fc2130a6aec50d1ab935b67e490111ada3f82500d48d2f8e) (ReplayFast.packedGroup 6 0x11c05d8127230a41ec141925b0aaa18f42d189e50ad64904c198bc30f2e187c9a7932711321e647dc9588848702fc92c8127230a41ec141925b0aaa18f404f8243120648ec1ee841310a224f41364243817e4964093918520f60a0c92d85550c7a3b1c11992091e921c8438d8690817f41ec05f82212476049c8c2823924b649541e782bf29ba00d404f91db0ae2151c1b88823104a4c9c99e93f104863fac3a5923711fe0b7488081f7008a50ba121c127230a00d42a38371104a4cf44119327013e476c2b882431b9a48dc155835512a90afe04f91db024e461405d80d1116a3faa110c127230a41ec11982392412496c1ee863720e102fe09391850a8e2cf483d40bd806e4c8a02fc05f12ad027e2c283171d8e072412b80bf24b215ec05e818124b6027c83d41818c6615544d59440817b41ec91b8317049e482412081811fd6014c11080bd24b5088605f9259281a03442bd8633288209cc233890c830302fc92c831704ae3b1c031827b17de26fc04f925b0c66119a04fc0bf24b2108c04f40bf824e461405f8feb062e093c9048181046a0eb43e8934911ca41ea0c0c317049e48240939185030208cc83d4181817e3fac18b824f241209040939185075a1f449a487d3267a0afc91b82170a8e3b24762907b0f8e088428a85b50b6616540c08592857f41ec0939185017e3fac10b8547062e093c904825704823b1c7648ec50f8e08cc59e87d10fae1f4c9a48829267a2394110925b0a2a164c30a807f133a490498b82bf1a9102fe0939185062e093c904824100a602fc83d955908461f8c9bd88290076569491d40bf80a6049c8c28317049e482492d874b246e085405f937a83031d8c35485a8817f48dc0939185006e41ec88082331b5502f69bd8127230a00dc83d9101053e229203fc3ad0fa24d3c10b80270a8e06fc1b0856f0092061c159897d1bce39d405f80bd0ec617ec3428491022201fc44f8881276a16b421188790dda3e5a03fc859030201fc232464f8a8e085c32783ac932b151c327813892fb151c10b80490f090c5e18b8585a8ea3faa18bc58524b2049c8c2967924820c5c1d681870fa602ec4be431784d241ec09391851d8e08cc4ca9209062e0c641ab8359162525f699e897c933b17cc1df957307ba48ea4cac127230a08e4119925b2a0648224bec58524b2049c8c282170a8e59e49208bcb04d9253e34a91328b0b41eca61805b299e3fac2bd81ff1d8e027c1df842324b618cca20918103dd027e2bd858503fe530c04f805b03de2fba2c2c127230a161492d88e50fc620a431e95a5105a48ea04fc09f06aa580204fc127230a161492d80270176049c8c282390f8e027c3cf9349222e2396120824f11c91f1e0418081248e108490445858af618ccbb24127a0f6040c4a793df24761f1c91b92590a8a4ee47f5821928be25f4ab991011056049c3ce833f160a011492098510b0a4c5cb3c816f2702455a4a7d3df129e48ea4bec7c7246e4f7c91d91db0486253e1e79254927715e499848e5aab24822463c05d0be507960f2833a900302ec83f47c7a9761f1c08192588f8f496c83d842327723fac2a093df2476445c451824110464d2499395592bf248248e891da8e97034483f4429a76e36b4214452f86e2228c681403380660abe017903e83a71d5c29d955303a507c60f882ae895b5a5cb3c81c4861b51d419d4039861200e2140c5fd259109fe142835082875aac25640dd808e08243c2407d831a050c297403995ce4294250807c8043008401c8eb901ba09fc36886d50c023aec37740dd9d7209fc24d802100ba0044203840101ba00e4287877328461c94195874b0df21bdc4bf824b0cba26747c78c1528ea439c120830d06024f44784936f268a38ec3e384c319ca294c10b981105022e2a3e3ceab183235b47cc83d31be512264b8981f067509fe8738021080e09fcc2a803909125544a3a8042891309fc01c802100ba004475c850f128e1004203816930aa03744be818d0c0e2004244825f03d207e43e34489802203743b9898313390f8e0088007001e251a13fc0210c0e00e475c850f0ee60ca4186827f1d4e05a2186c0dd00420d243b987250df6181c20380391d72143c1be8169031a0c0e83789d484ff037413f80210692508c463899d0ee61c9401c840100ba101c40080110c7a15a456493d10606319c601427f804218f420084071d720dbc06e83492846231c4ce87730e4a143c01c86fb12fe1bdc303805d100205a40c6825f087609fc5738f5b06063b744ca84891c760a041f184cd191509fe5f98ec318322dac0b68c1b183e085c1cd9091236501961ba93450a3e09fa010c0210806066a010c32b04d23ae4186894f0826037449d8e0b0ee60ca401c850f02d23a9c0c687250df226744bf93df0656097c0688021105a28147948b6b017624e48e38aa502da3b0c848806511c928161408938905b15642cb428193ee27d4562896b2121008606e8e0b06521dcc39286f9133a00e475c850f02d23a9c0a293df065645f401081fb06023d6c60c402181ba382c3b987250df22674195917d00724f7c75c850f02d2063414080d1260a097c4b886f70df61d2c5648c19127200847a78f5a8043156429f80bb031a20b41018021132a36b485486a3239e0744529493b861a0cac75c80dd0072143c3b998550e32)) (q (ReplayFast.packedGroup 6 0x7de297859708c24394106911280db436c0fb903f01a23ecc110914b042e01b45dc809b10b108860fb903f01a23ecc05d809b2242436c2a9852f1c5a15542bb8597228243942cf820904420efc1ff85e52cc643bc788871b0b6626fa110c5550a2e44acb6e8221130d07de81f81f70a5e0c8e2f9841308320c8c3fe41f7900251d47d990db04260b54036914b207e0f641df809b224214bc716827b0b3e3c442f2871b137e07dc87782332cd507de2aa84350b6501b681f83bf21b6026c890806d042e0e9cb358f1504660a4c87781f700fd021604d912107c20fac89783c5010907de1278a0e81371e3404d83d7225e451c1ee914d207e07dc50881628137585404d41f7813651d47d985590a5e08242cb90e4813740fc04d8fb303ee44bc1eb955683ef026c7d993b921b60dec8a6838705061f449a982392296151c0fb438781363ecc068843682c70f2c0418283070e058a21bc09b1f664ee486d914b041610ec87243878b5e0f2c11c8ed509aa3e5a04dc387229a14bc21b809b225d10de2f08387229a10dc1ee8c188bc34f7c86d8387229a157c81f852f046643bc1ee8850886f221c81f43a78a8e01b429783a7224e10dc11990ef210618921c3d03f22960e1c88993df21b608e42f04387a29640fc3c682190a8214bc11c83ad0fa24d4c1c3912705661a8c6e545e18a82085c1d687d126a617841c391268bc315042f0452f8cf243bc81f8637229a10447d9852f2242185483346798a5e44843c28637229a19e486d8829895640fa33cc52f224210447d9863d229618dc8a680290f0a18548e890e510f23b6a297c52f0c6e453481f867921de4f7c86d823908223ecc30a806d0c9e61448934679a07e18dc8a6863d229616c43c282370cf21e323c8c3d706f919e631b914d08223ecc30a91b50c9e0f2c33c91268f1b4f7c86d47858a5e10447d982170422436c8728637229a10447d9861527be474489090ef20ce40fa33ccbe1225d14be31e914a8303445c31e852f061651d47d982d51c5a093c12b90ef210606048a6810304e6436c0138a1101760cbc383903f200a451a0c0c57b03920602297c52f229a15542cb452f8a5e0b5484182688a5f093c877903f28ea375c3f1863d105220b4890854b07a214ba2f0c2d5086e08e481f4437842e0124013878526121e34159864f034e1f443b18dd130710e9ec2890ef2cf20904a3a8fb3074e452c11983ad0fa24d240e185c9225d0e9e71694750c66119c9e3820101bb26fc4c5827a806716c481f8033046e177a036d03f21ca216c06e8027042257843e893530a8e01b48a68387095644821c3cbe1225e07de1e585af01063b547cb83a709aa451a06ec2110ae2011c01395e10fa24c9c0fb87d70f364d3c03191270cf20acc3278387030e10dc71c406da1ca216c2a3879100da448431b88b510e901b61088571008e009caf087d1264e07dc3e9933d0fae1e6c2a395c300da178406e876311a922d604d912f110f0f248a34875a1ca216c01382112bc21f5c41495731396448242dd0e510b640fc11c8233229a43bc31b85bf16b644844a888871169216e872887510b640fa43cc3cd228d216e2a38027012e216a43ac3bf0c2a17648a6903f046643bc8388859a28e0f3c8904825852601fa2bbc48500c609ec2aa86311c5a168cb7885771955200683f91128f23009c10493090fae1e6c3c187911002444a3c3c0490f0e39d23e3c7c709d213745a647c789ae34e23ccc32d066a0d0c6a4479787ae58523a5c33b04d91c863909007251d1c86390927d088a498a390d30b0882497a388ccc118491bb639e87450e9a074a354ca8b04e516ee10893591b99167e2aa97c70b76167a348cd3f1a76175c612468580ba1c4455246799f6625f4893443d887a3c1221cc43d053e0a4c879843921ed16ee36b86c51e3916d670f944e8b67094cbd4418f8316063c6ab442380ba108c54645ad9ffa0a6c7f145a9809219e22cac02d046621d22c9cefd1de9026e2de809a8b0b067c0d18aa286331a545cd831906222432248c9cf0d2a08c41ed44658e8e5b8a211cbb517622eca1edce1f1ae65b921b0c63d111d0c5e3a687450e7a000c003812085bb35844e842bf8e8a1cf44c78d068487157429d82218b76337a093c015000a08944ee40bfa7be0cea04fc5a728720cea04dc55f07b617c203fc09f23b6049c8c2807f0412161203fc127230a01fc91d80350136496c2a680bf0fae20a41b883cd24a9075e1f0841280ff41ec0eb807f2aae3faa0ebc09b24b6108c1108127230a153405f87d5271e1f449a983d7248e4954041935b1daa1354c1a407f824e461411080bf0fa24d4c01687d70f4a1f549c7809b24b61534254924717c201fc920409b817e1f5c3d287d1024e461431b81d704420f742af837b10a23fac9048027048602ec83d80812c56026c880815724a9090e1bd8feb0c6e0f742af8851241208849a9907b08260f8403f924117c2491c04283c924a901fe09391851d923b1403f961524b101fe03f864e83af41ec91d80bf0fae20a492a8127230a0f3cad240bf813e049c8c280bf24b218f483d828324b6155412182bf246e075c90481cb0b7e3d244538b5b233248ec7b094dc83af0afc91b8127230a41ec141925b005a4db4119923b03ae58ac14f9100857f02fc92c82d5013e476c12180d11fd6) (q (ReplayFast.packedGroup 6 0x35946b4937f113e330c3c6c84f0d671acc72946b980ba363424c8ab315da2bcc42f80a9273a4dfc1bf8e53159d137e124805d09be2f1c6908d3d1a72250457b44df84c21e3435c89b109be1f1c44c889f112e22ac439889311e6598455d44df80ba2f0c57984df2cc11ae6130878d00ba42645e08af11a6a315c6b482fd113222acb8686b88f8f381c4678b8289bf21bc4368dc51156224c69e88f3191d0a0602e8c21154a308c5f38dcb03560a02124c24907fe100c068826100ba0d5486684850f8e439c49584df297644acbb287231f8e07fc4a784a689bf100c1ff824901a2433424287c709be129a3e3c26100ba27343c687c715e22acc5798af70bfa30ca3e3c7c71a7a34d426e8ba72d9a335c43683250f822d3cb518c8e8f8f1fec62b8d39119e520444f8cd50f8a0c943e38b4d2d4632323fdc1ab27925cd44bc8f4718b91e3602e8c21154a308c8a98be689bf0344866835906aa0924201826100ba439c193892b0ff61e346108c07154a2fcc6118b1f027a03dc3b484df11d91fee08195511c4d1e36130832706aa06e408c8359019a034402e83431eb607d4092874123c21e12124c3ff190a034486684850f1a098420183ff183201746878aeb1a22314c0d582f10bfa4b2456a96a5139a21bc43590e7064e1ee49d28b4519a2092410891ea8f1b0ffc5dc4785921a1c6482547838206554489941198ef60d0c7ac89bd06325b545ab8119023a048428b47278bfa0932154c0f705511a6e39390c28d130efc344941920751a261df98552182116c85c46798cf20f1c1e590b88cf3429c1e992d48b8718bc20c41638a9a058a0c7c18d031d16ce2e185b28c8f02dc54c4641831637c2319d1cb29a517b63b9851a82df015c0b744818d3612022f0c36f15a1177e2df945081170174045426ba60209aa0f0c55703c10d1e1a38eec8b5f5b7c5c040ff801203fa2c5c9c51d9515de32085ec86f31c7c1bc452f8a96177a28bc3431511135637d8934886f0bc44024435892a55b20bdc17b29e10e9e6df83de870f35345c5436b92ba2c7c8018a2886bf1d8c3ae8d3e8693067c0d081a314350cfe811833f0066110c858433f8882116c81a42af88823eb20e5d77701b3036486d844323790366220845b21a1022e068960b011643340e5825304f60c0418486951a9203620e5c08b219a09a2087c30104f5036606c8f488117072c04582af067e0984087836a855f10240e5c4a7067e0abc045826104a60d2408784850436072c2e6876f06be102434b87570dd61bf41ff84232e662c6c5ed8e5f17550d7e19f808b04c2043c242871308063d9a19fc2af0116093c12983491b4603441af871b067d0d7e045835f2a860014a1580d1049e0e1c2d38fc6870f022c130830886bf368c045834904a6093c15780d10dfa0cfc13083090116368c1a48253049e0abc06886fd067e169ca5d8fc6867f16fc0e589bf1a663f1c2b08ccc855f0344087808b04c20abc2f985bf2496312412784850b9a0cfc7ea975f06be506c3b58b1b152e239c5ca435f87fe108a19fc2af021e14dc087808b04c217cc1ec916e855f10242f941f7937e4f1a045d1170b7e08b400682af2f8e17cc1ff81f70812022c00a96c9129a582c624810f0b9a0344069819d066e4e2c7e38ecf15120d640908f22855f540c123c32704d1043e08781b30b7e0ca4aa183850cdd043e2df85cd1892091c2f98f3b129a0d240d980af033a1214068826107fe102431297671d5a03cc48e8fc708465ccc0874247836616fc0e595972c165b24002800d0192251a0acd0f109450306060805d183252ec15740c1818233440ac85f31832296c1aa863304c6314ca8180a5043a2ee460c85cd190a52ec0e89171047645943f2820f274a091a060cbb902b217cc60c8a5b0b9a0c9464294bb168a1ff40e881a1205a1fb41aa863304c61ec4822905318a60864060415994b61c8c1958327168a1ff4668813d0342321460c85cd177252ec81681d10fda415c3e2835502b20a8c82242af8be632141938aeb177207441788cd106aa098462995031251041e2f581071c5d07de2dc861283bb01743bd8ef30dc1060624294e28137026c3b2876719cd026e69b876d19d501b64068f6c806701b48a6809b224200cc86d903f095607748a5947503023eca0eec06d229a00cc86d809b224240fc255821728ea3eca019c1f721ca026c890803322824ee47d981dd00da45342a5903f07a20dc4411882b264e1e743c191130206445cb17914a83ef474487793b9006609ec036914d0b62026c89081dd0a9640fc1e8823701024de4a3c870702aa3cca0eec09b055e44820c0c209042643940c091128067026c890806d229a21e41c390db006607748e890e483bb026c890806d229a1214a3a8fb3010a452c1c3810321b500ce1c390db28ea3ecc242809b224201b48a690ef00664394042914b0ab607dc72a903e810b011c014854b2ae608442b888231db6591419f858b264e18640d388b11b9900cea3a8fb301364484297838721b6223c8a5957310464d4c0f48033224e607c042903e8067026c890806d229a152c4518827271e208c9a793490b620d7c2b78de71cea191c344903f006608dcaac93ed0c321fec0ee4387a8ea3ecc1c3806d229a026c4149120870f14bc10982172226396c8a54221820e261a036d4bb00d9) (ReplayFast.packedGroup 6 0x89c6a4906f03ba126c20783bf01b25e340ae8bf309863d6c8b6820d0f69057698280bb13ea072c19f81d52a51036602e82eb1eb62c640ae89f513ee25ac06c41dd893e1024b0a89d4829709ec3708e27304e2f5c34784091bb61c94a6089d4820b09841aa8067037201cc19381190ef6439c066824901a209ec03b89ff00ba0d0c3a6919f0f0607747e38b6b015304947ad407386aa019c124826100ba02a4039919f124101ce0548261068606e4033877b00ba0924066835501a209ec03b80c1020a063cb37906f00e641840a58e351c4e1d5c3a0917f0e09052e13d86a300ba02ec204849b0be627549ef8cd32c2a052a039c343019a019c3bd81b906aa0414b37906f04c2063c054805d0492034413d807701821a8c05d831b137e303c0398e27081217cc4ea93df02974c147e38e8516d5041605480cd0492019c1aa80d104f601dc060877b04c206e402e8343033a3acc082814b0812126c2f98d6103d61a3c3628479062e1674996934522f508767e38bb883d71b8445b96150605052e033877b01a20d5413d8105064a0d0c0dc80cd049201dc0ce80a9018238d424f88b708da052a0aecb11172e60b45c7414b824a14dc34e4105837203040b4833481530304033835501a209ec3bd824904c206e402e834323e219fc0ca95ad0a7602a419a96d10e0902a61aa805d01a209ec81380672aa20334124807704c2387c0ff8fc706861dec8f8867f2b5a1b0428b81b915b60c9451690410812204a03bc77b04c206e402e83430d2a08c405491f1204e01dc248867f1c3e56b4b7283151351030603383550ef609240668261037201741a180e1019201ec192832b02ca44b40ce831701820f6c82540c1819a0d0c0dc80d106aa09ec033807b02ca067465980e12b3a270423680c10da2049439040c180ce03441aa827b068632cc0dc807b02ca03344e0849b04c20414195945f1f8e4102054c77b0686273c34a904b233e1d5c18a912c80ef1decb58878480cf019c03b84090492098402e821d0182372c89c83410bb217ec4d8814b17062a3c5e280a90ec63c643f88899113e1ee442794df0b32099a0a5c9b10492019c060834100ee102402e91391b960874130858d10be316c0cf8c9103a203dca4487e90fda1f943dc87c5109e4e940ae8ed302e6084409840c180ce01dc068840917de0924130814b136203020a5c14b1a1230645dc8c531a2643ec24c8894829719e42ec8399184a306c5b58be723ee43ea060c21d00ce033403b840917de092413081b90686187c44c889f112a201c455884f274a03040f58c2518362a945b58be70ec6600499f951f29be3b4c60e8bff183e0dfc0f4811f1b5a109474f819d029610a2060c0c10499087603b840917de017410e9139168a030401089b10501087603380770492098402e821d00422d1c58f8b5123562c9453a8b17217a17643b18e0705fa4dfc3f88899113e2ce40f488ab109e6004a8f95e729be2d245a5839906fe36b474f8ad32919087603b840917de01742f989cd043a2d448d58a75162e0bf4126421d80ce0d7c02e8077081227342f98bef049209840dc89b1049a0d042fd8621113e213c10e8c5b0b1a2e0a10ed51f2bce08741cc8149304a23221a0cd1f0b1a2eea10ec60d177d019e03b840917de01746888bc315e634ec17e8067043a2d3c01085f305032734126c3552521087602e8c2303d702641aa908680cf09840688077081207ac02e82491a3a02a42ff84f51a762bcc61189e31786277c6888341043a019c10b8211049a5f143fa87f90fe61fdc1cc839f0736215c42787e71a5e537c1408b4f033e37ec69e948d1c4204ec20d87cb2b8a04343c342818372017401081491baa17cc464883502d1087669d8bc305fa308c688821d169e00842f989cd06aa3fea10ec09909ca3e720f5c05d18b101de124826103d60874140807718b6347c69b8af512ea02a43b481ab0c424dfc56a889f0f1a331a140cbbb151e5d5c5d18bc080ef01746c6821d03d609841248e071132227c44a88071156213c9d282810b1a346c5788c5705fa600499f94df1a4a330c1bf8076850307ac10e8e07113e21cc02e8d8d04c2137c12486b92cc250d41958a74843b098414084df049201745798d1d1a6a316469d966110d64e94a5b821d064e335a0f5c26105022fbc12480d100ba07ac5e18af31a3a34d462c8d3b2cc221ac24cd3a510090a0681b828083d7137c124840f17de034413086510ed2126462d8d1f178a2bd44ba80a903d609343fc88730e2907ae57a81ab18b607a40f58801296e1fe4439884f0d665a9224cc49917762e0c547966110d64e94a5b821d064e2ea224cc58d0d0a315457685fd0356126496446858ed217342fd90fb1132227c44a880710e6213c9d2966115664cfca6f8ed3296e2b3c1bf81e90436394cbaa93df29351946124826100ba346c84c8bc11a6e2bc462b90fb05fa363444c8895100e22ac9d2933f30023b4c6618d2503d20d54b4b44df80ba137c3428c210ca234d2342c05d09be1a443428bef049203441309661093221ac4388281274a226c5bc87fb1a3a3164402ced3296e07a4400c23706aa1ef23fdc5d721f6348226fc24904c2017426f8d3b18b634dc57a8d3f184a25d4a4081ab19b251ec270832516a1137e124826100ba363426f9757206e1ae468d8d3518ae)))) (q (q (ReplayFast.packedGroup 6 0x10e414989f121f123560258390919f17eca6b48b5890a5cca458cad30339225614886fb0f0d221e2eb947a868333d43b8834090f318f436948518e320a421c9c50f072501b6428806d2f0a00ca43acadf046e08e486341c38466070a14ec29d10ea00cc14c807e90eb0a6c4b1485f8a9a217a0f5cfb103d63e8242fc549232d0abe9ed8033055e3eba19cc1cb067e08cc11c833890b72bfc39248599d8605b41598ee290a301b47b68033088244c2427c0a908125f7219cd0ed2446110c90f420f841e081c10a9200841f4734107915e820f0ce408341f7867207da08cc339023120a619c96ac8b270ce42c9459f8672167a110c3390441209e19c8a9483a70ce40e940cb8672032a121c3390485096e19c825a876f0ce41db481386723a3a407c3391359203619c8dec863b0ce418e480786724942402c33921ad087e19c821e90030ce464d47fb86723d423fcc33916ad0c7e19c831e8fef0ce483044b7867212da3fac3391c81162e19c858a8fe30ce45b246ef86721bba3f6c33914310de619c83788fd30ce458946a186721a820f0c33903c11f9619c8eca8f970ce48f0459b8672166a3e3c33923f91ed619c90a28f470ce48f44799867244623cac3391bb51e3619c8db68f0f0ce49154785867247523c1c3391de51d5e19c8f4a8e170ce483746ed86723522367c3391c5d0e4e19c83928d730ce45af46b3867236e234ec3391c9d1a6e19c86ce8d2f0ce4699469186723aca342c33916b9194619c89d88c6b0ce45ec462d867218d2310c33912ed135619c84d480970ce4025457d867215f229dc3390a75183619c89c68bff0ce44e145fd86722702064c3390191179e19c89be8b970ce44dc45bb867226da2cec339136914de19c89b28a170ce474d44df8672269a268c3391349109e19c88e2883f0ce44d0404f8672013a1d8c33913150ba619c898881c30ce4070429186721d5a0cec33903390a2619c8de084ef0ce420f41fda1322f1c5e18bc503fa28c40d784d9278a21c45b5889b16f239cc398866b0e1507f684c8a8f03565d5c0fe8bc517862f1c1d88dcb16f2142c438889b04c21f1a0fecbad213250b426c8bc68153008403d80a8818b0a4458b8bbb175228c40d080a7027a1e5406240a981520ba40fe827713aa52ec0f185ed0bcd02a617481fd0f0206f42048407004227841fd80a906aa14dc14484d11d861e8c21391aa89a30ba40fe85370152101c9018ee6884f300c07e803305424352174c1fd0f0206f4204840713c20fec05483550a6e0a249ef84df03fa1e040de83dd0e4a17b49ef8409080e00844f083fb01520d5429b8289064e0ba42978427049e56149b88fc685d33b3c174442789a20a445c59823122d07f619c8781037a102420389e107f602a41aa8537051200443918719084e4f7cb0485632a02554c0fe86ed03a6001474782571f8e229c8b58b6a884f1024213807922e9109e05481bd0812101c4f083fb06aa14dc19c81e72aa61c643918327037a0c5ca3a84a30b3224b41738f5b04a608bc6ae89d084ef1e040de8409080e00844f083fb01520d5429b82890022001c00a800f04ee167438c950107be554c1de8aab084e128a0a6c0152aa619f40a683bc8b3b1e040de8409080e00841fd80a906aa14dc4f0828904ee005439291b92b0a0f7c9ef84df0a5f339400c920288f70a8401942e9803214ba13bc015000e0c9c00883d90bca17ac38d942b2a8640cc19c800f2212393c7e382e917162e7c1488ba904ee41ca144c339064e00442b3847b0bca17ac38d82892146096474689c88513203c144447b864e1674b588d7308f5167619c85672146096440789c88b333aac6e58a9f1ff1159e19c912d002a2e9229bc0a9080e169a297ca45191e2ca46388bfb1899126624c8c2289bf2fcc6e58ec28933024c5a742dd983a3a1c60f40a9867200440de89e1080e0c5c05486750ce6168437740a9880e0d540de89e1064e008403d849b00221e0424c8c152ffa1974054882d13a902a60de89e10936101c0108011064e0d5424c97fd0f023054081917f0e82508c705831728ea01ec16e825f032607646b380a902da130c5f940a986aa101c0de83170042102400883270932382c3c089e10936508c60a874122fe0b7412f819303b2040c0548eaa893317942f586970f3218b466642dd867232f474791e1282a0b7201bc037265512469278bac81bb0ce406e447986aa0c2419c8355031e1b1c36c8e8f000a03fc1804429ae464c046a541ef83de604a206c15501f229dc55e43db84fa32da1cfc33923e50e6e5fc84db098a2c7c98d8bf686bf0fac5b8434983ae379a1a1c06304f50d0619c840c863737040ad418f8672093c767826906ae0d640c78b12862f09a4033826c86071a6c38642eb8ae216ea140c349144a285a133c047005215142b891b6849316c429741ed83da4372106c5cb01ee2d120f5c157204107760ee945f223d07760f18d830acd01b6036880d08b6110c97141d5b032289a0aec56102b716f431b83d90be1052e0248c7c82330af4759410582e621b43e0815a81b341e433c40c198725f145f54077adaa145a039ce730bae1d74a37401993ea25ac43b8019046e25b2033c0c100ce0d54068827b0ef609240668261037201741a1807715b601cc38390e7064e27fc08c81050dde052c2c486c50206) (q (ReplayFast.packedGroup 6 0x2141e68de2810b0214a3a8d76810b377c026805f013e585c6f480ab1bde198cab98085104636d49a79353120e0f0c6e785c91ba502f6010807a813f0134073809f0aae02f46f440e7809a1954073409f86de017c6d4804d017a37a436893e3013d02f605e80e79bb210fc6f140bd8e0e02ac6f7854b00be36a427884ef1b66373c6f1962310664d3c433882309d6228c0aa80bd1aed02ae0268723009a157402f8da92c2e37a46f1843f1bb21954b0c8db330121a8c36a8dcf1b5e370c10a891680bf01346f1805f015637a4b0b87070e4637bc22c8dc930aa4f7c3cb83bf1b5e374c2a685dd0c2a409a055cde30156373c07384591b91039e02684f52c1261546bb83bf07ba0f5c6f38def1ba620c441e83a08157017c6f1804d088611646ec8dc90caa11a4a1d950080bf377c2278de2809b01346f1804d015636a422d805e815701340558dd900be11046f140ab81ce01340558def00be13c4277842f1b5e03bc6bb9557077e0f5c6f18dd30e120e8441f80bd10ce0554275442fa7be039a077c04d01ce58346f4803f015637bc02f84f109de03bc1df83d71ba6378c1d08709108620fc3ec886710fa13ac6de8155265503bea0c80e7809a37242fa804d81de017c27a804d01ce1144c268efb28324f7c1eb8e5d1e5e0e961d288430fb2152411c9840883b13bc687404f809e4dea073c0e7009a017c07785491df611147a1879107a200bc48583711e5e208c025934f120e3c5a1c4c3a91a590e0627a84ef1a35039e02680ef00be4f7c073867109ea39749ca87d1269e4d4c1d283811e5d039e9ef804d00be03bc2a484f501ce397470e82391cf236143e88f2f269e0e061eb8be10f2e555c78b8f691bce365a073c4f501b639741d18f2e809b017c077854909ea1c2422b844108b6039c0268ef11c264f7c06d8e5107463c9a073c44d08ae1c242a484f530963bdca0c93df07ae395c1d18f2c809b03bc1e9805f0e12152427a804d01ce4f7c1c08e0d1bf22f842174381a7be13d406d8f6b0a4636cc72483a31e25039e05584f309de3b94704804b08d20f7c79b8d430bda3512026c3d30e12152427a84f109de013470480e70702390c20e84eb10ca4d3c9a98389074a3baa1c4c0e707121276a3a8d8a883b00f428c4389809213d42798de707123c042b98e7b111e18ac31c858a87030f4c38484f509e60e0478084611d9a0a849ca94af0fa21454c304381847200b42a484f311e639ec1c08e751efe362a1c0c831271e10740c78e92809b13d49ef804d07ae036c3cb95571bf2388c1c08d78809b4f7c27a804d1bf210be70883a384723612026d3df09ea13ccb068f6b0a42148ca0b94a90746393473183a51b0a15bc41d8237105e38dc1c488bd009a38ca1d1c4f5005a08e46c28f3511e639fc7bf8d93070332c40ad40ef8156017c27a84f109e60e0478380ef1ebe3dbc220845b1e9a38a47b580db2c1a50642918f391ef60efc6d9808307463c7c41d856f105e0e2473a804527fa3682077c0ab00be11347b7404b88d20fac1c889bb01de143c02543818156017c22b8f6e82b708e41d640ab9396153c2de805f015615846e4815b1c123bec1e4983b107620bc1c084411de10e062178ee507021554b118f00870310bc77284f509e6588c1c08f010ad64cea217c0e71b6611a42af852b0a62148c29c838f085e0fc450a86850a1a12722a7c56100be153c48585f48f2351d46cb45f58f22017a2dec9cb00be16f4228c451309d16f677b844d1df515864e580ab00be3bac22b8f2e84431554318961f22565b74110455f9b6611a4295914f17a617d20adc05f1396056a18dd83b07923bea0adc45d08b63bea055c5bd00be0f6478d815b0abe02ac78084571ed102ae1ec805f0636056c2b0855f1b4e18dc29184f3015637247218ee512523bc43f08d8b01a24dc420c8413143e143c1f784b504ed1f8601682170fc202ec191492988823bea055c0ab08ae11147a140ab81561e4622b8de281570f6431b85bd0f22505c25a83230156034c13b49179c62588a481d3a12c4523fe24d877912c11e4622b845d1c39154e01085f280bf37d427a805f1f0e154c3c8863709de343c684840306451e4647f87911e1923fe1e78f748f23154c02f94c11f0d154ea3a8da500be3e1c1df83dd07b237d47868f3d307620ec9a9882f1046241cab98f251f0215e431885532f3239b22a9c05f1f0e0f7478683d91bea3cf42a9890a80bf1e4402f8f3d17c23c346fa83d107d6173427a84f109de346468d8d090bda101c6908d1d0bae306a02fc05f1e1a152c4858df480bf017c9ef8e6c8f233c943c88da500be4ee473647919bea13d4279804907064d3c4118831107a017c7368023074a3cf447f87911e1923fe2a5961a80bf23fc4818f0d1bea0f4402f8f251d7a241a02fcdf512063c3447f854d0956242c10482171e7a3a2c02f8f80920f13d4279983687870f0c1d049039bea240c7c08559120e1e5c79e490791fe13d41d288430c7a165c3ec8ccf1d15240e11c88ff09ea0eb43e8934f26a6379c1d28f2517c23cf247fd4751b4923ce2b784f509e6082c0269309186a0e22476c0671969239e0338c6c91cb485c11b92b491c72bdc17b8cec8d4b1574316871d03a50d061a0867a813f51d404f44cd89ae133462045918d5a1644483443d835a5f5221cc6a5087a) (ReplayFast.packedGroup 6 0x1c7c428431b960638f212ec25d0fd10b5e5fa8aa7185a303424a82ed2ca1082e60682d7180105fe9479191053648c20bec801060d05c65eb878481cf12948e9405f87fa2d1a026c2171f51012e37086950519006e2ab853700350116073804500be11640b88f55088e3d0c0258f17009a3da410583c302fd0136022805f08b205c47aa84471e8635c4026405f82e20c6c022805f1c3a38641e7843f1c26012c706820b02fa388a025c04b01cd082e022854500be00bc481837082fb013418d81711c3205de1bc961682e30c6c0b8804481cf0c6c02280e702e3114c2258e1c81cf0c6c02280e71e5e116470840e782fa017c191983b26a6208c18d804501ce05c47118545121505c602696170e4605c2073c32301ce01141b7804d09e211642238f4302ee3da4b0b820b00421c8c1ef8afb16a905de19181768417195428685572c2e1b44a4686fb1c8e167423590aa82fb0c6c0228f5508b238620bbc0450a8a3b7a073c0e7041505c618d804500be3844714854b1215039e07384ef02fa05dc0b88b4c82ef01742778a6082e3017c19984ef012a05c407e8c9682e313bc02f80950666039c0be805d07120e042798d430c0a0c6c022804d0cc61ccc0bb81710e5a3874462844b1a9e18fc70c86fb08d60a421c0c31b008a0e0470e843f1c250e06022805f02ae0e021c4c4f509de2d646a0809514d10e062238f42866705f427a83fd09de039c5ac805f00ba29a40498c3682fb039c022836f009a05f41c4838129560ea41ff83df002215743cc8a012ad212ec0c695430caa16941fc838d074211d43338eef0ef60cca1d0c73302ee13cc2778cdd14d6356c32393cd18c50e362ae871d0bca15f400d438989de343c0268323187605fa0bec17d071213bc687804d064605fc1d98f768713039c18d804500be13d42778b591a822c041e780f91c3905f60be84f509de0ffc68d417d808a0dbc02684f309de05f41c4841707520f7c2ae8c3d0f3212ec32a87232b1617bc349877b0c190e26073805f09de2c8c616417d81ce01141b7805f0e6e13d42778c37188a304c5918a3d185a0ea41ef85cd2fb5039e026817d01ce0ff41c4838d2b423e0a1c6c04d0712039c39185cd02fa0ff433187370e6613c439684ef1abe358c38688c1113639cc620438982fa039c022836f09e213bc1c483de81cf13bc073817f1a1d039e073804c870718fc148417d89de13d42788d5502920c6c0b481b519ee2c04022817d0e5a0e0c70e844b0c2e327a1c1c4ef09ea2c0407d8c9e86370c6c1918383009a0e3418d804506de02ac1ef4383870610721c6c383083a0c6c1c6804506de013471084bb07be194c45d438d8706082a191c0450646017a1c1c38307f60c6c022836f009a13d427884f307be1c8c055923f00f619ec6ea95cf093635421c1c31b008a017c1c18323878a0f3c797431b878605fc18d832307f60e0e02684f300f600840db923f0cf6144424d8d0a864701ec026831b247e13d427980212b9e19ec24d8d16863713bc18d84f51a350c6e1e1817f09de082c1d48d0e841713c42778d2c82ff011402f83d1079e3dba077c167033902ae32a87cc810b5b8429d8666808b011402f84f509e213cc27780851a46349468b83fb0806342c52e80951692027e0a481b702d10216022809f1c12017c02684f509e213cc27780ab1df6055c0428b47169a2d2c48f8b45080610041e483d31dd63c1c1d9855d2c1e1c7437d80ee8157027c02f804d09ea13c42778efb015605fc6968d1b13b6615c0a483eb07163bac46d83c907be343a0bfc09f1df6011402f84f509e206dc0b481491a320fec1f58d0d07923baa055c09f1df6011402f804d09ea13c40558021036e05a40c681491a320fec2008d0d0aee0f4c78340ab813e3b9402290fd00be013427a84f102fe1cb42778d2d1a36276cc2b8149105205a45788a61030a06d46738853015615742ab85651e0e3c04721983f050502ae46885a50a5212041fc8483094e12cc29d409f808a013427a84f109e613bc2b180ab013e082c6968d1b1a4a276cc2b814911a216940b4838b2305082e05581b702d20524026856309ea13c468c83fb06e9027e1eb809e81cf18dc39185f28157017c04f83bf07ba0f5c055808502ae3dbc797983b10861f649ef8e5d01fa4e52055c3d707ba13d470e8e291c2202149ef84e71bf215341d1409fb0aa0132042c4f509de2d1c1fd8b4c808b013402f80451efa027c72180851e02155c49d408580be01340228f7d1df6021478383d309ea13cc0558eeb07be058c6848d0b042e0e349fe8d8a815713d41f585c91776082c73d4085809a3df427a84ef28ba390c0428c211836100c1fd84010645021602682331d2618dc6d14045809a01147be8ee4808b013404280ab0aae011441b87d901ce3c1c18d86311dd60f641d0404589ea13cc48383831b1601149fe40e7810a1274042804d0c7a517472182390a9a2cf410982091d9a39ec2bd9386815702140268f012c4620dc3ec842f1e0e039c0558d8a885f0214780962306360f0c775431b906220f418d43c38c6e0f6461d804c87431c8cb0740ef8832104c01083ed0d9e2d22073cf010a82027c721802d047223cc7bf8e7a8157056ca2e8e42810b3df4026405f809a017c6d480851efa3722042c0850896378a04fd45d009902166ef80ab1bde))) (q (ReplayFast.packedGroup 6 0x3d6c3ca8b211b1e2494122878883cf2fbc207801d00ba1d1c39f83a322ce1d042ba976500ce0334069874d2bb2396c24d8795279e1c843c388c916d1007602e87470e7e079c1d1916717de15d4bb2860b00ce17e42c4820b041a2c7c2c282471e160b5400e8c0a848f01743a08bef081e019c06680d31cb6126c3ca872113aa2da49a38fb4841b01742ba97650b66019ca14979901a2083416a8a9b0e2508365f7840f01a6091c7ad420b80ba459c3a08bef0aea5d9420785b300ce50a406680d32f320344105832d041a091e2309510841b103c39f874d04f62a6c24d8bcf11921e545b9420b80ba308a0f3c05d233d07665f98c930bae323a0e9d1df1d6907363708bd70d2a303a0dcc56f201105663178290829b411c818829920e904ae160830482130a4437f87c681d31104221803281970a7c23d40b98dfe12fc21288d0816b3e6c8068fc3203a058c80c408986f216ec00a838d0f6900e618e89ea806f1c6401b80390e3e26a404486570cea073429e85a104d25bc46c44039806e0b7c39180890cae1f7cb1b95ff051a22348fc847f0622001c0f3803920d603a201cc037111a195c33a828d000e4ca43ef895a806f022438f87230cae073401b95ff051a47e41948327000e00540f380390cfa260c2b18fd7019605341ef9465190211f441340398cae19f401b888d0fbe158c4ad40378112195cb468723016a00e419182bb058e563c2b28431021202e413d82d7006e34a42188521019603a658f8bf301fa0b72065d06b06222a04a2883570f9502e6065827a807302d401c872307560b5c32b968d0862042405c832703a502e632b828f002a32041ef88c919a2296c6858b45190a1efc6864039816a1c7c32b87190072091c3a6828f001e03a41d082d106aa399a01cc0890e3e5bbc32b80af071200e40dc83270f9502d604486570d3e4d94a8e832301e24edcb58843329520fdc18485808113022405a86572d1a1c7c39180670172034c0668d73033a201c194811f058e53b4191811f00ba24140958f31094904ae085805d090a100c2048b7330aa232449c820d15d50226a3a87230256022416b807b075645d2095c1590e4604ac1d580b503a60c8c162830d04e5074e317827282b359dc095c3550cae5ac4074800f002a001c19390970e460eac16b80b52d1a0d5c3da8ddd071a232409582c504aa4a74191412b83ce0c9c38f87230e325a5c51d8f5b05aa2a4434a81d906ae097205ac657051a02d405cc0d3019a1ed205ac657051a001caff81e7002a0c9c19491f9111a5a3439183ab011202d475180b9163e30346158bf50416037a05cc6572d1a1c8c1468015111a0eac00395ff03ce022405a8ea3064e0c443ef87190226178405c853b025502e632b828d001e005405c862f13d6143c20a412b8e465534672867d0a7e1c7c38c8323104e04ac22f89ef0ade0dc4411934f1ce24424261414d95862c7c6068c2b01be2fd2095c46f0d4102d632b828d002a57fc193831123f21c7c38c81cd025602d420083b704dd04ae32b828d002a57fc193831123f20eac0e684850e3e1c6405a88c902560534302901a829b121438f8719064614ec41382e308de3d6c8699116816b0eec637852103a502261d5865707be0e6c29080892bfe0a348fc8327002a250c1de4089873619d41d583df0cae5a3404494b107f60facb9388f481130e6c29083ab07be195cb46871f029a0c4414380b50ff60c8c2c582c7058a04244ee83bd01120674748874a816b0eac1ef80b5029b1c7c32b828f212e053205ac39b0cea195cb46862f050e56b420b80b50a1e201c13b815887370eac1ef871f0e32195c0e683af0736563c4d485a10a7a105c28784af0acd0ebe1d583df0cae1c7c38c81cd051a47e400a8c8103a50bbe53f8a7305de29c21d5c65707560ebc14743ab87560ebe003950087570c9c2b18657039a0eac34183ab0cae0a3419383110ac65a3438f8719039a26a41918e8d0e520b14774810907ae37743db826e8757195c14685630e3e1c640e6853d1352260c74643a38aae13442d143a1931e4e2a0a6c015077a47b4290814c873716941d58e8c85af0cac1948deb0cae3e3c0c29097051e005416b8c8127ea0a2c19182c50d510b5e32b8329051e0a2c00780150e3e1c6419582d70cd20aec40688130d5202e612c80b91fa50e36128822885af195c16f952d0652195c147800703ce1c7c19582df0042195c1478015000e07344c19333045e2324bba8f5b05ad02e630280b885bf1c8c3398675071a0b7a170c0110a790b7e1d0871906561dbc191869b13521a4c16f93df03ce001ca768cb523e90b7e1d087190d360c8c3b7869313520cac01082df04f6582446483df13020b847a982d685bf0e8438c869b0cea0c8c3b783b3065226a4aff8693065600849fa82df07ce1ffc1d183d7075e5f3c21c839a8747008419583a10e321a6c3b789a906461a4c1d982df065257fc1d183c326364ccc00394ec8787252c7eb82d687475f3c1d1839b1296282c26682d6874741ac7ad84f907460da464a942c87671dbc4d4816702ca32cc34985fd019a39f413d42dfa0d60b7c7ad439b97e22fe41cd942c874713e41b482ed090e2b021d0c7190ce619d429d838da1ce0e2612080170b410b8617089f287030014790437984a65b52022c0450f1d0cce02288808647) (q (ReplayFast.packedGroup 6 0x272c842879920fa1c8cb708467089607da233c53b2c3210fc84044519eb61144aa88dfe88a311442278f4088a33d6c22e945f1011113e9ef8f5a888f098c19284ac888b017418b44438b02240221dc4a703ed10e62ea875d0cda10ec457861b0e5e10e221dc66d0e6a1cc4454908c88734f2c386442f8cae00dc33f4425824e24f220ec5350a4e17c215dc07b0576013220ac4a72df207da1fbcb451fbe2c7a1f6c07b1d2a01321b3d71306ce2cfa1f3ca6f078701ec026434380f629bc067804c868317cc34a8757129d07de1a18ff501a2474a0f0d18f0a66354a02dc63d00b64d740bfd47504f5016e0bf846700b6530c12b81f682ff4d740bf805b111e173c7ad8bf2839316b47dd417f8af6016c10182c329864d7412b81c902fe040c14e417f80b6530c12b81c903c215ec10182c326ba064c0c194270192465c01f886308ae05fa0f0c57b00b6080c1618117023e530c9ae81930306073c12b81c9053a03240bf803f10c61c8422587e52fe618ec1e141c98af607240f083408787509c81383c3078b1c841388d8e8787501c3f286d7189d03be0b280ee877b126caec40dd835a029c4a294d880eb03741de807481bb0ef431e82732c1a0f0c6bf863d0ab206d48b385a301ba3d740b443c38ab218f42cb8d7f077a4f7c36b86d10d8a1b74b06961507ae0f748b389a30b461d0406e90d3082e4ca424d8005000e500c1bd8f5d2b0a12f41e18a9b00320b721e1ceab058e2fca1ded60d00ce0ede0a38336875b4f64268406390ea2b7c86c823321d90096031802513f10e9602e89a2804b0a940658024872b19e497c437b85220c542dd4349857a16aa074c0e925da116c89a42e381d20d220adcbd109ae138c5ee4065a9825064032815b30aa0b8c71d8349a5de116c89b42e380ca056c71d92e680cb11a4032415baaae61541be83750a3e4d14001839508d250640e5985506fa38ecb0a897107c20dd428f934500060e54234815b28322f8417183a52252116c96542e385c60d220add1bd25da42c480b815b17c21f44b0192cc86930df482690b1206a0a9464242e385c60f1c1e98be121410b8e85683cb17c24b2a0efc23503bd0ad68ec830884e30a8441241eda306105a0ebc59b0405061e34881490fed04e6493892481af035c1384031a7be4652012c0251ffa01349ef919703ae4a3c9ef919700620dec94a885f1afe034421d91e505c604e43e887d7264e1e940c3927917c249c48458fd11d06055c12095f7011e48520c3c37b252a4f7c42f91971afe034421d82e303d9009601293df232d00960e7804d004a4a3c0c392930ab2422c0eb81570f2e49e41e496210f4e2244b0a83dd252a217c0b19389077a09e20c3d28f009a151c10b82b524e2075c0f683ad132a061c93c87d10c2a02ec1eb934f06910ad65f0927903db422c0eb815707923b520ebd08b039e16dc11c81272529071e0e3822104f501360319103009a4434aa884570065018e9ef804da05e0edc026910d22060f3c1e191032196018cb35404da05e0edc865910d139644440268163220e2f8488281ed07ae075a0f6c6150c7a443c0f6864f1f51075e4e59111219640bc886804d02c6441c5f0910505061f449a783b72c2a443c0f68fa9030e379c05d81d6809b013431e82b4809b443c0f6804c856b15642cb8d7f05690ede8658239076e4442031c21700c6443a1e1d4751f510ef630a8596876f08cc09390e883db4444aab910d07ae441c068843b03da058c9ef90ca83db4f7c0f64063980618f403183b3a04e09ea1d7c6c10c6e1e0a1d5c241062d0e861918f7287371b0c19186730cea168200dc6bf0f1a006a01ac02f005200d47c642c7858e032c55042c79f764f047d242bb85760b1c53a431d865631b2181c75d063a22ac18186b511821cd4b1d431d8eba226445f95ba861f39cc9e595b485c75ebc949412f8c16183c1208017124204bc2ae902a85bb2c445b18a2b172e2e6427d8b92824f0b7431b808b04da094c12794e70b7e2d6c2ef8f3b1b460d5c1ac819d05c617cc1ec830f024e0c94a54881308e61884a3a831d09be275218ec07b00850c3e31b85bf16b6022ca7382dd05c63cec2ef83572a86001419a80c902d10b8e2df8f3b0bbe0d5c0ce808b064e550c002826d04a64fd438d84c106b21bb423986211b4603244ea42dd8c6e022ca7385bf1b8209ec2f7832726e2550a16bcbd713510b1e07c80fd15750aee07c80fb16510a36191926b0d350a1e18483010d2a0af437689e684ef21ac438880b0f5e578c187426f8f2a27520f3d51d06010076033801d2f6a079a123c9130809082e5768af115e61c3c56e401d803a1d0a0f3c05d0b66019ca148247019a034c3a38a5906021d043a982b91c16565200ec1e7003a102413741e787fe100c1f6846100ba241424280670aea5e642fc85892eca459c0f3820b1f0a23dc98682a11571079e02e81b11ec6079c6778d4b10aa2bf2137c067048e118402e84850aea5e641ff85b318da3d6c20242478aea0174bb2420b877e082a106c46d093d082e2078611090a019c2fc858904164b2467385890c3a243c2ec8be88417017424280672311079e964973319e100762078bef003a5764068857500ba5d942d9979903ce130c5f7840f003a0084b78853f0e8e1cfc1d191670e82019ca1480cd01a602ec72d849b1536) (ReplayFast.packedGroup 6 0x14ce37d9568874718f41d1449d95d22a8c25d8a7285cb2bac24e82f105ca31aa1d1c6cb0aae168c1d187191c3d0ba643c82e88a0b14140ce41e183c201321d9c5fb0ec6188a174c63d0765092e008824b05d11376a0c9855055d11a61cc8190876b049c055405189ba01421c7c07b14fa013217ec2fd17850cfe1f980ee85a752a4a5c832c850f11a41c7426b983621846054233812654fa110cb6b17722eb45188bc711662eea0c6c18d20fd07ee5f38c21154a28e461380a50356519c1da419b80ba10242a9418d80ba0634033808b0b560334143418d80ce01742fc82d50b9a063461194d51815063602e85b916b6019c13482570e7e1d343c185f929760b542e6818d178653545d6418d8c4e51d404589231faa2374119915508ae36420c2cf1b0a6a08820b6c0190335059e19f81ca8033006416f80110c7a18dc8b9876f065218bc873816702da1fc448e8185070207ea0c2c2df22e624740b290e728462b2c2b4803f070a09ac07f416d82ce18dc16f80190c7a4dac8b4917306561bec37c876f0c5e00843378169031a1c2c19c88fc82cf18dc16f936b0dee1beca2f816c80330b7c31e863726d645a4242917300f20b5419586f70df6508c3b783290c5e00840c1818502ce247429982d3031e00640b6d3df265a001c2e04019a4360064755816c8a6716ec33480152b0a1aa2298c355004914460bc8852878f1dec1e343838832170c1c141ed85aa019c1ff8ce70e02346a03ec57900fa05a475681ec86332e645c38b8517221a2c5c94077978618dc2888bc300ee0d5413180d5064a0cac18c805d0a32474c24f844702490c665ba8a8316c62dec21a8b6680ef0c940da826300ee0c6434987f88a232f0c847802489c3139c04996c082eb13840ba41ef9dba144202dc05b03dd0036001800d03f21822282c5c7140513ee43b823911a50e463bd9826871b0e343728bc481ef01745728b4101ee31fa1c7c38f072214acc1e4477997208541098f9e87ef13a44a442a187ee13ec282429d853a14c4150853287c726c405543c78ffe1b9a1b5c06723a50096012826301a90096a3a8024818b08d403184590225009601284070f020c940de826300ba18f4317863706d65064c2a8ab7013e0f8c2ff80c503ea3aac157436b880e18dc31e833b031e01741b580c596d62ee4060c5490469009602e8407080218f431b80250676063c1b580c1064e5a0c062436b98ca07d47558c69183103065b58b17178e2ee42748234804b101c20084890c6e18f402e8263095e506401280c106d6151457c8515213a40e47ce85a920a103067e38c6503d2063c0fa8b1f1d5613a40f583c7018100962039855283212bc31b863d00ba098c19385ed22e62adc23b81f518ca2c7c54f84d3004a2fda23bc36b178a151423b851481ab4f7c9dc80d5067515262a2854909ae153a2adc5f92c7d153e0108bc08a93138c5e3454589ca2c5a2a0c89d2d1652d227ac589015613d47fd91d113d113d67ad818f020112066348f9d180a408223ac6b117890a5e1e3983484e309c423a8877052e257a11ac9ed090208d411c906c88ef310c27a438d8d5638040fb426b84aa194431a400b8ede002a133c2f704d5084610882668233062c08c407d831601f212dc24f04b502363c6808c81d703ac23b4087810e0e3229fc55b286514f62b1872886330bfc18c41078bca041a090c121052114e68b084bc8973063440240b3af5602ca135c1a91551083e1a5826a8203083c080407d828a01f225bc78d097107ee30781fa868b12dc14442c5868a0b141bd428f86b20cac19285bb051e18a429196e08a670a5c15190c88a5b14b4313859f0d8a1bb2298c03300fe0a5414e45278a4e450c88e843f2269149ebe88459247111de23b8e652fdd14661aa8f5a8a2b0d54842447592ca09c423a90568a0b400452344fb87ee5ae404c8a3689eb1a240cb44f3a32658fa0bac9672b0205d44a9886c89e3024ca4b84efa8ee572a275d48f273e212a266c1af299108be129822f0df20a42082c4db2d6e041428244bfb0422e2a25dc1a509c2175c44387311e7d12ce5c49650881b2d1403d840c895f2ee4aab94c106fa58547e3934506ea000c28f938b049e07d460c440d881a013224ecba1171911aeb0a84af30aa11ac2428d0f1c4e1dbc3bd8d1528a63382235c4af09364d1400383750a46500cb0a98550ef21b8434a89211c76555c1be941908d6019435194c10396127419f834510b2321224ed2ef25d649fc960849d17f90cfe11c833e895f5854252d8550dc9127615182a121b1121e25e84bb031655f2241ca7f05da2d0a240d0bb0466488a23fc4a308fb1de4625447b976647145ed4475852e410a005c67500150b3e3a28e810fe20b3a01ac0351aea3ef4011904688e701ec0d980c888df216c19b446ba8ea4c12228c56f2ab5112e30386030c0a332cb81442f9f52044614c842f1fc5004e0888012815711ac228863708e658ac22585b70f323e0c05585350b721a948fa444b88d61144239962b16a6112c237823308ae483a237c46b08a24644239962b16a610fc8c680ab08dd11ce23989cb08a111ce026846b08962d4c239823308b2483a239c4510c6e11b42358b53232211be22b85b688db3e0c29887cc88d752ec228444b88a2272c83e844b2116115c842446781a6142a225c55d0c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x36b425a89928027004cc2a961500160174253934506ea24841c88003000a147c290822d040a16aa009d85500ca002c20780b12c2a4e0408f8dad01e21984253843312420fe425a8466801711140dd80d1015e004c5f7801f0016019c2018409015a09ec2868345094643c463380ab0116033c390837d2832059c60840cf80ba61542ab81e12272517458740ad823a004e0dd95110ef2007c00580af0376102424d828900260dbc1be941930aa272c71d816705c63f92009c01f00ce102402e8013015a022c8c58341196a02aa056c0130ef206ec057800b09360a240338409015a033c464917d0e4251740f040cf803e019c201840901c631b405540ad80261de40dd80af0016126c144801f01a2019c201840900ba02b406780e3046a02ac2a4917c819f01740dd80af0ef2126c14487bb015b01641d181f50c4a3f1a02cc9110e41004e3bc81bb015e002c24d8289090a1a8c00f80d100ce100c204805d01760b540c686d50dba1e2c4ea8ca506da03cca2f80351d6e2f0c0a5805911922bac5d7801317910166071835f13dd007e00581bb015e102400f837d00b2517caa88103023a24543bc828913a90166204801f06fa019c02c80cf0aae306202cc0d10812007c1be806700ba306402c815d038e0d044e940598812100c03380d104f63064286801f06fa002c02e88c916de038c4e985ab0d2a223c09786e0803f01740688409037602bc02c800b00ce16ac045840301c6007c13d850d01b20d14536961511922da4390401f80ce0c240748409001606ec02e8067015e01642d580d90a1a0d1408e86c9003e1574002881280b306ec068805904f6544408e40598812019c02e8c231832100c06c813905aa06340be88c9015a302c60d8aa500b2309a0bec1bb01a202bc02e81391cb6063428684091832100cc0f80d90016506408e86a309360a2471d84dd039642bc15982170a924afa09cc50d0812019c02e8c1901b2002c09c817d2c2a066c0678dcb25221a241e9848283372f5c9a280030f0905f6204806701a206ec06c8c190272143400580af0aae1204067849b0512363c1098b6a827301744e585f32316155c067894f13a50366068805d0016090400b8409074603640c68c3b225609ec12198551b961d5460c40d98812615420184090016034402e806701b216ac07183a302722324b3b8fc716d904e613d811d01d31de4b7740d981a2019c074812f01b209ec39e87450d8605f206cc40900ce034402e8c231832100c1d1800b025e09ec16a8b6b18162a940d4826b139a03643b98894825f102403380d118320e8cb3b8557032e120410c8b6a80b306a44ac400b81a20904204805d01761d3400e825704a601643ab80e92aa2002c67284c30226213408dc925027224ba074c40930a9002e03387470c1601640748241002e00840058309068503a6068840900b200745b5805d0e9a1d5c12b8dfc80b30344129860b04ae0074204805d00b20df4a0c8b5b023624549a28375000e148ca0184dd0672072c5b58fd5042e03a208dc0d10c16017402c8b5b1c1610241be825304ae0074033811d1f8e2c8457380ab1b964a4202cc01d00ce046c02c811d15ce300a08ec067061101664ea81bb015e1d1c48a80592ffa172c04f83368237046c057825700ce102400fc07b070a007a08dc0d1003a019c91e827a822b34a40fb40ad8ee617b420184092b321c92038c05d15d606c409987b9103210a4677839d19e1007e0d9805d00e209a402a85ab003e434c51080410806265c10695da803f01c402e85ab01c60154aae850d003e169c3628812803f5064038805d0b56022c07181b311920154aae850d01a203841348241002e1214079801f283206cc01e8345043a4f8c08a407184d2090400b8055090a181cbda825704a609cc0d980e100e25064b8180d1003a103c0cd88c9015a00f410e93e31dba062408aceb7177102b6079801f803e02b408d811d022901c620481b30e8e01c40a493cf041a0672038c4090366090400b90f5003a05940ce84a700b20f7c24f803f00e101660c6812e80ab01541368269015e016424f847101dd09b6033805580b2127c253847100aa0cfc139826d082e06d472c83f107e60fac6be85050d2d0cfe02a835500b218bc20f8055093e11c4253816d01de2474197986b1d49015602c84a71906127c2388055067e18bc31e841f304e3df419d82cf262d0cfe19f841680b301642448781064a0e1cb3680ee870f0084295857d1b664f646ea814907d60e4a02cc4890f02015402c83f322a24fecc0f8e9d0d66064c3c0945f00420c941aa82cf1f8e0e1a244c1b702ca122449f88d4891305940db8055093611c40ce830904d202bc05b8273080e12222b3c58302dd159601b8a788ac3066440c88ab11f513ce0d484f28abf017469d8ce92ca62bca2aed34513a9154e8d791c9079641421e8d05b23c60f448ee43c18c7a45fa0aec3c116de0efc31b937d0782155c1df8b6f0c6e104c1f583e102ba049ca3a855316fe1524842926d2516483c8c88ff71bce30d49b64557a8ea0f045b783bf011602ac0ae85e316fe2daa2a9cb6f0782498c0ae8b7f0a9102163cc855d0109153e47091948a8b073c11c8db10a6b0a7c14990fe8907585494542fb88ee28d213cd77d04f10b6e17682db166d0bbe17d82ef05ea120a1d1c3a317dd) (ReplayFast.packedGroup 6 0x12140058c1680031d0c0338001074a079c3a1800110f24124a3080072c1a00743f2806c80031d0c03383010002011c01f801306e60ab43a1806707fe017418483b7006e19cc4eb8cd3068e0c5a000c00b00261d0c000806706020ffc06680d30092190a000c0130e86019c1808047007e04741ee91692ffa1a8c9ef801f13fa009c15b800080934d944eb811f1161011e023801326521d0ca8083d707fe45a4291851f00ce0c0434a80491d2e01b465980ff08e602bc9c54049a6ca275c90397ea808f04743a14023803a1492000c0130e86019c18082ab00625d441eb83dd077e002c068805d0176099405a8bc3004601248df91ad238245641b180830c32070402385712b122a3c3ee87a51082000404e8297021a03d47a2847a809308e41418a0d0fa24b4477091ee804f00c4ba880130e86019c1eb83ff0016034402e80bb1f36413c85a8217004e052c024981f20ba15c41808bc30556562499387d12612175c4d7401f803e1d0a03ec00b2df101ae0058f568093426c95d92c302c6469a01cc00b01a20282018c03901a200c416a827a8073121401c801307fe019c005805d1786108cb998a9717aa06a4be6403980620b5400983dd01a2017401c882d016100e6018801307ba034401c902504264f7c8e6403981a2004c1ee8031042a08649ef8fc88063004c1ee83ff0016034402e80310d4601242d3806b00ce4f7c1839773056e0b0484f803880d7017400980310d4601242d383dd00164a440338fb70b1a157a024c06700621a8c005805d2eae44ec01cc05d002600c435185a707ba002c25392f4806300c4024801300ce01745e183ff00162a3c01c8bad2e7217ec5dd4039835204b4211403180ba01245e1803127be004c033803907ba0efc00580d1017640a47d08fc90aa2598c7f0806b0b1201f423c8a7b03d6360458a406b80260f74068902527be02ec1df8fa11f920f5c80890290aa2598c7f080832d1e019c02e80cd01a6063c7ec8571062e0904056809d02aa01ac0f540ad8f3e4c9c0f982ab0601012601893df0026019c01c83d707ba0efc068805d01760364bb98049204a3e847e49011010602b44418f791fd102b631284c280934f7c068801307ba036406980cd07fe5dccc0f806700720f5c1df80bb01d2008c05691cd236647248d491150106012404e815502ae033c035c03f09bd01262b78049001602ec3cf87a1269e4cf41bb8e751bce163c035845f0bf65e8c27c974519cd02b600983dd00624f7c06c80e900460344bb9803907ae0efc05d821725fe4b6c2a88083015a055404e879f2692063c67292270e72070c9f3829b04820c2c77c9256815b004c1ee80d9042e4f7c068977300ce0ffc005805d14f60c5c1278ce5015903a682a8217217d036601c80310026017472d83dd01a2036480e9021089a40a206cc03100fa0174009882d27be0f7406c91c9041247fa03ec55900ba004c2d191a30d8e20b4824801d00ce0f5c00580d11ed601f400288130b550366009801d0062468c1d886eb0b12019c1ee83ff001629ec06c80e901e207b46718495250103c65398ae3093a132c26a8ae081d3017467440d9801629ec009801d0b120f7402e8d811a6a30fc5a78f3f09aa34f2056c05d04d6308a018c01307ba034402e8031252220b405680b1a7be5e32056c01307ba00c494880d121120f5c93b8039077e02ec7fd80232c1a02b2018c0d100260f747fd908900464a3401c929507fe02ec2c4854300620e340a5926f050e110493f403181a2004c1ee80311ff500e600983dd01a200e47fd83a3252202c4018c217006102c600983dd00720e8c948803100260f7484480d11ff6008c1df80bb1efa0134946815707ae49dc041809d0f4a1f5c3ed95e10a8a113c03385648073004c7be83dd01a201749ef86d3007202c482a903d217e3e8410b888a81634f7c009805d0da600e47be80d1260a002cb23806707ae0f741ff83bf017602c4bb9981f019e03648128fc903d640448058547010615bc04e879f0f4224740c79349267a54747f0858f09f2070cb9f88d881b3004c1ff800b00ba04a4105801307ba0ffc005805d042e2bcc5768af115ba47242fd85012e71033e8d2914881634f7c02e86d30072002c37140398016004cb238f7d07ba034489f91c3216e4bc480e92f502ae085c00580132c8e0f7443c92f5077e42dc05d93df23865cec91083d725a6020c7be80d1260a02743d287d7019a034c3ed8039234102b6041928d252a01340ab809d0f4a1f5c509803080276154005840f0162004c03380ad0602585406c91690a4a0ad40748643019d03a608f89e6819f004c0339615015a03648b48525056a063416a800b00ba03c45e1837d244a03a42a480cf23864bdc1529419227d03c600980672c2a02b4068830105aa002c20780b106fa099415e82b701a6142c90d89fd007e059426f40e9979a543c5d740d9823a004a056c00b015a129a067cbc30baa3e544668bb6815b004c36d985528320194033818d0016103cbda84b91d5a11ba00fc06705aa002c90d401381a209ec005849f30aa0194242800b081e02c41be961506de0174009826121a618441cc84a71c6a389c9a2837508d644cc3ac8003000a147c29083bb003e152459083d5108e211440f88710a062a5c5d98bdd035252f200fc0d11f8e034c12782032702)) (q (ReplayFast.packedGroup 6 0xb54b2884850012019c00b80230612508c702904910b5008e0138013002a0b54b2883ff0012019c00580370256005400486c30646002433986750712111200ac013004e034400a40138016017469a83ff0012019c000800b004600c43b78743093e38d401c801305221bf44968369007a06cc06683450e4100f603d985d009900e600580230e86127c033803100120b7c03d985d009a0da401b938080632b5c20a402380ce0c241ff80270012019c0058023006e1dac16a82df14f60d4440c88030cc6308468d8af1191a2d3401885fb01f60aa4a6b813b04725502018c2df05aa32344ed8b4d01be34b446f839b0a6618ca011c0090ede0ffc03380170002002c02e83010a361a5401880390316060c08f88d5093e008c36f87410b5611e40a1403980121dbc014403180ce0c04004876f057a00a600b800907fe019c000885b0e4a06cc06683df01de25fa013c0670016339c013806715b9009e013806718ed009e00b8027001200e416f80cd063a06cc01e81ab00025ff437d8049092a5a9443787b913aa03cc077810b0265009e24a803900121dbc00b80670052216c3398675004e1a5419183890bf200dc196803d006206ac005970f09b62d143a885330c6628b2014c495004e00e4018806b0d2a00243b786a300ce005c00080d10176216c0bb807b0daa3a548a1911b228a0fb4b6f8faf0422152c01482f1006e0c8c871814b270217dc1cb912280d700243b78067002e216c33a81e31525012616f8e0b0ede1c2a01ec05d00ce33a201cc0270012019c02e80392e2a3414b30886f10ae00f467e804911d22d02024c06700ba06cc98d8149019a106c0ce95c5023e33e201ec06700ba00e4682966110de22acb8a8027006200f44778cf8807b0024005806700ba341467f803d019a06ccb8a8017023e01244cb83ff19e20c24038404980ce0ca4184892c807b019c02e8b4101ee3d1201cc06700165cdc0d596a510e2226c033805d00720ffc6758ce309220eca01cc1ab2d4a21b43e080310012019c01c806719c20c240354039863a5dd40b082ee804f00c40d5806700ba009c1828acd00720124035803d07fe338c2fd8491259101aeb5288711136005c00080d1017617649e48ffb24ce187c426930d07a2108405540499a0a09f465d403d87b633ca01cc0672d3d009e03380d1004e1214087402780ce0c040048067004e07dc18e8e9905b5009e0188067196a00243b78067002e00041f681b305be0ca406680ab06f20d145f182df0ede0ca41bc80e101de0e146599423024208bca86400991ce002200fc99117f10076005805d160d00565ce97328013019c19b800b001200745758015092a343a00ac067028e00740048014803b007c1ff80670016017400e8d351a3617ec6738d390bae5e8a00ec01d09b2009c0359650804f019c676401d919a019c02e88f9028e03cc000801707be034c066801d001611cc01e823527ea265c085802729222b72013cf572bbe012200fc0670016091a00ec05d03b2007400480670016340463c401d80ce002c02e83ff191a31dc6478821190d002600b80010012239c5b74009802e0004464806700120b54005840b00ce0c041df80170002002c7eb840f07d6386a004c0670602047400f802700ba0efc00580090d5e019c00b80d10d2a0c5c00e8039057a5dcc36c832f010611942d54083844a204a01cc0cd00ce279a013c0cd00ce0c0415c89e6803f5544000801700ba0efc00580090d5e0774a2f80d1003e40a422e8f8a803f000402e83bf001600243578017020655443c5811d00ce0c0415581dd28be1a8c013801f25fe0bac902402780ce0c0406682bd13cd007e00b801f08ba40f200fc3cf00ce002c02e8af119ce34e42798d34803b019c005805d17662a5c5ee854909e62f0a004c01d00ba0efc03382c9003e00241df80670016267c0d9811d002e000402e92f10d921b6c36e830111920e040a3831700aa24c4a2f87490f664dbc0844009803a007c1df8067023a005c000800b133e13e434988c9028e0024a2f82352f7a010421080e32c4a11e414681490a0e15a405c401f80ce0cda00ec2d506c9005e0c6803900ce005c00e862d17ae022c06680d300ba453c00f83ff00161b9424f802701da565200fc8c7002f00740c68039001601743b78017081e107400f87230dc9007e0c6805d043e389a00bc05d003e0eac00b401f8bca17ac1ff8039003a034c066818d00ce022c0058593090a127c01388ed003d0076066808b00ba00742aa859704be0c5a01cc18d007101c6000930d27ea02aa036c6ad1789011eb97861e8063019c605401f8156101200ac0f3019a019c00580ef021601c2000c001007e03342394013803a2482000d3df0002004c1ee83ff0016034402e80bb260a007c02380152a0205dc001849f08be00c40fa91bb00ce607c7d385aa80630054000800b094e540400283532b0a14ea00ac01f0062004c1ee801500c608d422d84fa80932c2cb998ae8802b004c0368261003e00c41ee83b71c16012439d86fb2b0a00542ff81668093004c1ee800100160122036c00100260f7400580671d9e0edc024d7fd094d011e02e831701a2004c1ee80310002007c230800b2c8e047436d80d3015e4c141ff80bb093e117c0b38287068a094c12b97552375009e2c0811f1c8a067200fc0670002) (q (ReplayFast.packedGroup 6 0x287452d8a6703521d841a888171126291404396c481330d2c184401d80120d2c31b8001003a1a8c3b38ae7013210440588407004202d4518863d1472021c27a9290816b00043b3840706961a8c57380b52bae60443b3834b0d462b9caeb8001087a025c75540b586961a8c57381ad07ca20643dc840102f2029c5768bbb00d2125c09b40b180022f04530828515e209fc0348853103205e43dc8137090a474a056d3c3169a346c6c383fd1a1d02661a5801d0d462b9c004800105020f9440e87b101322f045308af1169a4c846104099803a0d2c3518ae700020a041f2881d0f62101c200863d0132604452d809da786342204cc00100f218dc04c8ffb1fee0f4c7c94099903a1ec4000807903aa009c51887fd02ba0df417d4027804e2bb40348bba803b0264004834b000202745328a61080e296c00e80b4813b02640048001035a02740568bc11a6e2bc400c82f700d218f469c95491d421d840bc8180815b027420880990696100401080ad18da101c05c80b1016a2ee205cc40715d602d6203877d0c7a1b84c2a815c816310042c084070efa18dc30a80690c7a3fbc7c986e11ff215bcc2a84811fda00bc27640ad86962b9c056409d835a00241a580b115ce34dc20384010f260272058c099001202c431e8c8d0eee1b8400080790c6e101c2009855016a2dbc24081971192075410c8399012a03745dd40b5869645f420640b18696091415d40af95da232c55240ad80022f145328d3f283e1a1c68f409986961a54573869f09461a5434f811480130264b288485001213fc00080af015a190a057c0992b6e594204cc34b05aa2b9c31e8695015d002627f834b01322b9c00440998d2a026416a863d015f22d4750409980021db404c84d91199026604c8a66815b006431e86931c0a3a8431782d50d36233437d84db098a2d2a04ecb511a26009c68f4099978e06b41a58af711c601a4429835110fe05e440c8d210f7210047ab81368113069c56e408794b628e42ed8a668107122ca0e406b95e601ac0448083191e021c67482ed12360e3c1de8d26810f2bcc64780fb184601ac044877901060264192809d009a32cc1c280ab2bb2021cac28379093626a435c40998106323c04c838e81170e8c1a74089813a34d40418af301120e3c1958325191e022c69e4089813a022469a409d991e026657982f11785022e21a8cd680d701ac045808315ce0e3a035cd3b00d6323c1798bc280d7022c5a78d3b00d634f404c8d3512e621b43e08327191e19dc66b409980d634f40458b4f0152308c68884e501321452035c08b013a01ac579409d9a76022c5a78d3509264fcc647408b9a762bcc17e8af32d5e020c0fb84a7036e128c0458d3d1a7602746748781064a308c6478cd7054e3314055803b270102760db866b15e6020c0cc81a90cca158440a88170e5e33149d28893130a047cb4b84e3099e07a46888d2f02920fec0ce8d1d1da6095462c408b863a008421d408385aa020c69a8355011333a4980881d10e61db438a8af281074d0c3bc835519d2020c5798c8f1236349c24d95ce81072d3c9a1835519d2063416a8011191e0cdc19680df1a5e17b40a894a9006e0e6c04788de80fb000420c407183462f942a083cb1d5d01ae69d8b4f1846067c3ad866b01f223ac688840907f6298c68e80a709321f0c27040678c6e0fec35d404fad2e0b9a023c1ad008d01260fb8f5b091900f6875903b046e452201dc311011100e62a4823516d500c6089906b08a6018a014c5632b1d009e04a953e80470634b15829d003f18dc236401d94ae28c417b8a1c802f081c7ed4015ad2e10c4a0a401397da0f9a005c03b009d0026b7c96508003019c00988e7003a0004184840d0026239c00e800b002a017401380670362000410788151016456c18480090652336c055821b27ea5344c22401591ce002c0138013003a12cc000c01311ce0074575802700021254b28400180121dbc00988e7003a2bac00a802700ce005c000800b00ba325c6a58c2d2a9620544058e0b2ffa216c19486eb0df606cc66d816b1a8e033462f957929a2332410d80490156097c4ea82bd01dd007603380170002008c005801d005261740188001002e002400980d3019a019c3b7832900e20c0434a801f033a05140a487c71191007e005801d003e00a487e985c8053002c00080170012004c00f80d3019a00a4033804d0d7a371c18083090f461dbc34a80392ece067201cc4b7230d00c6005802900ce1012014c01f002a000422a401f802e0054004807b019a03bc033800100ba382c5b788c906524fd41a48300803b0d940134015804e00c400e8365003a00c4004801505be01ec0098067002e0004005985d007a00dc361832d0646371c0148c6e803b00c4033800b0012005416f8a7b004e00e41b4801f003a1a542ec855b064500e6018802709ae50b2018c009002a0b7c009802700ce002c5758b45006238fc24a94488063004c004801505be2d1401380670016103426380370d86325c06f8d470e320cb419182d300535ef4516401593620052011c30916dd005603e811d001610ea009c0270012019c00583ff0026005416a9651004600a416f8037025500a600480230652000400b8013004e005416a83df27ea5944242806700ba0c2470594231c0a41242d5935d0051008e0098027002a) (ReplayFast.packedGroup 6 0x8c2e685890b3e02a4010806b008e017405788cf010d011e30f889f0f62011c5938c7b17e2068411940238262007c0118021031a01ec14e40238262007c0c6829d0c6e01441ec802300f603cc1de80df026903ce0c6812d053a049c03d80f309460c949c083e30e2103ce31b818d0b9a2b9c05580f2826b06341e24133a12a117486041318c6e02ea097c637062d04b60c6817e825718dc03e412989925292041c083178d03c60788c24800318dc30880b7000201f2091c65324310056b4b8015094504860dc901e823b2f1c0348098822b458c11b904280cf41dc81c829920a100060008066821f000425f410d800207ea008c011078d042e0008382821300040b6410780020a8200dc0110035041600082dc81ff000464140f98002166207bc011020d03d600086a881e7000445c40f180021962077c00129cd03b600888a681d3004483240e78002293206fc01103110186008806081bb00043fe40d9800228ba06ac0010bd1034e000981081a3000448440cf80024dc2066c0110d31031e0008eaa8187000491440bb8002105a05cc001148102d60008a50815f000452140ad8002291204ec0011455026e0008a3e81330004533408b800228c2044c0011439021e0008a4880f3000452740718002299202fc001148d01760008a2280a3000420940498002292a01bcbc709ce2c5a00bcfc7074600dc7fe80171f9500debbf82788063022c47f401d9bee0f4c84940199b6214d42a74013800209ca005c00b2aa2098c00583a306aa00943b8863700ba0c9c01b871900262434256801d26e208a40188049153e45e400c403186aa0094250401d84c6002c01b835500260c9c2568719121a0094250827a802718dc00583a300a21d341aa832b04c60d5c193801d0dde282413d960900f61fe401883e70b0e004a00ec63706aa0cac13183270ee25c84115801c80a31dc4005871902b1002e31e800a804f21dc27d8968803314648358fff08ea3392005c2630016006488b8025004e12843b881cd0619009e131911706560d5c00583270ee212b44ff830c8033098c00c8637064e1dc402e91170656433401280d522124dc41148051053a009a028c62f0b75009e3728abf10f641ac537400b8c6e0c9c02e83570656009c86688390015009e1319117004a1dc4713401d85ce3d6c1f3400ba2124dc40a9800a8033098c873807a8013006429880010012006420380790802338c5d68a5715ba01a40538089018e1eac3e08ce1003a33b46058637012e176c7d0401d95ba008459d809509ca5b0200cc01905aa002400091d3090a017c5d68a5719ce00746058add063a01a4676875f2b660144013405f8002006416a91d3090a01e431b861500be18f418e809b04c6026403b80d503ea3aac0fd405f803201c40418a8700e2000400c82d523a612140438b4d144e07543af80512b66017c5a2408780e2020c00c8001010e28741788a44810f01c4041801902ea2bc41788c8c810700045188b17178205d45b5407180320b540388bc713621a5431e891904c612b479840718002006403c8071143a29d4552809305aa18f413180d508ed01c600c82f100020b548e989b1192618f44a786010ddd006603880090002021c5d68a5719ce302c0448add00d2020c675801919da1d7c0288ce107fa338c24a95b2810f021c038800106aa026e22380e6810f01c4000801905fe026c22382631d56252c0fd407180e20074000809b1472021c58f409b85fe02ac04cc6950131021e00e807105fe1a5400080871d5602ac04cc2630c5e145a043c01d00e20bfc00091d3090a01e434a8f9304c618bc31e87fd012607ec1fe8f31044e110a038c07100022bc45e08a6100d22d340d080ad0f5a1ee4610800114c22bc40348b4d30ba1f240b98c6080e301c45a88001144e06bc0ea8a75010705ecb304071800201c450e88e914c901c6b7c80710126069400e8083010e2bd475a88710f5e541c1318ab2810f01a45e2966110e21ebca8382631705020e04981a503a6041457a4071800228e481b8aa5184a3aac3b28122803b000400483671676295c5d68add00d200746c393c3004f33841fe8ce2803b002456e8b3b19ce000452b8bad0f5a1ee463b8495086d0026000834b0012007416a80830502009c5e08a6115e201a43c980ac804f01c42008407069600040418281003a0b54043834d103a1ec404c8027302102666c3809c810f0d2c000828103aa0d745a34071880e0d2c0008083050200745138a5b00e20c2450e82d506961a54522834d103a1f1431782b50dd21bec52a8a5f09a64382038c40714b62874513877d14ce2274274881d00e21f1452f80870d2a29148708a550c5e22da043ca2714ce2874b748a648107007416a8009069600040418bc114c22bc403480871a1e0ff468d80a710fe552404d80191a71021e0048083178200045308af100d20a1400e82d506960c2400c8d39115a20743d880c3012e3082041c01d0132007416a84070802008404380830002604468486871a29020e010840101062bdc3b080ae810706b40108401016a1cac3b08bc71a42324c03480a701f64f0c3d687a90f722124098813501060fa408584851a560dfcbf640b5835a00842008407069600041a888190f7202c407d82210a221f22058c001097e21fc64340878042101c00e82d50002)))) (q (q (ReplayFast.packedGroup 6 0x23c02d8263010318f421087bd00cf0024180405b811e098c2a480e308025e4a026cf8d07963efa017c01d1bee0f2493b402d9f4604e411c8fca805751d400b401f82022f1200bc01f1fda005c4e58ffa802f007c7f6801727be3eea00bc067005e0ba402d801f1fda00bc2b18f930b9a073c1908fdd0b62020400b82412aaa22943f18841085e007c7f6945b106a0f5c7fb8ff31b2a3fc200bcfdd005e007c7f680171efa013200bc02f05d23fe42e681cf0642007c7f68f93002e3fc41eb802d1c4a1f5c3ea87a5271e027c7fb4017805e0ba47fc85cd039e0c840338663002e59e47f7856f03d23e4c0168e250056088a016c01f1fda158c088402b879616c40168e25114a10ac3e794af03be1f5c05286f30c321e94393802b28b21fca017cf930b9a073c1908ffd005e013443487d5271e028c7ee8d9b1fed028e033805b039e00bc1638ffd1f2600b42e68321003e3fb43cb8ff715b258b47f8402f803e3fb401f8ffd1f2617340e7832100ce15340df960d005e3fe440d8e250fa21d3c02d8fe31fba19142d888a5048259e4b0e8fee813f16c400f8fed07a6076c0158ffd28b60132033cf9300ce027c7f881631fed027e00f8fed07ae4ccc7fe801f1fda036c7fb845b0099019e00f8fed007e01340338ffd08b63fda033c01f1fda3e4c7fb81631fe20f5cc2a405b831e206a015c15700565422017c74f01e5007e00f805b1ff9007e017801f1ff500be033945f06de3fdc7dd802f08ae3e4c7dd80170955019e1b7804d1fda11647fb405b88ae3fda017c5cd17be3e4c02d81e91fda00bc2a58371104620ac9a487a7013e08e4aac85950146029439381a11b31016e2e68bdf1f263fb402d8fbb00ce027e0c78fdc80cf00bc2a580d703be055407e83c280b73fb401791d11fba08dc124400d801a002403e400d804a00347358316801b0034a3a81bd24865a5c13d84a3004a0c5c0068695282a027c3088050801b00943c0800d00b60c4c7538257062d016e0de8025001a0b0c0ce8255062d00360c78025001a016c033837d30aa20b44e580dc80b7009418b81f901ee063c006832b008e016c057837d30aa037623e813101f102be00680f7004a0c5c0fc805b0656011c0bf84a30f020cac012831704ae09540de80af05125544a0281e10a4e085459080191715016ea3a8025062e095c12a81bd0f0220b42d383a300b6040c0858b8b05123eaa033c025062e095c12a80f7037a1e0400680dd00ce0e8c1448b7c80cf0374012831704ae063c006811f00ce51d4093c2fb1715047e07b836b2aa211fa033c29d029a049c00c8067079a031460c410b8746040c14e40f7837a1e04048d381023e1a7c04883150cbe24b418f84ac81234e0408f869f05220974100831303890036006869f023e4e04b4b80e502161e040de80f704ba024418984ac8217003408f869f01ee042a006c00d004a104424f827a803751d402c80c71949003603e945f02da1a540b58317001a50640de878100f60e14028832b00aa0c940b288130636184405b80471442434c0ce8993000e1f9401c83a300360f145c54039a8ea00e406984c3183100e60cb8161007105b6251816b9c1e01f20b3c4a702fd0586240821902b905668068f9b079640720a9c6790d120e541e492da82a361940ce414b8c7a0cdc0a3c1370dc90166013823508ae044a00dd4750af6223c9ae801b00b10516257833a828713bc715413b826e1dbc28d409397e612140848001026e1dbc0568b29191a024c39286fb1915037e0b382e3228a4b9c22492fc8127024c06f4137a8ea04dc13d8355027504de37781370cea19cc1c48316827f213c1ba413b802604de09b86730cea0b84125947523ae1a6c13d41378ce619d417086ee825708540954127826e049a07bc73b01ed04660c18118827351d481441378c6e1e6209ac63712f504c62d3852e81f351d407c412f8eee05c206bc23701ad04ae2a1859081ef1d1c16740f391ae0722066c0cd0599006e365801a81ab18fc0ac400181e604ac011804701aa1dd407b863700020c5a07bc38b07e203da06ac12b01aa011a093c12d0c6e14ec6bd40f3893e04b206fc13f0996380a068c4cb293102be4e78012810b0d146d64047825a18dc0428de500460fec0c68023297604bc2128637031a011c096859f004604bc0008ea90722004a04fc35906f502461ac804a808f008c6f283fb094e04b2011c0231e0618dc02380ba8097095c1624047825a18dc29680230c6e012c023805101520cd418a8090808f0a3c07280468123008c31b805107b2012c054914f2d1a1304b9383dd01e5012e31b80230096196c8a78091013d012e31b8051025a1434025871b0bd61794892898f013f52eca3a8637031a17347e380d08097008c31b805107b204b4286818d065e0cdca5480472e4e039434090f10096128a023c12d0a1e18dc010914f1f1d008ea5d81310c6e008c6bd812d0a1a0eba011c023031a049c02380ab17e5011e09880af031a011c4e58023013e0d3c9c082e6813f18dc02880a9229e06341ec812d013e11fc06f409f885a501ca54809f0669037e31b805107b204b429c80df01e701ec4ea40df80a202a4242832506da363c10a8318815f011c0988023031a037c23e8bf3196a02ba06fc12d031a128c9c08c6717e602be0c683b4808f04b4098863700a2) (q (ReplayFast.packedGroup 6 0x3b445b811726d1010e03b93310152156413740158d2a387caa88015029e576c05482311ae6121c71e83d7008502a60c9816f05a10056213816f002900b6010947506aa47e401695510179013e09281e0805b06f41aa87810062383c0108047009e02a401691f928ea2f5c37089210d1e5aa41f78345055e2754087837d053902a601681772c2a01dc60189d505ca1e541f788c8809f47e4707947506aa00c40548177009e01dc9ef9461053a001c0879403055d02a68fc83550f0200c40549551019f0084a3a8355017b011c0928017021e006405d80c681532f5c370868f2d520f5c027c12518050086010804f031a1c8c06780d3064e02a405e8135030a51d4a5d800d05160a74083812681a703bc02740cf825a013e03780d9109e013cb0a808115ce00341734081826e45ca027c0bd0ee6013c09b88ff019d013e06c8081009e6034573408181ae020409b871901a602a463380d980420aea069c7730d3a000ca80898d026e0b9c00b815d01a5020606b877300421c942f686f90dfa1bdc00581bd0152096c4ff81d70516311c0168d7d0a3e3afc27e83bb027e4d1c390808105b1035e00580a9001903567de8fc1087e3f12067c7250cba2752065c67b2d8e4bf2061d4050a4e08540f040c19eb60a7c03140bf805e02d46569253194502ee04c85d700d5026657b809919260bc45e34099978e02ec676809900d6324c07d826681770d5408e802a816706a41a888190f7224dcaeb4005800a2cc2035c00500d502be0028bc2814b001486240a3800a0412050c00503b1027e00281fc811f001429f408d800a0e7a040c005026101f6002913880f300149014077800a1d02037c0050185019e002861280cb001405d405b800a2cca029c00518e501460028ca0809b001403c4041800a2b1a017c005195d00b60028050804b001464c401d800a329a009c005062d002e0028012801301f4002c09f000a00740b34005800a0d5431e800504c651d43bb800927be0cecaa881cc801300b4002800b003a020ca3a800504c60094005801d0c6e00bc0fa8009126500be13d8485018e0432016c777000a098c012947504f6002c00e8325036a061c223849e804b51d400286151f8e01dc00e94751f8e00140058082800b00940029475021200b431e862f0eee18dc020802f00ce07d2020c18f24d602047e3402fa8ea019c0464025a8ea18f431793df2aa24cb40018067005d00163178005004a311c19b832d0d2a1ba2012c04d00b618f401280050c5e093c0208485005a007431b812f00a607d460b405b808218bc36489fa804b001431e8777004a019c0e64025800a01043bb81370daa00242da81fe800b0104016863d0c5e00740048025000a51d47e386971f8e0b54242921b00f6359c7c8402580821ddc31b93b927be0cec36a885b1e650016020802d0c5e18f40128777000a18dc36a853b0d823f1c36680cf236214ec09b8330809b04dc19b4041813e052a017c12f067500b6a3a801d00ce2e740048f70804b0ff4002401d880e0016002835500ce00160029475003a05140128041081d0096a3a801d004a45f40698016803b00140168637005e0074946402d800a18dc01688c8808300246b5402d805a0014b0a8041009a086402d85490c6e4b3c85983cb25e10136b0a80050c6e054a020d615000a18dc0a9837d005a001431b82190a92154c01682190a9218dcc2a837d21be51d4a0c930500ca185406587db0fa64cf40208c5125890106032985528ea0df4a0c9305005a086431b90df0a92032c02080050c2a08e41e5864f25790106020856f213901063ed87d3267a367a016d475000a18dc30a87172c2a403c1be804d12de151c2a4804130aa506416393050fb61f443eb87d526a61e949c7806f025600b47d181390952404a037c0050c6e51d438b80652c2a0482020c0050c6e51d438b961506fa01344b7900f0082016e35884a51789013631b804d1f91010631b8158800b18f404f9475173a027ca3a8041011e016c0028c18808300145b5837d013e51d4247806f06fa027ca3a8fc708021814002863f01423d9413189d300810286c2a82d7094d027e1aa8066811f00145b5406f881e00140378411004a023679480c7002d01be071806f06aa445c30393410b8a035439e8081956a0c22037c44b00de1dfc1ad8263057e04643c6808d02a101be22580e304d20c241808777011d016e31b8161032d0106205827a800b51d402d80410c6e001413482410c7a339404f86a3010202ac30a84c303ea144c4428889264e1e6cafc811b0b9227bc0378063283200d408980c11639027e040805b00822b9c055408f816626a483486fb065d020602d8066800b016c02081e3265a148400283b907de002462380f480b7098c88b863d0016010431b802500b651d413d81f5090a2f1c0418bb917822e9c1928ba880b7098c9ef9475001a0792020c08f04c6016c07193f500821c0c20097bd0c7e18f421080d50102027c184869b233a0c0204fc6c9094d0206a3a80bf028a3f1c7c4405b80b6038ca3a93f500821c0c20097bd011e0b5413d826301021ddc2f389a9084202fc0a28fc7012e0362040d47505aa028202dc0e3011e589402d947505aa020412083e10c7a10843de8549213a23c482f408185aa51d4127814480b7023c131805b28ea02045dc405ba8ea) (ReplayFast.packedGroup 6 0x1084012802d07ae0efc2e4811319ca130cab9882b0f3a00d416a81f513de005c17a8d6e804b108400683d907ae0e8c02c401b86aa0d64016800700620394138400d80160d54006955100360e8c0128421005a51d40fa867b004208d42a48bcd063a3f3a00dc02f001600340128421005a08d40028137000e006c178815a805f5544006c02f00de002c0068c46805f002c210802f004a0d641ab801304ae09540708031805a0b5400382c504e100be2108025005a009c03182a3000d00b628c800a804b00040108de48037006c575401d84aa004a00dc06b0112006c00e802f006200945398ae3005a00845744025803600bc044801d2d720094000985d00f640f2016c75d09d20fdc44f88c32941009600d8025006200dc00e80890042001453f8e6f005a0fdc46196c72b6900de5568aa3000a2aba012c02f004900c61a5800a805f006c2ea85d9155a008455840258d46022400e96b9003600940008a970b1a2fbc85f4025804202641df80211bca022400e96b909c642ea00ec00b006200942ec8089012e00740178021153a381c45087ef2fe2001a017c01b005e007601880250bb20efc3838de50d461c1c00e4031804a006c005803100722f143ae85d90112025c01b40398036009400580310eba17640448097000a2a5c01bc00703a208fc3f588c12d8900c60168005005f0cac585402d961a0084584402580362ab40128aaf000a002a012c01b155a008455886a3150616340038a9f0871006e27f83bf0011001e003801b18ee001401296c70042011c33d8bef00f2028497f4025800e008404c401d89c6032a00dcb8b00d600740568007004206b400d807905f202946c0401b815a001c01090cf021e07c401680950036009459a401b800e06dc1a590cf0036043c05687790ed62aec0f780b309163222016c01d190900960568eb116510076867801d00d602b43b580b0803b0fec003401b821e00aa003cbf3191a001c0aa806b0976006c05a833529322cac2658ca9295652a4651839909e1006e003815500160d640008327003a009400d802f00be0ea401694b10a36388429e83a6805f002c193801b017201ac0038155191a039c275401b804a323403580010276324437d800b06b21c94331801b090a01e4bfd4025803a002c1938c8d00d61da4003801506b20d5c1aa80b9009204f437a8ed7096221ac1cc880b29ee534404d821b21a624f46be80911d510076005806b000e0d54646801d004a17ec00a8049013a132c9c285890b1a32440498146804b021c0688c9c803b0074043800100160d64646800700d600b4648809d0b1a60b200ecc8d000e01ac00ac4db2931001e0058357191a001c00a804d00b60cac192802f00a61bc42668025002602dc00e81490752532c0ce80eb21a500760098015009a3234005835500b60cac017832500a6001c00e84c90282006c242815f10d6202c42e95d529a252cc13a821b073224f46be8ed121a5006e005835502fd005600a800b16520cac04c4015991a55c400a8c8d0bae002c02e832501721bc470b4015991a06bc056400780163234003804d010e01742fd832b064a02d405c86f109b201ca003c007002a2cb4646805b035e002c1ac8001003600b459a83350bae11a4a54402d826e146a00dc05b191a324455f8fcd16210056646800b0656005400d95711945006e00a840f191a0524005832b06ae00040b4801b073206442eb8098803712f441a83de802b002c192832b191a014c028802f09b21d7c05386f1035e14249bb94c7046e09dc0208069015d001e64681af0016001c00a832b0036014c028801d005e1bc40a080a70ebe574426495b110d64ddc11b95908037323400d8ca30252327200dc5fb005a227c00d8e73195100b66468769035e21ccb8885088037029c2fd8c8d0ed206bc408889f1ce64ed43118999133631d42e985d1067a050437a94d124e60ccc11b86490ada02fc0a180450a3a1a9c23182b10d190056646800b035e001c1aa8001066a016c59687690bf62c4400a889f0c4643ec2c480811921005605387b12a8a29c2003c325064e016c5978f0f16690016707947506aa1e0401886a30042011c002838500f6517c02a8325000e1b041d18f7d2a6e37ac4098039077e005c00a8bf2802f00d44f781f519ca11440894015818e005c06a82931fce08545b540078f020d54002807b064a517c1c28cb30042011c7078031002a1a5418d89cf2c1a204c00380772806006a00ac01300f60154a2f8cb30042011ca3a848500621ae4aba825104b209543fa801b2c1a00fc5eb8fc700c20c6451982710155001601080471c1e51d41aa878100620054002802d00ee10b403a89d4805b24843f682af13aa4f7c06f80c6800b001400a83550f0200c401097cf005a14dc326804e805b0d540de9551000a0084a3a802d07ea27ac05e402d837a0014aa880211c3e0654033825913d6033a002c015037a0d543c0803100421a5400683fb005a198c1d181951c3e5544be780a90462010c2918563018602bc00285f90e8e24346b98325013200dc1878b6a800b1a5402389a906f61c1419280a3000a0062021ce1f032a449404680cd04ae14da016c695139e0f04021851f1d7e0eb4268831501d900567079475037a0d543c08031004200b434a800d002a273c1e080430a3e3afc2ba86410596))) (q (ReplayFast.packedGroup 5 0x1403587630d4602643368303013e003c5dd93b51132479c44b400f8116000c49e83fb04362ee404b85490479003600286a31361002600c8fc6800b003c006800b000a01bc01080bb17de00245e2400f801a01bc0058005004202ec000800327722fbc00f400d8022003ca3a81090016003404c80bb00d6006c04595711781003e00880030016004c00e8019001600741aa813706ae03fc009800300f6003c01d8016803b51d404180bb0016006c006c06f0206003200dc00100060d54bc64017927a0192008c01717de0044037800c802334dc008800b00e206bc035876928c6545c62d800300330194734893c802f005c0088d3700162fbc1aa807100d6000c19580f1178a457432540179a6e01c403595710131004669b84d7098a136c6898d3116a21beca7a8064801b4ee405d800901764ee40e7806b0006004c13d8485011600345e095c9035e21b494087e7177624f410d823a801b002c04c80bb00020014aa88bc5000a001c4d8964a80130004001978f16ed000600680008007000c0108019031e002401694750022005c001800b000a2fbc01240199bca0fec011401780120b540c68013049e00b2008c009000600440c7802700160084002867a8023000c006c021008d0026a5d8003001606f43c0945f00264744aa8806f002e00246ff807f00660a540034009a7be000c0058005011e5544a2f91d1001200f422e802e80134f7c00680031192002c00283df00f9000e00580070006063c000835506b20d5c0048c47005a018c14a82a30032009c407825513d50026004835706b20d5400895510206004c4e780171db100461ab8355000e000c0c78001005a018c14a82a30032009c32b82c32d1a00740ce400986ae0d540038003031e0024000800d003600b403182950546009c00883a30032195cb4686510406362401483de8033030408a80188023147c294857b0afe160c00883a080374ee413d400380160d5c1ac8355031e0034001801b00621d3c07482030a3e263c091944e80630004004800d0069006e0058357000200240068355031e006c0188035807e0f7a018c74f0b5e159c06440038006015c064401b80160d5c623801b1cee080c00180c88037002c0c780010afe13dc00d402583ea01b4672400f853a001a006c00d06c2003a00bc2550f6a012a007c00d277201bc13d800b06b2517caa8801304ae4f7c00b8171001e009200bc00d277201bc13d8017094d00be4728132802f00340f1800d265a002c3c081bd0a3e000c10180050026095412b8e0f0b920214251400d801a0f6400b40258b16275200bc017001a10841eb80c4802f3dfc003800d07b2) (q (ReplayFast.packedGroup 2 0x51d4004400d8016000405d80211782022c035832b002a2c5a000c00b00020d54242817e80030014351800b17de01ac000800d001e1634126400f801a002c002806b0ec60004001808b001e00843ba8065178224f4ae481af043621bc43597351156202c39a86b70cc6146c1938bbf29a22ea2007c00d000e) (ReplayFast.packedGroup 1 0x40058355000e2dac0638a850055000600980050d46002c5f78003000202ec010800d00de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36561 : (runProg 6 (evenMask 217) (s36561,get4 s36561 0) p36561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h42 h70 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36561 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z6842,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4642,Z7395,(R Z966 u84 84)⟩,⟨(R u104 Z2064 104),(R Z5343 u86 86),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2834 127),Z6112,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R Z6976 u70 70),(R u1 Z200 1)⟩,⟨Z1251,(R Z4920 u76 76),Z7677,Z1251⟩,⟨Z2240,(R Z5540 u90 90),Z2240,Z2240⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6280 u110 110),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4088 u76 76),Z7106,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5032 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2467,Z5748,Z2467,Z2467⟩,⟨(R u127 Z3164 127),Z6559,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4348,Z7224,(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z5210 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z5970,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3300 127),Z6707,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z6879 u110 110),Z35⟩,⟨Z1046,(R Z4751 u84 84),Z7481,Z1046⟩,⟨Z2099,(R (R (R Z5378 u36 36) u86 86) u100 100),Z2099,Z2099⟩,⟨(R (R Z2883 u24 24) u40 40),Z6158,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z272,Z3832,(R Z7010 u70 70),Z272⟩,⟨Z1303,(R (R Z4939 u76 76) u86 86),Z7754,Z1303⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5563 u90 90),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3068,Z6338,Z3068,Z3068⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4152 u36 36) u100 100),Z7136,(R Z562 u76 76)⟩,⟨Z1493,(R Z5079 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3218 94),Z6596,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4424,Z7254,(R u15 Z760 15)⟩,⟨Z1892,(R Z5238 u84 84),Z1892,Z1892⟩,⟨(R Z2695 u84 84),Z6023,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3373,(R Z6729 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R Z6901 u70 70),(R u65 Z71 65)⟩,⟨Z1129,(R Z4814 u90 90),Z7604,Z1129⟩,⟨(R u42 Z2142 42),(R Z5408 u86 86),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2912,Z6194,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z3877,(R Z7035 u70 70),(R Z374 u24 24)⟩,⟨Z1377,(R (R Z4973 u76 76) u90 90),Z7785,Z1377⟩,⟨(R Z2345 u110 110),(R (R Z5611 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3100,Z6442,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z634 15),(R Z4220 u84 84),Z7166,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5145,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z5792,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),Z6656,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4492,Z7284,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R Z6054 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z6758,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z6929 u70 70),Z139⟩,⟨(R u88 Z1216 88),(R (R Z4864 u36 36) u100 100),Z7647,(R u88 Z1216 88)⟩,⟨Z2191,Z5486,Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z6222,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u36 36) u100 100),Z7062,(R u65 Z434 65)⟩,⟨Z1400,(R Z5007 u76 76),(R Z7833 u110 110),Z1400⟩,⟨Z2364,(R (R Z5708 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3119,Z6492,Z3119,Z3119⟩⟩,⟨⟨(R Z696 u30 30),(R Z4270 u86 86),Z7187,(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5193 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z5864,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3268 63),Z6684,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4578 u36 36) u100 100),Z7340,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1977,(R (R Z5313 u86 86) u90 90),Z1977,Z1977⟩,⟨Z2778,(R Z6084 u70 70),Z2778,Z2778⟩,⟨Z3517,Z6791,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R Z6852 u110 110),(R u65 Z22 65)⟩,⟨Z973,Z4680,Z7422,Z973⟩,⟨(R u104 Z2071 104),(R Z5354 u86 86),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z2846 127),Z6131,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z6980 u70 70),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),(R (R Z4924 u76 76) u84 84),Z7681,(R Z1282 u90 90)⟩,⟨(R u42 Z2245 42),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3030 63),Z6290,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4104 u76 76),Z7112,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5052 u76 76),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2478 u40 40),(R (R Z5753 u36 36) u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3194,Z6564,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),(R Z4378 u90 90),Z7229,(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5224 u84 84) u90 90),Z1791,Z1791⟩,⟨Z2647,Z5990,Z2647,Z2647⟩,⟨Z3320,Z6712,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z6883,(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R (R Z4768 u84 84) u86 86),Z7487,(R Z1070 u86 86)⟩,⟨Z2125,(R Z5384 u86 86),Z2125,Z2125⟩,⟨(R u88 Z2889 88),Z6163,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3859,(R Z7014 u70 70),(R u15 Z320 15)⟩,⟨(R Z1314 u30 30),(R (R Z4946 u76 76) u86 86),(R Z7759 u110 110),(R Z1314 u30 30)⟩,⟨Z2295,(R Z5580 u90 90),Z2295,Z2295⟩,⟨Z3080,Z6402,Z3080,Z3080⟩⟩,⟨⟨Z580,Z4174,Z7146,Z580⟩,⟨(R u94 Z1536 94),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4438,Z7263,(R u15 Z764 15)⟩,⟨Z1899,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1899,Z1899⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6031 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3392,Z6736,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z6908 u70 70),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R Z4818 u90 90),Z7620,(R Z1151 u24 24)⟩,⟨(R u42 Z2146 42),(R Z5414 u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u49 Z2927 49),Z6199,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,Z7040,(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R (R Z4977 u76 76) u90 90),Z7795,Z1387⟩,⟨Z2351,Z5621,Z2351,Z2351⟩,⟨Z3107,Z6447,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z648 79),(R Z4238 u84 84),Z7170,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5151 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z5810,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z6664,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4514 u36 36) u100 100),(R Z7288 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z5279 u84 84),Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R Z6063 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3460,Z6762,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R Z6937 u70 70),Z158⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4879,Z7651,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2217,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2217,Z2217⟩,⟨Z2972,Z6228,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z446 65),Z4020,Z7070,(R u65 Z446 65)⟩,⟨Z1404,(R Z5011 u76 76),(R Z7839 u110 110),Z1404⟩,⟨Z2368,(R (R Z5714 u36 36) u100 100),Z2368,Z2368⟩,⟨Z3123,Z6538,Z3123,Z3123⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4282 u86 86),Z7193,(R (R Z719 u70 70) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5197 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2593,Z5871,Z2593,Z2593⟩,⟨(R u63 Z3272 63),(R Z6691 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R (R Z4588 u36 36) u100 100),Z7359,Z917⟩,⟨(R Z2002 u40 40),(R Z5323 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2793,(R Z6091 u70 70),Z2793,Z2793⟩,⟨Z3530,Z6816,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z6861,(R u65 Z26 65)⟩,⟨Z980,Z4710,Z7431,Z980⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5368 u86 86),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u127 Z2852 127),Z6139,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3817,(R Z6996 u70 70),(R Z244 u70 70)⟩,⟨Z1287,(R (R Z4928 u76 76) u84 84),Z7685,Z1287⟩,⟨Z2252,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2252,Z2252⟩,⟨(R u127 Z3049 127),Z6310,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4120 u76 76),Z7116,(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R (R Z5059 u84 84) u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2503 u110 110),(R (R Z5758 u36 36) u100 100),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R Z3201 u30 30),Z6570,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4392 u90 90),(R Z7234 u110 110),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R (R Z5229 u84 84) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z5998,Z2669,Z2669⟩,⟨Z3326,(R Z6716 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R Z6891 u70 70),(R u1 Z43 1)⟩,⟨Z1075,(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z7574 u110 110),Z1075⟩,⟨(R Z2133 u106 106),(R Z5388 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2897 104),Z6170,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R Z7026 u70 70),(R u79 Z335 79)⟩,⟨Z1357,(R (R Z4951 u76 76) u86 86),(R Z7764 u110 110),Z1357⟩,⟨Z2319,(R (R Z5588 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3091,Z6418,Z3091,Z3091⟩⟩,⟨⟨Z586,(R Z4196 u84 84),Z7158,Z586⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5111 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2534 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R Z6616 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4456,Z7269,(R u15 Z768 15)⟩,⟨Z1906,(R Z5260 u84 84),Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R Z6036 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,Z6746,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R (R Z6913 u70 70) u110 110),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z4825 u90 90),Z7626,(R u88 Z1158 88)⟩,⟨(R u42 Z2150 42),(R (R Z5444 u36 36) u100 100),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2940 113),Z6211,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z3911 u86 86),Z7047,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1392,(R Z4985 u76 76),Z7809,Z1392⟩,⟨(R u42 Z2355 42),(R (R Z5663 u36 36) u100 100),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3111,Z6474,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z660 79),(R Z4250 u84 84),Z7175,(R u79 Z660 79)⟩,⟨(R Z1629 u30 30),(R (R Z5155 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2550 49),Z5823,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3259 127),Z6672,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z875,(R (R Z4554 u36 36) u100 100),Z7292,Z875⟩,⟨Z1943,(R Z5283 u84 84),Z1943,Z1943⟩,⟨Z2757,(R Z6070 u70 70),Z2757,Z2757⟩,⟨Z3488,Z6767,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3761,(R Z6945 u70 70),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4907 u76 76) u90 90),Z7659,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2224,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2224,Z2224⟩,⟨(R u42 Z2984 42),Z6234,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4058 u76 76) u86 86),Z7095,(R u65 Z452 65)⟩,⟨Z1408,(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z7844 u110 110),Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5722,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3128 63),Z6547,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4302 u86 86),Z7199,(R u15 Z730 15)⟩,⟨(R Z1735 u36 36),(R (R Z5202 u84 84) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2598 49),Z5915,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R Z6696 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z935,Z4612,Z7376,Z935⟩,⟨(R u104 Z2009 104),(R (R Z5329 u86 86) u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2802 u86 86),(R Z6096 u70 70),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3536,Z6821,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R Z6874 u110 110),(R u65 Z30 65)⟩,⟨Z990,(R (R Z4734 u76 76) u84 84),Z7451,Z990⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z2870,Z6151,Z2870,Z2870⟩⟩,⟨⟨Z267,Z3828,(R Z7000 u70 70),Z267⟩,⟨Z1296,(R (R Z4934 u76 76) u84 84),(R Z7744 u110 110),Z1296⟩,⟨Z2261,(R Z5556 u90 90),Z2261,Z2261⟩,⟨(R u127 Z3057 127),Z6316,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4136 u90 90),Z7132,(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),(R Z5064 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2518 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u94 Z3210 94),(R Z6588 u110 110),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4417 u90 90),Z7249,(R u79 Z754 79)⟩,⟨Z1871,(R (R Z5234 u84 84) u90 90),Z1871,Z1871⟩,⟨(R Z2673 u36 36),(R Z6016 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3352,(R Z6725 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R (R Z6897 u70 70) u110 110),(R u65 Z64 65)⟩,⟨Z1095,(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7593 u110 110),Z1095⟩,⟨(R u42 Z2138 42),(R Z5396 u86 86),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u104 Z2902 104),Z6176,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z349,Z3873,(R (R Z7031 u70 70) u110 110),Z349⟩,⟨Z1370,(R (R Z4968 u76 76) u90 90),Z7768,Z1370⟩,⟨Z2341,Z5604,Z2341,Z2341⟩,⟨Z3095,(R Z6434 u110 110),Z3095,Z3095⟩⟩,⟨⟨Z591,(R Z4210 u84 84),Z7162,Z591⟩,⟨Z1553,(R (R Z5117 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3247 63),Z6623,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4480,Z7280,(R u79 Z792 79)⟩,⟨Z1920,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R Z6044 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3434,Z6751,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z6917 u70 70),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),Z4855,Z7631,(R u88 Z1165 88)⟩,⟨(R u42 Z2154 42),(R (R Z5470 u36 36) u100 100),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2952 113),Z6216,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3982 u84 84),Z7051,(R u1 Z415 1)⟩,⟨Z1396,(R Z4990 u76 76),(R Z7814 u110 110),Z1396⟩,⟨(R u42 Z2360 42),(R (R Z5670 u36 36) u100 100),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3115,Z6482,Z3115,Z3115⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4260 u86 86) u90 90),Z7183,(R Z692 u30 30)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5168,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2570 113),Z5855,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3264,Z6678,Z3264,Z3264⟩⟩,⟨⟨Z886,(R (R Z4572 u36 36) u100 100),Z7320,Z886⟩,⟨(R u104 Z1953 104),(R Z5303 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2769,(R Z6079 u70 70),Z2769,Z2769⟩,⟨Z3496,Z6777,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3765,(R Z6969 u70 70),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1239,(R Z4916 u76 76),Z7666,Z1239⟩,⟨Z2231,(R Z5533 u90 90),Z2231,Z2231⟩,⟨(R Z3013 u90 90),Z6254,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4074 u76 76),Z7102,(R u42 Z472 42)⟩,⟨Z1412,(R Z5023 u76 76),(R Z7849 u110 110),Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3152 127),Z6552,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4324,Z7218,(R u15 Z735 15)⟩,⟨(R Z1761 u100 100),(R (R Z5206 u84 84) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2623 113),Z5959,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3296 127),Z6702,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z960,Z4630,Z7390,Z960⟩,⟨Z2029,(R (R Z5336 u86 86) u90 90),Z2029,Z2029⟩,⟨Z2806,Z6103,Z2806,Z2806⟩,⟨Z3542,Z6826,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z6844 u110 110),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4646,Z7396,(R Z967 u84 84)⟩,⟨(R u104 Z2065 104),(R Z5346 u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2837 127),Z6120,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R Z6977 u70 70),(R u1 Z201 1)⟩,⟨Z1254,(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z7678 u110 110),Z1254⟩,⟨Z2241,(R Z5541 u90 90),Z2241,Z2241⟩,⟨Z3018,Z6282,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4092 u76 76),Z7108,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5047 u76 76),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2475 u40 40),Z5749,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3166 127),Z6560,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,Z7225,(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z5972,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z6708,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z6880 u110 110),(R u1 Z36 1)⟩,⟨Z1048,(R Z4754 u90 90),(R Z7484 u110 110),Z1048⟩,⟨Z2109,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2109,Z2109⟩,⟨(R (R Z2884 u24 24) u40 40),Z6159,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3854,(R Z7011 u70 70),Z300⟩,⟨Z1304,(R (R Z4941 u76 76) u86 86),(R Z7755 u110 110),Z1304⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5565 u90 90),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3071,Z6340,Z3071,Z3071⟩⟩,⟨⟨Z569,Z4156,(R Z7141 u110 110),Z569⟩,⟨Z1499,(R Z5084 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3221 94),Z6598,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z761 15),Z4428,Z7255,(R u15 Z761 15)⟩,⟨Z1893,(R Z5243 u84 84),Z1893,Z1893⟩,⟨(R (R Z2696 u84 84) u100 100),Z6024,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3375,(R Z6730 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3670,(R Z6904 u70 70),(R Z87 u70 70)⟩,⟨Z1141,(R Z4815 u90 90),Z7606,Z1141⟩,⟨(R u42 Z2143 42),(R Z5411 u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2920 49),Z6195,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3878,(R Z7036 u70 70),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R Z4974 u76 76) u90 90),(R Z7787 u110 110),Z1381⟩,⟨Z2347,(R (R Z5613 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3101,Z6444,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R Z4232 u84 84),(R Z7167 u110 110),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z5803,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z6659 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4496,Z7285,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R Z6055 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3455,Z6759,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3741,(R Z6930 u70 70),Z141⟩,⟨(R u88 Z1217 88),(R (R Z4865 u36 36) u100 100),(R Z7648 u110 110),(R u88 Z1217 88)⟩,⟨Z2197,Z5495,Z2197,Z2197⟩,⟨Z2965,Z6223,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4012 u36 36) u100 100),(R Z7064 u110 110),(R u65 Z437 65)⟩,⟨Z1401,(R Z5008 u76 76),Z7836,Z1401⟩,⟨(R u42 Z2365 42),(R (R Z5709 u36 36) u100 100),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3120,Z6534,Z3120,Z3120⟩⟩,⟨⟨(R Z697 u30 30),(R (R (R Z4274 u36 36) u86 86) u100 100),Z7189,(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z5865,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3269 63),Z6686,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4579 u36 36) u100 100),Z7341,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1989,(R Z5314 u86 86),Z1989,Z1989⟩,⟨Z2781,(R (R Z6087 u70 70) u110 110),Z2781,Z2781⟩,⟨Z3524,Z6806,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6854,(R u65 Z23 65)⟩,⟨Z974,Z4688,Z7424,Z974⟩,⟨(R u104 Z2072 104),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u127 Z2847 127),Z6132,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R Z6981 u70 70),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),(R (R Z4925 u76 76) u84 84),(R Z7682 u110 110),(R Z1283 u90 90)⟩,⟨(R u42 Z2246 42),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3037 63),Z6291,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z512,(R Z4106 u76 76),Z7113,Z512⟩,⟨Z1447,(R Z5053 u76 76),Z1447,Z1447⟩,⟨(R Z2479 u40 40),(R (R Z5755 u36 36) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3198,Z6566,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7230,(R u79 Z747 79)⟩,⟨Z1808,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1808,Z1808⟩,⟨Z2654,Z5991,Z2654,Z2654⟩,⟨Z3321,(R Z6713 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z6884 u70 70),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R Z4770 u84 84) u90 90),Z7488,(R Z1071 u86 86)⟩,⟨Z2128,(R Z5385 u86 86),Z2128,Z2128⟩,⟨(R u104 Z2891 104),Z6164,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R Z7015 u70 70),(R u79 Z328 79)⟩,⟨Z1341,(R (R Z4947 u76 76) u86 86),Z7761,Z1341⟩,⟨Z2300,(R Z5581 u90 90),Z2300,Z2300⟩,⟨Z3085,Z6410,Z3085,Z3085⟩⟩,⟨⟨Z581,Z4176,(R Z7148 u110 110),Z581⟩,⟨(R u94 Z1542 94),(R Z5106 u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z6610,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4440,Z7264,(R u15 Z765 15)⟩,⟨Z1900,(R Z5254 u84 84),Z1900,Z1900⟩,⟨Z2700,(R Z6032 u70 70),Z2700,Z2700⟩,⟨Z3393,Z6738,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R Z6909 u70 70),(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),(R Z4821 u90 90),Z7622,(R Z1153 u24 24)⟩,⟨(R u42 Z2147 42),(R Z5418 u90 90),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2929 49),Z6202,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3884,Z7041,(R u104 Z386 104)⟩,⟨Z1388,(R (R Z4978 u76 76) u90 90),(R Z7804 u110 110),Z1388⟩,⟨Z2352,Z5623,Z2352,Z2352⟩,⟨Z3108,Z6454,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),(R Z4240 u84 84),Z7171,(R u79 Z656 79)⟩,⟨Z1606,(R (R Z5152 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z5811,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z6666,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4516 u36 36) u100 100),(R Z7289 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R Z5280 u84 84),Z1934,Z1934⟩,⟨Z2750,(R Z6064 u70 70),Z2750,Z2750⟩,⟨Z3464,Z6763,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3758,(R Z6941 u70 70),(R Z163 u36 36)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4890,Z7655,(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2218,(R Z5512 u90 90),Z2218,Z2218⟩,⟨(R u42 Z2977 42),Z6230,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4034,Z7079,(R u65 Z447 65)⟩,⟨Z1405,(R (R (R Z5012 u36 36) u76 76) u100 100),Z7840,Z1405⟩,⟨Z2372,(R (R Z5715 u36 36) u100 100),Z2372,Z2372⟩,⟨Z3124,Z6539,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R Z4290 u86 86),Z7196,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z5872,Z2594,Z2594⟩,⟨(R u63 Z3273 63),(R Z6692 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z922,Z4600,Z7361,Z922⟩,⟨(R u104 Z2004 104),(R Z5326 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2796,(R Z6092 u70 70),Z2796,Z2796⟩,⟨Z3531,Z6817,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z6862,(R u65 Z27 65)⟩,⟨Z984,Z4718,Z7432,Z984⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5369 u86 86),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2855,Z6147,Z2855,Z2855⟩⟩,⟨⟨Z261,Z3823,(R (R Z6997 u70 70) u110 110),Z261⟩,⟨Z1290,(R (R Z4929 u76 76) u84 84),Z7686,Z1290⟩,⟨(R u42 Z2254 42),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3050 127),Z6311,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4124 u84 84),Z7117,(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),(R Z5060 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),(R (R Z5759 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3202 u30 30),Z6571,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4400 u90 90),Z7235,(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R (R Z5230 u84 84) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),Z5999,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3328,(R Z6719 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R Z6893 u70 70),(R u1 Z44 1)⟩,⟨Z1082,(R Z4775 u84 84),Z7575,Z1082⟩,⟨(R Z2134 u106 106),(R Z5391 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2898 88),Z6171,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R (R Z7027 u70 70) u110 110),(R u79 Z340 79)⟩,⟨Z1364,(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z7765 u110 110),Z1364⟩,⟨Z2338,Z5589,Z2338,Z2338⟩,⟨Z3092,Z6428,Z3092,Z3092⟩⟩,⟨⟨Z588,(R (R Z4200 u84 84) u90 90),(R Z7159 u110 110),Z588⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5112 u90 90),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2535 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),Z6618,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4468,Z7270,(R u79 Z786 79)⟩,⟨Z1911,(R Z5264 u84 84),Z1911,Z1911⟩,⟨(R u49 Z2713 49),(R Z6038 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3399,Z6747,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R Z6914 u70 70),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R (R Z4828 u36 36) u100 100),(R Z7627 u110 110),(R u88 Z1159 88)⟩,⟨(R u42 Z2151 42),(R (R Z5464 u36 36) u100 100),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2943 113),Z6212,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z3934 u36 36) u100 100),Z7048,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1393,(R Z4987 u76 76),Z7810,Z1393⟩,⟨Z2357,(R (R Z5664 u36 36) u100 100),Z2357,Z2357⟩,⟨Z3112,Z6476,Z3112,Z3112⟩⟩,⟨⟨Z669,(R Z4252 u84 84),Z7176,Z669⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5156 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2551 49),Z5824,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3260 127),(R Z6674 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z878,(R (R Z4556 u36 36) u100 100),Z7295,Z878⟩,⟨Z1944,(R Z5284 u84 84),Z1944,Z1944⟩,⟨Z2766,(R Z6071 u70 70),Z2766,Z2766⟩,⟨Z3489,Z6774,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3762,(R Z6959 u70 70),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4910 u76 76),Z7662,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2225,(R Z5529 u90 90),Z2225,Z2225⟩,⟨Z2992,Z6236,Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4064 u76 76),Z7097,Z459⟩,⟨Z1409,(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z7845 u110 110),Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5723,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3137 63),Z6548,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4306 u86 86),Z7201,(R u15 Z731 15)⟩,⟨Z1757,(R (R Z5203 u84 84) u86 86),Z1757,Z1757⟩,⟨(R u49 Z2610 49),Z5942,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),(R Z6697 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z939,Z4616,Z7385,Z939⟩,⟨(R u104 Z2010 104),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2803 u86 86),(R Z6098 u70 70),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3538,Z6823,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3617,Z6875,(R u65 Z31 65)⟩,⟨Z1023,(R Z4740 u76 76),Z7459,Z1023⟩,⟨Z2083,(R (R (R Z5374 u36 36) u86 86) u100 100),Z2083,Z2083⟩,⟨(R Z2880 u40 40),Z6152,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z268,Z3829,(R Z7004 u70 70),Z268⟩,⟨Z1297,(R (R Z4935 u76 76) u84 84),Z7745,Z1297⟩,⟨Z2274,(R Z5558 u90 90),Z2274,Z2274⟩,⟨(R u127 Z3061 127),Z6328,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4140,(R Z7133 u110 110),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R Z5069 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2522 49),(R (R Z5764 u36 36) u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u94 Z3212 94),Z6590,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4419 u90 90),Z7251,(R u79 Z755 79)⟩,⟨Z1873,(R Z5235 u84 84),Z1873,Z1873⟩,⟨Z2678,Z6018,Z2678,Z2678⟩,⟨Z3357,(R Z6726 u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R Z6898 u70 70),(R u65 Z65 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4790 u86 86),Z7596,(R (R Z1098 u24 24) u30 30)⟩,⟨(R u42 Z2139 42),(R Z5403 u86 86),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u88 Z2903 88),Z6182,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z353,Z3874,(R (R Z7032 u70 70) u110 110),Z353⟩,⟨Z1371,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7771,Z1371⟩,⟨(R Z2342 u110 110),Z5605,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3096,(R Z6436 u110 110),Z3096,Z3096⟩⟩,⟨⟨Z618,(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z7163 u110 110),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5138 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3248 127),Z6624,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4482,Z7281,(R u79 Z793 79)⟩,⟨Z1922,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R Z6050 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3436,Z6752,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R Z6920 u70 70),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4859 u36 36) u100 100),Z7632,Z1167⟩,⟨(R u42 Z2155 42),(R (R Z5471 u36 36) u100 100),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2953 113),(R Z6218 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3986 u86 86),Z7052,(R u1 Z423 1)⟩,⟨Z1397,(R (R (R Z4992 u36 36) u76 76) u100 100),Z7815,Z1397⟩,⟨(R u42 Z2361 42),Z5676,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3116,Z6484,Z3116,Z3116⟩⟩,⟨⟨Z693,(R Z4262 u86 86),(R Z7184 u110 110),Z693⟩,⟨(R u88 Z1649 88),Z5183,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2571 113),Z5857,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3265 63),Z6680,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z887,(R (R Z4574 u36 36) u100 100),Z7331,Z887⟩,⟨Z1956,(R Z5307 u84 84),Z1956,Z1956⟩,⟨Z2773,(R Z6080 u70 70),Z2773,Z2773⟩,⟨Z3498,Z6778,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3767,(R Z6970 u70 70),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1241,(R Z4917 u76 76),Z7673,Z1241⟩,⟨Z2236,(R Z5534 u90 90),Z2236,Z2236⟩,⟨(R (R Z3014 u90 90) u106 106),Z6255,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4080 u76 76),(R Z7103 u110 110),(R u42 Z475 42)⟩,⟨Z1413,(R Z5024 u76 76),(R Z7850 u110 110),Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5743,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3153 127),(R Z6555 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4330 u36 36) u100 100),Z7221,(R u15 Z736 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5207 u84 84) u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),Z5960,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3297 127),Z6703,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z961,Z4632,Z7391,Z961⟩,⟨(R u104 Z2058 104),(R Z5340 u86 86),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u63 Z2814 63),Z6104,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3543,Z6827,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6846,(R u65 Z20 65)⟩,⟨Z969,Z4648,Z7397,Z969⟩,⟨(R u104 Z2066 104),(R Z5350 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),Z6124,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R (R Z6978 u70 70) u110 110),(R u1 Z213 1)⟩,⟨Z1260,(R (R Z4922 u76 76) u84 84),Z7679,Z1260⟩,⟨Z2242,(R (R (R Z5542 u36 36) u90 90) u100 100),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6286,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4098 u76 76),Z7109,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5050 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2476 u40 40),Z5750,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3175,Z6562,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),(R Z4372 u90 90),Z7226,(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R (R Z5222 u84 84) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z5978,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z6710,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z6881,(R u1 Z37 1)⟩,⟨Z1063,Z4757,(R Z7485 u110 110),Z1063⟩,⟨Z2121,(R (R (R Z5380 u36 36) u86 86) u100 100),Z2121,Z2121⟩,⟨(R (R Z2885 u24 24) u40 40),Z6160,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3855,(R (R Z7012 u70 70) u110 110),(R u15 Z308 15)⟩,⟨Z1308,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z7756,Z1308⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5577 u90 90),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3075,Z6344,Z3075,Z3075⟩⟩,⟨⟨Z574,Z4168,Z7143,Z574⟩,⟨(R u94 Z1529 94),(R (R Z5092 u36 36) u100 100),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2528 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3224 u110 110),Z6599,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4432 u36 36) u100 100),Z7256,(R u15 Z762 15)⟩,⟨Z1894,(R Z5244 u84 84),Z1894,Z1894⟩,⟨(R (R Z2697 u84 84) u100 100),Z6027,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3378,Z6731,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z6905 u70 70),Z88⟩,⟨Z1142,(R (R (R Z4816 u36 36) u90 90) u100 100),Z7610,Z1142⟩,⟨(R u42 Z2144 42),(R Z5412 u86 86),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u49 Z2921 49),Z6196,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,Z7037,(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R (R Z4975 u76 76) u90 90),(R Z7792 u110 110),Z1382⟩,⟨(R u42 Z2349 42),(R (R Z5614 u36 36) u100 100),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3105,Z6445,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z646 79),(R Z4234 u84 84),(R Z7168 u110 110),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5148 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z5806,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R Z6660 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4498,Z7286,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R Z6056 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3456,(R Z6760 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z149,Z3742,(R Z6934 u70 70),Z149⟩,⟨(R u88 Z1218 88),(R (R Z4866 u36 36) u100 100),Z7649,(R u88 Z1218 88)⟩,⟨Z2212,(R Z5509 u90 90),Z2212,Z2212⟩,⟨Z2966,Z6224,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z440 65),Z4016,Z7067,(R u65 Z440 65)⟩,⟨Z1402,(R Z5009 u76 76),(R Z7837 u110 110),Z1402⟩,⟨(R u42 Z2366 42),(R (R Z5711 u36 36) u100 100),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3121,Z6535,Z3121,Z3121⟩⟩,⟨⟨(R u94 Z703 94),(R (R (R Z4276 u36 36) u86 86) u100 100),Z7190,(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5195 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z5869,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3270 63),Z6688,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4580 u36 36) u100 100),Z7342,(R (R Z914 u84 84) u90 90)⟩,⟨Z1990,(R Z5315 u86 86),Z1990,Z1990⟩,⟨Z2787,(R (R Z6088 u70 70) u110 110),Z2787,Z2787⟩,⟨Z3527,(R Z6814 u110 110),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6858,(R u65 Z24 65)⟩,⟨Z978,Z4696,Z7429,Z978⟩,⟨(R u104 Z2076 104),(R Z5364 u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2849 127),Z6135,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R Z6993 u70 70),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),(R (R Z4926 u76 76) u84 84),(R Z7683 u110 110),(R Z1285 u90 90)⟩,⟨Z2248,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2248,Z2248⟩,⟨Z3042,Z6298,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z513 15),(R Z4108 u76 76),(R Z7114 u110 110),(R u15 Z513 15)⟩,⟨(R Z1470 u30 30),(R Z5056 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2497 104),(R (R Z5756 u36 36) u100 100),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z3199 u30 30),Z6567,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4388 u90 90),Z7232,(R u79 Z748 79)⟩,⟨Z1809,(R (R Z5226 u84 84) u90 90),Z1809,Z1809⟩,⟨Z2665,Z5992,Z2665,Z2665⟩,⟨Z3322,(R Z6714 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z6886 u70 70),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z4771 u84 84),Z7568,(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R Z5386 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2892 88),Z6166,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3861,(R (R Z7023 u70 70) u110 110),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z4948 u76 76) u86 86),Z7762,Z1343⟩,⟨Z2313,(R Z5583 u90 90),Z2313,Z2313⟩,⟨Z3086,Z6412,Z3086,Z3086⟩⟩,⟨⟨Z583,Z4188,Z7150,Z583⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5107 u90 90),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2532 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),Z6611,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4452,Z7267,(R u15 Z766 15)⟩,⟨Z1901,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R Z6034 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3394,Z6742,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R Z6911 u70 70),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z4822 u90 90),(R Z7623 u110 110),(R Z1154 u24 24)⟩,⟨(R u42 Z2148 42),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2930 49),Z6203,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3885,Z7043,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1389,(R Z4980 u76 76),Z7807,Z1389⟩,⟨(R u42 Z2353 42),Z5643,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3109,Z6455,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z657 79),(R Z4244 u84 84),Z7172,(R u79 Z657 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5153 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z5812,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z6667,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,Z7290,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,(R Z5281 u84 84),Z1941,Z1941⟩,⟨Z2753,(R Z6066 u70 70),Z2753,Z2753⟩,⟨Z3465,Z6764,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R (R Z6942 u70 70) u110 110),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4904 u76 76) u84 84),(R Z7656 u110 110),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2219,(R Z5517 u90 90),Z2219,Z2219⟩,⟨Z2978,Z6231,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),(R Z4052 u76 76),Z7080,(R u65 Z449 65)⟩,⟨Z1406,(R (R (R Z5013 u36 36) u76 76) u100 100),Z7841,Z1406⟩,⟨Z2401,(R (R Z5716 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u63 Z3125 63),Z6540,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4294 u86 86),Z7197,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5199 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z5882,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3274 63),(R Z6694 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z924,Z4604,Z7367,Z924⟩,⟨(R u104 Z2006 104),(R (R Z5327 u86 86) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2800,(R Z6094 u70 70),Z2800,Z2800⟩,⟨Z3533,Z6819,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z6870 u110 110),(R u65 Z28 65)⟩,⟨Z985,Z4732,Z7433,Z985⟩,⟨(R u104 Z2080 104),(R Z5371 u86 86),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨Z262,Z3826,(R Z6998 u70 70),Z262⟩,⟨Z1291,(R (R Z4931 u76 76) u84 84),Z7687,Z1291⟩,⟨(R u42 Z2255 42),(R Z5554 u90 90),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3051 127),Z6312,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4126 u86 86),Z7129,(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R Z5062 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2514 49),(R (R Z5760 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3203 u30 30),(R Z6586 u110 110),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4404 u90 90),Z7236,(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R (R Z5231 u84 84) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2671 u36 36),(R Z6014 u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3331,(R Z6721 u70 70),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z6895 u70 70),(R u1 Z45 1)⟩,⟨Z1083,(R Z4780 u84 84),Z7576,Z1083⟩,⟨Z2135,(R Z5392 u86 86),Z2135,Z2135⟩,⟨(R u88 Z2900 88),Z6174,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R Z7028 u70 70),(R u79 Z343 79)⟩,⟨Z1366,(R (R Z4966 u76 76) u90 90),Z7766,Z1366⟩,⟨Z2339,(R (R Z5598 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3093,Z6430,Z3093,Z3093⟩⟩,⟨⟨Z589,(R Z4204 u84 84),Z7160,Z589⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5114 u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2536 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z6619,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4470,Z7278,(R u79 Z787 79)⟩,⟨Z1918,(R Z5265 u84 84),Z1918,Z1918⟩,⟨(R u49 Z2718 49),(R Z6039 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3432,Z6748,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R Z6915 u70 70),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R (R Z4839 u36 36) u100 100),(R Z7629 u110 110),(R u88 Z1161 88)⟩,⟨(R u42 Z2152 42),(R (R Z5465 u36 36) u100 100),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2946 113),Z6214,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R Z3976 u76 76),(R Z7049 u110 110),Z406⟩,⟨Z1394,(R Z4988 u76 76),(R Z7812 u110 110),Z1394⟩,⟨Z2358,(R (R Z5668 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3113,(R Z6478 u110 110),Z3113,Z3113⟩⟩,⟨⟨Z671,(R (R Z4258 u86 86) u90 90),Z7178,Z671⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5160,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2568 113),Z5828,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3261 127),(R Z6675 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z879,(R (R Z4560 u36 36) u100 100),Z7304,Z879⟩,⟨(R Z1945 u40 40),(R Z5288 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2767,(R Z6072 u70 70),Z2767,Z2767⟩,⟨Z3491,(R Z6775 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3763,(R Z6961 u70 70),(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z7663 u110 110),Z1235⟩,⟨Z2229,(R Z5531 u90 90),Z2229,Z2229⟩,⟨Z3002,Z6242,Z3002,Z3002⟩⟩,⟨⟨Z462,(R (R Z4068 u76 76) u90 90),Z7098,Z462⟩,⟨Z1410,(R (R (R Z5019 u36 36) u76 76) u100 100),Z7846,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5724,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3140 63),Z6550,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4310 u86 86),Z7215,(R u15 Z732 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5204 u84 84) u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2621 113),(R Z5954 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3294 127),(R Z6699 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z940,Z4620,Z7387,Z940⟩,⟨(R u104 Z2013 104),(R (R Z5331 u86 86) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2804 u86 86),(R Z6099 u70 70),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3539,Z6824,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3618,Z6876,(R u65 Z32 65)⟩,⟨Z1025,(R (R (R Z4741 u36 36) u76 76) u100 100),Z7476,Z1025⟩,⟨(R u42 Z2084 42),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2881 u24 24),(R Z6155 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z269,Z3830,(R (R Z7005 u70 70) u110 110),Z269⟩,⟨Z1298,(R (R Z4936 u76 76) u84 84),Z7746,Z1298⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5561 u90 90),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3062 127),Z6330,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4144,Z7134,(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5074 u86 86) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3214,Z6594,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),(R Z4420 u90 90),Z7252,(R u79 Z757 79)⟩,⟨Z1874,(R Z5236 u84 84),Z1874,Z1874⟩,⟨Z2684,Z6020,Z2684,Z2684⟩,⟨Z3359,(R (R Z6727 u70 70) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R Z6899 u70 70),(R u65 Z69 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4795 u86 86),Z7599,(R (R Z1100 u24 24) u30 30)⟩,⟨(R u42 Z2140 42),(R Z5404 u86 86),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6184,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z354,Z3875,(R (R Z7033 u70 70) u110 110),Z354⟩,⟨Z1375,(R (R Z4970 u76 76) u90 90),(R Z7772 u110 110),Z1375⟩,⟨(R Z2343 u110 110),Z5606,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3097,Z6438,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4215 u36 36) u84 84) u100 100),Z7164,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5143,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3249 127),Z6627,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4484,Z7282,(R u79 Z794 79)⟩,⟨Z1923,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R Z6051 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3437,Z6754,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z6927 u70 70),(R u65 Z129 65)⟩,⟨Z1174,(R (R Z4862 u36 36) u100 100),Z7644,Z1174⟩,⟨(R u42 Z2156 42),(R (R Z5472 u36 36) u100 100),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2955 113),(R Z6219 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3992,Z7056,(R u1 Z424 1)⟩,⟨Z1398,(R (R (R Z5002 u36 36) u76 76) u100 100),Z7816,Z1398⟩,⟨Z2362,Z5694,Z2362,Z2362⟩,⟨Z3117,Z6486,Z3117,Z3117⟩⟩,⟨⟨(R Z694 u30 30),(R Z4266 u86 86),Z7185,(R Z694 u30 30)⟩,⟨Z1659,Z5186,Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z5859,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z6682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z888,(R (R Z4576 u36 36) u100 100),Z7333,Z888⟩,⟨(R u104 Z1962 104),(R Z5309 u84 84),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2774,(R Z6082 u70 70),Z2774,Z2774⟩,⟨Z3505,Z6781,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3769,(R Z6972 u70 70),Z194⟩,⟨Z1242,(R Z4918 u76 76),(R Z7674 u110 110),Z1242⟩,⟨Z2237,(R Z5538 u90 90),Z2237,Z2237⟩,⟨(R (R Z3015 u90 90) u106 106),Z6256,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z478 42),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7104,(R u42 Z478 42)⟩,⟨Z1414,(R Z5025 u76 76),(R Z7851 u110 110),Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5744,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3154 127),(R Z6556 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4332 u36 36) u100 100),Z7222,(R u15 Z737 15)⟩,⟨(R Z1763 u106 106),(R (R Z5208 u84 84) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),Z5962,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3298 127),Z6704,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z964 u84 84),Z4634,(R Z7392 u110 110),(R Z964 u84 84)⟩,⟨(R u104 Z2059 104),(R Z5341 u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z2815 63),Z6106,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,Z6828,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6847,(R u65 Z21 65)⟩,⟨Z972,Z4676,(R Z7419 u110 110),Z972⟩,⟨(R u104 Z2070 104),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z2841 127),Z6130,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z6979 u70 70),(R u65 Z232 65)⟩,⟨Z1273,(R (R (R Z4923 u76 76) u84 84) u90 90),Z7680,Z1273⟩,⟨(R u42 Z2243 42),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3025 63),Z6288,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4100 u76 76),Z7110,(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5051 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2477,Z5751,Z2477,Z2477⟩,⟨Z3177,Z6563,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),(R Z4376 u90 90),Z7228,(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R (R Z5223 u84 84) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3319,Z6711,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z6882,(R u1 Z38 1)⟩,⟨Z1065,(R (R Z4758 u36 36) u100 100),Z7486,Z1065⟩,⟨Z2122,(R (R (R Z5381 u36 36) u86 86) u100 100),Z2122,Z2122⟩,⟨Z2886,Z6162,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7013 u70 70),(R u15 Z309 15)⟩,⟨(R Z1311 u30 30),(R (R Z4943 u76 76) u86 86),Z7758,(R Z1311 u30 30)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5578 u90 90),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3079,Z6348,Z3079,Z3079⟩⟩,⟨⟨Z579,Z4172,Z7144,Z579⟩,⟨(R u94 Z1530 94),(R Z5104 u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2529 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),Z6607,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4436,Z7260,(R u15 Z763 15)⟩,⟨Z1896,(R Z5246 u84 84),Z1896,Z1896⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6030 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3380,Z6735,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R Z6907 u70 70),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R Z4817 u90 90),Z7611,(R Z1150 u24 24)⟩,⟨(R u42 Z2145 42),(R Z5413 u86 86),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2926 49),Z6198,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,Z7038,(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R (R Z4976 u76 76) u90 90),(R Z7793 u110 110),Z1383⟩,⟨Z2350,(R (R Z5615 u36 36) u100 100),Z2350,Z2350⟩,⟨Z3106,Z6446,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4236 u84 84),(R Z7169 u110 110),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5149 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z5807,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3254 127),Z6662,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4500,(R Z7287 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1932,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R Z6062 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3458,Z6761,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3746,(R Z6936 u70 70),Z155⟩,⟨(R u88 Z1228 88),(R (R Z4867 u36 36) u100 100),Z7650,(R u88 Z1228 88)⟩,⟨Z2214,(R Z5510 u90 90),Z2214,Z2214⟩,⟨(R u42 Z2968 42),Z6226,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4018,Z7069,(R u65 Z441 65)⟩,⟨Z1403,(R Z5010 u76 76),(R Z7838 u110 110),Z1403⟩,⟨(R u42 Z2367 42),(R (R Z5713 u36 36) u100 100),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3122,Z6536,Z3122,Z3122⟩⟩,⟨⟨(R u94 Z709 94),(R Z4280 u86 86),Z7192,(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5196 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),Z5870,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3271 63),(R Z6690 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4584 u36 36) u100 100),Z7356,(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2001 u40 40),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2790,(R Z6090 u70 70),Z2790,Z2790⟩,⟨Z3528,Z6815,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z6860,(R u65 Z25 65)⟩,⟨Z979,Z4708,(R Z7430 u110 110),Z979⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5367 u86 86),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u127 Z2850 127),Z6136,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R Z6995 u70 70),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R Z7684 u110 110),(R Z1286 u90 90)⟩,⟨Z2249,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3045 127),Z6302,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4116 u76 76),Z7115,(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R Z5057 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u104 Z2498 104),(R (R Z5757 u36 36) u100 100),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z3200 u30 30),Z6568,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4390 u90 90),Z7233,(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R (R Z5227 u84 84) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2668 u36 36),Z5994,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3325,(R Z6715 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z6889 u70 70),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z4773 u84 84),Z7573,(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),(R Z5387 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6168,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3862,(R Z7024 u70 70),(R u79 Z334 79)⟩,⟨Z1344,(R (R Z4950 u76 76) u86 86),(R Z7763 u110 110),Z1344⟩,⟨Z2318,(R Z5585 u90 90),Z2318,Z2318⟩,⟨Z3087,Z6414,Z3087,Z3087⟩⟩,⟨⟨Z585,(R (R Z4190 u84 84) u86 86),Z7151,Z585⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5110 u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2533 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R Z6615 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4454,(R Z7268 u110 110),(R u15 Z767 15)⟩,⟨Z1905,(R Z5259 u84 84),Z1905,Z1905⟩,⟨(R u49 Z2706 49),(R Z6035 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,(R Z6744 u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R Z6912 u70 70),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R Z4823 u90 90),Z7625,(R u88 Z1156 88)⟩,⟨(R u42 Z2149 42),(R Z5422 u90 90),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2932 49),Z6204,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3886,Z7044,(R u104 Z397 104)⟩,⟨Z1390,(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z7808 u110 110),Z1390⟩,⟨(R u42 Z2354 42),(R (R Z5653 u36 36) u100 100),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3110,Z6472,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R Z4248 u84 84),Z7173,(R u79 Z659 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5154 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),Z5813,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3258 127),Z6668,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z864,Z4538,Z7291,Z864⟩,⟨Z1942,(R Z5282 u84 84),Z1942,Z1942⟩,⟨Z2756,(R Z6067 u70 70),Z2756,Z2756⟩,⟨Z3467,Z6766,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3760,(R Z6943 u70 70),(R Z165 u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4905 u76 76) u86 86),Z7658,(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2223,(R Z5519 u90 90),Z2223,Z2223⟩,⟨(R u42 Z2981 42),Z6232,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4056 u76 76) u84 84),Z7081,(R u65 Z450 65)⟩,⟨Z1407,(R (R (R Z5015 u36 36) u76 76) u100 100),Z7842,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5721,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3127 63),Z6546,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4298 u86 86),(R Z7198 u110 110),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5200 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z5887,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R Z6695 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z934,Z4608,Z7372,Z934⟩,⟨(R u104 Z2007 104),(R (R Z5328 u86 86) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2801 u86 86),(R Z6095 u70 70),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3534,Z6820,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z6873,(R u65 Z29 65)⟩,⟨Z986,(R Z4733 u76 76),Z7450,Z986⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5372 u86 86),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2860,Z6150,Z2860,Z2860⟩⟩,⟨⟨Z263,Z3827,(R Z6999 u70 70),Z263⟩,⟨Z1292,(R (R Z4933 u76 76) u84 84),Z7743,Z1292⟩,⟨(R u42 Z2258 42),(R Z5555 u90 90),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3056 127),Z6314,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4128 u86 86),Z7131,(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2515 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R Z6587 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z753 79),(R Z4406 u90 90),Z7237,(R u79 Z753 79)⟩,⟨Z1817,(R (R Z5232 u84 84) u90 90),Z1817,Z1817⟩,⟨(R Z2672 u36 36),(R Z6015 u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3351,(R Z6723 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z6896 u70 70),(R u65 Z63 65)⟩,⟨Z1086,(R (R Z4785 u86 86) u90 90),Z7577,Z1086⟩,⟨(R u42 Z2137 42),(R Z5393 u86 86),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6175,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7029 u70 70),(R u79 Z346 79)⟩,⟨Z1369,(R (R Z4967 u76 76) u90 90),Z7767,Z1369⟩,⟨Z2340,Z5599,Z2340,Z2340⟩,⟨Z3094,Z6432,Z3094,Z3094⟩⟩,⟨⟨Z590,(R Z4208 u84 84),Z7161,Z590⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5116,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2537 113),(R (R Z5784 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3244 63),Z6622,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4476 u36 36) u100 100),(R Z7279 u110 110),(R u79 Z788 79)⟩,⟨Z1919,(R Z5267 u84 84),Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R Z6042 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3433,Z6749,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z6916 u70 70),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z4849 u36 36) u100 100),Z7630,(R u88 Z1162 88)⟩,⟨(R u42 Z2153 42),(R (R Z5469 u36 36) u100 100),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2947 113),Z6215,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3980,Z7050,(R u1 Z414 1)⟩,⟨Z1395,(R Z4989 u76 76),(R Z7813 u110 110),Z1395⟩,⟨(R u42 Z2359 42),(R (R Z5669 u36 36) u100 100),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3114,(R Z6480 u110 110),Z3114,Z3114⟩⟩,⟨⟨Z689,(R (R Z4259 u86 86) u90 90),Z7179,Z689⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5161,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2569 113),Z5853,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),(R Z6676 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z885,(R (R Z4568 u36 36) u100 100),Z7305,Z885⟩,⟨(R u104 Z1951 104),(R Z5299 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2768,(R Z6078 u70 70),Z2768,Z2768⟩,⟨Z3495,Z6776,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3764,(R (R Z6967 u70 70) u110 110),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1236,(R Z4912 u76 76),Z7665,Z1236⟩,⟨Z2230,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z6246,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z471,(R Z4072 u76 76),Z7101,Z471⟩,⟨Z1411,(R (R (R Z5020 u36 36) u76 76) u100 100),Z7848,Z1411⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5728,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3151 127),Z6551,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4320,Z7217,(R u15 Z734 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5205 u84 84) u86 86),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2622 113),(R Z5955 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3295 127),(R Z6700 u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z941,Z4628,Z7389,Z941⟩,⟨Z2015,(R (R Z5335 u86 86) u90 90),Z2015,Z2015⟩,⟨(R Z2805 u86 86),(R Z6100 u70 70),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3540,(R Z6825 u110 110),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3619,(R Z6878 u110 110),(R u65 Z34 65)⟩,⟨Z1038,(R Z4747 u76 76),Z7477,Z1038⟩,⟨Z2095,(R (R (R Z5377 u36 36) u86 86) u100 100),Z2095,Z2095⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6156 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z270,Z3831,(R Z7007 u70 70),Z270⟩,⟨Z1302,(R (R (R Z4938 u76 76) u86 86) u90 90),Z7747,Z1302⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5562 u90 90),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3063 127),(R Z6336 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4150 u36 36) u100 100),Z7135,(R u79 Z557 79)⟩,⟨Z1492,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3216 94),Z6595,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z759 15),Z4422,(R Z7253 u110 110),(R u15 Z759 15)⟩,⟨Z1875,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1875,Z1875⟩,⟨(R Z2694 u100 100),Z6022,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3372,(R Z6728 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R Z6900 u70 70),(R u65 Z70 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4799 u90 90),(R Z7601 u110 110),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u42 Z2141 42),(R Z5406 u86 86),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6186,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z364,Z3876,(R Z7034 u70 70),Z364⟩,⟨Z1376,(R (R Z4971 u76 76) u90 90),(R Z7783 u110 110),Z1376⟩,⟨(R Z2344 u110 110),(R (R Z5608 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3099,Z6440,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7165,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5144,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R (R Z5788 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z6654,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4490,(R Z7283 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R Z6052 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3451,Z6756,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R Z6928 u70 70) u110 110),(R u65 Z130 65)⟩,⟨Z1181,(R (R Z4863 u36 36) u100 100),Z7646,Z1181⟩,⟨Z2189,Z5477,Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z6220 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4004,Z7058,(R u1 Z426 1)⟩,⟨Z1399,(R Z5003 u76 76),Z7817,Z1399⟩,⟨Z2363,Z5698,Z2363,Z2363⟩,⟨Z3118,Z6490,Z3118,Z3118⟩⟩,⟨⟨(R Z695 u30 30),(R Z4268 u86 86),Z7186,(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5189,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z5863,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),Z6683,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z889,(R (R Z4577 u36 36) u100 100),Z7338,Z889⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z5311 u84 84),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2776,(R Z6083 u70 70),Z2776,Z2776⟩,⟨Z3506,Z6790,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R Z6974 u70 70),(R u1 Z199 1)⟩,⟨Z1247,(R Z4919 u76 76),Z7676,Z1247⟩,⟨Z2238,(R Z5539 u90 90),Z2238,Z2238⟩,⟨(R (R Z3016 u90 90) u106 106),Z6263,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4086 u76 76),Z7105,(R (R Z506 u76 76) u90 90)⟩,⟨Z1427,(R Z5027 u76 76),Z7852,Z1427⟩,⟨Z2454,Z5747,Z2454,Z2454⟩,⟨(R u127 Z3162 127),Z6558,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4340,(R Z7223 u110 110),(R u15 Z739 15)⟩,⟨Z1765,(R Z5209 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z5966,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),Z6706,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4636,(R Z7393 u110 110),(R Z965 u84 84)⟩,⟨(R u104 Z2060 104),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z2826 63),Z6108,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3560,Z6840,Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36561 ok36561)
