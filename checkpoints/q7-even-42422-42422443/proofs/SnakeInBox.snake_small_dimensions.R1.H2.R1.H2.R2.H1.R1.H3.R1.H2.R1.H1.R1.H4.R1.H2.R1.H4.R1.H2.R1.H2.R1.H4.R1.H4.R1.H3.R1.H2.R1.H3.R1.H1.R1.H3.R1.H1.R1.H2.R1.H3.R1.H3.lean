import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s31900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16106414104) (lf 8117513229723985657876) (lf 57349)) (node (lf 15302295684) (lf 6862999529118679597084) (lf 15302295684) (lf 15302295684)) (node (lf 113813078204559) (lf 981894677983346760) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 122610043732050) (lf 16577880247) (lf 16577880247))) (node (node (lf 79791760605869320014209030) (lf 1135024766928781398) (lf 909835981346619434) (lf 79791760605869320014209030)) (node (lf 12416622771) (lf 864790088797028392) (lf 12416622771) (lf 12416622771)) (node (lf 51133398278219) (lf 14497079391) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034785) (lf 8117369107938839773192) (lf 8658034785) (lf 8658034785))) (node (node (lf 10134659219) (lf 9298023783451228373008) (lf 891813886658396216) (lf 10134659219)) (node (lf 68723570860061) (lf 131955086966830) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 111055640805388) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 112162400288792) (lf 8117513256112264724548) (lf 8043618171440365453450)) (node (lf 8486466154191170060422) (lf 864793391090106426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 105015709368376) (lf 7315742795) (lf 7315742795)) (node (lf 3424599) (lf 7748380189865518874644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 107214597963816) (lf 828753596270444582) (lf 1597575)) (node (lf 1333122668064743462) (lf 8264979100320919928860) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 6107619411) (lf 117661435363414) (lf 6107619411) (lf 6107619411)) (node (lf 16980599003) (lf 127556167499880) (lf 16980599003) (lf 16980599003))) (node (node (lf 80396297311661228071944203) (lf 1008885487810838544) (lf 14496399402) (lf 80396297311661228071944203)) (node (lf 7010591510958326464662) (lf 1135009369000722472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 105012487913480) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 74772159889416) (lf 3260675) (lf 3260675))) (node (node (lf 3557007381) (lf 8265069165716397735952) (lf 945857084065988664) (lf 3557007381)) (node (lf 1564855) (lf 9298023803242437673012) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 882806686598234124) (lf 3522863) (lf 3522863))) (node (node (lf 120957017759898) (lf 1135012667535654936) (lf 990900776921169990) (lf 120957017759898)) (node (lf 110514274869385) (lf 1135009369001230394) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 891820491177246788) (lf 7449960495) (lf 7449960495)) (node (lf 3195235) (lf 7231925398996240449556) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13221666949) (lf 112163273752630) (lf 118758396526630) (lf 13221666949)) (node (lf 1974447) (lf 1080973872201269276) (lf 1974447) (lf 1974447)) (node (lf 680005) (lf 8265123242996786741326) (lf 680005) (lf 680005)) (node (lf 140754468946140) (lf 666607514460258312) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3154239499) (lf 837748699420753936) (lf 7748515314347014651954) (lf 3154239499)) (node (lf 35737953542169) (lf 117661435084840) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 81370235961356) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 891787500258377736) (lf 3244301) (lf 3244301))) (node (node (lf 5838659603) (lf 837755296490422296) (lf 990900775847247932) (lf 5838659603)) (node (lf 581699) (lf 1135006070466347060) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 105014501408806) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 891820483057057804) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 131955220398104) (lf 14496399440) (lf 1269903)) (node (lf 12175256455500754599946) (lf 927847084408291392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541480) (lf 122608700719172) (lf 140753663541480) (lf 140753663541480)) (node (lf 3178869) (lf 828743702544842772) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7305658333200028598407) (lf 113263389466702) (lf 1044936275599491114) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 1080981568782778396) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 131955757613142) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105567) (lf 747672312182259720) (lf 2105567) (lf 2105567))) (node (node (lf 44531361882121) (lf 918834389205827600) (lf 891813885987225656) (lf 44531361882121)) (node (lf 33539064487979) (lf 131956428505128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 115455096930316) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 828743699054886924) (lf 3408153) (lf 3408153))) (node (node (lf 10330428900450345598984) (lf 119852807553048) (lf 14496399420) (lf 10330428900450345598984)) (node (lf 1630279) (lf 8043708257722201391158) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 14967046186) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227975) (lf 14496169996) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 138554572242968) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 1135012667536113728) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1024115) (lf 1004418179181199434) (lf 1024115) (lf 1024115)) (node (lf 3408255) (lf 7453376399873705295892) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548869) (lf 107212853018652) (lf 118757188796436) (lf 548869)) (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 9298167929425630068808) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1112522164304265398) (lf 115455969452114) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 79174032212100) (lf 131956429316192) (lf 945866977925742634) (lf 79174032212100)) (node (lf 101167217918100) (lf 864791188308672552) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 860268901815189512) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 7231952413996934955016) (lf 17249050849) (lf 17249050849))) (node (node (lf 12013723795) (lf 8265042144118633463824) (lf 8560181064089500958776) (lf 12013723795)) (node (lf 68723570810909) (lf 1080987067548958766) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1004410478975811604) (lf 942187) (lf 942187)) (node (lf 3424553) (lf 127550328487948) (lf 3424553) (lf 3424553))) (node (node (lf 33537050976269) (lf 100063611633688) (lf 1044953873959944260) (lf 33537050976269)) (node (lf 57729259987013) (lf 9298059835337991585850) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 122608700391484) (lf 8255266859) (lf 8255266859)) (node (lf 3391835) (lf 828743699055067156) (lf 3391835) (lf 3391835)))) (node (node (node (lf 873778601320824964) (lf 16106455075) (lf 828753598149492774) (lf 873778601320824964)) (node (lf 10994736881380117200906) (lf 7379562406379015110684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 119860458618970) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 801715503818178568) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 702640709391581200) (lf 7305739413381651562546) (lf 15944059559947)) (node (lf 9076653868811560468630) (lf 981890277923356712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 945830694914506760) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 1044909887320457224) (lf 3326211) (lf 3326211))) (node (node (lf 810733704834072708) (lf 8265123208911926280208) (lf 8560280143281303289912) (lf 810733704834072708)) (node (lf 70922862567481) (lf 1008918478797406260) (lf 70922862567481) (lf 70922862567481)) (node (lf 860261) (lf 105013293449236) (lf 860261) (lf 860261)) (node (lf 3277107) (lf 990893079265738764) (lf 3277107) (lf 3277107))) (node (node (lf 778273) (lf 131954817695768) (lf 990902974870585418) (lf 778273)) (node (lf 128107668906181) (lf 900825486644019264) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 107758515519556) (lf 16175194347) (lf 16175194347)) (node (lf 3178857) (lf 972875385979420692) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617319431) (lf 1135014320695902262) (lf 1044953871946678310) (lf 2617319431)) (node (lf 16174817425) (lf 963882480913006620) (lf 16174817425) (lf 16174817425)) (node (lf 6241689621) (lf 1080987069696442446) (lf 6241689621) (lf 6241689621)) (node (lf 16980590812) (lf 7231790284410349322248) (lf 16980590812) (lf 16980590812))) (node (node (lf 11745239183) (lf 981863889644093456) (lf 8560181060790966075442) (lf 11745239183)) (node (lf 66524279119897) (lf 138552156323880) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 14965620748) (lf 139103053652125) (lf 139103053652125)) (node (lf 3375377) (lf 118756383260680) (lf 3375377) (lf 3375377))) (node (node (lf 12282159239) (lf 1008892084880637976) (lf 118760812396604) (lf 12282159239)) (node (lf 1630403) (lf 7600923349557583544374) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 12818284586) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 990899676335603724) (lf 3473729) (lf 3473729))) (node (node (lf 1564823) (lf 1008923970718318616) (lf 990910679370924114) (lf 1564823)) (node (lf 129206509478091) (lf 1080981571198697536) (lf 129206509478091) (lf 129206509478091)) (node (lf 942131) (lf 108858027147334) (lf 942131) (lf 942131)) (node (lf 3252619) (lf 945837291111677972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666164743) (lf 123158994116704) (lf 5369200682) (lf 22541666164743)) (node (lf 1089973376486105234) (lf 1080983767806066716) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8191327264458147414166) (lf 1008926171352268890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056415) (lf 891787497708011528) (lf 2056415) (lf 2056415))) (node (node (lf 10035389081661512728584) (lf 7084387473004291375120) (lf 118759604322360) (lf 10035389081661512728584)) (node (lf 94905178124558541550665754) (lf 138554572242984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 14967046156) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 81369229328396) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 138546786926616) (lf 891820483728162884) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 1080981570527608886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 882810542271004722) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162443) (lf 118761349333004) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 837755296490520604) (lf 12953329821) (lf 12953329821)) (node (lf 120960038027460) (lf 1008918480139583560) (lf 120960038027460) (lf 120960038027460)) (node (lf 991285) (lf 111057922941002) (lf 991285) (lf 991285)) (node (lf 138551552344099) (lf 8560181044298291658772) (lf 138551552344099) (lf 138551552344099))))) (node (node (node (node (lf 548875) (lf 900827138327379996) (lf 91263491981350) (lf 548875)) (node (lf 126455515504774) (lf 6863008536317934354460) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535523123217) (lf 981897982155374670) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872528070710259417144) (lf 127557845188703) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 109960827576454) (lf 702640708586242064) (lf 111057922768938) (lf 109960827576454)) (node (lf 93696104730989123407757334) (lf 131953609588776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 860288693024784392) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248821441) (lf 7748461248061741924360) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161436819) (lf 927853683088670736) (lf 909828287046959160) (lf 14161436819)) (node (lf 11658900736126696718364) (lf 7084387492795500675124) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892581) (lf 81370236452884) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 891810587452260364) (lf 3162411) (lf 3162411))) (node (node (lf 85837127537679366701088780) (lf 131953878056984) (lf 1044942872938086468) (lf 85837127537679366701088780)) (node (lf 57729259986953) (lf 1135019268766662714) (lf 57729259986953) (lf 57729259986953)) (node (lf 137454927306954) (lf 6375997500) (lf 137454927306954) (lf 137454927306954)) (node (lf 3375457) (lf 909808493555695636) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 1008913530592428078) (lf 1044926379994873894) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 8265006121918684200988) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 1135030265090900064) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2072701) (lf 891787497707765768) (lf 2072701) (lf 2072701))) (node (node (lf 1206973497100812292) (lf 7379400270195359711248) (lf 882803388063383602) (lf 1206973497100812292)) (node (lf 66524279136309) (lf 1135012667535654952) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321693) (lf 990866691188293640) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 7748515291257270468616) (lf 3227913) (lf 3227913))) (node (node (lf 810733704834072708) (lf 1080987065535692816) (lf 107757508788284) (lf 810733704834072708)) (node (lf 96718788228421268288241696) (lf 927840487338524724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 827461) (lf 860285396503117862) (lf 827461) (lf 827461)) (node (lf 3424567) (lf 108856349261836) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 117661435084824) (lf 1044953874362597450) (lf 778263)) (node (lf 1044953874296258756) (lf 981896881838440512) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943823) (lf 118760409915460) (lf 16040943823) (lf 16040943823)) (node (lf 3178861) (lf 828743699323617300) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134560903) (lf 1008913531397734458) (lf 945853783786012714) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 112160655999004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 47834326425623) (lf 1135039061318139982) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056863) (lf 972858892499451912) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 1134986279256391696) (lf 118759201833010) (lf 11745222791)) (node (lf 66524279021593) (lf 113257751363624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763637916) (lf 14965768204) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3490067) (lf 8117513223126915891208) (lf 3490067) (lf 3490067))) (node (node (lf 13745439023113) (lf 98959536488472) (lf 14496170044) (lf 13745439023113)) (node (lf 11953940559313576148996) (lf 9298023804341949300790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 108864469516330) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 990900775847247884) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627507527822) (lf 1008926169741606936) (lf 1044956067077619804) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 1080983770221985856) (lf 129206375243915) (lf 129206375243915)) (node (lf 7718199347) (lf 118760544133190) (lf 7718199347) (lf 7718199347)) (node (lf 3506553) (lf 7305793440084505690132) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541666230281) (lf 981897981551394894) (lf 891820483057057834) (lf 22541666230281)) (node (lf 3825639475) (lf 9298167905236374257692) (lf 3825639475) (lf 3825639475)) (node (lf 123709622509769) (lf 1135026961187274842) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023615) (lf 1044909887320309768) (lf 2023615) (lf 2023615))) (node (node (lf 1204243) (lf 1080966174814453776) (lf 7305793459875714990136) (lf 1204243)) (node (lf 137451705688242) (lf 7084387489496965791790) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345474265) (lf 12818677772) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490077) (lf 81371108376588) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 837768490630152216) (lf 972888583340376132) (lf 10537361547)) (node (lf 113812943986823) (lf 9298167919530025418806) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957033582820) (lf 118760075051058) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539279) (lf 14496399372) (lf 3539279) (lf 3539279))) (node (node (lf 15101075617) (lf 963856087935942684) (lf 15101075617) (lf 15101075617)) (node (lf 14765629636) (lf 8043708267617806041160) (lf 14765629636) (lf 14765629636)) (node (lf 8121147507) (lf 14496292944) (lf 8121147507) (lf 8121147507)) (node (lf 112163273441296) (lf 8560199058696801173524) (lf 112163273441296) (lf 112163273441296))))) (node (node (node (node (lf 1204357) (lf 1008913529384468508) (lf 801731997163995174) (lf 1204357)) (node (lf 57728185999399) (lf 9297978754052024352796) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396644407632502259728) (lf 1135020369486250062) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8255332411) (lf 14967046252) (lf 8255332411) (lf 8255332411))) (node (node (lf 1812045835) (lf 864770297587499024) (lf 127550328799274) (lf 1812045835)) (node (lf 101717107859607) (lf 112162668757032) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 828737105475076104) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 131955086721040) (lf 101162318168120) (lf 29139004497941)) (node (lf 516151) (lf 9297996781644673400884) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 118760074805268) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 990889780730806284) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682645) (lf 927847081589604376) (lf 108858899562566) (lf 121506840682645)) (node (lf 57729796874249) (lf 1080987068354265146) (lf 57729796874249) (lf 57729796874249)) (node (lf 200119438647402) (lf 14497079356) (lf 200119438647402) (lf 200119438647402)) (node (lf 3490145) (lf 1044916484390076436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1008913530995081268) (lf 882796793678037030) (lf 10000343173)) (node (lf 16040452263) (lf 918844285615931420) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 8265105228598277226574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389500989) (lf 118756382703624) (lf 8389500989) (lf 8389500989))) (node (node (lf 1171471) (lf 8264843985735028801552) (lf 1044932977064640562) (lf 1171471)) (node (lf 31339772715033) (lf 131954817695784) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 105012488142856) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391755) (lf 882780301003620360) (lf 3391755) (lf 3391755))) (node (node (lf 1677910023) (lf 1135039057157390352) (lf 1044942872669356092) (lf 1677910023)) (node (lf 17248559289) (lf 1080987067951611956) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3178813) (lf 14496006156) (lf 3178813) (lf 3178813))) (node (node (lf 1319055) (lf 13691191320) (lf 990907372917112912) (lf 1319055)) (node (lf 1044953874296258696) (lf 1135019269169315904) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040714415) (lf 1044942872669577284) (lf 16040714415) (lf 16040714415)) (node (lf 3309933) (lf 7748461254658811691028) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355835527) (lf 927851487487967304) (lf 909828284765110314) (lf 13355835527)) (node (lf 102816619602099) (lf 1080977170736201756) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 9298140915524447191126) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138689183988937637950) (lf 6789149491433807593480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187857) (lf 1080962876279521296) (lf 990910677223440434) (lf 1187857)) (node (lf 12416630964) (lf 1008926169741606952) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 108858027065356) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 990866692060708872) (lf 3277077) (lf 3277077))) (node (node (lf 84626873552489231146975240) (lf 109955994943512) (lf 118761349333052) (lf 84626873552489231146975240)) (node (lf 918844288368394372) (lf 1008918478931623990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266164902) (lf 122609103093802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293509) (lf 118760812396556) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 131956428505112) (lf 6509830173) (lf 6509830173)) (node (lf 129207314768011) (lf 1008911877701107776) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 108858899685446) (lf 16846315699) (lf 16846315699)) (node (lf 3391869) (lf 972885281584218132) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79790579942186610048679940) (lf 1135020368882270286) (lf 118760409694250) (lf 79790579942186610048679940)) (node (lf 33538930286613) (lf 837765192095219752) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564376776) (lf 138554572243064) (lf 14564376776) (lf 14564376776)) (node (lf 2105473) (lf 7305712368694143107080) (lf 2105473) (lf 2105473))) (node (node (lf 5570224147) (lf 8043645186436697161744) (lf 972885284000137272) (lf 5570224147)) (node (lf 35738222026781) (lf 918844286823890990) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 1004393986301149204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473695) (lf 1044926379994693644) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 131953475354648) (lf 990899676335702084) (lf 14698111123)) (node (lf 118211393151111) (lf 918839889582620730) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033566408) (lf 105015709139000) (lf 131957033566408) (lf 131957033566408)) (node (lf 3293521) (lf 6567788569145960087572) (lf 3293521) (lf 3293521))) (node (node (lf 417827) (lf 1134992876326158364) (lf 417827) (lf 417827)) (node (lf 44535523106831) (lf 9298086864632337252424) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896951) (lf 127550328922192) (lf 7986896951) (lf 7986896951)) (node (lf 131951059558416) (lf 990873288056635412) (lf 131951059558416) (lf 131951059558416)))))) (node (node (node (node (node (lf 90117) (lf 16106676248) (lf 8560235087493820203028) (lf 90117)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 9298140907827865796680) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781975) (lf 990907373118521426) (lf 16577781975) (lf 16577781975))) (node (node (lf 79791760605869320014209028) (lf 1008926176385433690) (lf 108857020432426) (lf 79791760605869320014209028)) (node (lf 101716973740181) (lf 131953475354664) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 120959097626716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 8560090965708674318344) (lf 8658034753) (lf 8658034753))) (node (node (lf 10403094675) (lf 918844284810625040) (lf 7748524324844804292664) (lf 10403094675)) (node (lf 35738221977629) (lf 1080977171944161326) (lf 35738221977629) (lf 35738221977629)) (node (lf 827459) (lf 105013293056020) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 5369053196) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 927841584031383576) (lf 8560235113882099269700) (lf 1286173)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 122607895412792) (lf 7315742763) (lf 7315742763)) (node (lf 3490135) (lf 972868788909555732) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 107214866432040) (lf 972878685722312742) (lf 1204363)) (node (lf 10920940896786378440712) (lf 1080966175619760156) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7718264915) (lf 1135024767532761174) (lf 7718264915) (lf 7718264915)) (node (lf 16980598971) (lf 127550597431391) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624270987) (lf 131951059206160) (lf 120953527566378) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 900825483422728232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 74773166686216) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 945830694041911304) (lf 3285391) (lf 3285391))) (node (node (lf 83417800140907063963435012) (lf 1080977169930895376) (lf 990910677626093624) (lf 83417800140907063963435012)) (node (lf 1564847) (lf 1080973873811882036) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016514) (lf 1044940126843371540) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162419) (lf 891813885987192844) (lf 3162419) (lf 3162419))) (node (node (lf 120956816408724) (lf 112163608395800) (lf 1044943972449714246) (lf 120956816408724)) (node (lf 128107668906183) (lf 918844288031850560) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927759) (lf 891820484734795844) (lf 7449927759) (lf 7449927759)) (node (lf 3228003) (lf 7305712375291212873748) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1613957) (lf 981891933365026870) (lf 1044926379995037734) (lf 1613957)) (node (lf 1581201) (lf 900805695434719260) (lf 1581201) (lf 1581201)) (node (lf 5570600981) (lf 1080983771161509966) (lf 5570600981) (lf 5570600981)) (node (lf 17181942010) (lf 6567707497755597504520) (lf 17181942010) (lf 17181942010))) (node (node (lf 5301985295) (lf 864770297587630096) (lf 972885283597484082) (lf 5301985295)) (node (lf 66524816023605) (lf 123158993305640) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218701) (lf 122605478772748) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260685) (lf 972888579313844232) (lf 3260685) (lf 3260685))) (node (node (lf 5838921751) (lf 864776894657298456) (lf 1044943972181000252) (lf 5838921751)) (node (lf 614467) (lf 7084387493895012302902) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 122606687453222) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 107757508788236) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 113257751363608) (lf 1044956066809086032) (lf 1564827)) (node (lf 12175328513094792527882) (lf 9298086860234290741312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771)) (node (lf 3195253) (lf 882786895388966932) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1122313) (lf 117661435977814) (lf 101162317971498) (lf 1122313)) (node (lf 837769598330101906) (lf 963856090218020892) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804116164807) (lf 1135039061855010902) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105535) (lf 828737101985300488) (lf 2105535) (lf 2105535))) (node (node (lf 44532435656713) (lf 1080963975791165456) (lf 909828284765143096) (lf 44532435656713)) (node (lf 33539064487963) (lf 123153356161064) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827031) (lf 122609640030220) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 81367887151116) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345582600) (lf 123151745089560) (lf 1044956066809086012) (lf 10330428900450345582600)) (node (lf 47834058006599) (lf 8265069186607118663734) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 122610311200810) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 120952453726220) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 138546787581976) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 927853686846767176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1024121) (lf 118760812568650) (lf 1024121) (lf 1024121)) (node (lf 3506559) (lf 891794095449096212) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 90119) (lf 878301993364799516) (lf 990873289130475540) (lf 90119)) (node (lf 127005875298439) (lf 1080962877084827676) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998018190) (lf 131954818089032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147497) (lf 122609640243282) (lf 8121147497) (lf 8121147497))) (node (node (lf 900799099506311300) (lf 1135030264486920288) (lf 118760812396586) (lf 900799099506311300)) (node (lf 1499191) (lf 900819985864507432) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 666607518017028104) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050817) (lf 7305739390291907379208) (lf 17249050817) (lf 17249050817))) (node (node (lf 14161207443) (lf 1080973871395962896) (lf 891813888537444408) (lf 14161207443)) (node (lf 11658630518499585720348) (lf 131953073258542) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 876611) (lf 891794096455729172) (lf 876611) (lf 876611)) (node (lf 3457321) (lf 7248101388) (lf 3457321) (lf 3457321))) (node (node (lf 51129237020685) (lf 1135007169977434136) (lf 118760410021956) (lf 51129237020685)) (node (lf 40136939708425) (lf 1008918479200059450) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 108864469516348) (lf 7181262891) (lf 7181262891)) (node (lf 3490139) (lf 81367887331348) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 16106676264) (lf 882796790993616934) (lf 1089541)) (node (lf 1433647) (lf 918839887569354780) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1135026966556016730) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 828737101985054728) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559941) (lf 6641530507245635469328) (lf 828760193340211250) (lf 15944059559941)) (node (lf 1515577) (lf 1008911876090232872) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1004418174752014344) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 74774038937608) (lf 3350935) (lf 3350935))) (node (node (lf 85771907383428) (lf 1080983767000760336) (lf 990893080339775544) (lf 85771907383428)) (node (lf 70922862567457) (lf 131955087015988) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047258181) (lf 81371108990996) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 1044936275599491084) (lf 3309875) (lf 3309875))) (node (node (lf 221207) (lf 109959216431128) (lf 1044946171204337738) (lf 221207)) (node (lf 119310502109321) (lf 9298059838636526469184) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 945863686705791044) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 8117369114535909539860) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 112163273785402) (lf 1044926380263669798) (lf 4764803079)) (node (lf 131954281660560) (lf 981896879422521372) (lf 131954281660560) (lf 131954281660560)) (node (lf 761877) (lf 1008919574282502222) (lf 761877) (lf 761877)) (node (lf 17181941980) (lf 7305577260705321746440) (lf 17181941980) (lf 17181941980))) (node (node (lf 13892722831) (lf 1008885487810969616) (lf 891810590002561074) (lf 13892722831)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232520908) (lf 105015306240012) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3440913) (lf 1044909887320621064) (lf 3440913) (lf 3440913))) (node (node (lf 14429642887) (lf 131951864545304) (lf 1044946171204288572) (lf 14429642887)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 107764957872170) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 1044942872669356044) (lf 3506497) (lf 3506497))) (node (node (lf 1826967) (lf 131955757334552) (lf 8560280157574954451026) (lf 1826967)) (node (lf 113813212455051) (lf 963875881427320896) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896979) (lf 122608834707526) (lf 7986896979) (lf 7986896979)) (node (lf 3375481) (lf 118757188403220) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13745036271621) (lf 16107798723) (lf 14496006186) (lf 13745036271621)) (node (lf 1089973376620322962) (lf 981870488727535644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571222) (lf 9298167939321234718810) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056383) (lf 909801896485928968) (lf 2056383) (lf 2056383))) (node (node (lf 9731956873) (lf 918836588229115920) (lf 990893079265771576) (lf 9731956873)) (node (lf 94905178124558541550600218) (lf 138546787581992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 120952655151116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 945837291111350284) (lf 3375389) (lf 3375389))) (node (node (lf 3959644179) (lf 112161863352344) (lf 972886384317087812) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 8265123229802647207990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 891817741525762098) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195211) (lf 1044950569250865164) (lf 3195211) (lf 3195211))) (node (node (lf 15100813469) (lf 864776894657396764) (lf 15100813469) (lf 15100813469)) (node (lf 13758972100) (lf 131955087179848) (lf 13758972100) (lf 13758972100)) (node (lf 1024053) (lf 122609103372362) (lf 1024053) (lf 1024053)) (node (lf 878287698908119056) (lf 891794097328144404) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163273539612) (lf 909818389160345638) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 7379517370382741323804) (lf 126456052375686) (lf 126456052375686)) (node (lf 53331750412305) (lf 1008919579919646798) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056315) (lf 127558315868264) (lf 2056315) (lf 2056315))) (node (node (lf 109960827576452) (lf 79167521751056) (lf 115454224498730) (lf 109960827576452)) (node (lf 101717107957927) (lf 100063611633704) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 105012487749640) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157563658807279808) (lf 972878683709046792) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 7748434236364146507923) (lf 963882480107700240) (lf 945857082321141816) (lf 7748434236364146507923)) (node (lf 1564735) (lf 7379535397975390371892) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 122605479264276) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 909824986230177804) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280084) (lf 1135009369000722456) (lf 909835983628353606) (lf 85837127663781805736280084)) (node (lf 57729796874309) (lf 1080977172749467706) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639378441399517284) (lf 14965932092) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408225) (lf 81369229508628) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 131954482987054) (lf 91266713354278) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 1080969474154692636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 16107798648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615677) (lf 909801896485683208) (lf 8389615677) (lf 8389615677))) (node (node (lf 1206980094371930122) (lf 918820095554453520) (lf 97861904072754) (lf 1206980094371930122)) (node (lf 35737953558569) (lf 112163608395816) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 1004423672310235144) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 972885280778911752) (lf 3260681) (lf 3260681))) (node (node (lf 98966516703364) (lf 1008885489422041104) (lf 945863679390810172) (lf 98966516703364)) (node (lf 11806492703664705601568) (lf 963869284357554228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 860288695038050342) (lf 15638241477) (lf 15638241477)) (node (lf 3506487) (lf 111055640952844) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 119860458373144) (lf 118760812675146) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 1008918479602712640) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 122610043617348) (lf 16040943791) (lf 16040943791)) (node (lf 3195245) (lf 7231952420594004721684) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208302727) (lf 112163273834560) (lf 101159096746026) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 1135019266753396764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672326) (lf 1135020364117508174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007735) (lf 8117233999950018412552) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 918829991159250960) (lf 990889780731052082) (lf 13892706439)) (node (lf 106115288719541) (lf 1008923970718318632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232406172) (lf 107764957872140) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3178773) (lf 990910674404868104) (lf 3178773) (lf 3178773))) (node (node (lf 31337759301641) (lf 100059182333976) (lf 120952453726268) (lf 31337759301641)) (node (lf 125907840344261) (lf 918844287360761910) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 111055640977450) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1044943972181000204) (lf 3195205) (lf 3195205))) (node (node (lf 2214830105) (lf 131956025802776) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 981890279936835648) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 990900776048754758) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 7453367392674450538516) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40133852274697) (lf 1008919579315667022) (lf 909834881834975274) (lf 40133852274697)) (node (lf 33538661834773) (lf 131951865298972) (lf 33538661834773) (lf 33538661834773)) (node (lf 123159866687688) (lf 131956428701792) (lf 123159866687688) (lf 123159866687688)) (node (lf 1958111) (lf 6789203534629336137736) (lf 1958111) (lf 1958111))) (node (node (lf 3422724115) (lf 9297996761853464100880) (lf 7453367412465659838520) (lf 3422724115)) (node (lf 1126004372998078618) (lf 9297996778346138517550) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890961569) (lf 7248535564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522845) (lf 828753594659684364) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 864790088797028376) (lf 909834884116725828) (lf 12550643867)) (node (lf 127008023060679) (lf 131953610129462) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 1044940128856637490) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178833) (lf 1044956066809085964) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062800) (lf 1008892084880736284) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1695823) (lf 8265069196502723313736) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 14967046224) (lf 8121147479) (lf 8121147479)) (node (lf 981891930814890000) (lf 909808495837659156) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1597573) (lf 131954482839580) (lf 801731998506172454) (lf 1597573)) (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513254010252492816) (lf 981902380201885782) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885787659) (lf 900799095143333904) (lf 7248412714) (lf 2885787659)) (node (lf 135802102669479) (lf 1008908577555300392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 891787499385962504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 882780298319200264) (lf 3219847) (lf 3219847))) (node (node (lf 1946361877) (lf 112159850692624) (lf 972892980581646392) (lf 1946361877)) (node (lf 516143) (lf 7379562419573154644020) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 118757188689940) (lf 1990887) (lf 1990887)) (node (lf 3326251) (lf 1044932977064558604) (lf 3326251) (lf 3326251))) (node (node (lf 87971467575444) (lf 1008911876090232856) (lf 972892981521170502) (lf 87971467575444)) (node (lf 12101532526851584983048) (lf 9298167921729048674362) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1639378441399517284) (lf 122610311200828) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3514795) (lf 81371108556820) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122437) (lf 107214464286772) (lf 891803991053746214) (lf 1122437)) (node (lf 1071961176664227982) (lf 7600959364060951412764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241804357) (lf 1080981572138221646) (lf 6241804357) (lf 6241804357)) (node (lf 8389369917) (lf 990866690986311688) (lf 8389369917) (lf 8389369917))) (node (node (lf 1140973575) (lf 1080949682139791376) (lf 97863783120946) (lf 1140973575)) (node (lf 66524279136297) (lf 109959216431144) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 74774039224328) (lf 123709890977949) (lf 123709890977949)) (node (lf 3457291) (lf 891787498379329544) (lf 3457291) (lf 3457291))) (node (node (lf 3691192343) (lf 1134986279257047056) (lf 107759387836476) (lf 3691192343)) (node (lf 1153027620231119008) (lf 1008905280631341108) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 1004413778718703654) (lf 7449944167) (lf 7449944167)) (node (lf 3244349) (lf 120952453562380) (lf 3244349) (lf 3244349))) (node (node (lf 1564833) (lf 138552156323864) (lf 115455969345616) (lf 1564833)) (node (lf 1044953874296242312) (lf 8043708263219759530048) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855513644349823500462) (lf 107759387836479) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342701) (lf 972878684514353172) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208417415) (lf 963880284506996808) (lf 101160438923306) (lf 11208417415)) (node (lf 100617462112403) (lf 927827293198991388) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 1080987070233313366) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105595) (lf 747672308961034248) (lf 2105595) (lf 2105595))) (node (node (lf 44531361898509) (lf 810727105817378832) (lf 118759202062386) (lf 44531361898509)) (node (lf 12886417590) (lf 131956025802792) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 122608834625548) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 1044909887589253128) (lf 3293461) (lf 3293461))) (node (node (lf 10330320810210796666888) (lf 13690535960) (lf 1044950569250865212) (lf 10330320810210796666888)) (node (lf 8412634141899923931268) (lf 131955087032374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 6375997482) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 1044946171204288524) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 123153356161048) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 9298167925027583557696) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16309182643) (lf 122608834936902) (lf 16309182643) (lf 16309182643)) (node (lf 3416479) (lf 8117450179329202356244) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 981902379597906006) (lf 990899676335603754) (lf 79791760533807327459983364)) (node (lf 4094107701) (lf 131953072652328) (lf 4094107701) (lf 4094107701)) (node (lf 123159866687688) (lf 105013293342740) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658067577) (lf 7453286321284087955464) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422773267) (lf 8265006115321614434320) (lf 8117450199120411656248) (lf 3422773267)) (node (lf 68723839311931) (lf 7600959373956556062766) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 122605478952980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 101158828195852) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 98964099989528) (lf 1044942872669454404) (lf 12550627467)) (node (lf 8486466157489772093634) (lf 7600923351756606799930) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 101161445752888) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 747678906030800916) (lf 3342673) (lf 3342673))) (node (node (lf 1482885) (lf 6862972507520915324956) (lf 1482885) (lf 1482885)) (node (lf 61028197556295) (lf 8265105225299742343240) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 7248535632) (lf 7986798647) (lf 7986798647)) (node (lf 107212852920344) (lf 1044916484390387732) (lf 107212852920344) (lf 107212852920344)))))) (node (node (node (node (node (lf 155653) (lf 16107724824) (lf 990910675210174484) (lf 155653)) (node (lf 30239724216359) (lf 7379508363183486566428) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 1080987069293789256) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 1004423677276291154) (lf 16577781943) (lf 16577781943))) (node (node (lf 110510650499207) (lf 131956026663002) (lf 1044943972181000234) (lf 110510650499207)) (node (lf 12148170901) (lf 98964099989544) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357895706) (lf 127556167467103) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 801715507710803976) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013707411) (lf 7896107262643771342864) (lf 972886383511781432) (lf 12013707411)) (node (lf 68723839311925) (lf 1080981569990737966) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 882810540257738772) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 14495858700) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1008906378532012056) (lf 945863681135755332) (lf 15944730714125)) (node (lf 1646665) (lf 918844287629197370) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 107764957872188) (lf 7449960523) (lf 7449960523)) (node (lf 3539287) (lf 747678909252026388) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 109964249595944) (lf 8117396146029278461990) (lf 1597579)) (node (lf 1333122668064743432) (lf 837755300651417628) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 63227757748243) (lf 1008926176989413466) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315739) (lf 666607512983797768) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624369291) (lf 79172890460176) (lf 828760191998033970) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 112163071459368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 122604673957896) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293443) (lf 118756383096840) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 8265105194513416765456) (lf 1044953873154637880) (lf 99516339626131)) (node (lf 1581121) (lf 900818889574252596) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1044916484390510612) (lf 1876069) (lf 1876069)) (node (lf 3195187) (lf 101160438923276) (lf 3195187) (lf 3195187))) (node (node (lf 120957017759892) (lf 981894675969933336) (lf 945866977925791818) (lf 120957017759892)) (node (lf 119310502125705) (lf 8043681241621995257920) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927727) (lf 1004411581708681284) (lf 7449927727) (lf 7449927727)) (node (lf 3309923) (lf 7453286327881157722132) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 91266713518118) (lf 1105927)) (node (lf 1974465) (lf 9298059818845317169180) (lf 1974465) (lf 1974465)) (node (lf 679957) (lf 981897976518230094) (lf 679957) (lf 679957)) (node (lf 140754468946140) (lf 6789068426640514777096) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731956875) (lf 900799095143464976) (lf 8560172053591711318066) (lf 9731956875)) (node (lf 31339638497305) (lf 16107798568) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890863261) (lf 105014500835340) (lf 123709890863261) (lf 123709890863261)) (node (lf 3293453) (lf 909801898767892488) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 900805692213133336) (lf 108858899480636) (lf 12282159251)) (node (lf 680003) (lf 9297996782744185028662) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 101159298072618) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 945863679390810124) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 1135020364117164056) (lf 120953527566416) (lf 1826971)) (node (lf 12175328519691862294538) (lf 8043744292016778559552) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 974963) (lf 1004413780866187334) (lf 974963) (lf 974963)) (node (lf 3277173) (lf 891794094777925652) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13745036271623) (lf 119860459233370) (lf 107756703416362) (lf 13745036271623)) (node (lf 1089973376620331187) (lf 9298122869240100470812) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804116066455) (lf 1135024762164019286) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056439) (lf 74770817564680) (lf 2056439) (lf 2056439))) (node (node (lf 10035172900632860393480) (lf 819734305072136208) (lf 101160438956088) (lf 10035172900632860393480)) (node (lf 67624059232307) (lf 1135030259721961512) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 14497079308) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 882786895388639244) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 16106455064) (lf 120953527566396) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 1080977172481032246) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 127556167467050) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342663) (lf 127550328799244) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 810733698323644444) (lf 6510092321) (lf 6510092321)) (node (lf 121509793849541) (lf 963882483865796680) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389599285) (lf 122610043666506) (lf 8389599285) (lf 8389599285)) (node (lf 3539327) (lf 7748524305053594992660) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155655) (lf 878304192388087836) (lf 1044916484659019796) (lf 155655)) (node (lf 100067236438150) (lf 810733702887145500) (lf 100067236438150) (lf 100067236438150)) (node (lf 8781650092016033906830) (lf 1135039060915486792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8658034793) (lf 120960775348316) (lf 8658034793) (lf 8658034793))) (node (node (lf 900799099506311300) (lf 16107724920) (lf 990902974870536234) (lf 900799099506311300)) (node (lf 31339772796967) (lf 112162400288808) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1004384089891045384) (lf 138003542139083) (lf 138003542139083)) (node (lf 17248952545) (lf 7453313342881852227592) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013756563) (lf 900799098364952592) (lf 7748542339243313807416) (lf 12013756563)) (node (lf 11658900736126696767540) (lf 1135039059170656302) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 942115) (lf 1004411578487455764) (lf 942115) (lf 942115)) (node (lf 3506473) (lf 828760191729549324) (lf 3506473) (lf 3506473))) (node (node (lf 51131384569877) (lf 864793387331960856) (lf 8560280149878373056580) (lf 51131384569877)) (node (lf 57729796874311) (lf 131955087065146) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 122609103093820) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 882786895388819476) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 138551552344104) (lf 91264834306086) (lf 872488965)) (node (lf 25841409253391) (lf 7600923335263932383260) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 131956429389920) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 74770817318920) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 6862891436130552741904) (lf 972878686527619122) (lf 9887580933094851559428)) (node (lf 31339772813353) (lf 131954280759336) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 118756383383560) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 7305793433487435923464) (lf 3178761) (lf 3178761))) (node (node (lf 98966516703378) (lf 981863891657768976) (lf 1044936275868319800) (lf 98966516703378)) (node (lf 11806208975238779568160) (lf 112162266611764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 893029) (lf 122605479493652) (lf 893029) (lf 893029)) (node (lf 3326259) (lf 101162317971468) (lf 3326259) (lf 3326259))) (node (node (lf 778267) (lf 1135017065582231576) (lf 111057922818122) (lf 778267)) (node (lf 128106595131529) (lf 927853686309896256) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194319) (lf 945863680263340100) (lf 16175194319) (lf 16175194319)) (node (lf 3309929) (lf 8560090972305744085012) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 963877535123947578) (lf 882803388063301674) (lf 4765048839)) (node (lf 1466419) (lf 1008918477186793500) (lf 1466419) (lf 1466419)) (node (lf 565269) (lf 9298167932724164952142) (lf 565269) (lf 565269)) (node (lf 1056891) (lf 666607517010395144) (lf 1056891) (lf 1056891))) (node (node (lf 11745222795) (lf 131951059337232) (lf 909824986633027634) (lf 11745222795)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197264028) (lf 105015708942348) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457297) (lf 74774039101448) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 85769960259608) (lf 111057922768956) (lf 14429905047)) (node (lf 1728707) (lf 1080969475899523126) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 107758515421226) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 107759387836428) (lf 3522881) (lf 3522881))) (node (node (lf 1564815) (lf 117655797940248) (lf 120960775454812) (lf 1564815)) (node (lf 129207314784459) (lf 9298122889031309770816) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896947) (lf 945864779774967878) (lf 7986896947) (lf 7986896947)) (node (lf 3424633) (lf 1044916484390223892) (lf 3424633) (lf 3424633)))) (node (node (node (lf 22541129293829) (lf 13691805816) (lf 120952453562410) (lf 22541129293829)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 131956026048602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023663) (lf 74772159741960) (lf 2023663) (lf 2023663))) (node (node (lf 10805715081) (lf 8043618164838932889616) (lf 1044936275599523896) (lf 10805715081)) (node (lf 138001260109979) (lf 6863008546213539004462) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095471648) (lf 122610311200780) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3391773) (lf 118757188075532) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 131953072652312) (lf 8560181070686570725444) (lf 6107389979)) (node (lf 118211393167559) (lf 1080987068085829686) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789388489) (lf 97862910869554) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244363) (lf 120960775323660) (lf 3244363) (lf 3244363))) (node (node (lf 12953329809) (lf 900805692213231644) (lf 12953329809) (lf 12953329809)) (node (lf 14765629642) (lf 112163608789064) (lf 14765629642) (lf 14765629642)) (node (lf 13724936103172049240116) (lf 115455096930384) (lf 13724936103172049240116) (lf 13724936103172049240116)) (node (lf 900799095143686160) (lf 7748542319452104507412) (lf 900799095143686160) (lf 900799095143686160))))) (node (node (node (node (lf 1106053) (lf 963877533110681628) (lf 91264834158630) (lf 1106053)) (node (lf 1035927981531652230) (lf 918834390011133980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 131955221430350) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389615707) (lf 14497079404) (lf 8389615707) (lf 8389615707))) (node (node (lf 1138699) (lf 810727101253746704) (lf 14496170026) (lf 1138699)) (node (lf 101717107957911) (lf 1135007169977434152) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 882810539452432392) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 8117396129536604045320) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 981896878617214992) (lf 118759604486200) (lf 1220629)) (node (lf 532543) (lf 918836590645035060) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 945837291984273428) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 97861903990796) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280076) (lf 900825483422728216) (lf 118760544010310) (lf 85837127663781805736280076)) (node (lf 44535120437257) (lf 8265123232001670463546) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 115455096930364) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440993) (lf 118757188255764) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 7748515307749944885286) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 864776898415689756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 138554572898428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8658067517) (lf 74772159496200) (lf 8658067517) (lf 8658067517))) (node (node (lf 1206980094170578948) (lf 7895909104260166680592) (lf 118759201669170) (lf 1206980094170578948)) (node (lf 35737953558553) (lf 981894675969933352) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369885) (lf 1044940126038065160) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 8117450172732132589576) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 9298167898639304491024) (lf 118760409694268) (lf 1237015)) (node (lf 11806492703664705568800) (lf 8265123228703135580212) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 105014501015590) (lf 1908965) (lf 1908965)) (node (lf 3359035) (lf 5369200652) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 123158993305624) (lf 1044946171472969802) (lf 1319067)) (node (lf 1044945627757707400) (lf 131955087114304) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055)) (node (lf 3244397) (lf 7305739396888977145876) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355786375) (lf 131954483134528) (lf 882806686598234154) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 8043708243428550230044) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 8265123247394833252438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974959) (lf 8559955857719852957704) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 1080959577744588816) (lf 1044932977064804402) (lf 13892968591)) (node (lf 105565532897460) (lf 131955757334568) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 107758515421196) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1044953869933412360) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 102258474024984) (lf 127550328799292) (lf 18143619751945)) (node (lf 112713432342661) (lf 1080973873946099766) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 111063492804650) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 108858899480588) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 119854821228568) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 9298140903429819285568) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 1004423676470984774) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 882786896194338836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 131955220398115) (lf 107757508788266) (lf 40134926016521)) (node (lf 4094074931) (lf 1135039057962696732) (lf 4094074931) (lf 4094074931)) (node (lf 123159866687688) (lf 1135039062526099552) (lf 123159866687688) (lf 123159866687688)) (node (lf 1958079) (lf 801715504489578504) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 7379562399781945344016) (lf 882806687403638840) (lf 5570207763)) (node (lf 137451705688218) (lf 1080969475362652206) (lf 137451705688218) (lf 137451705688218)) (node (lf 141302345474209) (lf 14966161420) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359007) (lf 882796790993436684) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 112162266054680) (lf 945863679390908484) (lf 14698127515)) (node (lf 118210990497927) (lf 1135007169977974838) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 122607492759602) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211601) (lf 120953527566348) (lf 3211601) (lf 3211601))) (node (node (lf 319523) (lf 131951864643612) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 1080977173688991816) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 120952655151184) (lf 8121147447) (lf 8121147447)) (node (lf 1008913528579162128) (lf 945837291111841812) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1138823) (lf 1135014318951071772) (lf 828753594928267302) (lf 1138823)) (node (lf 57728185999369) (lf 7379535384781250838556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513262256791027728) (lf 1008923977966157910) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16980599027) (lf 120953527591004) (lf 16980599027) (lf 16980599027))) (node (node (lf 5033271307) (lf 112159849906192) (lf 120960775323690) (lf 5033271307)) (node (lf 100617327796375) (lf 131953878057000) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 891787497708158984) (lf 3227907) (lf 3227907))) (node (node (lf 1677893637) (lf 1135019265948090384) (lf 8117513249515194957880) (lf 1677893637)) (node (lf 1581247) (lf 918839889179967540) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 122610043224084) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 97863783038988) (lf 3359023) (lf 3359023))) (node (node (lf 990879889489084564) (lf 131954280759320) (lf 1044953874094161990) (lf 990879889489084564)) (node (lf 119310502125765) (lf 131953878564922) (lf 119310502125765) (lf 119310502125765)) (node (lf 200119438647396) (lf 127556167467068) (lf 200119438647396) (lf 200119438647396)) (node (lf 3539297) (lf 6789203541226405904404) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221568645) (lf 1135014320561684532) (lf 972886382303821862) (lf 13221568645)) (node (lf 1581231) (lf 8043681221830785957916) (lf 1581231) (lf 1581231)) (node (lf 761939) (lf 963883578008715342) (lf 761939) (lf 761939)) (node (lf 68726792364093) (lf 1044909887320064008) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154255887) (lf 702640714760290320) (lf 7305793456577180106802) (lf 3154255887)) (node (lf 66524279136281) (lf 1135017065582231592) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766861) (lf 122604674187272) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178765) (lf 972886380290555912) (lf 3178765) (lf 3178765))) (node (node (lf 5838675991) (lf 85764591550488) (lf 108857020432444) (lf 5838675991)) (node (lf 1597507) (lf 131953475911732) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1004423674323501094) (lf 7986815079) (lf 7986815079)) (node (lf 3277117) (lf 127550328635404) (lf 3277117) (lf 3277117))) (node (node (lf 1826977) (lf 981897974504865816) (lf 120960775323728) (lf 1826977)) (node (lf 1663051) (lf 8265069192104676802624) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 107764958199876) (lf 16175194345) (lf 16175194345)) (node (lf 3285391) (lf 8117396136133673811988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 131954818703432) (lf 118759604289578) (lf 13355901063)) (node (lf 133602945179827) (lf 9298086840443081441308) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 1008923972329013334) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105591) (lf 747672310303211528) (lf 2105591) (lf 2105591))) (node (node (lf 44531361898505) (lf 7084369458605781860368) (lf 990889781804892210) (lf 44531361898505)) (node (lf 12886417588) (lf 119854821228584) (lf 12886417588) (lf 12886417588)) (node (lf 778319) (lf 6375997452) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 81366679191564) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345598996) (lf 113254932480024) (lf 120960775323708) (lf 10330428900450345598996)) (node (lf 1026930679425286276) (lf 112162400829494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 122609640030250) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 111057922768908) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 1135030259721961496) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 131954281218112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126035163082014898) (lf 111057050402890) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3359103) (lf 8560172037099036901396) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 1008923977362178134) (lf 1044942872669356074) (lf 79791760605864921497911300)) (node (lf 3825639445) (lf 819754091852234792) (lf 3825639445) (lf 3825639445)) (node (lf 15034163400) (lf 107764958093380) (lf 15034163400) (lf 15034163400)) (node (lf 8658067553) (lf 801715505831755784) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570453523) (lf 1080969473349386256) (lf 8560172056890246201400) (lf 5570453523)) (node (lf 33539064504349) (lf 1080973873409228846) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 801722101760671764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 107756703268876) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 864791188308672536) (lf 107759387934788) (lf 14698111115)) (node (lf 7896134315035445444742) (lf 8265006138411358617658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 118760075100216) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 7231871355800711905300) (lf 3359063) (lf 3359063))) (node (node (lf 1876149) (lf 7379481341585722294300) (lf 1876149) (lf 1876149)) (node (lf 100949364644900102929465358) (lf 1080981571735568456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 118761350226002) (lf 7986667575) (lf 7986667575)) (node (lf 109964249595928) (lf 81371108868116) (lf 109964249595928) (lf 109964249595928)))))) (node (node (node (node (node (lf 286725) (lf 138551552344088) (lf 1044953870738718740) (lf 286725)) (node (lf 88859811120682653817520134) (lf 918833290499489820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 1008916275747618888) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 1044950569250971730) (lf 16577650871) (lf 16577650871))) (node (node (lf 110510650499205) (lf 1135026965952036954) (lf 111056043720746) (lf 110510650499205)) (node (lf 12416622741) (lf 1135006070465789992) (lf 12416622741) (lf 12416622741)) (node (lf 121510733439179) (lf 74773166129160) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 828737102253850632) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161191059) (lf 8043681215233716191248) (lf 8117459206319666413624) (lf 14161191059)) (node (lf 68723839311901) (lf 8265123225404600696878) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 882786897200971796) (lf 942183) (lf 942183)) (node (lf 3375401) (lf 120952453414924) (lf 3375401) (lf 3375401))) (node (node (lf 33537319477261) (lf 131953609588760) (lf 990910678431400004) (lf 33537319477261)) (node (lf 44535120453701) (lf 1080973874214535226) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 107758515421244) (lf 7449960491) (lf 7449960491)) (node (lf 3359067) (lf 801722100888190996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 119859854393384) (lf 8560118003799113007142) (lf 1597587)) (node (lf 10994736874783047434250) (lf 9297996768450533867548) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026183699) (lf 131956026736730) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315707) (lf 747672307484426248) (lf 16846315707) (lf 16846315707))) (node (node (lf 111061010333835) (lf 1134986279256260624) (lf 7231952437086679138354) (lf 111061010333835)) (node (lf 9076653869361651826838) (lf 927847081589604392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 945860934235734024) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 990866690986704904) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 1080981567977472016) (lf 118759604715576) (lf 99516339626117)) (node (lf 35738222010401) (lf 9298059832039456702516) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315726437) (lf 81371108728852) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 118759604289548) (lf 3227955) (lf 3227955))) (node (node (lf 270359) (lf 1008916274136809496) (lf 118760812445770) (lf 270359)) (node (lf 128106595147913) (lf 1080973874617188416) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 1004413780731969604) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 801722102901522452) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006706695) (lf 131954483052598) (lf 990910676418134054) (lf 1006706695)) (node (lf 1974417) (lf 927853683893977116) (lf 1974417) (lf 1974417)) (node (lf 761925) (lf 9298140911126400680014) (lf 761925) (lf 761925)) (node (lf 140754468946140) (lf 666607515668217864) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9731956871) (lf 112159850037264) (lf 882803390747803698) (lf 9731956871)) (node (lf 66524279119913) (lf 13691191336) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 12818137100) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326221) (lf 945830694042075144) (lf 3326221) (lf 3326221))) (node (node (lf 14429642899) (lf 112160655245336) (lf 111056043720764) (lf 14429642899)) (node (lf 1614019) (lf 918839889314185270) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 105015708942378) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 118760409694220) (lf 3440961) (lf 3440961))) (node (node (lf 1237135) (lf 981902372551442456) (lf 127550597431376) (lf 1237135)) (node (lf 120410416455883) (lf 8265105220901695832128) (lf 120410416455883) (lf 120410416455883)) (node (lf 942163) (lf 108864469598278) (lf 942163) (lf 942163)) (node (lf 3309941) (lf 81369229656084) (lf 3309941) (lf 3309941)))) (node (node (node (lf 22541129293831) (lf 123158993305635) (lf 111055640952874) (lf 22541129293831)) (node (lf 1089971177462849682) (lf 8265123215508996046876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571270) (lf 1080987070501748826) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056431) (lf 882780298319052808) (lf 2056431) (lf 2056431))) (node (node (lf 10035389081661512728588) (lf 9297978747454954586128) (lf 945857082320977976) (lf 10035389081661512728588)) (node (lf 67624059232299) (lf 16107110440) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 14496292876) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 909808493555515404) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 8053391384) (lf 127550597431356) (lf 3959660571)) (node (lf 98530627489893313900199942) (lf 927841586850152502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 12818677802) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457353) (lf 7248412684) (lf 3457353) (lf 3457353))) (node (node (lf 10805813393) (lf 819740897712603164) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027460) (lf 981896882375311432) (lf 120960038027460) (lf 120960038027460)) (node (lf 991333) (lf 1044946171204460618) (lf 991333) (lf 991333)) (node (lf 109964249595939) (lf 972886381095862292) (lf 109964249595939) (lf 109964249595939))))) (node (node (node (node (lf 155659) (lf 900805692213452828) (lf 828753594659717158) (lf 155659)) (node (lf 126456052433063) (lf 9297969746852769595420) (lf 126456052433063) (lf 126456052433063)) (node (lf 53331750412361) (lf 1135017065582624840) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121032761) (lf 122610312216668) (lf 8121032761) (lf 8121032761))) (node (node (lf 109960357789828) (lf 138554572824700) (lf 1044946171204288554) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 1008906378532012072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 105012487602184) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952513) (lf 828737103596027912) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 9298059812248247402512) (lf 972888582535069752) (lf 14161240211)) (node (lf 11658900734477227950108) (lf 1135002771931463726) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 1004413777510744084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522857) (lf 882803388063301644) (lf 3522857) (lf 3522857))) (node (node (lf 51131384569869) (lf 112162668757016) (lf 990899677409542212) (lf 51131384569869)) (node (lf 44535120453641) (lf 112162669264954) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250187) (lf 12818448444) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 891794094777778196) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 112163273687086) (lf 118758396362790) (lf 1409359877)) (node (lf 61026049810471) (lf 7896071240443822080028) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 123158993502304) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298289549712696230074) (lf 882780298318807048) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9887580933094851559428) (lf 7084252365015470014480) (lf 8560118010396182773810) (lf 9887580933094851559428)) (node (lf 31339772813337) (lf 105561169854504) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 122610043125768) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 882780299124572168) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 9298140877041540218896) (lf 891820483057057852) (lf 98966046916740)) (node (lf 11806492703664705601592) (lf 1135019268364009524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 105014500868134) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 107756703416332) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 113263388508184) (lf 972892981789605962) (lf 188431)) (node (lf 128107668906121) (lf 963882483328925760) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194287) (lf 1004418178778546244) (lf 16175194287) (lf 16175194287)) (node (lf 3342697) (lf 801722104780570644) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597689991) (lf 981891933633462330) (lf 909824986230177834) (lf 9597689991)) (node (lf 63225878437907) (lf 131955086819356) (lf 63225878437907) (lf 63225878437907)) (node (lf 1761367) (lf 131955220742222) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 7748299118475156291592) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 79172890591248) (lf 909824988512075826) (lf 13892706443)) (node (lf 66524816023577) (lf 131955220398120) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135030266232520860) (lf 12818284556) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 972892977360420872) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 1134992876326060056) (lf 115454224498748) (lf 963870385950048390)) (node (lf 1613893) (lf 864791192066850870) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 122608700391466) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 108857020432396) (lf 3547567) (lf 3547567))) (node (node (lf 1826959) (lf 1135024762163740696) (lf 127557845221480) (lf 1826959)) (node (lf 120410282221707) (lf 8265123235300205346880) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255332403) (lf 1004418178912763974) (lf 8255332403) (lf 8255332403)) (node (lf 3449251) (lf 81371108704276) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666164741) (lf 138552156905596) (lf 127550328635434) (lf 22541666164741)) (node (lf 33538930286643) (lf 1080987066340999196) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 1135039062123446362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 118756382949384) (lf 2023647) (lf 2023647))) (node (node (lf 87970662170760) (lf 8264979093723850162192) (lf 101162318004280) (lf 87970662170760)) (node (lf 104466155454618) (lf 1080963977804431406) (lf 104466155454618) (lf 104466155454618)) (node (lf 12987084341976450596896) (lf 127550328922124) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440925) (lf 1044916484389896204) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 819754091852234776) (lf 891820485607211076) (lf 10537361555)) (node (lf 127007486189767) (lf 1008906380142968886) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080992019110461640) (lf 1004418177570586674) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293515) (lf 127557845188620) (lf 3293515) (lf 3293515))) (node (node (lf 15100813457) (lf 112160655343644) (lf 15100813457) (lf 15100813457)) (node (lf 120960038027460) (lf 1135019269706186824) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023543) (lf 122609640030288) (lf 2023543) (lf 2023543)) (node (lf 900827137522073616) (lf 972888580119150612) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1138821) (lf 981891931620196380) (lf 6789203551122010554406) (lf 1138821)) (node (lf 31338833174537) (lf 1080963976596471836) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513262256791076936) (lf 113263388852302) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389615675) (lf 14496399455) (lf 8389615675) (lf 8389615675))) (node (node (lf 1006739467) (lf 819734300642705424) (lf 120952453726250) (lf 1006739467)) (node (lf 135802102669491) (lf 864793387331960872) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 882780300131205128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 8560117987306438590472) (lf 3187075) (lf 3187075))) (node (node (lf 1677893651) (lf 1008918476381487120) (lf 1044936275599687736) (lf 1677893651)) (node (lf 516155) (lf 837768494790950964) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 118759201587212) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230805) (lf 112163071459352) (lf 1044943972181082182) (lf 121506572230805)) (node (lf 57729259970569) (lf 9298140900131284402234) (lf 57729259970569) (lf 57729259970569)) (node (lf 200118431989860) (lf 122609640030268) (lf 200118431989860) (lf 200118431989860)) (node (lf 3473761) (lf 990873288056324116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 837768491234181172) (lf 972885282792177702) (lf 4630683653)) (node (lf 11745419407) (lf 9298023790048298139676) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 138552156323960) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389501021) (lf 945830694041518088) (lf 8389501021) (lf 8389501021))) (node (node (lf 1206980094371930116) (lf 8043483056850111528976) (lf 990889780730888242) (lf 1206980094371930116)) (node (lf 66524816023607) (lf 1008916274136809512) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977997) (lf 1044909887320743944) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 131951059992592) (lf 990899676335603772) (lf 1677910035)) (node (lf 12953526433) (lf 981883682867068980) (lf 12953526433) (lf 12953526433)) (node (lf 1876165) (lf 882810541465698342) (lf 1876165) (lf 1876165)) (node (lf 3506491) (lf 115454224334860) (lf 3506491) (lf 3506491))) (node (node (lf 1319063) (lf 16107798552) (lf 118761349333072) (lf 1319063)) (node (lf 8560262138234951729288) (lf 112163071918144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 1004423676336767044) (lf 16040911023) (lf 16040911023)) (node (lf 3260781) (lf 828743700665794580) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11208351879) (lf 112163609403464) (lf 891813885987192874) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 8265069172313467502620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 981902374564741206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974943) (lf 666607518889443336) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 7084360451406527102992) (lf 97863783284786) (lf 7600842263877932630150)) (node (lf 105565532897460) (lf 1135024762163740712) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 122608700391436) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 118756383490056) (lf 3227925) (lf 3227925))) (node (node (lf 31337759285257) (lf 105557411561496) (lf 7248412732) (lf 31337759285257)) (node (lf 1026932878649893058) (lf 9298059833138968330294) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15503777959) (lf 111057050353706) (lf 15503777959) (lf 15503777959)) (node (lf 3260741) (lf 111056043720716) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 1135026961187029016) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 1080987068756918336) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 1044943972181205062) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 7748515297854340235284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 131955221356622) (lf 945863679390810154) (lf 40134926082057)) (node (lf 3557187605) (lf 1134992876326813724) (lf 3557187605) (lf 3557187605)) (node (lf 15034163414) (lf 1135030259722158176) (lf 15034163414) (lf 15034163414)) (node (lf 9445859000902036996286) (lf 7231925392399170682888) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3422740499) (lf 918839886764048400) (lf 7748515317645549535288) (lf 3422740499)) (node (lf 35738222026805) (lf 864786794020339758) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942040) (lf 860278798225293332) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 91264834125836) (lf 3440927) (lf 3440927))) (node (node (lf 12550627475) (lf 1008905279020367896) (lf 118760409792580) (lf 12550627475)) (node (lf 127008023109831) (lf 7379562422871689527354) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582792) (lf 882810542673657912) (lf 131957033582792) (lf 131957033582792)) (node (lf 3244369) (lf 127550597431308) (lf 3244369) (lf 3244369))) (node (node (lf 352291) (lf 85769960357916) (lf 352291) (lf 352291)) (node (lf 61028331806791) (lf 927851482454802504) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896983) (lf 122610311200848) (lf 7986896983) (lf 7986896983)) (node (lf 131951059296272) (lf 118757188567060) (lf 131951059296272) (lf 131951059296272))))) (node (node (node (node (lf 1204359) (lf 107214463729704) (lf 7231952430489609371686) (lf 1204359)) (node (lf 1333096278779019272) (lf 918836589034422300) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1728595) (lf 131955758301270) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 122610311331932) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 981863889643962384) (lf 127557845188650) (lf 5033517067)) (node (lf 135801968418983) (lf 102262634922024) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1004413776705437704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3252619) (lf 909801896486076424) (lf 3252619) (lf 3252619))) (node (node (lf 3556974613) (lf 8043708236831480463376) (lf 8560235107285029503032) (lf 3556974613)) (node (lf 1564859) (lf 864790092555223092) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 990873288258060308) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 101159096745996) (lf 3506479) (lf 3506479))) (node (node (lf 990879889489084564) (lf 105561169854488) (lf 118760544239686) (lf 990879889489084564)) (node (lf 128106595147973) (lf 1135039059975962682) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 12818677820) (lf 1957999) (lf 1957999)) (node (lf 3162467) (lf 801722101559345172) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1220741) (lf 878304194132918326) (lf 945847186716491814) (lf 1220741)) (node (lf 1433745) (lf 8265042150715703230492) (lf 1433745) (lf 1433745)) (node (lf 6241804309) (lf 9298122896727891165262) (lf 6241804309) (lf 6241804309)) (node (lf 114852675792889672121417788) (lf 74774038544392) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301739535) (lf 9297861653864642740240) (lf 882803388868755506) (lf 5301739535)) (node (lf 35737953542185) (lf 113263388508200) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733389981) (lf 105013292728332) (lf 121510733389981) (lf 121510733389981)) (node (lf 3195149) (lf 8560181037701221892104) (lf 3195149) (lf 3195149))) (node (node (lf 3691175955) (lf 810733698323546136) (lf 118760543928380) (lf 3691175955)) (node (lf 565315) (lf 1135039059573309492) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1044940128051331110) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 7248248844) (lf 3326269) (lf 3326269))) (node (node (lf 1269911) (lf 1008919572671741976) (lf 127557845188688) (lf 1269911)) (node (lf 12175328519692063694914) (lf 1080977173152120896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952553) (lf 107759388057668) (lf 17248952553) (lf 17248952553)) (node (lf 3482023) (lf 8560117993903508357140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 109964249989192) (lf 990893079265738794) (lf 13356032135)) (node (lf 102816485367955) (lf 8043744272225569259548) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 9298167937122211463254) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105583) (lf 972868788104249352) (lf 2105583) (lf 2105583))) (node (node (lf 18143082815497) (lf 7379517363785671557136) (lf 882806686598266936) (lf 18143082815497)) (node (lf 1531963) (lf 1135026961187029032) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 115461539381260) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 801722100888010764) (lf 3375385) (lf 3375385))) (node (node (lf 10330428896601853558792) (lf 117653515862040) (lf 127557845188668) (lf 10330428896601853558792)) (node (lf 1026932878448541828) (lf 1135019268498227254) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 14497079338) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211591) (lf 115454224498700) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 16107110424) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 1135039060378615872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 991347) (lf 122609103142986) (lf 991347) (lf 991347)) (node (lf 3383707) (lf 882786898073387028) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869319544422404) (lf 131955758227542) (lf 107759387836458) (lf 79791760605869319544422404)) (node (lf 4094074901) (lf 837768490630152232) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 115461539487826) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 972875385174114312) (lf 8658067521) (lf 8658067521))) (node (node (lf 82814444134824463330082835) (lf 864770301345923088) (lf 882806689282687032) (lf 82814444134824463330082835)) (node (lf 68723570860085) (lf 9298059828740921819182) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 801722103908155412) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 108856349114380) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 900819985864507416) (lf 972892981386952772) (lf 14698373275)) (node (lf 8486430125394151096454) (lf 1080969476167958586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255283307) (lf 122610043519032) (lf 8255283307) (lf 8255283307)) (node (lf 3408215) (lf 747678907372978196) (lf 3408215) (lf 3408215))) (node (node (lf 1876101) (lf 9297942725255005323292) (lf 1876101) (lf 1876101)) (node (lf 131405532717255) (lf 8265123239698251857992) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880279) (lf 118761349439570) (lf 16577880279) (lf 16577880279)) (node (lf 13691805720) (lf 972892978165727252) (lf 13691805720) (lf 13691805720)))))))
set_option maxRecDepth 524288 in
private def p31900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc84152438386920e0a1bfc34906fd0dee1a4837a86fb0d241be43df86960f7a1f0c34b07c110de1a6843688cf138c233446989c611a28f3c5ad23cd127e270849e8937138424d449989c2126224ec4e1093947861a591e089f3137c27c44f789be13da27dc4df09f503461a480d0a57b0d3495e522389c6488a915c321245504a601c92c302514bfe0ae92fd8f2a1b8e3e786e28e131f3c38447838f361e0a398c7cf0e614bee0b9819aa5f3083410780150a22080297bc71d0e0d034602f85570705033606880cd0051496628e8021042140de26b868509d540d634284b102362a2492c92f49f073e0c22284411fb13e0e7ff844d22fd10d61a684349f0340dc2268f829efb3df47c0844d20693df622284411ef94bd60eb82f925e7059c0c95181888a4602978c44d088a460a977c17d018a0742976c68109b64bac21087870f121f7c3ed87910efe4bb427546eb82ce136c97584210f0e1e243ef87db0dd61dfc0c992ed834e1152379c68109622a240ec879d03261d3c37952d183ca4b42975c16d0c36108424152e98c460bc2277c4d709dd0d7601e835ca5cf138c26f8472a5cb15342ba52e38b5616a429152e18f2a1f363e787cc9513135c0ec84b109d525f64be8a8912ae0adc4a94a89859e0af4544497d85a20aec166897c97a33aa471e81891ca92f265e4842117a14b7696e92e1031a063c71252e19ca6062471d52df8a9a15c296ece471c5a062c75352c98072022221ac5db08692d3e5a792c8a5b705c40cd52d98d0e190a96bc4e30c060dcc2364435822210d296acabb25a726ac038890c9e6f3cdc77184431e5d4b4626b868509d64934199493393b62b8c0388932a59f1474010821285e70c7c17952cd8076014c044471b8e821c6a1afc3e506bd2d3e5a782cb056a2a4a5a7caaf05722d3a965c04306bd4b264c489670566267a963c107086d4b1601c812b2587007c04452c189c6137c23b52bf80a6084a95ec4e109c610c295dc5550aa219da12ac1f904a94ae61a6810708694ade31182f2a56b2edc52882f9171d4ace2c181f724710cee345833aa5630d3421a52af8a7e012c2b4807f255b1eb435ac78f0d694aae2a6820ea55302f411a52a783ce132495142f5863e0bd2952c31f0c460bd2951c17303414a8694d929e8b6f16dc2d98522a53f07dc04d822889fb1a3427e529d8b0607dc04d927d04524a6e90086bca53300fc094529783ee027c11447598f1e1d6294ac5370086080236dc78f0db54a4e2df85bd0ced1b763a086dca523199c32d85350b814a3e76884411d694a3628c851b0c5d47a62ab91e8a51704840c9440989be032c2045289863a1a440f8833aa50f1a4427d52858d16191a941c67f06614a0619f852f06a149fe0708916a4fb026c912527b8a5a18e42cd5279869213942718382a4df1a4493752778476028c06a83dea4eb027c11347238faa1c8a939c28724e300fc100526f89be07c427e526d819603ba935c52d0a6245f2934c11108710a3e18c828ea4cf00c41a8807b24cb1abc3a9524b862a492a931c03106a1498611c8210a4bf05d40b883dca4bb1d0c38ec7df0e39496e0dd81cd01dd49663c986ed8fb61bb292bc61f0c3a148a92ac31d0675494e31084c10c8d483627280d5241949462608648a49f135c0f2924b09da49363a587998f361e62925c1e50669492618f862b0b5219da0d2c5db0222099a0d1c1a3036a069291cc50f2472166a923c545009a0daa357c7d70d5d49163118676a4871a1c32052418efa1f7c36f52298c6e166a912c02d01c202c23dad1270a4a14dc87c9229244a1a7e3aa869f0f6a48d482e523f8a7e48f62cb923b8a1e48e63d887d50f3d48de2c08596a46b160c2cb52338c7213fa918c351245f166c916c755244f1f243da4711a44e1c42915c607029a0a92914c535222a0e4c89247698ed2489e3ea8750811b007400b808ca44b0cfc1a880351e4d488e303814d08d548860ec81b309d61bd43ef87908db31ef436c521f8ed21f5435e521d827a17cc90dc161243318443e5c6e70f361f42099c3af012104b618c813b0bea0a44308872f0fbe1f2a049c133003204b2048c093002a02422cec4df09f90a662a682990b33016c10944ff8b3a13fc2cc5217a41e04a290ac5810b35484e1a383a906b9484631582f0a417001c002920aa41f040c08081d0a4071c8c3ea87c08dff15a490186fea41b16e4204464b89ca16e42064359868e0d62324c6490cb6192a8fec009000647f2905c5c904a91c1627284088d571aac38247638f1e1d8a3b7c76f0e2148263ea87688ebb0d1c1af46978d2e1d72903c3470a6e0d7a902c75d24071f543d452018faa1c428fcc75f0ed51eae2c191f88e530024000853f06d11a6e34d87aa8d471a8c39451ff805a00c47a1475f8d361d7a8fec581078547ee1a3835ca3f31ec42cd51f78b361da43b7c7d50f611c063eb87008d4f1a9c3b751f58faa1bfa8f9c7270e2b1f2438a51f18f2e1b363df86cca3df051c0a58028a3db05240a28028a3d718840ba849aa3d3017c10951e789c20f1c2044333862a0cca8f2c283020a099a8f1c1b7037e06828f0c17102ea0f828efc6610cbe0d241a5840ca3bb198c3308197033207428edd1db04f609d485551dba16609c487251d9837207040d051d78cc6196c17a51d58842218a8e9c1e50661) (ReplayFast.packedGroup 6 0x4e6459d8a0d27062c7c0eb93410e961bc43a083070c2a2cb29ccca0d27062c7c0eb93410e961e642599036a71f0dc4203536f83b2046c9b78a88a70f4c8441d841508262c9459885ad0b8215ac2b692570c854c86990939904862c7c542938f262e2cec9c69386a71f2d049c78b2ca73700e4907812ea71f4e6c59d932104862c7c9c79398a7374c845428243163e4e640f39283270d4e669908243150a2c7c506897b05ba024c165811b1f6d4e5e1218b1ea6af130c27d5321a6ae4c849cad39316594e1e3429386a72713243245321a6422d029c8c1eb098a4d52990d383163e4d5c9908b3b165a4e3e0f584c503424a8c0ba8b17166e0bec2549152a6434e0c58f867f11b607849ab932105f62a1458b817305ea18b459b84a5270d4e362508648a71701c40744195866606549c4c6f10e954d5e596935716824e0c58f938516761a14542929507e212849c3d3770fa94e162618648a6af4e0c58f8a0d11b607549a0874b0f324d5c59d86f10e820c1c5968615096a454a9c1c24516794c5e3449316a7031df43c884eea6ff014c014537d8a6a15d29bdc6a30d414de60b7817100514dde165897aa6eb04ec0b0537382ea06829b8c203054d4dbe97e8162a6db19743328646a6d7166c9b4c6c70f754d9e2ff8676a6cb189c17985d58baa19da9b1c5a704654d863a5935f8f3213ba9aec05501154a0e25084a5250606829adc6210972191a9a0c30726810bae18082eaa6b319b411d5357896619f427653558d1a13ea9a9c07301d14d4627792fd02c14d3e34d87b2a6371a24261931aa3e347c4277534d86621f9698a81608f4f47b4153463f8c5a127a175c61702ce0c5c259867d03b2135c3c887930e6a1bb43d382eb05d2064c0ca863f0fca026c2c185c901e6165c3d892010e461bec11382550bf616943cf448582da12129a5c54d2693014c10853478b5e17029a2c54d04214d0e09e8160a68319fc1994615894212dc59b81690c2a120c2228192a67f05d424e533d8aae0e0299dc1c101dd4ce630a8484a66f0f1c24e5321895e4c8299ac1eb098a13ea999c3c702fe18b424e533186da101a997c11b03254cb61b6840b265719b423646e982b61ba43c65329897613ea993c6cf0e954c5e2639316a64b1a14199532380760802990c68506664934276531f8d9a03a298ec6950ea14c6e0f784faa63300ec957531783d613ea98ac6e70e954c4e12388daa6231084241530f84860242986c5a704694c2e2a692bea613185424152ef83d61672976c71b0df14bae01f92af8a6a0802954c3f107d60f1c26752878f3e1e42941c175166d49de35c8790a4eb013c02881d0a4cf1a9437b526383661e82927c5ad081548c629a83baa45316b42e0522186da11b28e9c0bf01d12d3e33e84b3260925f608885db04d11f96296863e8dd712ac37547e389ae48823f0c33f24611f7e2f992ec8fbb0e4495747db867e499a3ecc34b24ed13ae34084ea8faf14b491447d5862a493a096c2bd02591f3e27092ee8f931364975435f86960d7a3e2c31b25511efe4be8b4e8f7b137c943479b862a4a0a3c7c33f24c51e2e2c5927484a307e41284335862a0cd2119c31b046508a60fb8228844f07dc11344ed89ae13b21b2c34106c90dae1a0836a85230c64148420783ea081a11ac31b046908c618d823087870d0c1e1425783f2095a129c1f904a51d3e18a91d286630c54198432f862a0cba196c31506590d4619f835086cf0d041b3436986820da2242c4d909090ff626e83fc8da31d3c368474d8e9e1d32390c74f0e411c3e3a7870e8dd31d3c37441b38f3606ca07fc79b01fd1bc63cd86f08e831e6c3c546cf8f361b3a373c79b0dcd004e3a080128e7f1d0439f46c78e821b1a35bc7410d6d1cb63a0872c8d4b1e3c35247798f1e1de2362c78f0d891aa63df86a88ecf1efc3b3470b8f7e1c2a3c0c7cf0f0102863ed80a08f4f1f6c3ec47898fb61e223cfc7df0f3d1ae63ef86b88f0f1f7c3c3477d8fbe1df239ac7df0e691cbe3ef872e8f4b1ef43e2473d8f7a1cf23bbc7c90eed1db63e4876c8e771f2439d46c18f921b023bac7d70ee91bee3ea86fa8d2b1f5434a46598fca19623d1c7e10cb11e863f186588f3f1f7432c450f8f46143a37ec7a10a1d1bee3cf850e8df31e9c28746f78f4a143a0d9c6fb03651bd637c81b28da31bf40d946bb8dee06ca35cc6f5036503fe36880fe81431ae405046a98d760282009c6a900251a9635280128d431a84009469d8d3a004a34cc69900251a5634a8012a60f01043ae42e9862e0ba2175c31705d5120e26c848288a7136c229445589b6115222bc4db08ad0f061a183c0878b0d0c1e243bf86860efa982c4d709d513a626b84e8a06f079481b52e9863e4ba21aec34706b913f626f84fc86770c7419d52cb868e4b2a95bc31f256d4b1e1a692c6a6071a1492552978b164a5a92fc34b24bd49a62ed9268a48f0d0492353018a66484a908c31f242147ae26091ea84770c8c11d440d89ca10321adc34706b5125e270849686af0d1c1ab43e386960f8a1eec34b07b90f6e1a583da880f1394203440589ca1012205c4e508150a8e19082a2854f0c8415342a986420aa2218c34d08610bc618f82f085df0c7c1774439869a10e2219c34d08650e061a4838088df138c237446d89c611b2235c4e308d50a8619082a0854b)) (q (ReplayFast.packedGroup 6 0x515e29f83910ad151561cc8566a8a70a4c1335451889e11e29dcc6072771513e1bd838300aa0eea8fbc09d0b0247dc1e1544d82f60bba0cac1d70329512e0078256a893160c2cd54478e9a1f4a5cbcb971736129c513544584ae510e3918738a8831a0c19a46ab8d561d6a66fc7c10bd932fe9898d31197e111466f53df85024f7a989c31f06420a14989543f8a3614542ba40798092055c03c543d848e15caa1dc323063a092a3ebc5830fad47f602591fca87314fc1c68566a86f01f4956d2ad0acd1e163688785278547f61fa8368a3f3160c6b2472987ea47f48fc8728a86b47e41e1543386460c7492d8da18b82092a64acc9507223682a18c01523f550269f987190d8a4fd2508d4090cea198c2e08a1127ba50be191831d24b6092aa16c2e11a95371e1c583951b8d50ae3b186f68e231c441a8542987120e5c64c5427872e1e3aa12c0fd0d29508e3e5815ca843121c218541f8d7a02b2a0ec0152837007c097541984ca098c28d801f0429505e04d80b0962f2c5c2b454158b061beaa04d4091421504e190831d0f7d50462c583c2a6bf4d7c399540f802a1d72a06c4dd018606caa05c75f0d31225e44b82b71131502619083232555501e1d0835ca80b14cc98354038a7e0d92a00c45927ff01541c053fd813e162c1e253fb813a48929fcc09d01694fde1d48576a6031e942f64d4187520d5a69bc3a91a6b14cc1ab4d3386420c7416d4d31863e0c84697c1110bb609aa67bc3ad007a0d6a662c0412601165691385948e431c8432c47dd82ae1f72508d3f719ee331469b866b063e198c0dd81c31a8234d40cd8d2f03124fe45088d330502190c698863905c2289a9fccd351a8219ac331831d0c8618e451b4a119a6a19ac18f866314220acc4f482fb0c8627e2508cd350cd60c7c331832114220bec3218a18a7ef34dc335831f0cc60c8418e8287050a34cc6988d351a82190c697863905c22d1455082b317052c6617c8b18a7eb026c05a53f385c24a7e2c1929ea7e3280c50082fb141d4fbe1c8853f27db012c1b553eb88b24ae29f4c45907464f9e2a58380a7c3041c0974d3f87560d72060c0c1046934de94a8d371a7e113467b4d3f863e0c8418e93131a7e4f8469853e5875a14cc1ae53e386420c7416a4d3f86420c7401f82010a6a34fc30a82d70c1e34ca9f0c27105aa34ca9efc31f064209941318515003208029eec32106464f6e029820ca7b306e40e0819aa7af1cbc3a14bf592162fd42098c04a7ab10b423745d58bb217529e9c1bf093d4f4605183eaa79f079c0d053cd8be604f434081df02ba1b7c373877d0fa2115c30883612797156c1da53c9818a031c01453578d124d5a993d3270669185e0b3861705d11ef60f887bca78f181415453c583de16729e1c13d0be611529e0d1ed0052096c15253b5857a4ed29dfc2bd02764ef62fa8290a77706340c78eeca773053423753b783be05829dac13b27594ece0b7819aa763043c08581d0a75f26ec2598946a75b1a049a8c1df26a14eae18f817303a14ea60b982f4a74f05d41e6849ca74b01cc9ba53a3895e4b42627cc0b081e313a9d0cc73126e104c62753998b7203542054b4182862d029cac041025d4e0e30d8484a6cb05cc95b45798e860cd22bbc5770a2215e28f8c1e323e203a293bc4d7027a49dc27753398092081a999c07302c11cde39b8192a64b00e40455321828a0a82989c10504c54a0e0a6846ca3cf0d341a58498968317f41474b3d879e05f424e4b33878e2cca3b8c6d10ee12cee0a185fd24c52cde0bc81d09667196c32f849d1663070438247378de21cda596c6e30d752c960b48482963f070424e4b178d361bf2542c03506a225ee05888db8d8e1d6a41dc69b0ea5185659e9313264218545428b3d272e2cec0f1841508262cb45928b310b5a479c5a0883b11b62c5c0dc81e92666102c58f897b166e0db42528b33027a40dc0d183f10f2a04541ce86e302b603847b651e7a72a185246dc615150a4e0c41dcb3d10760bec1228b1e90772a1441d8649168120ee59688db10762cc40658b3d0b5a1c141de8615150a4e5c59d8249163e0794992874b0e82079c8f381a125062cdc0b29338907718540f39321150a2cf49cb8b3b1076103c5928a0d834647640d0936501dd236e30a8a85167a4e5c59d88db273228345a0539991b618549cc81b903d22c7c9908615150a2cf49cb8b3b03c64c943a5879908262cc459691e7166e129481b539991b62cf49908615150a4e5c59d8413166216b420a8b251076068c8ec81a125063cec205816f02e203841b8802900723a9a9cbc1eb26a94e0e9518b16a6cb00e40429378950b2a1459651d78fca0cd2542c4a10c2a13142648b3b1682475c33e897b03be4c143ce874d150a4e5a8ebd3990c2a13245a084c516764c8441d88db082a104c59e8b25166213942d69383163e0bec58b817323ae17042b5856d26ca148c9cfc62b05e94d9618f9364a3af13245a08b1f05f62c5c0b991d6a73b00e493a8028a73318542628b3b09424e0c9688b1ea70f3f2c2269134a6ef49d4044524b8dc61d1c19a4a85a4964ddc5424615967a091c30a93870c914cde3109336a70f185446d8b2d09862cec59e8a0d8d0e4e1a30acb41165a18549cc8b3b141a4e0c58f8307167a1a3427b84b511b64c8479d80e11d4e02441d583f08c2b) (ReplayFast.packedGroup 6 0x338c1a292b3199132f6a3f8ce3007e32f2668c63919a132f62208cd719d214dc655c39d23f532360fb852728292e5e082828504d2145410047d7995629d2240c18f0169001e0038e131a1a2e5c3eb8cfb0a4e52346848035197a12041a847d7972e347467d8d0d1a42111c3eb8d090f7214dc69f86c51a2649f46464b979c26001c6868b971a7651fc69c8d3d0b8e343c6ae4d3da8fe171c6d74d39a8fe149c69e8d4f1a7236bc0fb8583068a48f269ecd0f25823582687c0350a4e343c240c583013600d42404d3b972e34ec6b18d4f28fe10ec6ae4d3b972e384ca3f8d3b088e11047024d3b8b0607dc2938daf1a7236dc1a286371a5b171c91c4b97a8fe384c334866109be06f40e284e1291a190494a828505ea068469681f70b0634ec6cb8e051ade18e41708b969a77149c1a285c71a7618e491c843d1a7934ee21e8d9a9a5b357421e8d629a1b001c696947f1c163434a4484411b8134360038d2d28fe382c68683e5087a387a686cd2d1b8251fc2208e0a997b37141c48d0c995f1d6c3639416995731bc2538c74993f09b40494c9d81fa095a43ac3f5294519be46d80b48903137c2708c9e884f0fd43d8920928b9002601c92c3025d001e2138e13197a149ca3f80071bc234ec64e40078902109c65e8581013a51fc004866f000e384c29384df09c221d464fc75b0eaa1b1c91380b50b36060ca45466f9c26149c6d38d391b5e0d0c2e38d890cde353a64ec3451b1a35642e3866f8c724aca004c03f000e32f4a3f8e130ce6073c33084e3037a138433785c101de002464e8de11bbe03844958421124d327629386690cc2137c270809d0b02327464f859b0f721b1405a8183194b190c2674c9f8c72364a64ec09d0a4e48dc9b492248013149c26f84e3193e32ac652809d0b0248dc3d887b924121b14a2e83c528ca104c2108c5a800f00ac01a802d000e369c3378c9e800f00b401a8cbd0b0200240038e130a4e51fc64e8d391b5e171c91c86391b1132760158e130a6e47ec3378ca50e5232741ce8cae8cdf14dc1a3947f0ce619a40e7866109be071433784e1292a080414286430bba029c2c884cf0a4604949bf8558997b360c65e8035252a370265ecda5197a350c6f58d83013a0d0c6d987510eb61b1c01f8d75292204c26bac0f1020a1a540fc8d749b67360ca3f803f04024a5429288751b8136966f580391b06506c7098039013a022404780d901621b1c3ad8da51b8214ac6874da5875638626c1c2871b05350e27184e5009601246ed80d11a85360e6c18d17839619840de866f050a495415287be8e530e343944d0f86a234061cb83890726372c65294791be521d61a894a710e933e60f28685066a493481b48759b66110470046a791b60d42213cd0f084e0d0c7098d010ce619842728d1307ea0e3469685c10a4e1604a2e88750ed61a9c34d86f70bbe1592213cd0f1c2634346d28dcf1a1234b427284e301a233e4a4a8c8d0092086c01694a11a2e07d404e83431a02149c2c084270f52515468944278d2a109c37d4dcf9a1e369427284e31a1a034467c81f50686384c680852b006a37141a887591a5a160437b85c3257a108c68b4dc589c613941c2839706fa01546464da59c263474686809d28f232340168dc51a120e5c29583510ea248246e783c4890336946908d0f0902111c6844d0189c613942a0853f19f2034468644819c2634746808d17090237126e7c5811a5937160e781bd09c2344c6e28dcf1a1a525464680ef073252b26e7c4e109ca0e341fa8bf09b8b344c0e781bd09c213941ce83ab1a1a323407794929a030d1c04e834309c613849348d01257a10cc0fc851b0a2a03c400f8d3f24f232346868d13005a0fd402586990ebe517a6d2c1cf09be06f427084e5294a3694a3f8dc51bca4b9c1ce83ab01de52bc6f78dcf19560fd407089210946247aa57c43d29493796a3f8de4a95b03844834de5887a38026e2c4df09c611dc6f24d3b89c613942a0853f1a7603446e24da5a94a111c6d247718dbe05821fec77107f951e627184e528f147c620980bf23e13696a3f843d1b5d34e627184e50a8214fc69c80d11b4952ae029808ea953041413454a789be138c1c2847aa94b0fb4a3f8e050ce6198427184e10b82309c2108c1e9a7b138c27285410a7e34f40688dd4a94701342a28368a943138c2708433257a007c28d9278a93f1db4a2e549d83be526e340930525c34b843085499820a00fc09754978306024a35dc7810d754876168921ca92b138c272805507420df2a49c0e107ea247aa48c1830169523e28f8438a91b0f94a44548b8c62133aa44c4e109ca0f741ed80170a261d72709c4df09c611dc70954878cd219843235485837a07140d0536381864d8aa3cc3a528f1520e36086b08d3b1b0434e548189c613842e185c719c6041c21c547f89c61384a3e5299820a4a62a3ec107086551ee1a69268a8f301541be54778c5a05fc17a498d860e0c044c6533d80be4cf2922c687248920ee41d8566a67706d499d547584ae47cc94f54738a960dfaa38c66d0b8151be3108496a8db180c291537ba6f6095aa35c065015951a607080b6a8cf002c0565465813a02c2a31c4cb02ea134aa30c175093d517604e945ca8bf14fc1c8804b06d151762c083c2a3fb14fc1c891fca8b70a4c10954598c46190a99cc5412671))) (q (q (ReplayFast.packedGroup 6 0xbca46ec5f5056e506a44bc8e5112e0b3c15e88dc91cb23fc45282b511c955160da84fa86f30de4030551b9d92546c88a55439d2644541c79104aa8309742ee4c9d8b923272a9fc12503355376333866d29b954f67db827f21c954ee33d8bdaaa734414892838921f154de1c3910496ef0bf45bb553584b25132518ca3116fa0c045ed5531aa62294ca99c2fb143d54c6a5c82f9172154be083812aaa5b11641da454f8a9e0e0aa95c36d08ed54a60658406aa4f438c67a90e0aa4b1a043418bd6a8371a0ca0d5523818e0182a13c683284d2da62f985f516d154860f281d903be250aa8fcda51d9245dc1c59194aa3b3b248bb8397237d546e0ab8ff6aa33153c1bd551797be28cc1808b7ea14b3ec413b90a4a9cb53b4a724a2785ee0c0c1828a26a07b150481e55119336074c51846738cea199c339865f2a2154562c683de9bc33784463551380b20dfaa88d2bb04291bae2f986ea92ef25240908976aa1f06fc152550d804604aaa85c6670cda10a4a855503859e1e6a943d5030dbd34ee26b92871a75508ea118610aa1709842ee46f382361bcaa7ac4b129e954266d987330f321b9c275844b02b9513ea2783b0aa0f10a42ee550583c6104c277550382d21ae2a40c1d329020cc23cdc11b03ba0c1c25a879b29031d1c3a586e30de25202a80c2c10c293afe0b38ebea9ff510c18754fd854a0a8c0a48210823319f408c84b329e94a2e0b382fd251553ee97e9304a9f305cca7bc25905e553d60e993050f2a1e4c37186ed290352040ae47378f121e8a2a3c5470ae1185e30b830102ce1cdaa79c5470add34862da8d20a9e3098417954ef8f9634f2a76c34d0692119aa75c34f07d553a612e82a4a5ff077c08d92ff1511539e30d816d090553968f7846ca9c7035c0e854b588da52d423354e1986e17a459754dfa37e45dc1c49194a9bb127c0df846e9b4f04ec6d35241a4824edaa69c1df0276534a9a6c13d2699536e2f58614a9b305343e754d7a22e44041c490f4a9ab18ec31c91cca67f130499f54d3a5fe13a2a68c2592455533e84c839720e953360a682a8a99707c49ab4de189ce3782a64c14308a9531e08d811f141553163408ae6a987183c7b254c19c6a3d941cb8f42a97f015420354bd88421152a5dc1e71a8552e62598307206d52de2388dc4a96b051c21b54b384b24ada9afc68126bd52c62f98456a6bf077c9af54af82760572a45d48b0dbd52b625c849ca6bf4d7c9df54a78bea0af43084b2d965a0572a52c5f50276486aa50c17f02ee10daa4ac14d054d524e00f808aa127110484954919db646441c591a2a91b06dc2ce548b8e5e0a42a44c1d7060e1e6a3a2c7890e89058e333865f0c85057e0b181a702bd52060d58192a8ff268c5d182cf17d951e625083f0a8d30b444ce534d83ba4d32a2ac4bd0c81511e02f8210a8732efc2078bd6a43317d490c923ca7031a0c0ee9380a8532efc2098bd6a84f0774a0dc331282b511c308540d80ba11841c053e38cce197c2618640a7af005c00e808ea7ab17d409d9262a74f014c02882a8a74b1a040ef84eea7034efc9eb8330a6ff4bfc277436386c6115a9a0d2010f1549361c8839722dd40de81b924d0e9d4a1e30d9286a5c34b8427740b78bea1842059c0b7000602ca932c03124c94ce61d3805528e5499603e92650f1d4cde0f3819aa65301541bf52e78b9203cc12b483b90760d42355c6ab06a14b2e0798ce2a57b007c135527783be49da3f0c52f0fc14a0e04d848080f3085c03c52798a4e5152934c02d28d149162938596a47b076c9d247d986461f6269dc1d91a7547ae18f9244a32f149ca1c516d8a5e48528b4c527246d3afe18d940c992b50a464a44eb89ae13aa096c68102593aee14393e29d5f086c99c4ead8bfe4f5230bc3010c2d38660f593289c1712fc9d34e0583ae4d026f9c4bd266d1e2e0fb878a8e9f1a143a74def8196493a6f5c4e123d5379629594269bc32afc2098ac29bbf026c2c182269bb7121c1f04dcf894640da506c1e71419372e1e580cf080d371630392829b83151c2a4867699ef14cc67b4db38bea0a3a6c4c4bb272d2fd66c48bf49b5f05d424d4da780ee0ae49db4d938c4a364a1bec05d06f936966d28395071e45aa6d2cebd070e3aca6cbc1bf036e06726c9c175085212fc24d4d899b12364c2088c489b2736244984d8d8b1a0f8a6c4c415081e248a6c1c4bf086d35d602c81d09223244448b84111825244620a840f122135be6168415123135860f380c703a135766ba8d5d1ade0e446b04d5d9aea3574757838d1d6d35d66c18d6f1aea35826c1cd5d1d5935d66b7839922d135866b0917a9adf0e541cb838b232d35861cc838f22d935766ae8ecb07123aea6aec393070e3afa6acc283033d353e2ea82689a87139406581d09a7b07740ae4d3b894e4c1269cc1d703c207744484c5d89ae136c62e4a039406048408d89729407250c08f8a029a4316c42914d13896e0f1c59984fb036a06e424e86670e091f5634287d49a1f197c3338640966f138459b4d0d83ce49b2684c1e924a933ee15b82b513b533d61fa8c1499d314dc9654ce38b92095266dc68103be4e049e14cd7894a26ea668c03b011d332601183e2995714dc0218caa998704540034cbd8526099c00f945a800f001c6618e13197a336c29f8cf50a4e33d4668948128fe) (ReplayFast.packedGroup 6 0x36fcb0984dd09ae105c3ba87b32466361a6a6cc9724fa3532b0ec0170111586e26e84d7082d57e6b09852509ba135cafc803506a21d4c3ba8416abf3584cafc851509ba135c20b87730d2e500c226844119815866238926eac0b137426c9604abf357e429a9618998333846608cd927d6339ab0cccb72c32111c70d56198a4a584c2208e070a2a5854963844d1a4958562438de70f1e1d44904960b1c4557e6b09851509aa57e429a8c850076111c22684411c36349470392c72a5e122c0cc9376abf3036429284dd09ae5854afc8350ac2b14d4b0a56138a220e1429a9613072a0e4c1c38cb71c22375c9ff84592c2f11047035615806a33bab09c5351b720e346d196118732325c02a838519a1583e31c8d86ac1b0384afb560b89ba13642c083beac130e84047540389ba136ca01560780760222b02c09d0781580e02a8cd0ac030f9467455ff820e00a2aa9c34706a6554aafec68d09ed57ee3469228abf3577420c55f7805a01f2afac39f07ca54a2af9d3230a224d22a0dd41b17d2104c5f1470f840a1c3c05b521d83b601c490e55ed80be57b2af8c68d0b5a13ec0dc840aabdf41c483e83911ccd57b62ab837eabd7180c23655e98a32144c2ba55e793da01c44a254db8bc6536aaf2c5d70ba619daaf1c5ff0cee175c23755e18a9a084a481c9a3120601c455955df81c21e3c20e95dd8eee1d52986c125024e03326bfc0c3261935f66bf8d7d03a1576e2d382050f89576619a81af0e8e1b8c999523d83c20ad4925923cabaf1a140f1924b02b9573e0f095ceabab446c22090f8aba717cc30855d1838e102a90fd465243e5172ae7d32701d1573609e8683066a1d1c37187811a7a11149e154b1827a52c2999c1db2665572e327833481070b3c981408189fe4da405940018106000404055c98a6647eaa8cc37b2a32154c33b55c79b8215baae0c5e92b81571628983e2ab8714dc8fd55c18c2a17ac5755359a6b20aa2390c4dd0636169c390823496f72dec7fd55bf8bc62cfaadec54b0add56ee1c080590e095056a0a8334a6c306e40e093372a7e049c9e4489f8cce196c2e047d3913e1f4a47cc56b0ada495a44fc621113e091447c47d38c4224aa387c7d30e1e0882948c26d05b1227e44f8325049523b634188c983ca4d84981489f8c921884333865b0b821fcc94892570ad6241c496868311920b342ad862311da56ec45b82f9065e1d1c384822500ee227aaddc4c9122956e62a583a70ae527a617d89e896f73f541c48fe2945b28b45bd830117852a5e4f58ab106022a5a518c2fb14e928865108a30ab6f319c63a84ad14dd544625884a314d1535ea6b951121fa0e1c8844079805e01e23efc4a30fbd54ee340953aaa97076caa55299850a4a62a56c621295953a630094e8a67f188499f54958c0e5252a23c557288d3ab60a38eac9c1718a470543fd89ba0ff2825d04b2b7256dc5db55b985660b345ae55b785762d1aadac2472b1d5606ac095b72b6a2edaadbc2cd05a2265a657ccaf06a156d616589b8ab67006400f808eab63088c3848746971b2ed45c682f9149d2a664f78a9905f22a92ad7cc2d081e3052ad6c6c10e4d56ae38586e4ab530db46e255a7a58e1304a97531582c24c5419655a580a655faad1c0a509260602ad0c4451e8905ee0bd82f4801f003c057559f8d8e56763dd84fe93b70b344ed526d83de49b22a8c551041d566e5518abb059e2562accc25925d1565e9dc8476aae755cc55655958b02160c82c55939c7a0864713559182365202825cac7154a0adc5464e61a0963b6c10c8e60a097087410b904aab1f14d42a3529ba4fa4a6c6ef558d8d022a22ac5d01d043643b2064c0c901dd56265738aad059e2592ac3ce31071238f2a08c09f282156160a68476ab070134933558192b62b1c1678aa49f733ecc2208fb8aaff154410852618aa2498287bc44d088a43daabec4bd030155eeabd8e490882393aabdc44d088a3ac2abcc00d00f555de2378476aaeb0a9c3df5573953a0be44fa4a9b955627cc17c8a9aa08755cc10e8217208555ce88b821b204155c688b902104363a3aab7d0f51d1e0e5c88b556d8ac630caab2cfdd072a3952a67d4cf1cce39c41c98e6ca99f533c1cc9564aa4354847548e9b07263a82a90d52107320e5c8985521a2720e548aa4983856e260aa87c5270a5e46229b5c5db2a1d40ee2c1809b26d602c267dc04b009240ea4a4c94919f52d2615e8b48aa23535c1c9838d21e133eea9095108dd7046c3754b6fa76210ca4c2ccfb16de0b3c4c25001a00211047ed5439a8722e9a42cc3f510b155ae5b682b513b155a6082812aaacf0e2c7a95565872a41f2ab1c3c7080d55860db81c701dd557e1da952b0775114e2f98452989f0d241a383b2929354840ee81d71291288662782fb060e2882627cb9b05f229c25b7ccfb16dd2e866278c72944b2e8417d830714492e8653b82f9174155764748900aab70bfc5bc555989860fc2aabc97d277155360268206a65f12d499748e9aa9a22bc18088e882330b2408c55558072040c0955553a5ae148aaa8c36d08dd553e17e82ff146d54ee341953aaa9b0bec18388acaa9707740e988aeaa934454aa3c60f237d4b8634085f325c1543e088843691af235ca8788ff05922262a87c2c10586229246bc61511ae0b3c44a541b9222240a472c2592a1e)) (q (ReplayFast.packedGroup 6 0x2f3e1ce83a32c2e36e259ac4d909b6306a20cc35b09b2136c3e8841918351f4626d84d7183910661ad84b908311dde2208e088833136c201cc230bc630821adcc872bf2136426a84d71886341c20187d108320f6c1f0801701461ddc1ad8db918fa2cd42058dc309e6309259ac4d50cbe199c2d695c68eef136426b8cf28833100c64384dd09b6135c1f28db919aa2cd41c283a3075e368c64b80e1009610643bb8366966b0f942018b35190e15dc6dc4b358806321c1f28db91a0e310cafc84d908fa130c67085750a96368c1c78c9727ae02446f783e28fa3100c6838c43190e57e40e080a507c20f8c1f28db90fa22cd42d6840b06ee15d259ad4f30ade152c20547d199aa136426b8471075e325c99d950c8807341c6218c872bf213645e78403038202941f083e30fa211c42618ce1070e2cd42058de91bad2cd626c8d070fa211c46218bcf080602941f084c319c20e542628459089a110468a955519511f466838bcf080614c464384dd09b2136c26b89d10fa2018c1ca878f26762ffc3a889292c621a5c032836719351f4626c84d71a0e27445e78403037e321c0d481b10ca233640878437089a056c37387d118d217a463f94a7166a0aaca748b6a99b3341c6218bcf080602941f181c1037e33625e7cd0709ba136426b81b7037213cc6208bcf19b331ec205963108f931fe32b81a90362194490d4c7b8cda0ffc2374bcf9a0e137426c84d709e631040dc84590816199c32f84d909ae13cc5cacc690bc6190c63544039a0e310c26e84d909aa135c63f845d08060f8c62083db002e028c262844d2a5e31ec0e8440398fe116420181cd0cea102a201cd0718fe4dac22e8c430942321c26c84d5035206c426b81d11a86028c20180d31bb6365422689d118d2178c63584c9256e299c5ca8bcf02ba0aac15e922b16d52f3e32b84d90ca2135c37086e70dda1f4497a8611179e0aac19d4c9b9bae33641d780e11935365622c84d909aa11c427884c32bca10dc00c808b19c20e1c1ca8c9a99c3300c2f18c0098ff341c6218ce107b6110426c84d509ae31fc6e18dcd184a0e1c2388be699c336546838c430696321cafc84dd09b2135426b84411c0e31fc670946d188235341e58dc308de47bc01c9561195254360708928a8db0d2c23884c528020f8c6a68dc308de071c2058de98b5a53ca6e1c461080207426cac441089a3452683cc43190e121c2468d071b86365423884f12c2e0d2cafc84d51a9a37a4ae385ad0ced37a62208c7e9b2b370c1ea95f9190e310c6838d95091a121c22684411a2a381c1a58d4d18fe13549498ce106963534a36950d06da0ebc6f4550d89ae58145f48039072a32a2a36c4d71ade49fc5f483af1951370e6838d2b1b2b121c26e84d7096e12f41e38c4d0882382431c8d949a0f137426b8d0707ca12dc25e83c71b7e583c6264dad9b82148a683c48d090e310c1a58c872bf21354a368db918fa36b42228d071b8611c427884bb2b8e50041ef85ad1a9a19daa00c0172a19370e6958dc32bf2321c243946d18860d2ca00847cac0b0d2c6a691ef2b7a11baa36d3071a82381c2228d24a8030db464395f91b72353423781c70a8e102a6f4d56108dd370e62195f908fa34ac243834b06da493c0e3846f0bfe51b26a6c5490bfe148a621cc43079a0f4c695c4dd09ae304c25c8c1899e711c46124c47988a178c6234c4389ba136426b8c43188232161e48c249887310c23895e8988716342c78c872bf2137426c84d5190a33cc23884f10b8219dc621845b0792381c1ab84411b7133ce2c684dd09b2135c6338c410b821a1c1e484ca997711642438ddb0a3e10c2643cdc31976321c66a8dc319e634ac65d8c8709ba135c6f484170ef61b1c6a68e1d874a580a6f4cdc319e632ec64396109bb308fca234dc399e634ac1ce95f9008647ea679ccbb1bb2370c26e84d7082e1dcc3ba86970f6637a46798dd29bb334ac65d8c872bf237626e1cd2b1976321cafc8dc31bb30e341cc8da31a7e326a6e1ccbb190e582c6ec8da32c02370a6ecc4dd09ae588a695cd2b1bb2137426b84170ee61a5c6f48dd09bb30e346e84d2b9a5632ec6438db12bf23764a038cac9bb332ec6438db12bf20e64b058de3008658b41af8e0c9a5732ec6438db12bf2137426b80410eba47ec1c2960b082e378c3ba83e50f663834679c63709fd321e29483932c361dcc3ba86970ea637a422692810f1e110401a8c86997714a4a008cbb1b7e0e4c70b8447089a110470e8d2b1c12581422c8dd928061a5c3a88351006a33cab02c1070866121c1f54de9871a500a65dccf32bf2385c69f8cbb0732500426e84d701c210643b986972412500cb028dd91bd20e741f291fb1c3a01042258d2a983330642f18c16ac5b112c68d47778eee1d82a00cce92c5a14a426c84db1b7e33cc01a940108820d4470b8de91c121d4422386971c3a500c2438dd908b2306aa00c0352c0a1da41a84cc1abba0d42643cce119823364643851b19ce0e94a00563189ba136426d84d718aa0db4620562f8d124f12b16d5f9070a0e4c1ab8dbe86b3010c1ac562b88b2375a994c37b265232b422c8ca8ac53380c22c8e0cabf314dcafc56278a0a164ab05c4dd09ae582c20b96258eea1daab11d4030ec21ddc20b560980aa5822b10c01f0255587e3d89214ac270a0c04955f9abf2) (ReplayFast.packedGroup 6 0x199c0e0849e873710241ad8a3d080a0d6c2048a3d069a056cafc8ad3073528f630b8385190e0e8c1ce83a51b7232dc29884472c2a386a3bbc4db09ae1ddc3b3439b8812056cafc84db09ae0e6c4e3cc5f0bc631721cdc34d0735185e204815b06b657e426d84d70c2e271c1a68a3d14d60e6c62f4a6b88120d6c0ad8617138e28f41a695f914d62b4e3b384bd07361f42535c35b0812056c30b89c7147a16d4afc84db09ae11641c0801523f6307452fc4bd07cd28f626d84d70e0a10140e0845918be37cc60e49c78c2e10240ad835b2bf2271c5698349147a310a52bc621093d28f61ad84090b5a056c30b849909ae31d425e8c2c938f126426d84d718be1dde25e8c1c8c2f056c23a835b138e57e42048ad30692310cafc815b08120d6c3bb84a1138e18fc569834908be199ca3085ad0cce06a426b8b9914de34844ec85dd0236185a4e3d5f906b6056c204834d08ea1164214892d9a42101248fc4050b5a316a3bbc4990ece116423a4767880a101c3338b1e8933125c24c8667166110260ad84dd09ae1024370cc4d0bc6312a31fc17f0c7d102626e84d702b60d6c64384090c5312f4609440989ae137499f8a570c4212740da84d709ba26fc08d8c4b1c120aac167833b17790e6e2148d20835b30fc6898c2282b7056c64384d909b606b462b89c70bc6316498b868914be046c70482ab059e2f140f89254835b056c1ad84db035a0e6c68984028737137426d8c9a835b1a24675415b990e57e4238815b1b4615dcafc8c8706b611c45fb891f174a056c6d181ad17e213745e393970d1a13ec0da91e7093a1264314841f08b228f44e18a5b18a6046c25a8c8b1b6a0e1c6e941ad8e0a10140dc837709f61a342b7415b974a57e4643835b08e22fdc48f84d9096e13146708bf1081210141b0845915be321c26c81ad035206c463889d514d624b408d807302b61b8437286ed0ece4cbc1cd86390eed2e96afc8c8706b611c45fb891f09b22e946d184b719c22fc42d68c6d15bf321c26c85e313ae336456f4bf189ba13646234ba58b7a53ca48fc4c326364d5c3de8da303722e9448f8de90e09247e26e84d917e2247c62289bd177601cc1678c7e97ef11c41ad95f917ee1a246148c01196233ae25c9545295932c626e84d909aa219460884050e0a117c1bb81cd1907495c33b4c2988e257e41ab8bf7190e13646d18db9097211045f38e07070e58aa600c4dd09b253cc2d68d0f1a5630425fbd5f908e20d6c64384dd17ee197c278868d1b4615bc2a5840518312fde5fb835b190e57e426e84d90352300470c8c29182e26e44368a51186e046ca6d84b5188619b43338d212a1610a42ee8b8f0c2f093430b4c43880a1c1422c83770382189424f4c298bc626ec66c8ac8980330a42f18c2a97ef11c45f685e317dd2f1e5fb85e317f12b4ea6e84048c4b18943148522883316b4382435b86b610645698bc708e2370cafc83571bde300426c89b31372178c5d289ba98031ef464395f909ba3004a118c16980356047044bc786b6321c5e38e1b1802111c6dc4c0186b6321c5e38e1b083257e43ae844b008234925e3c4192bf235041ad8bc71802137426b84191826136461283d515a60d6c1a595f909aa11642158493085234846f784470816347c6418ceb0372032c93f939d1961300622084471c052f1e1ad84191b6a135c6c3863b0c9230c2569c41909b6135c6008c1c8caf136c26b865705a22b4a32bc4db09ae195c5e38c7f048624940388ad28caf195c0d486511bad300623c835b0f7a106464384db175e30844d882cf1c12112c6f783a91c35106626e84db180210641e3835b187a135c61c8ba5188536b61678e08980310641e3835b2bf213746008dcd28da11c45d28bf718a636b4223843d089618ec6458d869b5b1064a3684711b9a0f341ad95f909aa320c90d8e031b5a1a342bb546d980210641e384dd09ae312a9f1ce03243711042228db5198a347a6d6c34b092210a46d64dcd980210641e3835b190e57e426e84d72436312a600c419078e0d6c64395f91802373490dc4711b45373626e84d70bc619246264c0188320f1c1ad8c8709ba135c6008dcd075226fc6f78e0905a22b326f7c44d089636d26e6c41909ae13741e38c0106b6178c6268621248615da68ac6870ced300620c83c7079a0d6c1a58471147b57e45d287bd190e13742f18a3d17862fe41678c7f1c120e3c6f74ba58d1218843204a3d89ba13544e293570d1218846a681bb27c619da20cc35b2bf2137426c84191a2a11c46e68a3d284626f251ec7bd190e136490d8ce118022e9498b82cf147a046c704521b8f7a57e426e84d924363114a11c5770aea152caf8521b990e136466c9423243631faa11cc8719b213641c78def1c12486e1678aa89c13195c0d481b10ca2508a6f7c44b088a58a46e94dd7859e50526e6c35b083234542388dc3990e57e46d14cd980ee336268ac4d909ae31a41ad85e30c9231aa685c0cb0815322e69f8cc5191634541c784591a15368e70d8447089636566dc8d2519e701048fd441989b6136426b8c550f7a2f146438c5709b2135c26d8c550cae06c432885e318b24c5c4e38a5f02360b3ca77861086b7136426d84d706b610646798c550986350e62c8d078bc6315a679c4dd09b6135c25b83c7187133661688c7e993730f4621c5e3187d)))) (q (q (q (ReplayFast.packedGroup 6 0x135c690842f00520d5460e43bfabf2056c1ad839b0dc20efc24c930719ce0e6c0d4815b190e136c26b8e11195a0e7cafa80e1147a2492370c3c70eba0104b168e0d090e0efe68d84451bfd0e6e0d4815b0fa223741cd81a912420e7c26e84d72bf2321c0ad835b09b630e443987d10dc20e1426c8625123e10a4291857b1ba232b46f1804b06ce1d843b683be9243137464387d10dc232dc6f38cef1c460384016921e923f127c0df8469073e38420bcc17900511b860ad8c871c2257e41cd87d109ba135c43984db187206a41ad815b0dc210a446e852307b20f34a0748dd89b6135c26e8c3925ae55844df8acd124201c465646e183520e6c1cf87d109ba135c26d8c3902b611a4ab08921195a038467343d9885610a4243852307b200a4020962d1c190e6e1ad815b073618a66d88441088e37fc2438e0c8737137426b86e109b6135c26e8c3906b618a443981a902b61f441d983bb0a9657e421485230736304a314c4dd09ae57e40ad835b0fa206a41dd83b30a9621cc3128629092d1f46643815b1c224ce40d484dd09ae321c0ad838109b630e46e28b63137e1f446f78c4b057a38223e8c4d709ba18a6370835b09ba135c314439b879a297a1c0c3ad1c2106a60ad95f909ba135c0d48bf3070213d41ae8dd1071e32b21c0c38102b6321c2a58e108703135c26e81a917e6056cafc837f002a0e048fd8dff088236c21c0c37f002a056cafc841f23f64ca41ca8db083530d6c0ad95f909ae06a41a6838108520e6c69087d106ee148c1e9870503822fa46f98c090bc6301a3e8cd21080a102c1e981c72bd6148a1cdc1a906b60e04214834d02b657e41cd84f506ae0f1c49644f59b620e1c6e8439b89ea24a41c0c35b02b6136c26b8bfb0fa20f1c1cd838109ea152c9ff84d487030d6c3e883c70736056c64395f91c22152c1c0439b89b6135c48f4381a8620e020d4c35b09b6135c0d4839b078e307226acdb1072a32b21cdc35b190e57e41cd849f03821c142d694f315a50e6e1ad84db09ae06a443e8c872bf2199c31284050a962b4a0d4c35b02b628f40d4866d0cce0ffc9e9846a8353056c51e837706920d6cafc8625190e57e4569815b147a0e6c232835b038e1c141e38377244613540e4867702b6321cafc81a909ae15bc343868f18622ecc5ac8e170c722374617439b82b628f41bb834906b657e423586650bfe0e6c38283d30a4524a61bb95f90ae90e6e0e08401093d0d6e0ad8c872bf2137426c84db09ae0d6c1cd8c55188224a451e963106ee274452a846b0cba29ac63349d189ae0e6c26c815b06b6136c62a84dd188228f4b188c872bf22742535c5750b81295626c84d71106136c62a84dd18820ddc92b963109aa072423286770d0e29aa51ec46908ce071c336840a9253135c26c839b125231aa4e8c4d909ae137451e8c40937b0af490c492989b2135c2f18c688737136426d839b1a860e6c1ad815b190e57e4494834917e20db41bb89d115a615bc27e868d0b5a06dc0f584f70e0a11ac26883c91a990cc69c483308737056c937835b190e57e498b868909ee167426181b7166a488c494846b0c060e6c1b6857509e90e6e26e84d9177629544de8b61188a046c15a8e0886b7056c26c84db07360d6c56f8c590d1213dc2618c1a95bf136c26c8d0706b7056c1cd835b190e24a41b68bf109b213741ad8c8702b60e6c494836d0d1213dc2618c10925349bc26e84d9125206dc0dc81eb08da19b42058bbb188a26f452a811b1b5924a62ce865d0cbe1a2423695d117e119ce1b785b5081513d60ad8c871c210d6e1cd815b09b20d6c49492ef09ea134427b44f589b20d6c0ad839b13a2309c494859d037657e427a84dd09b2304227ac34d09aa16b4af2840b0862118c1bb8c8286b70e6c0ad84d906b624a427b435b8736056c27a859d0376130c4e895f909b213545f8835b0b5a19ca1adc34d2bca102c382843106ee0d6a27ac39b098627440ad8c872bf2135432f866309ea1a345f893b1081610cc56cc37714d715bc70849d182b613640dc859d12531a34344867398da178c637439b82b657e426e84d909ae31041cd867314d6032c2008929184a0fac26b84d917fe47ec26c84d7007a32b403989d094d7136426b8c2509ba136426b8c4114d61c1426d8c550ce60ddc1cd834d02b6321cafc83c90a4638442b98c6909b2135c26a85e318d6320434395e494d7136426b839b09ba31040ad8c872bf228f2339c4d709b20e6c26e8c41069a056c64395f90ce6102c51ec5ad29e63842339c4d709b2137462084db18aa056cafc81c72bd611b433685ff080a3214291439b89ae13640ad95f9184a135c26c84dd188258c49cc8b0709b631546e28b6b069a372c1cd81c723de052c20583550ce60ecc01c8ad9040a3e021cdd5eb244219b42ff840506b70f24291415b89ba136426d84d706b6056c1cd8c55188228f422c84050cbe199c5ca4a3d86b6056c26e84d909ae0e6c62084db18aa220c64395f909aa185c22f963106ee29ac38281c1037207340658c6715a62b7c51e92571a292b7e0cd84d909ae24a45ff8cc513a201cc0488ca90882325a569ce07088211146ca4a6b89ae0e6c0ad84d909ba31042d68c66947b136426b8a6718d6133c25a93e31b45185e20284070cda10260e3846e87370d6c64384090c2e0e6c5e78405080e) (ReplayFast.packedGroup 6 0x32b609e935090fb0d241a6813b027a21149dc887c9953218c57693b91081326e0da9254911b22343408888992f07a419d4855847a215240ac80b27722052408c34b069a51ba3fdc7fb10212156120885499170d1c1a583e6881b16e41a4834b01aa1032643d1c90882461a641c347069a47248c3844320091fee3fd838500420d1c00d87eb011601cc6418c851d6a110c7294c85887e10ec7244c83868e0d347278ed108923ac2640c17523cd31fe2d6840498fb1a2c0f48c7c8c9703543254c7d9ab2342262ecc5d15852c6618389fe944f27fc5138b1898d312d45264c678cee12445b54c5fabba106a62ec9ef29722b2262cc25905b9315e8bb844d1fed315609d82bd276d22a6a5c88a895030b24540411986120462626caaf153e0bec5754c4ba98e252c0908978973f196c2ee4a31890e133a511d5171462288c1838b9e94630be45184c47959e104c5704c45a44e13fa1ebc0cf07ad310e57382c9150531061848b82987f1a2ca2c4c3d889a402261cc03506a130a61c1851907c5307628482569833306460dc44d200d30661439124982300dc1a84c07819603141ef4c018b92095a5ffc03517f714ac2a0883a97ef1a2426184f697e708aca234bf185c2512c11443d787ae1c125f4c41313812f3e168813d248252c25e3c5ad0a9d00362e4827100192f1630394cc977b121c9b54bbb86da342a5d2c04b068a1a5c34a842527dd2e5629a927296d7579421b4b638136499a5b0c487086d061613695c082b302fc26e87470e961b8c36781b302b206140724b59aaae48aa50dc2b526e927fe9f88a272a9e286a0e6c1cd16b24a5407b41cd839a35c46988dfd088a4c4c68c41cd9422072433581cd0cc606ec0e18321063a36644ff82871afa0a3470a86430c722dd45a882cd152927fe68c8d990376070c672819b03123664508866b0cc60c841918e150c8618e44fc8a19040a27fa240c09d09012d6670a8ce5088237f46cc86391a6235c42978d5f28921dbc9f94b438a6a09b41004b358a3e10da598c4e326cd2c7e11b821088cb11941c14b07819655849964af1807257fa576c31902761b4256fc1bf05e5065633f8169095a065256cc601054e0aa412e82dc95a7085c10d8610959b189ca784a8786da54a253cc2cd260529ae169949494bf12242184a55a1ee3ee24fdc5e3150d2746a6d94e093934dac9dc47ff8ffe00a24e3c9c72a0226e24e3c2c3059e25d24dfc15f12f70774925492d8cfe1a0c61b49298c0e11e2492c1dd2b991f461c987d091b7236c0594921829a1efa48fd56d1589237601a92808fa31a9c059477f806a330420e45cf859a51a22e6c9df05962f722b7c5190a2615c2194d13f22a20fd48a443278a32144c2b743139b8a511ca4a427386461a342d7867684df096c15042518a66152c1cf8574845f1a0c09e94ef2ba508b69bc819a81ef1f446b4877f18fa284418f831306420c741398d77051a334c48f8d851b7a352c5a1826f27e60c9c194822f045a1c5c351825104a603ec07b85cf0b9a498a139c7d11ad23aec68280f304e609b42e487d11ad2247c6de8d4b28ea334a139cebb1a0a1f446b4831f0376070c48f8d850336334c139818914011dfe46e877f27be35a23bfc8dd1b0a3aec682831f0376070c191891f0efe334a46ec8dd0fa235a448fd42d1b0923766bb831f06420c8c18e8aed15e20acc53c48a18066062405a47d1863e0c8469793131b561114682478986022de23bfc19b031227ea24cc5410acd09560ee81e1114100362a0828d043215a43d491f50e46081c0068254800f12640038e131c3e366c6b18ced0eef06242c18033248a13d69b493f48933387c67687771b6e126401a92810eaa489c29784f51ac51dde70786e18752193a24cc3850932193c6db465783ee026c34a464f8086570a314c1f52b051396272875489f30074b0e44f5a46a387a272d227246913564bd878e893313946fb8d01070e0e547098dd5267232ca217c3a925c9067e0ba81eb0976067a204c64f0c9a108422a848308071e243bf43d9a50e05721e9c54b06f505f634484b909ed05e60be8178877f11f423b836d07010e6e0f784f887031024205435b8c4a148c1e9849c86af0b4c94441ad8e9a0cca0d4c1970255056eafc8c8702b60d6c0d481ad06ae16740dc838107361c142038e1106da37a21c0c1a902b60d5c1ad84f7097212dc1df4357835a06a41ad815b2bf2197432d94ed06ae0e0427c81b5036e127424d92d708da0dd41ec862887030d6c0d484b707021a241dfc4dd18310d5e0ad81a907021a2464384dd06ae2f1c70884f5267213521abc15b06b606a40d6865d0702321cafc835723f612dc00a84f9036e11b4a398e10870357e40d4868d06b6321c0ad81ad0cbe0e6c202836d15b106b60d4835b09ba136c0d68c3d1a2630820d6c1a906b6056cafc84dd09b60e042f181ad09ee167425c81b9187e0e6c38241ad8bc606a41ad84dd09b61a240d6439b8dc218a21c0c1a906b6056c26d865f09ee12dc25c840283530e6c26d84d703520e041b689c918ba0e6c0d4838106da321c32b43818736056c1ad83810c5206a426d84d7080a101c33681c724421ddc4e343818352056c643842f07020efa217d5f902b60d6c1cd86e10352321c708839f080a101c33681c7019e034c910839b068e06a41ad95f909b6)) (q (ReplayFast.packedGroup 6 0x4ac2418c850236394a206c33307ce1032241c027003604ac3fd44238c461a242638644881b02e4199834906960d3498b8617081902e619983e7262e108c05c840d90c2204c0138021004a006c3ff812b023634aa05cc33307ce0fec98b881302d2108c43184b910f621b40138021004a006c1a4834b081a54a4203882f0fe202e418d81d50ffe04f43c24423a3aa0fea204c8230a2e207a1fdc19306960d34425863f10c90cf6a41807a866732dc3f942498c464b620d6c349069a21349dc883e832720140d6886f035a064c40e8249111613146454249835a064c40e824910da341418b83490696135c3408409110e05b425183330f221e1c3cf84850906167c19e840510f10cf621185850fd20cf41a383490b460fec2f38441247245ba204c1ad0326207464084bf10dd0cce27581df100d09261a5834d0c26186ca308886832714840d682df10da009c01083470a3a0d340b3880510220924445868103b24c143c887930f3a1bb43a683330812215441a849704d6212410a8651032604547be8205105919461a3834d05ce0b94826844120a1125e40281ad0812215441a885310da092444581d90d02204498287910f3a1d34199861306960d3430d8887093e07040da87930dda4a2c41e871d05a6125c173925523be4d8c43c4497900a06b443682491116059c3798806881321b40d688050492222c0ec868110224c143ce874d05f21d3c166882c8667076434084d71a0a0c5c3cf8409106a215417c83328813169c423424990da0c5c0d687fd100a20440b3818305be009c0128349069a137c24b88330ca21a0c447885510a632cc645883503e221e425b80c30302221c12488812772212440382bd19c2074c08d8b2c84930c740108025081204d4124449786960d34309861b110e12dc24b4833835a2014419884790f232cc447483390da06b43fe8805102234144478c8b096e221c4198241106920ce26e8167062e0d241a685a7018619643d087410f9222049dc8849100e074c576481186960d3425084ab0962221c44591e7092e06d432d84fa900b178c43647fd835a1fce43685e310dd06b60d684b9102212843f987fd048e090c42982f925a222223fec1ad069a37ac66c88128fe706b41a68deb19b2204c01281ad19b2006c52b81c102ca12e418b886d004e008443487f10d0207645448c4f0f3a1fcc3ff84d706920d3493b8ca88fe70d241a58413080e21820d6c8050fe64c5c1f381ad0f7a1ff4429478d8d061e323fec86d0d06009c01080250036204c3ff84ab05f21e361679590835b1fcc98b83e7100a21b4250886b102632cc4308241105e169c06187fd02da186c26c8317004e0084012801b06920d3434181d705f206b443193b910824f543ff41ad8d061f240d6878c904f3d0c40dc4411ebd20163f9886507cf0d1c1a584c307cd1fce402881b048e220c43687fd0d021fcc65988712a0a1e743a68a79104d206e40d8805196e1ff4251886d06920d343ef886327723504420481b996e21a2402c86d111a21ac44488850fbe21fc423834906960d3430b88770b4e20cc6588855100a40d440d484786920d343ef887f2772211c2fa83171a7632c440d4c199832322a6a1c4212991350615b8cf89a634814a2b4d2b86920d2c1a68fed1fea0fd47f2486d996e21b2692c1df26fd346e3fa8c8309b233bc39786b91a3636cc0b6824d26ca214268fcc9710a5346e40c8cef0fea05a464186b89a334bf427547eb83a6076c3f54d0586920d342f98d04858b0b1416886149a2b1a3c684487b89b6136443d4c83817e02f46414d0786024bca670c349069a04f409d8ce09a0b17d4670481586920d342f985f5102934060418852832b0c1c0ca485b8ba2216a677c315063621544184c8390e610344184c4f817e02f46774c19903213244344b19a91a11a256fc1d702d2064a124c24929c5289e234865d2919217e0e2867688930d1c1a6885f190610fc224917e90bf0d1c1a68fd91ffe10ec802485d9f760a14856485b81fa095e170825723e64a5a3b4c38707ea30e43b4945c90b305cc1774825a9be0e1c1c9919c8ffb091442947ef9632289a3f3d26f099d1a9e01a94170a5e1a9a228c3470692547c228451784b20a8c150866515bd11463f78d01189e114496787e70ffa145c627851d0fce341441247fd8ffa2094824821718311ff6412821d0436345481147e7989e20943fe8e5f1daa086468a8e9288a3313c41287ef0fce11443fe8ed50a56086472f9259045638e476b8e6f006a1c446ef47fd86963b0c1a48ebd189e145c28e857319662164764445186923af4627834d2772216c76784511a023a4c16988530ffa217c0ee868323ad1f9e62787ef1a0200c441287e7067a0d241a68d0710ba306468a911b220a3c9c893905d0a7e026c6f28751174a323268ac51724e6339a42ec3470696087410b909f2362473c824950f0f1e49643a8822b26811fbe62783471d6620943fe80710fde091c42e4d078a2e1474682d43d0fde01c43fe4d018a2e006c1004cef905e10344304ced8a5e165c916878e99d71514aa64ce7868e0d347c14ce58cca190a670c8492772220266cc4bd1021334e1a4834b2a51295e1a5834d14ad33060f180e6996f0d1c1a583ea90a70d1c1a583eb10a532ce1a4834b18fd12e625c881099630d1c1a584c907dd) (ReplayFast.packedGroup 6 0x1c9d54911800e4ec241ec007107923e6003927491db001c95d48c9800e4922447c007241d19de003867683a3001c0e8433183ae0be419892f48ba7146c2e993490551223628283c290ff305c48d8413185d204e12388128cd3151437d466190ea0fd4a4f876089c703843ed44e18766137e2a58570839714542b841c588262a9a003c007038a4bac6614007800e072c27184df08ee3474270828928f6111470041cb8396001c68b41cb800e072a0dec2cd1449001e0de888d000d07160de8007838a066c43f80070cd2198426f84e11949073e9a2824125bd072e0e781cb037a07149608d7c911b2e54661488ba91e0f8a444c0e109a9221e120820e910b0ecc972487f90fe221426f84e10696221c25184a914e1221e27084df069629b42578a66910b1284a424883895e24ba440c9c7176e265c1648b1c90fb21e443e8c2490ff1284a43487d895230c243dc4a3184d21e625784a3185521de09e8d2490e7335c4d948718962128c525486f931a250417d89428bfb17f4a64442385f640da045c2d308462394152865b011521b60ee8683294921aea238dc490d34fbc10e8d3090cb1884a2a47458d7a4fd2256c4ad0e891eae9fe92090f55218e02e8d7482ff05fc31694f690ab12c425789f110aa2b5a0cec83d03392186426819c90bf079c0ce48578f3a1d340414855a7262b02429c0d300511d160b493090e8a5222428d42b06d11e7e310864288071e7c3c880208173100c05c401b80362bc21adc01b06b5189600d8624909f006c6a64179803605e2116c01b0459213600d93789097006c9b0484980364c323d3c01b0f4d211e00d88f8908b006c690484380362832420c01b279120fe00d93c08b6f006c2db483d80364e7241cc01b25c520d600d92569067006c8f64831803647ba014c01b0051148e00d8522905f175c2448438905b49f49b48596904704f440c4573874615ca410c3931871207e19f8c39006a4c7240ec72b0ef2106a40cc1dd26291d3e3a783ea902f070c42f481588ee0ee23b4c52f0ed11fbe19287ee90272444a0d44658aa6119212ac5d714bd07960f2825484e7137c139426f828a09ba1ebc5b107ad056e0ad8d109023056c6d4480d82b6328a405c15b1bf120260ad8df4900f056c6bd480582b633723ffc15b1bf51ff60ad8ddc8ff7056c6f647f582b637223f9c15b1be1033600d80cc8fe3074c99747eb859e509a3f4c2f72a9d1f260b7953e8f0b0ad49c0474f87e212fc1f146f381961c12355c4c1279d194603880e48c8b1a249ad463f82b6356a314c15b1ad9185e31092848b67056c6c845a38eda50422c2c175097e4f3a2bcc3a30ae9148694b92012c3d14760f4937289b31a1c2e044d7978a11e2263c4b707c512e60e3823a8807100c3e44497882a23b2242c07102bd120e0388e8688a30a8c150865d011511262d9823a8847199432e8c9b05e502de34080b6851b0e2c2988031051a1aac675440d88b24cf2204c505245d0fee1828a5287cf086c7be43d98a8a18a21a6c6390b0600c43f0434b895612d42588c6a86930c0459043479e6a454c0c58fc686670ccc74d839122710cce1c583891d5107b699d819a83271a1446440b98bfa350a045c1b724a9009e1cb9084804319f4982401b90da008400d82cf07b1006e1a6834b032618fc1f3802103da077c43686810116009c1a3801b06920ccc0958815017213ac3ca86e30e621f343088f8308ee4ee440593bf18aa086c404433383260ccc9b2824d0c460d341a5863f004207b40ef886d035a1024a7c83fb10861d2c251879909d510260458521004e006c1a4834d025e099cacb8ce687f7064c0b9833326ca188c0f6802110da53e442084c918fa34020d6c1df027654220c9c3e7004207b40ef886d01160ccc0c98349069a212c40681ad19b2132442784a309d61e5437183fb02ba045422484771b2e4db423743fb80420ccc43682ab059e347a0d6c021032604ec09e81ac87cf21b401083fb059e0f9a1fdc3d907cf21b40f686810042022c1a38349069a2a243ca87cd25fe4dbc09a806308a211f423b846f0bde4f2c30843d990aa00840c9886d05560af416882c91042496420441ed8042022c199819310da21a44288cef10fa336444181ed0fea076c64183d910a61a2c1f3828f05560af41649255108a20e40da94b287cf022c4348c1906650f6604581ed0fea320c01081db066621a466c888303262144311887d10da33bc34182cf0bd220e4147881929f2211468d8578851f13641ec41ed81160ccc4348cd911061364010887d19de064c428886d19a64a9c439881903a6046c0b481ed059e2cb4061823f106107b6045833310d23364441819310a24a9c40c81690042046c0e98cd310e6136443e8cef10aa214c418868b03da030c92a82ab165902e605c84a30962205a05cc8190956220a012c68b0c8500860138021004a006c65b87fe81170ccc0138021004a006c04583e70ffd022e1a4834d01720ccc344828f011611c458c428f86920d3405c93b90666064c436931b1096210421185f502760af440981d30236057436f872f051e0934974408b86920d3405c93b9066621b404584c3098e0fec42087f10fd6204c26c831902760af462783d982360f62045c33301160f9c42b408b8042006c045840d0666064c01383471916212c3f8842300e6))) (q (q (ReplayFast.packedGroup 6 0x379c2ba49eb859e27aa917d58118b948861ed83dd0a322f6600e821095570b3416589c293b7276c16582d117b1258e5558ae3059e258a5a5ca5708d526164c28b4aa43704340e84a97952e288290cd0df21ca0e1c870518184c20bc27ecd46526d248da54bd531230127a654b89e89b873f644d04c419b8625a2547ca8f18812a5e54b830705f22a824f4c9f913d227aa90bc25f05dd2c464da8b1117653106572896315561e6c4f94b1198621e6c526479f8c921e7c266434986922c423f4c7e9188137a641c8de8a41f12bc5dc518196f228ac1808bb89b7336e48c08c18964f281458d8307164d48164888b20a3e712bc2588a52a3df2ee44cb8a2b0cfa4dba598cb310ced47b62d78550a3d715b42914d718c7235c28f3c6210ced477e9b585d3086d475e09281270051475609e91d6a3631c746bf518783ce03ba8b5c89f0c85447688e8ea9042e40c288ec21d0432396a3e8c0350fa1444622690fb888a44ca868c683065d378e3328de2a13f080c10788ed942223b2700d3e507e121ae4358bc4932b38044ca82cd135542162948d24a0a3407c10d8e889a37084400e8d1aa06f07bc0775033a72211da803c1bf014e20ca800c4351f053fb65ac84769fcb0c84419802903a20434154472181861c827eccab105722d42547c96315560ad45474fd7911e04aa0a7c8f9029d3ee61028d7e984b12c425789f890e321c461284ab14992b5e575896915622b5c7afc2cf12493bae00e8382904b537c412916b071a46226fdcab31bf62be2768caed2bd6148a4b9c2c512e60afc163899e92e725cc30a4ec3807a582275ec6030ab136d63018db492e70b44166897298bb31745524ebb863e074275ace9b089a391a000c527043615040004e698cc619d42e04a6d894629b272fcab115d60b3c4b44e4faade385e70b8399072a43f2711c65d28e1387e27384769c370a9c154828105b9385e74483931d2d31661538c5905513856898844d1f8d384e41982da9a4b086c6924e1192ba2b441678aa69c1f0f8c24783f09c1b02940bc83e298bf317c9404e0987ea106cb1294109c0f0b441658a349c0740a48858dff2221380616882cb175137fe2c5809f07ea50d443a4dfda92a11e26fdc20516a537e619085231b0a1754a7e4b29965233e458e43d986820f626fbc3f528ba589420d49db93b6266a6fac607029a0a9c1408bc49be744ec2268fce9be340cc755821b22cd37be4a889570586259a4d2c5490c11253e437894e80034ab40004195935a26544a28195134937b66c282a49bd736141544de98b22148a6f3d2e5278d29a6340867b18e91f5e3eb84b3094a29a26bacd751d3136de2a595ea91930c7c33b88c91b6d072633881c908d9378e2c8884e9bbb19942c88d849baf0fac1f883cd099d375652b92b09ba70f2c3824dd1990208326e6cd850ced37066e09587072e559a6e4c1c51185370e15a8a949b833d047a583911c5d36f6025853f24cd36e62268c188227044c0144db78c4e148a598cb310c06148a6dac3730ab135de2098bac96972d2c6bb8bd89107128c4414db383be2262434c60f10d136c630791c69b5b1894a834dab94ae36a648892b09b473b942208eea9b37134c51883ea9b33112c22690fa9b2f111c7de4d95889a112c8c34d919d1e445c1c891009b0f3ef4222911c9b0b181430085229afb163c33b4d7b889a112c8c74d2b9a5635ec74e83871d3535ee1c78395225d35de15e899a9aeb43fc1ca91189ae33a1c86f838b21c135b67158f2107163c8a6b4d0e51d0e0e5486f4d639cc6416c1ca90549ac352449268eb907123b02013d5ef1ac2009c7344d6187120e2c7384d3b9ac23aa469d8ea09ac335848a1838f22a935866b08d3b871a0e6474e4333866634ec8974d61872244f26afd4c31e49003630785290019356e1da8461077535663438d4f908e190a6a6c1571f95352e332866d0b21350e62f878e9a83246c2f1891c829f053c0e84d3ba2860e5c74e481d903a338a698c53f107534ae89e8ea1071644c241dc52b107534960248541286d085647682149a4304140144d1f809e52fa44acd1f112a04844484d1f8236047c4554d1da542505a320c8350c81346e3128cd69a2f02940e84d1182f2126a5b3cbc1056a2d9a5b2c40f16c9341691387609a0309b41334cef8622339e39e86c299c320c423446fd8af61bf266ed4170cae1af266cc40f18e9335e2c783e2892b125440b4cd3a36e434484a915110b6469a661d5b106691276312849c996f16041a1852d0b8e48ec91b4cb3908200a421c8cb182f20f3c0534ca982ee00a2652c1450225328e20a819299372104077485790ae4e92645d47726d52b3e55c8ae1119a103c6858ace8583047c1608685060653d2045c259011510361ce840c990b16dc641c0cd0475320602d805703a116c60e0925f23c216c42054c7d84860b6a444c031111131ae1369294801f003c0914c6781da0742627d495086930be13b92ca9857008c0974c19a00210f42238fd68f971a04a5387cb18a9305e0f492fa90c70f7c1ee858f0935001e003886296df001c9bb419d800e06725b5c00718cd2c860038b6a9633001c9cd4af1800e2dba576c0072bc5297e0038d4e94af001caf24a4b800e5462506c007242d27c60038d60938f001c6e0498d800e4a4a4a0c00723d5175600385d4925f) (ReplayFast.packedGroup 6 0x15447c93a715b219b46c28ddd25820d741ac83ca86bb0f341ae432fa4960cb4375839b278a197419782dd050e0b6c140823f10d603ac674803b0762511c70d8145200e4a9c7c146eb865e492c16e828705b60a0419682ab19d200ec0768085045a08fc43580eb00c60ec437591ef0c92058c7c184cd090e1bca375c3830a360f2e6d48f82865f00ec92580ed05ba0a1c042822d05b60a048ef8385047e0cb443581fd01d6091c15583cb1d86206457888230dd64f141cd962f0cf219741f290071c36080c511832e90470b6c01d8dcb1a16211470995a515b120660bc8cb117911bae76181fd047e03ac12380d900761bac324816309420f948038ddd1c36080c40c92f522a120664a48063103233e451a84eb0f2a1c2410f957290332a6c10f870b0e922f5c3e7c3352a4a31ca375c4cf144649fa1e5c03b01da021411f886b01d60ec41f594470c0a386c7f2814507960e0c28d8cb31f050d76375853706b91bae70783eb0a26222c9398f8289870d2c2578a6c8867556c5dc43bd85ee0c145c8432d877a0eac19643bd85ba0a0416d8cd112524e9a196c2dd050e0a0416d924b01da091c01d8063010a08b43e7847123be0cb498d8b8d172d0cb601d82db05ba0a04925808523be1f3c23880ed050e08b40fe8e1d047e03ac12382ab086624440a28ca5166e05945118bcb07e20cb42618ad925821baa196c0ed045a091c03183eb07e20ef42508819034e0cb43a58741048e018c5c185e313ae208c6314b83834e0cb43a586f126b604f44ef443380760b6c16e8281249602148ef87cf08e203b4143822d1c3a08fc0758247055600a42198cb11446091c0318b9697034d045c0830117c110ce2198a2317062f2e2688c189707018c1f583f11b960ef405284a103a204d440c86eb946a178c5c189a1146e2f343758bd4903320644ef90d10e961d042f189d793264e0c4eb4a35946a2f2a8efd53519520bba3e7d24b01da0b6c07587cf1222307c23b47cf810a03b401d802923be56143e751df847e11dc0a691df183d2df65be8bab061228a2925c03b259a0224028804f05b60b749258df505020a1c32e866d26b2092c9cd939d27ca388a9ced2871baa3e0a9cdc1331c454e0619082da87d305349dc81d1086e122c24983e899af0fc41f5848d19ad4dfe5f78ba3060e28e29bccb9117720be45294b7d860a0c0c52244ad96fa0bfc5ed4421884212b29bbc62703014dd649a82fb11dd2e2e5d98b8b05f630c29b9c5c12452545293ad27513354d9e7fb8445236d4d9601c8199032e2dba9a8d34f09fd2f4e1e780289793384c0e8432f80c60cbc5e48a33133a046c7ff432f865e1d0c38e93511046277c2f189e095ef178c5584a3597822bdc5e98a35133e030c18d932ea6c3178c56b535b94c631943f889cca6a330ec6bf8b04a69b1a0c4df41218242047c4a34a07978e17021fdc3fb163a281c1838b2e87f70fec5dc830914550fee18183fa9fb73f6c7a4818d1dc94d065128a349fb7063c0c48fdaa67f2ed44df89b68a9f16e42a7533d86de0f2429152759132104c4cc521b837e49d25f4cbe9114529f63368ddc92df18544b7861514fa0af44a85205939211da63ac93918ea104c628446b906211ac1d2846e8213042490d4c1fa4460e949dc4b9798662ed44db8b97183d2dd615c8b749b6b36d441a4db98b56156260ccdb9089630624b7c2d112dd3aee33694e49bb7376c28f8b6095271254902410d821a042475d8264923f247c5f549899afa0f82156c2ad13110abe16282af1525479e34591e69afb16346be532b966a0f8a616d32b18594ce64d489c1081e2762953c4870865130e26192a726914cbe09e828ea65724642098c149fd356bc5f54def870e3fa2540c15f03be53ea4b9c9731bde2a04167950095032a04557496f857625ba768d32b1da14cb60e48b309b9b0c846e65329a2a63d8c0c48ff885670b2c159898aa63b3db40c49004a62b4ac47c1530d8982068a620cc411b854c2623b85cfa4562ef49dc40818c7a063c04045cdab12173c2e652ffa7ae52ac3d346058c0a181c6c283c90705306e60d9188a5fb12c42578a44a5f73fdc7b0818922a14bd68b0913f1e7237dc8a452e3988a1c9a96bc66d0cce177442252cf9b360fc21ecc0f30136160c1ec44c7898e0fc20e5c51b039525564aa82fb12d14b2e0dd819aa58729cc2b189f494b3296445d841314dd311e62388cca58321142054caf806a32ba95dc49109120fa24cac9952b354ab65278bb5185a52e461a52a7896e13c494688ec972f1a0c5cb52a1859e2572949cd850f4d4a2e61b8bb7060e2942943c019258549fe7e5844b22b949de12c82f0a4eb06dc0cd47d789ce1f5a444c39511114606293923489c70e542714b97859e4d32436c2cf10d906b615e81ac8ba7176c2e9422f859e08ba5a7c03f172d189e313918088cb07645a7405d80ba1192676c48707ca144c1f080230a2a10da476c20311d905660ed81589677136c59d428f83a60a3a26ac03109a91c3e15d870e974b160c676450d8a1a2e92621c2c518851f4629587d0a4cf4834a23525991ee35dc5d94de19bc22b0a92bcbb7249b178c5dc524b85b613e401d92cd1c26386a924c2d111fd49069e880d6898f131c1f54e0f9c1e0faa7f2d3a71fc9276e41982a492c7276c4b151ef962247cc67c91ee9bcf)) (q (ReplayFast.packedGroup 6 0x15ac2df85bd070a0fc45c0858f087d253e18d80bd02760a3a464c8c90cca4ea2442c8c90cca05ea157c1e303b22242156c2af055a25ba21fc56d087e134c6eb8b3085eb1284a4e417b82f60bc412f82f5005206fc0e0806080bb253c02e8884929f253c120944700ba54e45cb49558482511a4a7c05d166e22161dd824516ba26523c2c05d0775181674c9029043644b22c7c83525b1118e4aa895682fb0904108405d80ba1a34120824525de05f404984630a66094402093070256007c9a2826f0f7e181227bd05321c640748728dff21c1118e120824500ba13dc3df868d25de05f4049859d036e118c2b6894e88c7118c14282a089ef017434692ef02fa024c0fd952f2ba9118ea238884859336dc291884f169505f602e868d0b3a06e40db92ef09ee16f41228241048e05f4299825108160b244b987bf08c6153410880150eba0d7c5fb828904b2163c44989e91e7245440708ea48b1f2f342c78e0700e22e422c7caa910de0ca2231c7bf0a660a9cac083e51bb90b260be8ce902fa094430241bb888a3a420bec245048205f40dd94470766547c4ca41bb848a01740be82410f7e0c4c346859d036e4004150417d848205f42a694470766163a0bec17d0f0a118a0bec05d059205f4346859d037616f4620478580ba1a342ce81b71b6e0b246ac937c85930174346859d037606dc27b85bd05923e0c8008a5704aa0a844d2898c88c7400414442c980ba1a342ce81b71b6e525427b92ef17aa134412382c90376091412087850ada0ecc31284631319329652b8430988331047c14bd580ba1a342ce8bd509ee12dc2de81bb14aa310652b843700324aba5eac05d0d1a13dc1f58289177a2952164c38505912f365e682cb24912f3644c82cd11492aa65558998934f2894168886e8f0b268c6fd8b5317da2e8c9bf87848b1f1ed42ba42af855e25ba164d0f91d2644541ca890280bb0174122858f0592253e29a85750a96547c4ca8b968b1f163c02e864e8c0b550c302458f80ba09142c7899510ab547c34fc54b26f9163e87c8e93224e44547dd852f072a1a7c60843d3ab760f4a21fc56b0ada211c31284ce80bb15ac2b685bd0b7e0914120855b048e01744d389630f7e0c4c6fc858f129e3104ac0851f07920f342188bcd237a46dc42a84a3087e258456e822f15512f364498dc908264a84568494f848a253c1f29580929f128412085bf0b7a15ac2b682450f7e37e428f897306260e7c5ea85bd080a09142b5856d0b7e091c6e492d11bd2253c4238ad712aa0bec1678a9e8b1f16fc2de856b0ada269c5e68c410482091c12287bf1bf20c846be858f0a3e0c4c4b1958107920f3421886471b863294728d1b7087a46f26e1cecf087a3b4a652c2171b86220c65291cc9b87104c0388aab24e93296823909d22ba3db414f929d05c24362620c24507da56025e6c05d2c02269c12082450f7e0c4c2df85bd0ad615b46fc851f12e62f345eacde91bba0954a7e828526cd2f362de805d073e101412289a712c6091c5e6841315562f041689274979b017412289a704821efc18985bf0b7a15ac2b68df90a3e25cc1cf83851bd2377412a94fd050a2f348d990a11c12467a5e6cbcd17aa38246fb8f0497ab3fbc22291ae979b466c2228fe6890728844da8483122d269e02e8ce900ba0e7c1c286059d26449c88a91050c0a448c79380e1010243a2416c583105918161f28f27134e443a02ec24500ba56041c28b9680bb0fc412083b3288e15ac2b685bd0b7e091430287bf12e60c841898df907d635f41e4805d054209645a79000972f43e47499127174a41724a7c31f119219946f485d505e118166ac82410766511c2b5856d0b7a16fc1f5894f06420c4c6fc851f1afa0f241e6860500ba005400f82a108724abc1428a54929f0e142b6824107660fac12282471702253c01f9271172e06640cb8125000e00a404a90f91d26449c79391150a5e22225cbc1f3099e04aca0083c7003e264e06b888e929f16fc2de83b3070a2e042b5856d129e148c52b8a54929f0fac2b5856d0a3e35f45cb846388c62952437c86f129e268417c8992970303dc6a38d81174a3242512ca25170124a600f89288567370c1598c4097970aec4c040c983de03221bdd5ed06f52f26346934697731a3c9144b978a4626946be446586ea0182175c2eb08c92e4608d8e5095272a4c0e84b838816034c9a24a6d8a664b7a1becd85054d0deea4a837b06fa154c15345b98b7229b25aed51d16ba3b541c98eb296bb0e641ca9188966f3a4c89290f9072e2cda546c2bd15192cde7499023224a3c9c87c821b17fd2a6e07088c494db035411d48939126233c16788c28dd71bacac9821d042e3be251ac2b916b9275e0388916934f03846fb4953a0a243f2494c01d03023202484c0152c41222e6c282a290d714ac297912c9047313c6974819a0c2398c10d900e8dd73cac715821b1de51666084826a88d3511c1d942c980825722158d26701a10abe15789670562254a157c2c9055d0f2e91191e908ce11a42aa859887370c4c1069447041e052caf5435d934e01c448442c5821209a2156c2c5058e0ab2197c84508090cb69c0924b048e03ac076823f065a0b6c16e8281050e21ac19793e503960f2a197c2db249608fc19682dd050221ac0fe828701da03ac01d832f27ae56cc66894ab1c26) (q (ReplayFast.packedGroup 6 0x514c28d945a96f711345bd83931bdd36de00c94929527117422d8a929b6b07042058e0c9b47175c2334d9990a6102a6cbc02910a6374a650c3891cf1326607b8ca1070e0e5464c4ca181ee371c650491b9faa3fec1cb8e4c845f23dc48d822f1225364e02c80d69b1f06340c78ee89aeb21249ec4b9388262e4a5e7c071179d35c60f4822c9adf10c47c14b5183d613149514b4585b6384c1544a19968a2d4417c8a1895632b945588aeb10ae25a258dcd4f12112c4e6f582da94d30a4ca0c4a0596262c6c17c8a0493ff101c20280d32afd1fbea3b944d07c10bb614a829705da205c0e847e98cf648721a4c34913fe1fbc3f443498fde0d244ff467d94d219f463c45bb8b7619da429c0cf10a50bde17b8a1c9adb35bc5f54d69a78e0b6a6b1c3771d79353e0cc819703a130ae00b8c2a9a872f145c793b88b7723b42dd4c9383ce212c0774c91814e20c226bc4d705b5322e6e682da8bb317649d442ed83a20bb41624c8790660aa263bc459194931a60c48f7298bb199c6da4b578d8a2d5a620cc83049530c652b92b892ff111c4bf4aff95fe321a4bfc43d2305237e4bf807111bd308e8c6844123952e6e223843d1d612bfe2238afe895b12b418282f717352f1e32e8bc697c351dc9b582f105de175ca504a67a37211048bc44a994e212a4533425f84be32125e6c43d22e92f1e332866d16612e3e9b5947712f92e0608795a296bf4c3c1964af3a6ee10e2550caf3154208145a24b57a7ea02d404e90668ce31994336867116610436086826696a74e648f485b896970b4c196464b8b7247a43254aff887a45fa57bcc8b1a5d2b06166894c955705343038a93277118ae315927695532aac5e082d11551206640c859695674bc480184411fb9127e312849e93f706144fd8614951b368c4f9c44d2b41253e87a84412225250625a89f2924b47cc6348c309127160c2c0906684fb382c6c9852284e309f41388f9e8c5b34bc316936a910b00dc0188e468c0b20d4321443fa12641d20dec1bd1459105e5638a8d12b50176442838500ba105c21f868d245235741bd8604910b105c21f868d0b8216ac7119229110a01741228994910b017420b843f077611c41da8383002a00743d38605848a1efa272c3d71dd5017620b8e4f0c0a105c21f824500ba1394436caa515662b1c4ad8471124a2b02302c4171c9e21b4272860490db105c21f868d0b8216a491483bb076a11c45e38483803a131a20bc245082e560412284170f7e10fc34685bd292a091c4b9826f064237549c895590905179e5e68892890725cc3df826f15ee07ec0958be12af6224c4f48f3701c2385220bc2450ab610fc12385bd00ba14d420b95e908f215d442794950a72152c241886d1aea35a46b185e70c624c5c4a092b50a5a177c959833f068243c22f3cd7124ae30dc4dd891d16be1a0c91e44838a96090434684e7272255641f884b7090635d46b18d6d1ae213fc2c1809b0f761c6c11482df251a2d2c4e34483848e120c2f3863915fe26b44878a451806253c5ab45e79d3243fc88c8f2d0a62577a20bc4170bce35644e845e7848a10fc02e8471082e0e1424183a30ad614d42de868d03f622146ac8b810ab6495c2f381eb0f92375487b8b53186e26ec1178c2296a7178c17d8b8e8bcf4a2c43785e3124a308a20bc38509062e0421f805d08e20e8c2b58535048216f4122868d2ab20fc425b84f3194a105c9758a54882f10fc9c8868d09ce091c0fd888510de28944f485e70bc62954095801f111e49041f9841709fe3a6487f911900e2350a20bc7b10f721a5c3bc84172042528c880486d9346240c5d18bed10da2d4a5b5c45b16d52ffe1c38e4a97c355ec10b8f7c97b72ac40c98ae497ab18e431d912a86f3052c1bc4b7d8c72363a5b8cc930c7232e25a5c0f71af232441ca8b8091974c043db48c1a6ea23ea211c8cb1186234421188c09153230c46588a911a12c9e2fa949c86f3034c1bc4a9796fa2c9a462cd991b2e3eca21fc43f08fa0172302c2471c9e23145b88b4a887f091402e8a97048a10fc1c28604903348b41a8460589ca2f54a3c8bda89cb18143758953103214bc2728c3897b7091c5a58b71118d2f561238b4b16e2230c67c88ca972f1a1c8b54b91838e401a4f3c9f7057a279a516c41314592dc65c88b7101c23a245ff8e5896e338ac790803116e23bca5c8ce9701c23caa5b8c54116e12e2e2ea828896e33cac41d8f20969755c488b90f520422ffc7924b378d0247c257bc7bf0a2e25ca54bc7bf134b525423b496f84ea09fc7ce48798cca1562204c351081220ea21fc385048a017423b94950f7e15ac2b6896f087e356424185bd0b7e23245c08b8b24ae33e425088790c4a36bc22d898c92df10fc02e8477292a0e141f884c9094209143df8247090625bc4d28a9715c926963df8cf915ee2aba4b7c7bf0ab6091c59b8cf9134a25bc5f085f516a12cde54b893516e22f6c4ee8c7700e221b254bc5e30c7224cc74c49a599f225bc4d0949d17c125be2f18639133e23fc0388e9889073a1c86f90ef174a414a21fc24500ba11dca4a87bf12de120c04985bf0b7a0e145c08d4f087e0fec6cc8fb08907091402e8477292a1efc4b783a30ada15ac2df85bd070a07ec5c088850b1e017423b8247087e317454b848323e643aa4b7c24500ba11dca4a87bf0ada) (ReplayFast.packedGroup 6 0x2e5c907847d074a324426084c907c20f6c05181630815324626f922d192e132498b84772b0211f40c18127024a06645cb920f248248f44258c90a47b30b491e524190a64cc291ecd7926c9483e64d8b5d08fa11dc1c283b506ea0db40148c2d012a560487a8f2510d619ba5aec3bb16ba35b4a3f91149923049c6488db2a3bb073400380a70051446e0f38087010a08b26d9c6491a9e47746d94d6f8a5e19ba0f2c1e50669339632e8ce489bf14d4916920f247a4c3426f95b90aee15c40e583af0a9235ba26fd20f2482137c88d5241a47a483c957801909be4902924c1c32595490690d930d245a483c98b85770ae2072c2a4843708de11dc270511ba47a486c986920f262e07ec920936b0502325c2b7857125be0df42a487bf08de11dc88d84451f75490690792df24364f6490780611ae20a246b48570a47b483c9758b9502c6325c092803f25be31040a792eb0c920664092803f193548b69c98ce8a41f4e4c6ac8d350d0e494ca1f9317241e4b64916854b0a6a20d2916c66508fa35bea5a8d6ea41f501429a8b9523cd47be12282dca3cf091c97291cb812201728dec073118d2dde5bb81d0a3730dec9dc42eda7ea4da4a24410d85da043265ec5150a2232f2811c03b26b924be1c98818858b24bc1624e0182d24c4268cc247012106be3cb81af263d32ce0ed80730d060b3caec95ce911f5314570484f83be34640ae414f829e0e9c811414f848e15dc1c2814f237a4f9406c8243065a449c79390f90a5e00d461c875b0d8e505c82e414f829e090cac04327848e26dc1658bb4829f091c44793e507d646e47008327109e091c0e58087010a15bc1f180231966053c9f28f82864f091c193484fa372380412381cb0ade0f8c0118437109d47262c18228909f091c2b784670a6a213a700c243039a03b470093e5029e0fac24788f9079e0cb407680eb263200ec01481090511053e0a781cd237b091c447414f8486091c0a7888f875e15da193d3d7064e0f8a0a7c0ed047e4d2c19680eb111e46f401c91b927ca091c29a828507d6472444591cb003a0294658814f109e119c0e592c6a397383c41e51c9848e0c9c1e88085005146f601c92aea37303acada840a8e4f090c19642b5848e4ce4a1c82b50e4e2d945aa4727848e55aa2cac52d0b2a1c9a627cc4f15ed46be13b92e6a33b13240d1503d809e035a502ca05207a46721bbc37708d90a6e14d820ea33f17d41574ed588fa3b528cdcb912305463609d8b54973f19745cf42158cee0a6c10a518983ce068409281270d11460e53e82a8a2ff45fc9dd931ca2ff3f2c79c818b22b945d61ba91749877146426341ed83ce07b21bfc37f08e20e0a207c40f187545e6022926482270ed41dd847720920dd408951759062548a162c2c50551412623b952d08f92dde22e8da8952f06247a64a058a7e1514824487982c621e2344c8411a9d0c0e31186890c850bde54b92b7140a2ddc18182f6a2474554816821b1d41443e7da8445220544169618a409393272491550e7a1ce110486f50d180be00a2852d477187e133a850cecd043a471a849c64925d255f2811c2470aed1dbe3b78ddea033110488f50078ce211ba801c5310a5214b48c84fef84fe3f7a5bbcb7714513f969088fe49fc70e2c7f14fed96ba4f9ca8f46098a32147c3048d7c9fcf473431c915c9fcb189c2914db38cd6190a4cdc1e51b6523ee0f2899b03b623ea094d365025111a69a58468908f211c44f44338aa60e0a1dec3bd08653e762df8d7c933707946d9899a9ed323dc67c8916855f0abca4d4f5983b63cde03882251df356ac0b048798c8621e43024eeb9ece3ff40c491569d9f0f342914ebda0fe026c7a64cb783f232da712c0351c493acea1488fc9d63483c5d94db383c636ca748cf7b04ee4062559c27504fe3de20e2ccf9038929c652e8a71082622fa21cd2bb08710f9eabd83e71565266669c89429307260c4cc4da38bc631d2612c6711b464cb24a0cc2512822b9273cc20b107d03960f0932701c932a6177944d1951216e42d8f389bc70b6c02e4c81990200a2588d1f31621156633b85590c49358e437807111d10d2e1a584a8984745642228fca8cdf19bc61c497f92fe308a637c24116cf0ed4a23805c90b73c5c7828f6910b63d624c9d401132604aa5a4c4a3095e31ba0d4cb4916cd040e08181a88d5705d435540d381a64e3a2dac5b51ac519f6273867c9b0b0c748f348518682214259dc66d1bc5130e18c8b3a8953130c25445b79cb2365a25cc25d1b0a0a9c2db84b896930b3c5a44e5986e23662727ca55156608647be448585a212124f3c9e7127932460df81c719210986709818f031a3b8212fc26104bd392e42681a0868f0d1c9944e139f6243ac0c58f1e934b2694a238fec9c1748ac23b4def898a068a6f5cb9105492cbe2368438855f077c1574b1d8a361804a7e4b15803a084a17dcb2f163a0bec58a46718cba19c2337c0350cdd37761d883bb00aa4b22146c2170519138627083ba9baf43a413a90ac97372e6c9474dd39d121104748427184e24292506c03f14193726874827f1f7523ce18d80bd265d23a6aae88e911e60be445f4d8f93c2252c183899c9a3b0dbc2da8404814f05c405349ff8b163472422d20d288e27fa382c8450e09289e5138466868f363c1a34dc7a00a11148e44dc38032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x160c54c80b119ba1af434b86fb248e170c212844f1b52444a54cc035006643d47db883f850a4a52053c23f2be6029c1d58b85222a021c042823f27b6029c1d593490aaa20fc04a853904062e141c29127029e018c89280d920ba46042c1864b0f621ee410f92010ef21c1c11391b1083512ee7db84452225029e076823f27b6021c9a48555010a20fca9a926101d6511c205824327ba2e1412384bb171a029c1f585732a4e439225dc28901da08fc9a4814f288e0ec40429261010e4f6c2aa8deb107e4f7454c80eb081611dc7eb8e4b097613149104b8d82120a7468b8028970b090c46d4a9b83a63afa54cd4d91391254612e8b1c864f091c1938ac491d718e430248db848e17323edcaa915a1002e0058045044e1e2611582108e4b0e6454d4701a52a14d498c8dd68537199432e88ed05351b969ec8d71243601822b9c6e90dca0be42b989968dcb15cc4c742cd8d060b34a0a4573a56a1c9437285730e021d1a2b9c57305561ba40e983348e032a6495a86e50dd20be4371870111d6046c24247258d061b922b9c701256a1ba454c95810dca0be43418573070a01dc04889bf031238aa372c6e5171915ce5c287250ae64de46ac8b8c8e4b15cc9bc8b9717191ba637488b30e03091c5c646e9945607842b99379171a2e5c2ad8a99256a1a0c16683350e8e1c2496c8847147201d411246e5a56a28ac2b99379048e23dc08d8b970ab62a64ac08071090a1b9438582248d6f04f40e984ab1c02046c37445738ae654cc5154573860e1e22156d26f05b509e65e38466840f21fc92c82cd1bc1040e52b849a80fb2e4453e82a6801b00347358727048e416412185cc801b0364081901300920034103929520e600c413c908f043601f435691f51d5e0a2c16c82ad20b109e6006929520e6081c83380d925d63c047c88189212214bc46d8c10840f0e140068247252a41cc1cb838b211e3494840400d8206404c103828720b20a148278279001a423c2b99073198a422a2b9c207050a413c0819013050e416413c800d211e14d4123828d2102152c2b9908a84f3081c142904f050e41640819013048e0e140fe864f20e60e5c146908f2b7a4202103cf91040e4164140904f048e040c8098279051631f213ccc2f0e4a1c04757908b211e4fdc2269072840f3e44155828904f2422c145820684f3111457b9088840f040c80980d900f21ab48fa82170092091c7578ceb040e423c84085390a6a15ca081d0670d6e41cc13c908703f635542238441211a4224081952f020e212c0f380a7190109e613c908f255e00548b542798fb6416410e8d531f22055c13c89509aa71f6c82c821d0d6e41cc1cb852b01b249c4288823f22f208423edcf010d6e41cc06c8d571aa60aac848852f203208fc8479447072e379484084d50ea21d6c025853f012e026434b86c70fb60dac059813d030e06245965087889a3e4235bc6b70a6e49cc7c8906701b23c040c480b321221b1c31c959c8d6f193c1c29059048e421c35b821d14da423a35bd0911e02419c11f8dd92102012c06c95f70d621adc36087af0166465c0c18189211e3e444849344a2d708fc9a25019848e389629a92de9baf15dc972805c9b932d2c95f4db3829e0e9c0484da18b7a366238ac3510e2a1d52098c0f10261349629a95bc9923038493e94832bed319e932800b09a904ce0a7813298bb03846924b9f99d201725acc02f01c249a436186bf0db21abcabc812296530e1432745798a6a152c2bc4b158a5e0e5440c49a5982e0cb24a9c20d169657ca3ecc0eb18cd1c5604d87150d82489c94f80b506025122325c5270ace4d3c91a461d85ae4ee44be8bc48c0b4fcc17087170e7a0c3a260c3510f1e38920ffc98900462c82051c3d7262e4e4c05181ff0d0e19242508c97165209962f48c3283ff1924250939307ae028c64b93170c86188c30e81ff04ca08fc59489a50c09099698b81ff0c861874311939307ae028c13284c10c0a11f423b922b16b252a41b68c2d2a7918166eb94a91b91130626f916a84cb4c5c0518c9707ae19242509393165107fe3218605262e325c32484a12726091c1eb922d0146079c30f84df19ca188c30e82651652375c23e8477047e03640c192f918ba07fc26093e108d6476c56289530dd61f4480c44c1a236130230fcc2b25b51816928939307ae028c64b922d09be4c5c32186230c3a099430f86490942058c5948dd708fa11dc30285111b4209043ec864b185a476a3ecc7d9162a0f82302c6430c0a31741b992cd07692d768f182a687af028c64b89728147028c1eb82888983017412581e725b645d411643d787ae13049b58b5d014648b452a4b5d87ae132464b958087af068c051c649024e028c28f95a70332065c264812509be325c9169317172e0f5c23e847716ba326c6ad824b109236ca5aec063183e144c28c81150f7e181433c933e87b749ac33743d78a320f6c5cf83b100aa00a41eb944f24461efcaea43db99362d72051c199032e1324092812709be325c916931703062e5c90780a307b62e7e0e693d710790f6e05184c1099248b426f83b119220f6c1b6836f03fa0a14a3e8523173e1812648c183262e137c9168c97024e04942648199172e483c05183b100aa47740cb8c90a3bb212cb034c91824e04948ee40a383064c5c26f922d192e049c09284c90332) (ReplayFast.packedGroup 6 0x3b8c7c58e47013614b44448fc689c348c4270495791f23342304c3eb063a49bc26384710c11254ea239345076923ee9d287950f9a1a049af85f515a64ed244cc2b9040a088a446d2950769211e42392d89033062c0c4802d20de459c8b1881919d20f948aa914b01c2487c1fa91431956457a40cc09b031244e4297888922a91abe01681230dae1b5436086af28ce01ea240cced0eba005c00c8dda84af09fc07985c904ad0d161a284808c031804aa047ef809a2c1a010c4af00411f9602b8b1e8c07014c4a943d785560f5a1bbc60306ed05de0bb92168faf23ec273899a8fa3053c04843e986420fa23e7c34f16f51e860878af28813149c204478ba6061f3a3c1cb6b1ba91db629788188ec7007465841c983923b42390c0151cb1178690887ee87a7146c2f043bd8a960f4a17dc3bd05f51c7e25f851c8e37148c1e68de8846b1e4438e879d06361b4411a813526e100860ef8020835f06bc9d641d583a607540eb8898871b0e34884838f1d2d0e361c683991d1509861308e131e5206247de45d3809a023a207c04d08f90d8e38d8c0c856b091c0268fe906c62d7c07680eb047e56cc15a8321029a52541bd91b92956174c01e83e8856b0134123824328724ce415a82cb03ba018c207871f16da04ec3f282470f9d1c7e165930316ca1d1c3718da6881f0134123824328724ce415a82cb03ba018c38f87470dc646340b042b5809a2d7c121824706c62ae420782b52c0601349eb814f048e036456794d70cda00f423e94e4881f01345af8363292a0dec026824701b208fcad28ace86c70d8c0268243048e4ce4a1c82cf17410d8e0268247081e4ce40318243287207749a186e30e8e4c0c0318247009a4ce4207824328721c840ee93430dc61d1c36f877d027a3124ae583628e43013412382432872018c99c81dd081e4d0c37187470e3f4c0c602440f97fa103c62d471b99b231422a7c3b50776511c02f84710a9d1c6672a83931c911c4e4af896112d224f421089568dff1a3450346cf8c6e0bb233dc3970a56319a19ec33d24f918667ce856e8bf309b416e45f78096502c9f745f181c242122f0c5ff1b59172e904869700960fd444683688acf20c4803450da68a0172280c7d72b6d12060fc9424854703441514425a232380c831432b82920a82127c7d105dd089e96f856f1115069e4f589f682d705ac4b48a95057a2baa0b5c16b16ea278a0b5c2d10576262a07ccbd521d618dc87740e7941a0e44280858b013e14fc26e83170c32093c07380f9044e1c6438987630d364fbc2fb80ff95321e8207cc71f0722140429f80ff0be217e407c8d7e81ff0c5c30c850101fe4fbc34b87a90ace2a6a07fc4dd0f42183439983910a7e2d0454d80f984361bfc75740e7941a03e43c180e70d2e03fa073c783141a03e42c5809f01ce089c38c876301ff4fbc0a085f708a9039e35e86ad0e821b3c50680f90722012c07f81a7026e050403d93ef01ce1d84240876d29ce4ff207fc7390d5a05ac12783170722012c26e80ff03662a5c0aa807b03c2178418840f982d6186418b83910096140404f853f09ba143407c84250b961ab439c87a927de1d9438d878b0ace2a6c0d98a970e420cac188867b0ac92a6e38f8d7e952f0c5c26e8a96941b012c04f81f706821a943d6856714192a663068564952f2a6c0d981d500f528361a0809f03ee012c35285010f5a0e4429f85650682027c0fb804b0d4a1c643c580130eca4fbc2fb92970c32183439045678722140429f821b0acd1f4618f81b5038205cc506477f850a52622bfc38f221d15168c284451fbd087e872860f22a9076654b8fde825f2c0460a8b5b040a087c97b8d7e809b1c9c026410d863a03b40758b18810b1754086404d970a02141d5804d224d029e04d803301e6062432b941e809b02141d5804d170a053c8568f27014e4184876858327e6042690087b124f5029e82e91810f6248049f990e8810b053c5c280a7010a01347868f211e563cb4779833f0a8207e429585c91df6021e2c1923b246902165c2804d014e03b40758085010e053c1c280d9021204bc87f90a720aa43f48c087b124024fcc86f4109900e091c06c8003012a027404c80970136351c82d9061201e3514006905520c614ac2a083510fa224bc3a9877f18be15ec2bf857d0d3607641f98e0d005215940e893210d0204d44188b6924c501365c280ed01d60214043814f01b20e1402683a51d86151404a80290212333404d8d468a8b3c9c87c812f90d62a12026c0a7170a053c1c2804d20c2409c884912d21da07dc1a085450b0649ec31c852d0f6248e434b85c7248e447c2278434809b2e141c280eb01da0214043804d199a3bec79681090a4e00a491a80950f621ee4900875923920b7c5a78f271dc20eac6088f20809b2e141c280d9029e03ac07680a71532021c0268d4720c6415c82981091bee020482c905f171a04bc7c44b8d970a414c12380d9022a062488d87d1149e0f9482a404d970a0e1406c80eb01da029c043809b171a442c6c09029068201340848b910162337435e8697248e113c0978fc101ea10d4890412f850a04ba5c8c035006643fc41f8fc0971b026c1c2852723021ec43dc92010d8a1d6494f80b118720b7c0198b4f1f660eac7dd4a99a23240848808d791e4a445c82d852703ea15041a0804d0136)) (q (ReplayFast.packedGroup 6 0xf168179151229241ac6ff913e861f062452c412f99d204ba12bc5c9010d05be0b78493166a47820e4d387089a430c8b8825720f104be393832d03fa04bc01d8287048a0ce4048818701124a1c1d88051039615bc0e49314825f2d2c01d806305020a1c1558e1d065a0c7411e8b5f048a090c19b83ab011213e49438b6f05ce034c0978ac485cf16c42f081811702123c60c418780760154b01804d011103fe2268e6681f7113474d40ef93d201d44744081abce22c2005c22b041d00161438081000a395c778802d1f9e0a047d7826d00163e6c1708ce901de402c1f28ffd1fe603844ff40ef8c76063c9418ce7061d002e00282871de20a1c040800b000a3f7c72b900d0a523e6c073c09b11123ff206dc91b2aca246c1cc8718811f023c026960681030a1c002808116be0eac804408180160014143828104da020470e832d064a3ebc7e7900d1fbe400c7fe8feb072614fc12196071de23e6c02282e1067e17240fc8c3901361d443ad881f0cde2a1434b87230df61cfc07d818701b60dac12985890b0e0c3431a84c2810300141438c3d1fbd002e002828720120a1c002800b0dc23f7a005c57902660a1c00580ff072a3f8a005c287000a14c42bc85350502002c778826d026614c426087530eea1d5c3d287510d2e056c1a782ab1cae3ebc7e78d271a523fac7fe80e10b92012c271808125be15bc2b88f850a9221d4a5192471fe60fcc073956105520b6c19b833901de271c0628cd7180d039e7fe8e5701c214c426087530eea0d3c20e93cd126d02062ad82ab048e356420d841d1a820fdc27381df07e211dc250844f06d6150ca4e85ed0c6a18cc201400b8af204cc29a92e509821d4434b8feb1f0a51449234005850e14b400586390006001401a84ff0f721d641a8838501ce14d42ba80810a96091c048829981fe25847f140ff97fe3932073c2870a5a000c0028035001618e427f87b90eb20d441a780e70f9e387428340e7850e14b40018005006a002c31c84ff0f721d641a8834f18360e4c7fb4081870a15da002c2870009000e1438003000b09b400582811dbe27ac76e40038006039c07f80430a6e0d7c005828704da34fc14c800513d602040708f928103002c14380811f2d03fe143800b050209b407f40e7850e002c140826d01fe0a1c005828104da18e427f8f950f721b1404d89eb01cd0a66143826d00160a0472189eb1c8100160168287001618e429682811f4e038481d8f8680070a1c00586390a5a0a0400280030a1217242cd8edf1f4a3e843dc809d23ee00d4362875901620d442088fa680070a1c005828104da000c14c8fa480070fbc19f8287001618e400283c50a5a16048b687b9244e1d64204800309820e1417385079236258438c4003850e002c31c858102b600141368e1d02661f3c39487e1000600d47774409a2da1ee43ac86c50a5a315c7768c3923ee00d4208946487df0a1c0058639000a14b41408ee51f423f4c7ea91f703f20d0c2c0921507ea48e43dc8fd10a721b149fd8e491c3a36cc6e48f810a823f721e2c4a1088e0fbc0d186491fb6294a173c281050e14d42ba92e50a72143c0fa81f91ef103fe7d089eb1f190016143800b0c7214b4136800501fe27ac17385811c823b742cd87b90d8a4fec7c942e784da0a1c0058005053327ac7c840ff850e00142e481f90086002c296828104da58249f280ff1dce3fc47c88fe10b064fcc1a0853f25d903fe2e481f90c7214b41a1858113d648e44cd853f1f1d039e29b8fa91a7e0a62002c2870502002c76f8fa50a5a18e42c0859b0f721b14204809d0f6248241e2920123ee0d0c13682ab1f0e14846ef822b0b4e030c4cd80051ef2180ca238e431f4600b4912853f01ce3232002c00b05ce0b7c14382811dbe14b431c859b0f6248046ef87b30d361eec39f87b90d8a09b400280ff034619247d5818f25060c444fc802d064a08147218b4b143103fe2e385c50a0e33f467f852d0942539c3278741070a03fa204c09d27ca0a6672192251f4d00160fb86390a5a4acc14c85411f4609447d64003867e17240fc86390a5a16048b6859524721ec43db853b0a7a48243d285ed088218342af855d0812000c002920b078a300418c82e50e6e539a394c2870a5a0a047d28fad1f423e9c2c0892f00621ca47d48e431c3a3e8a4f5c6390a5a160ca2487b10cd34804391866893373eb47f88f9913170b842904961872a1e3a334c5c917e1002e14382811f3e17240fc852d1dc6002c01d86691f8600d44b0808f00aa014c7e28f7b1f8e0e1c1a8898b0ea12586143852d0cd23f0c7718035070a0d443a8800b16960a047cf85c903f225847e6930b1b663dec7e2898b8532160c7c54961850e14b43348fc31dc600d41c2835112bf1d5491391811f1519a6005803b050e0a047cf85c903f214b49f28fcd2c123f141a0853f010e3e2a005c2871dc6391c00580e11f8d002e143895f1f863b8c7c5809b0b06391c01682811f3e17240fc852d12c23f344c592011bbe08ac0058f7b053209447e24299868219a2005d2010a6e0a1c68182811f3e153414c800b068a4aac712944705364d147e48de70b7e16f44c6801f0752295c3128b2e93171af493e8fc692c32ca401685c912c23dec4c586bd282d262e9008ddf0456511c7e283410a7e32324b0c049043632447e3495f850e) (ReplayFast.packedGroup 6 0x30ba0bcc0a50a96051629a857082072e4c5cc40a5814a1b8417a80a5048a010c29a82810386040c101814523360b6a0a2c56b1ab20a0412285bf0b7a14d40978005050e09b41f295fd045a18941e68c8a820702940e182f50ad6356414081790b7e16f429a812f000a0a1c1368a11028a0f94afe822d0c4a040c38d41459422070c17a856b1ab205141408179048a16fc2de82470a6a04bc13683ed059a0a6c1568dc5194a07c214dc4a114220a04177855b025e0a1c13682ab0fae0b6c6e28ca505350b3624f862514ae1c6a0a2c0a50c9e0a040bc80a505de0bd412285bf0b7a091c29a855b025e0a1c13682ab1ab2051490d81a3249237bc25f87d705b612841f28dc5230632941664145814a0bd46ac828102f20bbc1228247028a0a1c474906b22a244fc93f8e0907ca452217ac179028a029429a812f000a0a04143826d27ee0bd46728649233a4e1425e92b707ca15bc0e592df296a10c41b3830f06ba0f140c4885a86cf52d4218812f050209b40f8c1f119a6038442d435d915a22dc45e88b90fbe22d210ac2151e710bd629a812f050215bc96f82f5061f090c18742f58a6a15c42a480a506ce0f940e5832f25be563c097942f27ee05e40a28043000a0a04143835d04da49bc1f483390fce271c24482f486cf0a040bc80a505de04bca1793f70a6a001414383ed06ce0ce42b889c7251a124426043678a6a4b7c052812f0ade010c29a82810ae2563c2a4830f06bb31040118b44861f5584589422d834607c48bf802f095245748e68f6d21b2502484e41c38c9e02920bcc0a50c9e04bc052817927ee06fc0a28535000a0a04136822d2676070c0e081bf036a010c29a856f0396563c96f9553258236a4030884d1b6a0bd618783c4845b4fdc937857125be35a20bcc1c3038206fc0da80a5008614d42ad812f000a0a04143826d0556091c122864f1ab215ac1d484fd05b61f5c6e28fe50b7a05e40d18175045a12841f28af100c20b36101829b99a6216c0f880e10846308c11088c10e1a33e43cc84eb11fd07c67528e7f1dae27ac7374179836a091416d8dc5038607042df824102f2133c57884c082f307040df81790c4a018414d8816828b2ca4052c535025e0a0405281f1028a0e14af4943f0aea0bd4aac868d07e2326425b89c705de18ba01bc02f006e38ba0a2c35d028a0a1c00281f105560b341e983f1050e00141b381831b36356423e43f793d63bf21e9c145050214d40f8847125ca091426b42cd86ce060c1e982cd07e20faca1f942087a711cc6ac92ce86cf2a340c49110859b0fc46ac811b048e156c25b824503061c4c16689e3133e273421089d4859b075416685e313410b3616685f30bc6273a1aec14503e2091c2ad82ab05ea4e44aac835d08e209141b389f70bc627e21b3c3d3129a298c45e954b06cd0f4e1e985e3117d0f4e1e98a2f146e1fa44a143d39a720b342f985e314c90d7652185e314890bd60a28287050214d405281f108fa35642b5847707e20fac17a84cf24920fa416d93b90c0e0d742eb898c86bb14d430c852285eb0f341e98522828b0a1c1408005025e14d405281f1048e156c15583b3028a0b4c1f4951f24de0bd45098a43128a28fc04087ca85eb0fa412382f522fe0fdc25088df25a617d4157835c85eb25645458abb156e45fc2fa82f487ef3a940c48e38828b0ecca1f82db1b8a379c0a2931487df18e48c5423b8476092a1f4c1e9033507c609783f1094207c41f482d30a6a4b7c2ad8005050e0aac0fd82430dca0fbc08d8a1714e62c9c53743ef930e27648cf89de87d315dc29a92df025e0b6c6fa847709c10f6629685312275085631c8f7083e3029429a828107b20c740f886910ae24d5c4e383f1096e08521ecc0a50a6a04bc140856f0ae2563c2bb83b307e2556427884b705b6373410ac2ef2519029610a80a507d50d9e09e8f36842b070429a82150a36147c707840b0b5a15c210ac12f0a6a070c1f883eb091e07049608d8d19ae383c28c8575076615bc96c8281242215ec99d81b50ab60014143836705b60f64078801f2766043c26784f10482186410a85ef2af63df4546802f00920fa40c48df31c2a2c5487d43e987d210fc0708891117a22bc47487ea87d34fd435e86c70cae1eec19f85030b2e15121ecc1c1036a06041f4903286cf383c122856e8393061c1d8412f850e0a04097832d03fa090c27c928700760c7419b8b6f08360224027804501220e14966818706720c945a5800504da072409983ab07e20fac2478367099e0604304862725810d9e1f583f12006060c99a8477089e0fdc9958d8307e6170c1b3430ba88a0c2a1b3c44d06ce3cbc832913b225e42c4815803307b10d9e1b390c71e1e413431c83ee86cf1024249876506cd124e396873f235e0c44170863920fd10268b7907111d63d021fbca8d00661134222854520ee44cca0490c0839307f412184f9250e00ec18e8b6f083602240278187048a09b493781c90e3e068c1fb8f8307ca347c6698da327410fde5788d830bfe53920e4d26f09f24a1c20d803b01120144966818704da07249f283f707da130424984088983112c6e343f7a4de0f943f38d1f09160fdc187c85b061e334a0e4c1c91f0628c46ca441ba33a424a204c1810f4257ac7f244039e86062489843f7a29242d48b08a05196e45621f7c03305d9))) (q (q (ReplayFast.packedGroup 6 0x3c22023c0a1070a029409780050066011c76d91c723a203841f291b5013a473c057839d0d7a172c8d14047800a029431c80e3008e567c31c852d000a00cc17680a5025e49a47384047a3560f948e14011822602841c2812f000a0a0413682ab0a520194023863901c602641e980b903f203cc2e483c105c60b9418b80b50022025c1f780df045a0c440a8860b036217b49018ce2862309b400287650e5a1cfc617831105160c9416d422d8a52183446584fe836318e42e485290bea17ec2f687c30d36159206fc15501be1aba0a8c033045a06c40a8865902461d3436b873b066a0c421f7c53b0afa48e2116c3fd24c6517c3f9839d0fe902d613680050c72228435e86c30e7a0c4419280b48173434c1f290cc816b1c8c0028c2f05160b6a04cc0e30c72203405a80f307820c5c04c82e301722284ad68ce2813318e41e0831701e6026411680b90622510c67143c1a9fe46ba116c315013218e407980b925c6338a05cc639006602e40918c450dad02e609d80b903b6077467780b28173058436f86b9012e567c45040b59d020f9473d4047800a02840978281008e3a1476c83e51d8a027405a86bd0d2e1c8c90491af185e02e41ce8ed681733b341c28ec10a7e0fd41b280b9078102d600280330169011e3ff8005006614a4050828104da011c86b91c503f203cc2e483e5235a0d0c04e822d23820e748cc853f0df2162c84d4047800a00cc05083850502038402390dd07ca433c04e80af0d7a172c865839d21b5011e0708005006602841c2826d055603cc357804707de0f948e6839d23420d040258cdd21450fbe07091b3073a464c1a0804b19ba4242023c15502a203cc0fc80330a520d0c04e822d015e1ebc35e87230d2a46bc6178049008e01a418b82e303661ccc14893bf0bf615a2032c52901420e14097828100ca3c7471f8f751ece07e42e483e507c73d741f18f55073a3dc21f1c04b0a7e0fd4428858b1e150196402812f05020f8c1f28f191ec6019471d43e3822618e4294812f000a0a041f18e331c520d0c2c081f90b92164c3d886fb0a8214fc2228e271c6238e42068e3687c7044c31c88050a520a041f18f151eae262c78143e3822618e429480a10502019414dcf130b02164c3d8869723fa3c441ce8f1680cb001408980a1070a09b415580650c7213fc3dc87bb0ef21cfc20e8cf90621044e05080a5025e044c7168f3f1e7a3cec1f28f351e6645a412ac7b10d2e47f4798839d1e71044e0508385025e044c8b28eab07ca455c8a680e101660274109c6bd0b9645841ce9144822702841c280a5025e14b408983e51d4e458c8a983d324d2178c35f86c70d361eec2b285052489044e29680050066224c2cb8b570f71043e0708fd881bb03740028f2f014a44e489d812f1d3600dc050838502170ed489880e1210a40ac07fd44704564a6c83240dd800a04bc01b80a501420e14140828704da03747878f4b1c5e3d3466a8f49088a3d147a383eb090e0ed47a1845900ca4a9c12a9421210a0064011801f0216043c28d851f0a2a3bd4614821307fe3734278811281bb001409780a1014a03748c783eb07760ed407b8445230a121c22c8431254e147c01183e308022bc4279904881bb04bc05280dd1d6e0fbc8bd40e38b02027493d9369114103760529003000a04bc01b863905da124c73340a18c9e09b41438005025e0a6c1e2841b08460a0485880ff226202840f680f3014a54840178f2f24d22d64070872520ca1af403487ed0cad0286052812f2a420f14898829b14823cbc12380e11161019607983990c7200bc29480dd01c60284091815100e2019421f87a90f62589c93c443f8b9203cc0fc86390a521c8c8d78c2f062e0b8417181b30dea1ccc21f85930f6e1ecc3d2869b0bda12649df443f8a1616043548694814303742e480f303f218e401785290da61b5c36a86db0e46489c34d87c7235e164c2f6831705ca0b8417185050a1616042be860b0c1a49e43d1806701421a52211c4230c72001407f841b078a0a6c052812f050e124c7a18399087e29140f6890f157a01c44d64493805e14a431c82ed07a641d207fc423078a04bc00282810c9e3a6c73b863909fe1ec439191af05c203fa211c64f025e0f1475c841b22fa0e64211829b0bc6290c1e2812f1d7245f41cc828703da4b52211c41b078a0a6c09780050502193c8be8eb9218e0e642228423230910fe0b1939309b24412211d13b20fe2f841708a1d27262e2220dc3c5014a106c327919088370f14052812f0836193c75b441b814a0f1414d864f227245ec7a583ef8c720f4eacf9268813f0b8404f91c886cf0e5c1b3429b8c9e0a6c1e2c44d00090d9e10d8bfa86bb45041a0804b19ba41b2187c30f031a06247ba430f9e7e062c8b2429b85360a04787829b1e5e0a1c0ec829b1e5e09b41fb42f583f248e2166c5410436100c31c935124f10ab60fc82ac85370294801812f000a0a0413680330312100ca908e9b216244ec89c80e103f203cc2e485f120560a6c89782ad8a7e41941a08086853747a4af6828b07e62072116c6dd0d8e048ca35801283e342ec0c48f1c838702a4032801282f305e40c6818b1e7905e66349162814b029429a854b0aea02941cf82870af24e1c0bc8245014a0e7c2bc800505020b6c14581c2806f00cc01b41c3889a430c1f7918b25c6) (ReplayFast.packedGroup 6 0x140009191012e019404c88591e9a3af460b89a505aa3ae4145829300f640e204cc001012e0264863897d0a89026604c907f22760004170883714fe44ec83f82e100ca060c04b8fdf1e9a02840528eb900e201a405340a5812e3f7c079913b20fe0b840328183065a0c942e4830a814303cc7a6809b0066048c36992010e463074114406580ca026604b8fef227501960328eb90132000489d907f012e00148c881d91402279405082e10436431c81c823f14d1019604c80012276025c07b803b065a090c19b928709f22dbc0ec818100ca122c2a24099812e0262050c93f13ca01c4455409997c2151204bc00101260264000803f20fe07dc89d8183012e431c42c82e11e9a3af453f88370b9225c49f0918501fa3274185872b064a0cb475c802d00d21a9204bc00124e2145401f80f7000a46445a78cbd23ca05cc81c828b052a3d3475e8096813300049388515007e44ec07b8005232209d48638b4f197a479481c828b052a3d3475e961302e6025e03d8eb90fb20cb419b8b6e80f7060c0168eaf0e061b140524065a31e44ec3248fef0c76283a002c07b00024a545ca913b1fde01940028099218e536c04b4099971e151203dc44d00cb000498c8b95252a3f7c2988f9b1de2395c0738fde800b00045ca9319000a395c778806501c23ff2032cb95000a3e6c5ca800500023bc494a93191cae01947f585792011019604d8fdf071614c426a404780020b7201bc00123dd0046481807500ee2272002c001252a2e546f9844d03b100060028011000200dc04c80470312019469b821480cb000402383c500f60a1c0ec4047878a01ec01b8065008e45bc2bc918a80cb004467480a100960d041e2807b000a00bc03280f303f23d3475e86950d7a02968be80e1015902660088ce9078a01ec000800500ca0a1c13681d9012f025c83f407b8002019413689eb000a011c22680f704da001403280010896004483d8efd088a038c04c907720e6121c03d84cd09a213c40b18ce503fd01ee243803700220a1c90d93d902de074427984df099501261238964806f01ec002801100ca02840008047089a462c0528189005e03cc0fc82871af6151475e80b122de00dc22c9173068645f415880e1207202bc024869c816309b4052844d1d7a11148c88dbf1b76062401780f303f20d0402585f70d4a1a64350872b0ebe1b6461791af28be048c8be85fd02860b8c1fc81550d7502962268f4c80f7011c0328001000a09b403d8099089a3d1a04cc63903121814226907880f7000431c804700ca0014136807b01320624302844d20f902662268f4a80f70004023900300ca0284008800504da01ec22683f680f718e401780f303121114302844d089641dc83d807b01c641ca03dc5c903f2121c01b840900f6113c95384310046147c1f0407b8a7e0d042fb93ef012a1d7c37e83e0806f116401b4001825e011c0008d2b00020014023844d06c202948984001800a011c226828700f644e40008579270d00060028065014202c4023844d225e000401780f300960d0483286570d7a49a4898407b800a019405080b1008e0f6406f844d0b9200bc89885f120560ab407f912e8003001402380b107b20284017800101be113489880e120764192000c047000a11342018047050e4e1c05880a101c200140328047089a000489c80b9005e03cc2bc912f0682012c03d86ad0cae4192000c0b90c62011c002801100ca028405883d901be11340c591370306172426984e722620384000841d20561dcc1568723225e026461740df808e0014226913a81bb08ac94d40b98236001205ac637186902c6002844d002233a479740a5814200441c2839906b244d4897857922710286008812f000a02842268ce91d7102860088ce9025e028407d800481430194008812f000a09b431c844d19d238bc0c486051ccd025e17083c080cb0a0400883c500ca33a48634065878a0a04008812f19d239dc85f8ce9216241342c1927b0f721b1493e8f0e808f010c0089206806f4a9c0118cba80230f14008844b00090046052812f000a0a1c008803717a2011c40c8f3c808f00140528179050206247a58f1b00ca3dda01bc011014204bc0028281050e14a40238037031218e404b80b107ca02d478a829b1c5102d60028189014209b405a839d13d63c1205ac0050b9218e40c4852904da27ac77f83410a7e0bd42c08f00816318e40c485291e3217248bf8cab1ea20d0429f92b31e0d026614591e8812f00140c4812f1c5e0a1c7ed80f7008e028405283eb059a0eec1da8ef513e6412424384f10a9e31da01bc011008e02841c280a5025e001404b80371d36042c79740978a52028409780971c5a3cec79a83e51e66095491b4097814204bc0028281050e025c04c8ea707ca3a7a04cc09901c202c41f2889320ce49149b4927c816300cc85b80f322fe0e741ae4099a2a60f948a34097806614a404c839d012d02662c083430a52026473a8e9d03f2172491f4099813a16041a180330a52043c859913d03f203cc2e48dbc812f45440878ea4808f02841c2812f000a0a1c187804722763cfc75583e500663bac8a680e1013a084c0584047850200140f885c903f20c3c29480a1070a04bc14381d903120f947b383e31c7d004606e8113014a0a0400880471e363ddc7b980658a5a18e41f28f5b1316)) (q (ReplayFast.packedGroup 6 0x575a24cc2d10bea315409d8205291512561228a4e82ab58642498a51145634e43418947059e0cd43a386e3092a1264a5b8155142912660c38493145629444a382cf0d06125469c83350e8e1c244f784990ab6089224cc47119d20eea24ac493128e22cc03889ee8927091c527448b928e0b444f74427884e45a20d2c435292a0692244caa715a225747af8aca8903013c028834288b7497c431443faa761842214c51f1849108e35e93f888370c8c18e82cd093a116c24a435b8c4a126c214835a881b0f441f6440991da084211ad049077d056e0ad82348803056c59641b382b606ca1ffc15b0d710ff60ad86d087f334844ed43f7a62e11f21f7d2fd181212d451f415b900a136c3ff852d07de202422388110a6e112c0ad87f3198a32ac69f880b0fea20344349273100d0fbe3ff83ef0ff614b426e85b30c7247dc3fe8bbd0c5209d44f5863e87df110440883ef0ffa10f4b00880887df110440884dd28ba1dac3af844502b61fcc662864f10160e141ce94030fe90f8e18892c48353122c0d44295852a0d1c963845b091207c21f0d60700a204cc0488535055634542df85bd0ad623243df8ad905561efca4a92872c0e0cac5a7931487b30f641688bca87b328d44dc400d813602740064337813a172a185c89f24850b9e944824a85b3146c963421387460ea407783af00b904360b382e881a713046e3843d1ffd0216000832d04860434196833701224a1c27c83a50756021410983f11832581c5c7821505ce034a162c5b107d1084e1968337042600ec16a4213865a0cdc04883a5010a06fc0e0840b0cda07fc10980f30a2a0b1416c4213810a02441d281c1080e0cb419c840b0cda13e4247830b066e04cc914939905560b64109847129960f641f085e912f10f8630a85eb13c50f661ec86150bd6319453b893b161e23cc63843d98bd256fa050c0a112ad0f4e0508598878b0284a5d43c181423f5a162c0a1058909e60508278877b02848c443ad81421a22094c0a102510e360508992871302842ac435d81422a4a1a3c0a118610d0e0508b1a867f02842dd433d8142353a191c0a10f050b2605082c886430284652431f81422e2a18ec0a11ba90c460509364861f0284494430b8142262217ac0a11af90b960508b3085c702846e840078142001a16ac0a116dd0676050819c859b028459042b381422bc2156c0a115d90a6e0508a5e852b028452b42938142292a143c0a113e10a0605089c684d302844c642558142175211cc0a1122108b6050883c842b028447c41f1814219da0e8c0a103a10216050832d066e021401d8b6e810b028419683370672043427c8091075607c494381bf038208541168255010a4b3416c8239055109560ff832d066e06fc048810d042a0b6433683ab067213e40f89287045a0aa412a82690a2a03ca12acc1728ee058c268423999ca2742116c0a1038212dc99a8e0f19ae0fac0c0858d010a0bc210ac091075613e410a8e0f0a2603ca10ac32d066e0ce404883ab03e20b6410a8477099a122c60f4215838205d4109c0a1074a11dc9028aab178a07fe11c95a483e3018c3de81a307e207c41a388b314a2291c59b8a4c821b0cb4000810d001107c61228c2c83b302846d541d5878e12fc1f641cd871a36420d8c97f18324c945cd8399072e2f3453341a981422dda0c5d2af252a0054286417991862a8c2088aa682df076c9a9415583ba286a0a8c5551cf1050e94987be825f265c0388aa48247204c7f4412183a652ba089c1d7132d042e0c1811b024225d207fc6570e8903f699e870481f7000465e820081ef000414440f380024c8a077c5ad27322e0a053c9d71585000e7e780a71f86000c7d880ef070a03cc7e693e507520e7c7238ee31f8e35347e28f8b01c200b4025833c81e73f1c7e780a71f86000c7d880f31c8e087407783851f960e747e2804b232e1eb435a960d1dc503ce07780a71f860eac7e540ef814e193c7e1400380064a52053cfcf01de3f347e380a71dc503be0778e4702663f2a053c95f014d03be0778fcf0a5e3b8c3c7875b0d8e3f1c93e8f8a81df0e547e340e78a661d7206fc5ad077a31fa058c97b1a790286058864f014102e60d48983138502c633a80a10cc602c40e683a9286502c605083ad1cd20134a1d40af83aa552c4cc40ad87ca1202053c52b104102860508cbf0cc619ac3218a11063e0c841918ccf199633c4663863905c22a82050c0a101ee14c4331866b0c8602bc05680a728263602056c03b015a35948fc8d9d24f61ec422692011a464fcc9898d72815b00d40568d490c7202c427f87b90eb20d441c2838926ba3542058c321063a1c9c1598d46815b00d42c1892f015a03645be903a815b160c5088541006a0cfc0fa831f0642165c043876d0f62170c1c28389240236dc9ae80ac815f03dc01a80a10a62198c3358643067e28440fa925b015e02c465a8c8f16e215042c1844d0fc248e464481cd192a170c2e393eb194d02c601a831f063a02c46b291f91b3a18e417687e1030603ba058c03506ce2842057c5310cc619ac3218a11063e0c747108cb91b3e359c1cb821b013627a40c1866e815b09ac6c593f31ad502860e68d331422080c191831d0142092c099805c814f0c7419640a58b061db2050c14f24b5026641c85af163a47b204bc001252901ee429840680cb) (q (ReplayFast.packedGroup 6 0x2bac0c2879b0c2a05fc3df42ef93ee259c24b8add096e1ef455782ef0c8a2baa24bc497270a2baa24bc9f712ce13641228aae83af2bac55789f71c0a1d2c378896715d62abc4fb830703ae19fc08d84b5030a341ca408adf092e185226cc16905dd125e3df8a9f02fe2b7221fc965119a01cc55c435b80ee228a177ce05060e4e243f84215842a023a116d3d7045905ce0b9825905dd042e0aa8093021504364db82452b02265c08689b50d0a0d6c123889d26061d2c3cc9505135e16b426c810d136a265c67c84af13750d6e0868997136a1a144ad8247113a26e4ac08a790e961e6424b89a306b654144d7435b932e256c4da89b914f21d1c3e695810ab615ac2b6843f19f20d6c2508640887f26e4343835b936a265c21f8cf90be612849d78873136205d41ad450faa9228921e0c041078104360868996864f0c9c616410b82160d62286c3530761142e2b591ea8a1336bc4848d10856b342c15a4507981233e45d545038b5e16ac2d68bd92a2913d69a2957f0b810a0629a82810ae111ee23d839289e32fac60a84111231109e00c82cc880b511c2a8840a874303dc16e4257880a01ec08292d6807b109c32783a107564f9401e913f22be45841a0853f0a4e14dc100828520d642d40fb8256884f14dc32783a107564f9401e9151227e457c8b08f3909e20d7c213914889e3000c79c803322be4584293917f070e41aa271c03d011d0b5e12282d689bb296408d84c0865f0f2419744a98902023a02cd3eb0a3612a49f480590685134601f84d089b711641d193e9003e50fc95844d180024f82029c03b259a014c2e9425d84ba03da266c47d0725130e0498a0306b10e4e1c98e930f6a00ec2619125224e3c9c100905d21d2149c04d92350f621ee490086c527e6228442e44c387263a4c26193e521f1130e88a8f27006a449c1c98e9320ba160c6d995370ed90e4e0318392873300b4293839918b90e4e88a8e931e4e417487491270b060e4c93e44c197d22762217c533085d12a61d1940c8337497c0f5819a8023240c00891bd12b5127e341867f18f1099e7539163043a43aa131c2630bb2099a24ec1e710c1126e33e84ee892b00cc0178e2c8927010c206448baa5e10d407b410d821a26e2244c63722a5103600092ae87c30fac0aa43959e4a416c88c90f5013635ba1c3c4f524690d667db83871f660d6472285371a7e3eea1accfc11f120d647d8858307271b1c3dd927a870f3b8401a83871c8a0e541f0438787263efc01a8db31f6a0e1c1f04393872600d41f0cfc11f623b847c483838a5e1c521accee124fa3e22185cc37061630ca1a3d1fd07ea168c3b042a587fe1dc2148c2050f8a195414842a384c20552126c24d169e068c151864f19d20e749c884bf24090a8e1268b4f2436018415582a31c460a9a151c241055634540308247259a25541558d5d16ce2652126c2ab1a2a0184151824d003a388c4ed42a383f625ca126c0610556093429b82a2849b091c0448241055648ac03083d700ba09341088665251a0a946f5848d23c50a8e71182a51bd60d7c8f1424d84820174204868d16ce11ea110d22b0706154c15140b9882602e20a4c639238901860a4824700c24f941f040618b7a0aac120814903e216fc1108d090f7e0174126856b1bf201741288347034647648f1930700c210348eb434780ba07ec174c35f00f909361558d090f7e145c1eb85750a920a045ae928d097e0d620f8c2470ada14cc8e541498b7e0aac1108d09049a4bbc4b182410f7e0c4c2a682110292255407787e5048e179c2de81f1067a0d1c1748e5083e30aac1208d090f7e091c97789630626084400f85e705120a7c0d181f1105e4d9c174c41315521222126c5bf0556088468487bf0a9a09041088149003e00744aa80ef0fca16f4111856d075209343df82ab05120a7c0f88cd72b01093619e841b272e565a111c54d26f908861228972836704f4a5e410d821a055498b85e313750436120896b0366091c120896b113a0784192958128821d0c38e87470f9a1c24341848b05d2263c0b38183064a15cc2ad8247113a0784ac094410e861cd43a3870912b60c5405e83ff026a08841028981044617bc32982a9049a0432111c247113a0784a2087470f9a1a0c1928222891725ac101944701de35fc4d742e98ab656044ad82e91302081411042e98ab656041748c590bde088a174c14d2ba626c20d9c247113a02f40f083252b0251043a1871d0e96256c18a868d0b82388c914859f135e1f14aed82031302386c09a81b302d2059c2f489b3131e05fc4ba42238ab65604308415594a20554524822313de293c12388b3128e01c40ed93430dc61d1ca20849a8447122c528415594a212545158155059e251a0aac1551472088c52684951456328c52782471165088e528849514561a0c2498a150c0e05340aa8a39128e077416783350e8e1d0c37187090e6a293c123868d116601cc6599333082206ac52385ad03e2184c4f785630446080c5e28c59049a287c37482e8892705544a38a39149e2944249868309370914515449394a2091c45989bd0ac627ba0aaca51092622cc0aa8a4d092a28ac4a382cf10ae33e42098a4f148e0db463f849d0936285224ec36d0b5a181c9dc88711622124434381f08937124c4598155149a12545158a51128e0b3c67c813b0896) (ReplayFast.packedGroup 6 0x105a24bc9dd00e224d2248c9770236047c50444738b7a151a1cac395087f3c940c490e4880b0904234440189820b449d0407f99f601fa1fbc15502360d6218bc1db062d0fbe01b821287170ea41c942ef8a6a153494a858f092d09261c2822304910b5600e8cd6849309241c2864f05dd09261c2838b1a6a091c1c28091070a21541c58d37070a091c04885791a5609241c583f705a90e2e04b8247070a02441c293850d3e0e14a8f8473048a0924000861c85df14d41774383817a4e2a1b0c361179d0d8e0498c4b06b10d5e168804886470db41e38766862f02f432842d5848a15ca147c32309223322104c093112a0d62054c0a9103d015e1068057080907060e08ca11d0507061c58397219105a64a18ac1127904860a787d1075e048493780630ab605a402482250e161d245da891903c251046194169a4de5602090c10d029e04846168d6d074e4e64031855b158a05a45ad813b0572070458081c391321c1c38e872f0521070608682b90276245c46981df1df222620c2c6e702c105a60a781211ada2b1408683af18660b441c98b4b263104860a78091070a04cc67b812122ed05760e081b905a904868a88f61212a470401a838280d704ec20040498092178c0a9404980d62ab4574820913ea01242e6816915c204845fb8ac482432594024806b155a2ba410489f50b9a054c0b48ae10d06046c4df8f5f087e11c456a406b92ca2ba410489f50236012446681db030a2b84258815d036a070c0a9888f09d601ac3ca86e302422a44a598a9d062e059c11e8a7b017a1f8c09e8ad50c0e0c4c535922b02b6511c2cf8d852409070e5748209012625944fa811b02a6310c035835882bb2ba4345925502a601ae1558ae9041227d40c28ae10962259408d8049119a076c41588290d0213ac427936f02ba04ec09b806b01c22a440e182d30f76024c27f8ffc84134e4c56241d585ba0e4a0c2c049119a08f453d80bd06364a241558153030a2a0c1ab8a9112ca04ec2f1828f15d2191456d418584da0614a658ac4830b061454140498092090c556404983aa2b840a98049262e178c574404983aa2b840a9832500924c6c56241d583aa0c942e641d599f212bc25884a315d227d43558ada82e7005400e82090f4d020e0b98bab059e020c2834173848a3032041c3ef02e6243c6078c09135a2eac041874b0f3213b46e78c0282e7302460789ad02e61e743a6808304862eaa0b9c2471812077c34093a5260a05cc1b184a303aa300a276c68103be4c149d281732a0a07545fc44e5870a357404884df9aba1c9c12194d70f7e090c6ae84df29ae13941c293d703fe342c11f93490a32131cac044e5904a0e146fe44df870a11f4412449d906a009223fc8a3082a276221cd58110d90af629b8f091eee3cf42c184650a5a18e493d8f1b0f621a5c94a82bd1ede3bbc2228f6b195633a43278d3f0bb60444958936b1ea60e1471e844f08fe4fb43d585391d9e3d6a204c10527290af679e8f091eee0a142328f1a81f7000407d80151b8503f607e92c082430af40904271887209c2187c30f0811125e0fe92de89030e741a98db90a45003e00783718f7e0b6c1c94049848e012455689f52a062ba2007c00f009a0c9e04b83ba801f01341dd83b9048e036429b8043092e1274a4a929504861204136826f0f4e20cc014865d0cca0a841b893c5050a09640f6864314fa0c9c1f283cd0696411c80283931eda3b4c007915c864f2b1426f83270725137e2879122893b01346ec83b8892f3764ab0837c89031464272427784ee000c13a8fac84ef09dc13f90b888cb09d44f54079a60e0e7c6e5400f805a055c0c480790d661ac436c86c1001d0e6680e90ed1d0e43bc1cc90e4868f439474390e320a643b41a390e087fb0ff43ce438f8b5a365a19bc38f066d052e0a5846486cf00c41b3443984f625ba0e9c0170ec5044e0e98112803f007c39043c5847a511a0fbd21909ed021e0fb8086871b24241c643bd8a5624ba1aec5d708710bbe8f3857685830c943c5422d84b2477a0f2c031162907661de933683af0e147f641ab86ba076205cc89701722612044c04d007202242409397258906461e3884482ff269c4f4417382fe05cc2738123032205d40d58d0b0de60f540f3800709420f140eb8019020212720d5c4e7094205cc0bf819102ea199c0d58dae83af079c0ce8d0c8357079c09180cb04721284686822d10bd0646258815482ff05cc27384a11ada0bbc0bf8415095e2fba0bfc4af123905ce0b9824710f505ce0b98415094624520b9c4a317cd054e573815315c605cc4fb9391158d05ce0c18ac702e6054e0a9817f03ae0914573417f95ce091c0a989f712ce0914557903505822a7c30a81692b321efa0b4c68515121e743a684e703c9054e0bf8aeb09ce2b9c5638245155e12bc0a9816882ff4e4c563415d8f2a1e4c37186ed02ba06ac0c8417382fe2b8a0b4c169272205fa0b4d3a315c5054e0a98aeb064a2b8c1828307189a18544fb832519f205cc3df415395c61a1418a8247119e078c24b8add0a2a148427687d50f2e1e7436684df15a202fc8e983d713ee05a41fe815312cd137e343922909be0be41248a9e8a43091c4678415108e2aea28ad2d115c5137e26f89f6892f12f4177c621248505fe4fb896705de059c0b48a9f15ba12dc3de8aaf0c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d942958d5f089a18e413d8ee9169e101c78a4345805e0a3422684d11dd10a3640d802e80b300bc02c8b95051901660178059051b113477440599e4a00bc1a783451c6a3d8441384471ec601647a784a91dee0a3478a8285034912a69758285005e3d842238f63069e209c29a8e25013216fc14a434582663d820a4c039095100be7b08f43005e0d140258253029100be7748f43005e094c0b98e350dc2193c1ce8f4f012e3d942948f251abe1f72017c02f02e638d20c2c185181a532c5f5418598162ae4121890b047a4a244d48afd055606145aa82d30bca2c8a0c2c07103b604ec10293bf030a1cca2a2c4b707d9150e07785768a7b55ec0708a8c8a4302f405f8afa87f70fec745447f88fe26a2287c041280254bc2b3844188ee0e4a1fdc3f51d190bee17d885907f50d369cc805685ef008c00b8c8283cb160c0f241f9889a11047fa40db889a036a0c7c247069a15dc1a6864f0a7a0364084851503f2063c79a8caf20d1063e29e8243069a036403181090a2a07e48ff956126760d443ad87550d8e489c2908543031e143c781418f80c6036465780b30cf60c340c18189031e00047c99097075a0bda2a1cf65195e42620fcd1ff0212018c1cb94cf2982471c0fc903a8a7b14f42a1834d16be090c0a7834f01b2061c28a84e5132a3c94657905a8a8714c406c8e35006a0af4736903b1d990d361a6853d848e094c02443ad807e4a6408283ac869b013428a838501b214f46578f351ece0d3471a453d870a41a484d8f0311ba14ee3aa92272465148606c8f67282e426a28ac34f24d5143e2c1927a872b0e541ac44d59e5643f474b886b09aa026c8304507823e0d62248c09309220d62280c10d0913046c0aa443f91ba1e3c71542c1961231245eb936324ba0b02133c0490a02288c13341a9835210da211c3a308e21bfa0a4c14919d201241229391156105260a480410256024c0bb89e9048a01221a2c109086a094c0258345012e33940a99549073a48b40208ce9270a1026095952f020255da1a2c6490082039c25e853306be35641cf8cc514da15c40e58539258e46548d391c1208246dc1a085810a5a07d46964149812e03c4662915081e3087c0a9404b809603c40a4848881e305248ab404b809603c20fcc63922a903c68e0863922a1012e0848253086a012c31c804b073a0ea41c29155227a0d0429f853700820d7c8a3858101e220fc85940f1a2aa149c0fc85c9162e49cc10f404ba2ae012c136840904ea435a025c041009646b429b835e809733a41ce919907563b341d491c700823d9c025883f21ad012e04e802d00960d040788183097e4fe435e8697068a4fbc28391ba81e30274a9780f123760c041a2842281e307e4a97812b237603c42e8937a886b193c08441498c760522201c5330ae90e862eb826884a7094c0848217812e085c0b99295050a0c3417783a1086a119485043a187424462177c43f21c9085e9f28cc51d92331494a828505de12bc10b8e2520810bbe94a828504da4f9417784032232416c87289eb2155100e201850f042e3b3473689eb1cf9143e822901513d6406a201cea1042e40b2177ccc522a233149f29295050a0904955934500b614cc6f684af0af615347f282ef0a1e100c766450f850a09b493d87b10a1e100c73e450f8cd24252257d11920b643941d0c46521550af676686391d41094e08482bd252a14dc021809702e6094c14484af0bb60444642430d8a1e416a129c2411c4a0c3404b817304a6471a186c09702e6156c1299119043a3b3212ac52304aa0e82170c53325c90af61708109061a0af2287d099043a39b221fcea1043a455221ace7d043a435215ed29505120af48ab91191d9a087410b91c7208a4aac17782590a1d0af694a828904a60af49558af7095d0af612992950512096421a8823095d094e28a82bd0a4e0874872835920b63c9421f802f04a50af67fd915521320af401781890a5a094a28acecb1c9a3a8473687771c6913b682195711cba08647654435a52a0a2412c853700860bbc909839b07c610d427684bb0a1f29b4201c247048a01846b143e38006111421a914e861b025c08442e182e6042215bc039011d04267a1917d226241d40848fd50066100c93582538c720bb2084d17d20ea160c8988f43007e49ac31c8109081a4abc87a826d050a42fc9f982e10b9219a438b87390f821a8c18685ed056e094a084c03f22fa41d42c191311e860f8c87a8001026242fc5a782df02124a7a098c63904ea0b842e4860528ea060c09843e3a2f645f4898863924d641d42c1827b0c1e0f8c85f84078b9219a466f43e3a2f6183c898827b050a1852174c071159105ce94a8173050a010c29b803d01e634fc8fd804d00a6581c27b83e3065648b41c994d502d505ce021853727ca03cc69f91fb009a014cb03928709f20ba42038c41049619b40b98370880f388c3d3837085d314dc02191fb009a4a5469f940701e60a240298c4f02ba33a4937824507260ba40d183e5080e10049b342e98a6e03cc69f804323f6013494a94070512014c62793e519d249bc122815d01a60f9417484070726100497d91bf208208644f34507889e51f227bc0391212023a1adc35b009112be25d84af042e13b672684451d8d12be7bf8445207d10062008c46803b007400b808e882f56041c943d987b2) (ReplayFast.packedGroup 6 0x55c1af8e9e82af0f0c1fa82511d39053e7558ea70006399471692dd092a14b43674129a57a0832091c2bf0586054a079c1c1218a42f41c88e7681db06bc9d24083921e07841928995066a1d1c3718bef010603b45224083a722020a076c325132a2af44d680710236057a041cc0f010626b2075cc0b01e62e9c34180ed148203ac4d4899502363d7c1b180b106b22ff409d8b5529a248ac5c3956905f20cc4020844721bd03ce0798c0b06ae26a2079c18501d61332076cc0b01d603b42f18c0c81db0f5c98b84cc81d7000459185e9181501ae18c806a8143117c219408d87323c7a026c173029e01340c384de809b091c024804d261e2654031824701d60234101891f17da04345d1868303ba330a046c0f301d60134393930f132a08fc0768063292a02840468be5021a2e8c57c816517c604f40ee831501860a92079c0eb029e0134393930f132a08fc12393db01b903ae026872702e64c3c07989952b66007407680eb19a202841f583f100a2123c262834303020d645f090f681e703cc026930f11b503ce0c7804d003a1c9c207847b030e0ad401d8eba81bb37ec48f9026811b013401d818725fe19b468540598076023a018d155006204a48768059007a3aa404682451e7a03842f3408d81ba000c0798129011a4a2402c803d1d52455479e80e1005a00c48b384450896456c8b180ad2296487c1f984c081bb01648aa915f0a6e0372079d15500b200f47548537025243b40ab915f000603766748cf3073a450c079906f007a3aa479e80e1005a459c93e903b0d7a18dc19b916307ca452a046cf3d22aa01648b3803d1d5200c412580dd20dd01668b391390a5e048c79e808d00b230e43aa9227246a41ba046d13922aa048c79e803b0a5e04a401881a72046014c0468db72286139481887691872452c3a8869729460fcc2788bf507e212dc9448d8d1881069e1c2913920de160c79e80350ed904a679e9155034e0004018809724e644e4292906f0136111c444916302523aa20d3c1a7012e44e20d3c44d000503ce2969166806300c404b8b8521d900c689c9155034e3aa4a90803101e6459a0d3c04d0e4e43b40c384e504862652091cea922724554a90803101e74a043ad86c71e7a49f483740db81b603ca07dd31901f5036e68c8247074a4a1c06d85ad0076366206dc2471a3213e494383af0482028c1228e23074a0eac06d803b2be64c8c3d382630a2625cc3a783df05f607da06dc0db048e4b3206dcd1901e6036c02a847681e703cc68c80fb830e05cc1d840f39a320ebc030839281b7525468a805500c60eac1d783a5113e388c5cb87bf01e612849d480db022a03e41f8810d1d624d3418540f3a92a113c68a8d19070a0ebc1d2889f1c461efc07993a901b503ce1238311204a44ac88380f909fe341492340dba43611bc69780f68113048c01540559a32091402a9581048a05cc06d8055048e4e4496284f9250e1a3426383eb07e2147c2d48b610b821efc4b982890266307c800405580aa04cc1c94055848e13e406d838502e600ac34685c10b5207fc02a808906b2131c0869373023a1094aca876d01e3407c79090f10cc243ca02ac68d0b8216a412384f901b605cc02a842325de37741ac84c70a01036e346922904260e9c27e81b9249d01fe120846925c900ae017802b00fe036c0788173021200d428a805911ba1d54913923502e604243b6850500a6426482d9015043220ea02cc173048e0e1402c40f18056036c03f8241005e03c494a810900ba00d4a2384e50eda160c84c830d1a62420a078c0db048200ac03f80f1222e416c079944700ba13b4810834f01f60e1421a40fb8a82192a079c0f100fe00ac82d8e8f222e036c0e69101174a14fc129864a81e301fc01580f305de03c2079c245005e036c03f802b048203cc129830d09da0d3c01a8583288e13943b640f380562e5c03f8e23113e054caa380f313d223943df40f3a75209343df40db80fe00ac88c80db214236c40a940db80fe00ac88c91c71b62054c10c8053208901fe122832d005e01fc015909b0136455c44f92d9048a471c04b81090a2a000476683970cde0d9c0c19045069203ec178407f805e025c084802b0a2a00d4000807f048a0cb406d94cf20d214ec1a840db806a525c1c3407f805e025c0848035005609140d385830eda0cb406d402b8a6a03cc03f802b0c9e375a015c0f3005e001404b8109081a00ac2968b95034e026c2c192350eda1ee462b8e150d8a1d642bc88a10531069e2268f9280ff14d41c2856b00fe001404b8b95081a0424015876d0af616f42df824504a901fe12080f3031609040d380f30ad60e1429a802f048a163c10b834f07520944129951b12d216f42df8289057a0c7c016850b0af60d1403f86b1244e0a343df911924f64392146d51b069e094c28b8df505190d16a8d834f04a64aac1cd8259051b118c1f142178a6a15ac12080f30b1e069c02e92ab12a2142c1228385072a18ac030817f1c29069e079856b0a6a4bac14282450b1e085c955934512a248ac0d383a92572253c0308908834f069c3c2421780ba069e1a78217095e012c72f416982d2381c0d340f3848214d40799319048a091c9a5828d050a581c19587bf095d0a36099817318ad00be1a2802e80b3408c272402f9e6a3c0c7b3828d17c2160c792802f00b2)) (q (ReplayFast.packedGroup 6 0x26441c422f820e0a5420d4223a772221a030c061070a04cc66281150ab611dc34693911c32043421c947d045e01c46e9417d837a04cc662805d0ad624240be41bd848a06f416e828305b611e423e84d7029a15343f28223067a4e5a111c1bd05ba0a0c26b85bf1212090427a4211935a2af4038824c813347b42d78099053a53a4a0e8210837b04cc662822300b9020e510830b037a27a2006c00d01050dee006847e86d7003426e4367801a125a1adc00d06b50d96006840086c700346c9415d801a0572104c00d041102e600680b885cf003417340a7801a029a0d8c00d036105e60068178815f00340574207801a081a11dc00d04750206006808086af00347b44349801a31021a3c00d20790d160068da2855f00341574343801a358a19fc00d14e10cde006838c866b0034759422f801a08ba198c00d09810c9600688a8863f00344604319801a21fa188c00d1bc100460068010861b00342f3430b801a23a217dc00d18e90bce0068c2c85e3003452c42ef801a4a1a172c00d188d0b0e00688948583003444142bf801a1f4a15ec00d11ad00260068008856b00345fa42ad801a4e82152c00d1265035e00680d68497003412541f3801a07ca151c00d11450a6600688c6851b00344784287801a23ba133c00d1245098e00688a684ab003447a424d801a243a123c00d1135090e0068906847f00344824239801a249a10ec00d1261085e00688fc8427003447041ef801a245a0f6c00d11b1079e006891283bb003448641d9801a22920e9c00d11a1073600688e68383003449d41af801a22ea0d4c00d1179069e00688b0831f003449b4185801a238a0c0c00d127105de00688d482b7003448c410b801a1fe2078c00d0fed037600688fe81b3003445f40cb801a23da064c00d12010316006891c81430034495408d9ebe318ca818a60801b0034121804680d70fc4151400f80620874022400d801a090c0078385170a1332026d0df21de414c3538f1e801f0284035800f009a558499d823f018a25cc123810b050e2cac4db811f06b2032494a83ad25d6254c17d808c8193028400780c512e6210c08540c5801e25cc007929507d6031400780c9009a079c0f685850c3e571493840c987e21284007800d098633e424840c5801e01ac064800d252a4aa2007c00f11b601ac06c804d1925003e46d806b0142003402695612676003c1f880cb076a37640ec808d099e51dc06240cb801e01ac0269561267607641f583f1001a091c267848d0d260a02007c0a111b60e2c00740c5848e288a007c04d2676028411f806b11b6003c06580c506aa06e40c082471096210404681771445032e0269187001a091c035869301420d4c1aa88db08ee0e7406e80cb06be133ca3b804d048e288c1a340cb809a461c050835306aa08fcab080cb11b6091c1f6815b079a51dc0788671200e199c19f882282b702841aa956900d600341a5936b1b0d03c615683cd03a619c4291900705ca0e240a8862c81bb02841ce800d06a60d54026933b11b601ac12382890812143c332866d273e16441f283cd04cd032e46d806b0142003402682470196032406e9561267603c43f7836d17762a1c63d95630cce28c49b592a905e64fdc13340f1801a110206ec06b11b6032406cc00d048e4ab2064c04d1a19030e2b78e2506f901ae46d80a1009a08fc99d800d014625241238163254a0e4c23b8bbb19ca032406c8a3316fe2f745df899d15ea563408d81670186169c0ad806b169903669c68cf8819300344a4818f048e03644ec8a6f17ae31cc20e8b990582046ca92877b05f226fc363927d1e3d031e6278a5481432654266800d801a193c063800d048e02841bd857709be03aa063c04d24d902860069289031e013412387bf01421a7c70b926d206e0324af69513018a30ec06e40a1801a091c2bb84e501d50036944818f009a091c1c2818524da40dc0649561018e03142708953001a0e8c29a856f098e0df41ef87bf084a07dc05080f10a5e10fa050d5950eaa489c93d400d809a40dc06380c9030a254c12384e1018a55849368385251203641da80a106fe0a9c28c87bf098e0f7c26a886d20a21bac435800d15090616944929503de01340218c9b206e032499d80c5030209bc1b881ef00864a54026903701924cec0628181193605dcab081d92512091c67483a92636236c511808c83031f940a882e2811b0134046416581a257b41b9837e82af511c4e4414f95523842088c393118a295411c81a88123013404840459d56044402292eb252a3ad2022c00102220114144814f198a3a920a7c1111c5a399429692350f721d6429a8e9b1bae0e1461c411180623aac2938111012e3a1c7168e6523021ec43d992010d36377c115814f02ae4474a238d3b0c1e15920a7c1110062025c743860f02a5044675580311d3604447504045808a0a1401f8ea1252a4abc7558e9b006204467168035077a160c7324045829e00c475580451d36548444292810eaa489c8c08e64808b4a5475a8b29029e3aac0008e870062183c75a80431d42149c00181570aca1ea434b84451d46176c0888ea519d232ac74e92b1086e113c1b2836b07ea01145e98e9e82af00c42a08e5b0a7e3a742828527288e08ac2cb8e2d0ede39920a7ceb5029e3aac29a8ea100863994716809b0b0614b491a87b12412) (ReplayFast.packedGroup 6 0x22600880ac809b00dc02683dd003a01341209221173d0136674804d022201742818955076a093c044404da8ee0132055c1f3042901360b98055048a00ac1038091070a036c08781550ae601348298f1f21de02ac0524111848a00ac088809100aa0ebc103839282230904088853519d201fe120805d0a9a4aac68d826900fe0a7c0308288817702ec0744223abd250fc16e82db01ee096414b82690c5e12dc1118d890ae509969c8868d26aa12dc18741d9938610440ec41e5a0220794815425b8036053a127c68d0b81053e18689630826053a124c963082a0c32114c4cd00461102110c22123d108962e7847a8377038c087d0ff1e4214b4087418d8ce25392087d0df20aa160c04d92350f621ee490086c504524fcc45082df214e2d3c1ac40e382e602b6747809f808a027c1ac8e990efe39cc2328e62813f011474c852d013e3a540c6863d1c5600cc1768e62813f043c74480ad008214dc327835f008a3a34715810f1d123a64296809f0c723a5c8fb839f07f502b61ac810f1d12038c74680ad0375038e7158e9901c60112087ce99069e398c112810f06b108962268e88821f1dfc73984650089027e0b98ce907ca3a3404e91690f621ee490086c511420d643bf8e73013e398a01ec53700863c7c01e835f21c500f6293803d008a00b408790e4836709140d941db878a0ed20b8c2d32456096c535814d0c0e07a409387e503a205c40ba90d1240a53920d9c1b30bc630ca0d9cc350d160b4c64b879e82df0db453582d3108a27242e786168227099459540ed821a032e07692572b02032c552807103b6044c5d78bb70be64d0c36f877d036609e2089cbb50226032c5d18aa501da2edc0b78bad2bf60924926416f8ac60434ac08075017e10440b786cb025f1c241124113821a2edc12781550196046c08986ef0dc609ba089c28324ae093c0aa811b01da04bca5b814d0c0e044c62c8623288e09cc5da428381da495c1278155095609e63228bb0822705540898b790ae64bca137c4851549093e0768bb7262e4932097cb4720960b6c086813b0196076c09781610dbe1cbc076839308e202445db93bd176a080c5cf40ed821a032c5d981e3025e093c5d18415176e5604076424f825e04340658bb303c609bc1278bad23a61b343cb93a5176d09be6bb824f80362ed211ac207005508be03a835a82070cd41788cf905f2040a111c0110089000e049800281bf006c06f416580be0592104c02b0495073e28981ce83630e140d841ff8972222a0fcc2cf269904be09780ca83ab1dfc12741cf8a3e0cba06bc24101ad040e081828680070b0c00141c9857a08220e2cb530569062e8f4834c82fb0e949cc417b959a4e7c2914133a43611ba08ed2f9252a0172088d319031504169cc82e481cf07e4084406b804609141209495113e388c00d802b072607cc073806b00ba1bac655929500860e640bd833710de0d0c51283590236047474b8e991cc615841c3406b875613dc00e803b08d6366c03540e792820c940e28a8e819f02e4011801b12aa0ed40ff84f7003a170434781f304824d241a3851b022102e601180db18dd008e2b5802307520ebc02e888700730e8c2b6856b1392181c099402384820e6c01c805d00460d546744023804600e4120839b00ba15b405c82510ad6033c94a8241062616fc2de8429051218b438d936a819f09041cd80e700b902e6120839b00ba0944189801b0056289c12280b9072500e60118241062615b400d802b00aa00749f283a701b616fc2de8245068e07cc21480b90221008e2b6856b00460adc06d8908804709041cd805d00820944011827919c2119c59d83d12809008e120839b00ba0104073952f04fa4b1c2ff83a0803716b400f802300362ee401c80cf09c60ee44aa839306e256044b9826f06aa0e3a067c01b0072008c0e482228073006c5dc8046803700dc1228023003615b42d6839306e225ccac083f1003e09441aa81cf04de366200dc0230036094463f824507ca105a00dc5ad003e008c2b68039074e31fc2df82ef0036033c51e842916c1033e18e8f828073073c02e402387de16b4afd8e23003e008c1ce8c7f273211dc1df8ce9078e0f241aa936b071e3ab42408057012e48aa011d5fb1c4616b400f83bf00b2412200dc5ad003e0adc0be801b00721a3c32d865d0b5a007c067804106a60e3c0118101020e04140ea83b906e20fe415482dd108a180499e41d584a20dc407782a8819f05f400d85bf0775006e01c817d0d1a19742d6801f00c211dc1df836d020e372c2db801b045d00e60be868d0cba16b400f8039019e075403083bf003654bc117c0412091075601c817d0d0e1a3426989250d1e16b400f810d056e48bcac08ed300e20d5a067d401007305f434786870d1a19742d68039002e008c0678d9908320db41ea8c2b08ee132c8f180010726412c4aa82a6807305f4347868d0cba16b400f91d7110208bc01c804103aa018411a41d58b5a007c8eb817d0d1e0752117c5ad003e475c0be868f0d1a19749f083bf03a9088e2d6801f00ba09044a9417d844616b42e0801f0ada073c1228061056e1e14128804102f9088e2d68b950b8105f69278da1038e04141508370826718941344061972a018204cc34313d101862df81bd0ad615b40998cc500ba0264122817d00c20e8c11782228133))) (q (q (ReplayFast.packedGroup 6 0x1732006c07b020e095a003c007002a2e5a003c2450072003400a889f006e00ac1c2800709ce1a345e485c10b5616a4023805516ce0d3c1a985230b86006c02681bb007a008c01680e1037e06dc0e4841d02f64d54132877b0eea0f9436387b3084a5654a0b924520c101363df895112e500f600a8f2d1e563c8c77d8527068214fc04340238072003400a80070d1a17042d585a9008e2f2402a8b6706a6148c44f80370056038418681c929d2427c31380230731006e0238015001a001c5e4805516ce388c1ce944709fa06dc03b8392800f00dc0f98039001a00f41f883eb099e123c00a804d065a0ed400383bb079e006c23b8d5b01ae0742026c03d006e00340268441019e01aa026c00d04b600aa01ec037001a013426794770056006c0a7805d002a00c404b803d21dd017602684a1001a00dc015801b010628841858cf914590136006803906aa005444f80370056006c026805d029e54bc07185090696005401591291e5244ac82f852910590176026803703e6003401c8355002a388c01b801b05b6500419b9569078208dc643404d801a00ac00d814f001a00dc015801b012e098407c833e802b091400a4023806e026200ac047004601341148039001a0fac2b6801b0482015402e8953002a01fc100404d8072003401183eb0ada00ac00d8973029e015403f4023801a00e40269385004601849b0815280c300e4006804d07520e7c9c295fd07ca0e4c4b980370ad615b427e81b502f605fc00d832915510136006802b0036018201bc039001a00ac00d9391009a00dc1228061829e08a201bc24100c209141b88037069e013401c9391001a00ac00d8245029e06ec1ce8477089e01cc0708f2d1e563c8c77d8f1f0a4e18e49f78d05289101ce01c800d113e00dc9d4802b073a4e4423b844f003609140a7804d014601840398f2d1df63c7c31c8465063e07040e681ad04c501ce006889f275200dc1a7804d0376036c0c18385005a02cc35e86c70d2e1eec0398399246640a4842912c80e700341c2820f0a3614e409493ed2152442c82b846521c1018601c800d113e01349c8802b00360184122814f072501860268039001a00dc1a9835527220e7423b94952772272425f827d167a10ac1058028809b025c01bc245008e003400d80db00ba00dc1da80b901a100de006803901b601740778023206500360268037001a1332026c245132a0034124802a806f000401b91ef0e0100de01b92950122017401c83f107d60134006824512aa13944ca8224809b0b5c04882410239003612280910d1a003491495e9005601cc044804d037a11e4040853c809b0224048868d0072003491493912bfa167402681b901be493c1f2806127cd02263468039001a48a4af48d130b5a0c84166809f028e14d416440738d1a00e400692291a2616b40398089059a051c04f837726f9027e3468039001a48a468985ad059a0064ae4936b0122136c2a184d700b902260398039001a0c34048868d245257a49c2804d037a02041f8822314a902062d6842f04a2029c1c0404d947a09440264073861a02443468039001a48a4a1f8d1327224e1406f8479086201ccafe83e503ae01864848f82801b0914044800d01220184015868d06e2020433285490c0e0a4c2018da4810300e4346859d036e57f425b8371001a0244030943f2bd200ac9c28269010218bc6d282e118b1022623c80a9013e248404440a980c257a401c85490c0e029c20184832bc1027e03081bd08f20034048802b04d20224040814d08ba0b6c2bf809e814f181c33882db03e1022603085bd2bd200e43468269010211bc14783eb0a8a109cae440818072094416a947280ef0aacaba400d80724e449c28245001a26542f189ab17521e6c521400d981e2eac341800c80e709540d3824d0486108411f4061807200ac9c8938500c201cc03b81a90bc6036203bc41114ba178c52d407380c200e4122802b270a01dc208808100e6046c0448c5303f22f0a044c0890bc62f02044d5030fb61e6a03bc077010307642f1808880ef046c04081c10192074c03b81f881030c343cd85e301b90186122803927224e1403081dd04aa091c0d39503049901861228995007202445e4802b27224e140408037013e084407084b51e5212dc0308071032902062908995015e02045148945148628ec40789fd0d0651044df80e50e8e1d0c01981170dc61c740b09363027203fa044c9c50822098a030c17912b227b455e84d91569013691183cb1bc500e601b82450112006c1c2802b009a33a407683150072018c02a80db07c22524030810d2b0206ec43583190d0651040538c1303de219c05f815901ca04e409b80a8814f4dbc0864061811200e4031801b00aa08d401583110ab603b406d8949063251040978746807333a4044804d173e03bcac0810f0ad6018401c868d14aa23142de87e509e606aa01cc04d011233a45cf9581021e156c07780ad021a080c076801b00560c44053831900e24c0c342812d0e8e084c3e680392ba6079a087c0ef00360ed40b280cf056103be20283ba811300ac026809101122114087408981222e7a026c04d0036024401b80890222255404480ef00990226674804d245200dc026801b012201744aa868f09ca265404441119a6a0172087c245002203b4086809f059651fc55f84110531) (ReplayFast.packedGroup 6 0x2d440eb40c5870a02440ca86391db502ae11780ab009f013c02c8385018a042e1178048818b06540488ed4811b0afc942404f82a6013c00d807581fe027c06f80dd017a01d40f180e90d9a1e5c10784e90d1612843238621014e129c039939300fd013e07f809f047a017400a81928097012c11e808d000e11c4062804f00b9031606280070bc60132046c0dd02a6012c003823d00ba0854238808d002a03140f08c21021a01c48ea40c5898a0fc2046c007047a017403f8015011a00da025c23d018a11c400380430216012a046c79b02b1013e04685e300c1012e1a79295012e013c245804a809f00540dd8049009e038403881dd1e3d012e02e825302a62b5c10f804b060e05a425d410b88e208f46748007002a131404b80f90471031611e83a3273206dc1d48471000e042c06281eb022207ec4e84111847a4abc10581b50f9207c2085c471004a0fac1f884c7098a08fca0080e70a7a013a062d581021a017410a81550a0203143cd89bf00e22b5a078c75d2091032ea75825281070004035405d80ba0444065810b035e03c40948049002a020c038936e80bb03b408593930bc60172065c00700ba178c085402986da372c0e783790b6a0ed41a983550a46159c2168028818b032c0aa879b0189043e0298e6081ef09c407b40ff813e105406e40fba3d20ed40e240f781ee01aa05dc4bd0175033e25e800703b202ee59988648157001c4fd406b8c2a01ac00380aa80cf019c05d406b8c2a047407f810f00d60614108958d0f2a1b8c242804880d7185403580ab8bc6033a035d39300d5023e00480ac80c7014c05640598ac60122003d385000d014608e85e901b9001e028800680a700240484051a70a192498b815509420c0c086805101da15cc3c6807280a30004944404f81ba063c0a38f5f025100ee04c82b902b1002601d808f00a20bbc00e818700a60024012804f02ba05cc02c81fd05120ec409084730186072c0db80ab07e203f43a781f904d6084c8524059804a03ea027c025000203ea004c77f02e600ec0128053030e052427b8009011e478c8ec800106560dc4684851d03d2197423682b315fd00961d583a500b202141f881490076014c055801b00c602141d583a500b200ec02980ab0426006c047804f07e205241f5811b0a26147c1008025182e07a498483d3051100961d5805907d60fc41d2803b00a602ac00d801d19ae046c01283cd010a084c267411b80b2012400e83ab010a0e9401d80530156084c1f88149075e1d3c0be8227023505f61ac811302fa3fea055c08f009e00749cc823d08921d3c70784c7015505f610c8f7e82370eac226810880c74a24031840b03724f6419d92a880c74a2432f8d0902c64aa202cc19d074a0eac042805908e205f4031820900d5018e03181bb021a090c00d80ed03364e6408d419b821a018c08a8149137e1924496411b86b2231408d844309e605540cf8d7503360acc88681ad2205090e34887bd1a1205241fb417da512560202cc10d03920164168807280b3021402c81490c9203e40264059833a07440be83a5010a006c086835900b2347c1628488841304340048506833b02140ce820907560e14ac08109005e00d428a83510ea2480411591191bbe416a0cec19d04831a2c64b92890f3d06761d581090a2a00bc01a83a5070a0d443ad86c7251206740a484d328c60fa20cec2ef003a00bc120818303d206749fc851d0b6221f48d44241821a13dc492815502363fe211fc48728424a9c28f8cc8825b01c409641ed83da06aa11dc22b003508e601b805d00c23d7c02a4235821a0ba40624113843a089c1ac4007800e044a117c007045d040e0038102820b001c08241c5800e07120a2c0070289030e00380c2811b001c04640eb800e03aa114c00706f5089e003836a844b001c6054223800e544210ec00706c9048600381208093001c0244217800e0a0210ac007093d084e00382e68423001c625420f800e126a105c0071c49081e00384e083f3001c11d40b5800e02d20f9c007044d07c6003834883df001c88241ed800e0d120f3c007169107760038d8e83b3001c19841d7800e247a0e9c00705f5074600382f2839b001c17841cb800e072a0e4c007158906fe00382e4837b001c62141b7800e15ba0dac0072b1d06be0039524835b001c67a41ab800e0ab20d4c00725bd069e0038570832b001c2bb418f800e0a8a0c2c00714150606003828c82ff001c4c8417b800e2e720bcc00712d905de00389c082cb001c581415b800e099a0acc00713bd053e00389d8829b001c5824147800e08e2096c007043904a60038216823b001c0f64117800e06ba088c0071465043e00389788217001c5ee40ff800e2ce2078c00717ad03be00389ca81cb001c4c340e3800e252a06fc00716150376003818e81b7001c0c240d9800e060206bc00702ed0346003815a819f001c59f40c9800e318205fc007161102e60038a168167001c4e940af800e2002054c00715dd029e0038c6c8143001c401409f800e31ca04cc00716e50226003810a810f001c0784083800e2672040c00714e901fe0038a7280f7001c5804073800e30ca035c0071655018600389e080bb001c5ef4055800e318a026c007186900f60038c508073001c5864037800e31e2015c0070141008e0038c268037001c1254015800e)) (q (ReplayFast.packedGroup 6 0xd4674847700724c140108079017d00e600e87950f221cc438e93bf1afe015406d4001809200ac2b180eb0ab600cc0428001288e010a000c0490056156c2b180eb004600cc042801b008602142b180eb0ab60e74000806b002201942ad80450072086c0f2406589ce019408b8c1703020bfc06c93932abe0742032c11905fa036461f818080470124015856301d60b440388063004600ce0298097040d008e00e802b0092158c03882d100c6006c05c8499017a15843408035010a011401184eb15021e543c887970dc61c7436681610f8a08cc18b8137027207d404d80330312207c1c3809700c9008e250803d0046343c04091f28173167c02482d100e2018c24c868100462a0408f80828047128401e808102aa12cc253804d00464db46c24081894214742518022807b00f49c9871f03cd00f611184b109ce073405c82d300d602ec2f580808057006c01e80c501a201e406c84a5096600ac38f811680f303449c98079022d031602482d1003a00d427384eb293a1e442fa85f30e3a036c0a38051016b06cc1698a6b00c6080c1178d7f01d6015604e815a807b0124168803500e200f4275812f0f2900f6024807100960b44031805300e21a0490e84a10c9200f40028eda807b12842098637016a00f402a832303cd02fe25084e703a6013419182c081630b4c0ab8a6a815308f400e407d80a60e1403e80ad01c208f4796804900e201b40ec810d01523c8400686eb0882027402b40a9814a3bea03ec05300f6012403e809f813e0b440a7407d8126022c10e807d05a205fc086808d013b52541b681911391023608680af014209b407782eb00c2033c3ef80b280fb024c045821d00e605640bd8071008a0c0401b80bb02de029c064861b0d6d01ee03581bd00920b1c0ac40798942129c046401d803a012201fc39300220d6201cc0531be1007606f803f0072035c0bc80bf0096078c168868123e2023c0b2807b00fa156c03c801d004a02540a693430dbe1b8c3be8795278610f4982409586da0ec40e7850d06aa063203ec039017e0b44047801b0f9602a416985e900d501e60bc80bf01ae01e40a68361102901e61b68043812e0ed201cc0070bc600e2020c4bd0c2d00fe06b807102f100d60f181df031d00be1aa83e500f9007e08281d9044e0b2c1ac400d805e010429981b708e606a4249819507520e4c006926f00360bdc0a1400d832a0ea42498393069e003410e825300910036299802f032a0e7c1d4849308e6069c2a48393260e01040068673003e01e41af83c723b20fe4324834b1fce05aa017c493032a0ea41c98493252a06541d481b70a6606a4017926f042607fc1b8402f832a14cc0d383a9092606a407b8c4f00864d9c10e8d1d06be034a013c03f009600bc1558091004e11dc01a83d88127012401dc03b05a20aec072403f804e5604017c027005e072201ac04b012201640a480110482134c0938171012a1444078402f80220004008828500960244013805902920044017801b19d200d40b1803f046e03540e884ec807f33a40a481f9076a382c8f4403589a6212419e8d5b088100be0258091004e01640a4824109a6518c0cc84412456027403b40278efe00bc0138093006a2424025809100b205242508477245600fc11e820d005201dc10e84ec80ef02b4ac58077043644b4857846520c101de814901708ca403a01fc05d0f7e02b467c82a50bc60d9a01ac04b007e024c09581010efe2424654952f002207f40178027012201640a484a119ca11dc204955106e6088424e86eb09da01dc0818398805f012c0138091012601640089401016200fc3bf81fd2a5e00bc1ce83e50812352c2b3402fa4565004418952f070a03148f4836d06e6117c1f58cd7037e177401781090a4600d42bd83cd05ea133c318868b0fc201dc88c40c582920ed2058c04b004e024423b4093802200040088125024e024c00d80cd067a04d4262805d099205242508115002a01240568cf906ce19fc058814e8127131426481990022049c092804b004e495432f85b703da11dc3bf922b0332065c2508115047a0b8c062815301da178c04940ed82a6178c0b540c580b20524276409d847a0b8a04ad4952772155c0b84093952a25a4a698ae480b30044000820b009602440e5877f002207f40f9803f00960e8c6628385036e06d423b8671081204940518d9900b2159c04a81ed030604241ed802e80b32d846c183d903a242ac0fb911908ca416a025c04f01d5009e0008011804e004404984c5000e2742013c011004e024c025833d08c211da025c47d0022024c61584a1018a009c035952b06c608f402e81d5007e4f8416e897319f20162008c093283a009c025801108ea11640628195036203aa025c385018a00441f88183004e30ac025836d08b2074422d8109005e1454337809d235210ec8d2404b88ee0046008804b0f7a006a008c093018a0fc408687bd01da220408a81eb09f619e400889be818b32ac01340918096084a013c053007e4bac94a80910efe03ac6e08d6101e6009c0988332815702b407c82348123014c975888c80b3028c25690e6809f042c027805905564a2400a405980b20e140488001015901661c28091032a01ac05580c500b2011413f82751caa1dfc74140c58156013c0038037070a0244022806b06120bfc06281ef02f6) (q (ReplayFast.packedGroup 6 0x2c001800d000a001c01b8031036e06d40a2823b00a207e40f8854b0f7e071c083900708820244aea40078416002a002c00b0006003407b80370062082c0db823b00a200743df8d2f14a9000e02980470016003419c81cb172a020c29a8b43000a06d40a282170416005c00c854b00664a4402a800719ae0d7407e81c727b24f1c0228c3f001e004400186390bd20702008c049001a01c4abd400f831e14f4073400788ee001c012400b80a6003c005801100c5002e009801503d2003c00f8023251202a4684865d0036009c010847723c6392c28e91d906ea052c23782d90015006e00980150046003c02480a90082325c01d8451005a01da00ac00f193e004c0119289001e0054054804108a200aa00ac023001e0054018890928021e2402b801a801f014c0178023002600a494480a901ee003c5f9804318d60fa41db8175240900be0098029006235c490d93d90046342432e8c97251200bc153814b005a1102017c023002600a402583e902ea342432e928901522fcc9b583b9026611da014c009005200bc007c049004631ac07b800f00c22952017c01301522fcc0148c6b0769003e13d800e8053002402480350046012c6278e4f0046004c01a804b189e00dc9448ce9005200e401780d280530124674847709da00a408940398046004c024803519d2012c6278031006e4a241c9802d01a61a2c24e887906be0dbc08980ca806b004c0548bf3076a004c01180a900960124944834f006a00f423b80390226094a01ec013015200ee5f983b8806b2fcc00d800b15ee016c2aa846f102900060248001013d00b6024810f001e18e40b5402b809200ec000803d011d00560548013802a00ac01a80a3070a023c00980650022068c25080910056012402e823b18d633e4016830506cd00d60098035002600ac02f803e80cb014c031cc6b0775004e009806a804301ac1158020800308ac0004039807201aa008c26d002100fe136803e800709b4001406184da069202fc26d0421015e0a8806a80ab09b46a1401d80d6097c00e4051803a07fc035404d84da4baa025c28900d50116136829a808708ac13692f880830a14035403783fa01aa018c1fb00d5007e093806a803708ac106401380a6005401580310122017405680410026028c00d955f03d9006e01580a30036017404880ad00820e749cc81ec802700ac00d803100ba0244056804103f607f400f8013004e03e41f886490099004e1c2822b015a00b400985b90225004e1da80fb00be08b42b9825d0026044a00fc02b0122012400d805d069e0e7401b9399003d01060248193007b04b40a74031805600541c9402d9e3e00b478f9053006243bc86f8ddf0a4e1c4201bc02b0036009c9cc80f90c92074c1298bda806b048c02e401f869e007c129402b809e03ac011c053004500962f5804c8047020c011826d064e00440248025012e2e3c1f3402584ee009413a827f1566086c7214025808a086c7484023810617e404b81da8043006c0f49289004e11dc0d081750161004e99e920c800300040098e1e800300040ac800101ba007405e801b0026000418d803509ce01240648075027a03ac01182ab037a024c045817b004a01fc051803700e61c7c053802102da0ff2012c0bd063600d4273816707fe1b2403e83828047006c2738001009201d407580710066018a009c0230026000400e8035009203741c186cd0f2e083c9c684e88047004c000801d09ce012403981ab01fe0374112836d00e2372c01195a9012a024c04c855b0276070a011c0130002139c07f8225035601cc012802300350096012804901ba024c04c818b027600a42ad8f588047139c07f8225004a012406e807103560db4039828b007202749dc803d00d606f4008841f023e17ac5408e5302be00dc32686df097a4e4c3c380a7164a01fa009c1590003007401a84e700921a0400084ef0f2a1e443cb879d0e621f3438e86cd0e9a012c009818f014202bc05e806714f23304074805d00da008c2f4806b005605dc01c809301ca081414880b70f8a08c409f85610abe177c2d08b62807306cc169809c805735fc7dc820314d60392011c18f006a1a0427787970d9a02f4074806d1982019c05780a1070a1e4438e87950f9a1e0407785f315a635fc3e282310b42169404d802b0b8e008c2988252805717cc229845506d20504a0540238dee2144352814108ad004e0258385006a000434084ef0f2e1b343c8871d0f2a1f343c0801d00920b441c18089010e008c0a385f319b632b49708877296203d42e3852900de01a4569855f1afe0da442887650b42030400940238092000447d801d006a1a0427787970d9a0e0c06d885700ba0b443c8871d09ce014400e80b500910006011800109ce08a401980230002043427381d904520e4c00a809300f656a404580ef02fe1f7c04680b30e3e038a011c001021a139c0ec82290d0200740248025004600ac23b955f013a156c38780e48057008c27380010452009400d82ab021a139c0ec82292abe17a42ad806b0bc60b4c03080e5272601042fa8223055d008e27380010452009408681d9001a11dc0148057012e0272000c04905a200ac2b1800100c6014c037821b0072008c00d403981d6156c1da944720a240a4052900e8047139c02482d10056158c075802300020e4c031821b0d02) (ReplayFast.packedGroup 2 0x9e03ac00480010016000c00681450a9600141d980590c920fc40554005800e000600180052512000405440078006002c10580f7001a031a002c005001601340058005000603dc29a820b03962d0c0da801903f234040e380c2800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31900 : (runProg 6 (evenMask 217) (s31900,get4 s31900 0) p31900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h38 h42 h44 h56 h58 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s31900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4109 u56 56) u76 76),Z7159,(R u1 Z3 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5103,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2016,(R Z5781 u124 124),Z2016,Z2016⟩,⟨(R u127 Z3057 127),(R Z6656 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z166,Z4692,(R Z7453 u85 85),Z166⟩,⟨(R u82 Z1316 82),(R Z5224 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2300,(R Z5935 u44 44),Z2300,Z2300⟩,⟨(R u63 Z3270 63),Z6814,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4858,(R Z7653 u104 104),(R u65 Z434 65)⟩,⟨Z1510,(R (R Z5478 u38 38) u56 56),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R (R Z6938 u70 70) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z669,(R (R Z4982 u38 38) u76 76),Z7755,Z669⟩,⟨Z1815,(R Z5661 u124 124),Z1815,Z1815⟩,⟨(R u49 Z2706 49),(R Z6486 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3719,Z7062,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4204 u84 84),(R Z7336 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5134,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u42 Z2084 42),(R (R Z5805 u38 38) u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3153 127),(R Z6702 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z218,(R Z4747 u76 76),(R (R (R Z7481 u44 44) u85 85) u118 118),Z218⟩,⟨Z1388,(R Z5257 u84 84),Z1388,Z1388⟩,⟨Z2348,(R Z6002 u104 104),Z2348,Z2348⟩,⟨Z3323,(R (R Z6832 u94 94) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u42 Z478 42),Z4879,(R Z7676 u118 118),(R u42 Z478 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5541,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3543,(R Z6972 u70 70),Z3543,Z3543⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5011 u76 76),(R Z7792 u118 118),(R (R Z721 u70 70) u94 94)⟩,⟨Z1848,(R Z5707 u124 124),Z1848,Z1848⟩,⟨(R u63 Z2821 63),Z6534,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3767,Z7097,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4436 u38 38),(R (R Z7378 u44 44) u104 104),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5154 u56 56),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z5828,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6733 u85 85),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4772 u84 84),Z7591,(R u15 Z314 15)⟩,⟨Z1406,(R (R Z5279 u38 38) u84 84),Z1406,Z1406⟩,⟨Z2384,(R Z6031 u70 70),Z2384,Z2384⟩,⟨Z3375,(R Z6854 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z525 15),(R Z4909 u76 76),(R Z7701 u94 94),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5586 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6286 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R Z6992 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5033 u56 56) u76 76),(R (R (R Z7825 u44 44) u104 104) u118 118),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R Z5730 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6564 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3842,(R Z7116 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z139,(R Z4592 u38 38),(R Z7431 u85 85),Z139⟩,⟨Z1268,(R Z5180 u56 56),Z1268,Z1268⟩,⟨Z2224,(R (R Z5860 u56 56) u124 124),Z2224,Z2224⟩,⟨(R u127 Z3251 127),(R Z6777 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z366,(R Z4829 u38 38),(R Z7634 u94 94),Z366⟩,⟨Z1452,(R (R Z5307 u56 56) u84 84),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6079 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,(R Z6889 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4932 u76 76) u84 84),(R (R (R Z7725 u44 44) u94 94) u118 118),(R Z590 u44 44)⟩,⟨Z1765,Z5627,Z1765,Z1765⟩,⟨Z2662,(R (R Z6332 u44 44) u85 85),Z2662,Z2662⟩,⟨Z3645,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5055 u56 56) u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1922,(R Z5752 u124 124),Z1922,Z1922⟩,⟨(R u58 (R u42 Z2971 42) 58),Z6608,(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩,⟨Z3882,Z7137,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R (R Z7165 u44 44) u118 118),(R u1 Z7 1)⟩,⟨Z960,Z5111,Z960,Z960⟩,⟨(R Z2027 u104 104),Z5785,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3068 u124 124),(R Z6667 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4712 u56 56),(R Z7462 u85 85),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5236 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2327,Z5958,Z2327,Z2327⟩,⟨(R u127 Z3293 127),Z6819,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4864,Z7657,(R u65 Z446 65)⟩,⟨Z1519,(R Z5503 u56 56),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6132,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3510,(R (R Z6943 u70 70) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z688,(R (R Z4989 u76 76) u124 124),(R Z7760 u44 44),Z688⟩,⟨Z1821,Z5671,Z1821,Z1821⟩,⟨(R u49 Z2718 49),(R Z6496 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3735,(R Z7070 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4241 u56 56) u84 84),(R Z7341 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1048 u22 22),Z5138,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,(R (R Z5809 u38 38) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z6718 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4751 u84 84),Z7569,Z249⟩,⟨Z1393,(R Z5263 u84 84),Z1393,Z1393⟩,⟨(R u42 Z2354 42),Z6007,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3327,(R Z6836 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z506 u76 76),Z4894,Z7682,(R Z506 u76 76)⟩,⟨Z1619,(R Z5555 u38 38),Z1619,Z1619⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6162 u118 118),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3559,(R Z6978 u70 70),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5018 u56 56) u76 76),(R Z7799 u104 104),(R u15 Z730 15)⟩,⟨Z1858,(R Z5715 u124 124),Z1858,Z1858⟩,⟨(R u127 Z2834 127),(R Z6543 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3793,(R Z7102 u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4468,(R Z7389 u44 44),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R Z5159 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2154 42),(R Z5832 u56 56),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),Z6738,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4779 u84 84),Z7602,(R u79 Z334 79)⟩,⟨Z1410,(R (R Z5284 u38 38) u84 84),Z1410,Z1410⟩,⟨Z2394,(R (R Z6044 u70 70) u85 85),Z2394,Z2394⟩,⟨Z3392,(R (R Z6864 u44 44) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z555 79),(R Z4917 u76 76),(R (R Z7707 u44 44) u94 94),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5600,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z6306 u85 85) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,(R Z6997 u70 70),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z752 79),(R Z5043 u76 76),(R Z7833 u44 44),(R u79 Z752 79)⟩,⟨Z1900,(R Z5740 u56 56),Z1900,Z1900⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6575 u104 104),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,⟨Z3854,(R Z7122 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z149,(R Z4608 u38 38),(R (R (R Z7437 u85 85) u94 94) u104 104),Z149⟩,⟨(R Z1286 u81 81),(R Z5184 u56 56),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2237,(R Z5864 u124 124),Z2237,Z2237⟩,⟨(R u127 Z3255 127),(R Z6784 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4838,(R (R Z7638 u44 44) u94 94),(R Z378 u24 24)⟩,⟨Z1470,(R (R Z5311 u56 56) u84 84),Z1470,Z1470⟩,⟨(R Z2476 u44 44),(R (R Z6084 u44 44) u70 70),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3439,(R (R Z6894 u70 70) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4936 u76 76) u84 84),(R Z7734 u104 104),(R u15 Z622 15)⟩,⟨Z1788,(R Z5640 u56 56),Z1788,Z1788⟩,⟨Z2671,Z6410,Z2671,Z2671⟩,⟨Z3661,(R (R Z7022 u44 44) u70 70),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z787 79),(R Z5061 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5757 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u58 (R u42 Z2981 42) 58),(R Z6623 u118 118),(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩,⟨Z3970,Z7142,Z3970,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4152,(R (R Z7296 u85 85) u94 94),(R u1 Z14 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5115,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2037,(R Z5791 u38 38),Z2037,Z2037⟩,⟨(R Z3096 u44 44),(R Z6679 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4733 u76 76),(R (R Z7466 u85 85) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1366,(R (R Z5244 u56 56) u84 84),Z1366,Z1366⟩,⟨Z2338,Z5982,Z2338,Z2338⟩,⟨(R u127 Z3300 127),Z6823,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4868 u38 38),(R Z7665 u118 118),(R u65 Z452 65)⟩,⟨(R Z1526 u22 22),Z5521,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2525 113),(R Z6143 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R Z6962 u70 70),Z3517,Z3517⟩⟩,⟨⟨Z693,(R (R Z4999 u56 56) u76 76),(R Z7766 u118 118),Z693⟩,⟨Z1828,(R Z5679 u38 38),Z1828,Z1828⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6507 u94 94) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3758,(R Z7074 u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R Z7350 u94 94),(R u1 Z39 1)⟩,⟨(R Z1150 u24 24),Z5144,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5813 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3177,(R Z6722 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4758,(R Z7578 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1398,(R Z5267 u84 84),Z1398,Z1398⟩,⟨(R u42 Z2361 42),Z6015,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3353,Z6842,Z3353,Z3353⟩⟩,⟨⟨(R Z510 u106 106),(R Z4898 u56 56),(R (R Z7690 u94 94) u104 104),(R Z510 u106 106)⟩,⟨Z1629,(R Z5564 u124 124),Z1629,Z1629⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6242,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3575,(R (R Z6983 u70 70) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5023 u38 38) u76 76),(R Z7809 u44 44),(R u15 Z737 15)⟩,⟨(R Z1865 u104 104),(R Z5720 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6551 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3810,(R Z7107 u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4500,(R Z7417 u85 85),(R u65 Z116 65)⟩,⟨Z1256,(R (R Z5163 u38 38) u124 124),Z1256,Z1256⟩,⟨Z2204,(R Z5836 u56 56),Z2204,Z2204⟩,⟨(R u63 Z3235 63),(R Z6743 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4783 u84 84),(R (R Z7613 u44 44) u104 104),(R u79 Z343 79)⟩,⟨Z1414,(R (R Z5290 u84 84) u124 124),Z1414,Z1414⟩,⟨(R Z2399 u106 106),(R (R Z6060 u70 70) u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3408,Z6870,Z3408,Z3408⟩⟩,⟨⟨Z567,(R (R Z4923 u76 76) u84 84),(R (R (R Z7713 u44 44) u94 94) u104 104),Z567⟩,⟨(R Z1735 u38 38),Z5607,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6314 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7005 u70 70),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z757 79),(R Z5047 u76 76),(R Z7849 u118 118),(R u79 Z757 79)⟩,⟨Z1907,(R Z5744 u56 56),Z1907,Z1907⟩,⟨(R u49 Z2932 49),(R Z6583 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3863,Z7128,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z158,Z4632,(R Z7444 u85 85),Z158⟩,⟨(R u58 Z1292 58),Z5189,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2273,(R Z5868 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3259 127),(R Z6790 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z406,(R Z4846 u56 56),Z7643,Z406⟩,⟨(R (R Z1495 u85 85) u94 94),Z5443,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2492,(R (R Z6094 u70 70) u118 118),Z2492,Z2492⟩,⟨Z3456,(R (R Z6899 u70 70) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4967 u76 76),(R Z7743 u44 44),(R u79 Z646 79)⟩,⟨Z1798,Z5649,Z1798,Z1798⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6430 u44 44),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3688,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z794 79),(R Z5067 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5763,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3019 63),(R (R Z6635 u44 44) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4016 u38 38),Z7149,(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4176,(R Z7321 u94 94),(R u65 Z21 65)⟩,⟨Z979,Z5126,Z979,Z979⟩,⟨(R Z2052 u38 38),(R Z5795 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3137 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4740 u76 76),(R (R Z7471 u85 85) u104 104),(R u1 Z199 1)⟩,⟨Z1375,(R (R Z5249 u38 38) u84 84),Z1375,Z1375⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨Z3319,(R Z6827 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z471,(R (R Z4873 u38 38) u56 56),(R (R Z7671 u104 104) u118 118),Z471⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5531,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6150 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3524,(R Z6967 u70 70),Z3524,Z3524⟩⟩,⟨⟨Z710,(R Z5004 u76 76),(R (R Z7780 u104 104) u118 118),Z710⟩,⟨Z1837,(R Z5702 u56 56),Z1837,Z1837⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6514 u44 44) u94 94),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3762,(R Z7079 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4408,(R Z7360 u118 118),(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),(R Z5148 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z5824,Z2135,Z2135⟩,⟨(R u58 Z3195 58),(R (R Z6726 u44 44) u70 70),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z300,Z4764,(R Z7585 u94 94),Z300⟩,⟨Z1402,(R (R Z5274 u56 56) u84 84),Z1402,Z1402⟩,⟨Z2377,(R Z6022 u118 118),Z2377,Z2377⟩,⟨Z3363,(R Z6846 u118 118),Z3363,Z3363⟩⟩,⟨⟨(R u15 Z517 15),(R Z4902 u56 56),(R Z7694 u94 94),(R u15 Z517 15)⟩,⟨(R u88 Z1650 88),(R Z5581 u56 56),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3598,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z7819 u104 104),(R u79 Z744 79)⟩,⟨(R Z1869 u104 104),(R Z5724 u38 38),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2852 127),Z6559,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3816,Z7112,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4560,(R Z7426 u85 85),(R u65 Z127 65)⟩,⟨Z1262,(R Z5169 u56 56),Z1262,Z1262⟩,⟨Z2217,Z5856,Z2217,Z2217⟩,⟨(R u63 Z3247 63),Z6767,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z353,(R Z4823 u56 56),(R Z7623 u44 44),Z353⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5303 u84 84),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6067 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z6879 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z586,(R (R Z4927 u76 76) u84 84),(R (R Z7718 u44 44) u94 94),Z586⟩,⟨(R Z1760 u106 106),(R Z5621 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,(R Z6320 u85 85),Z2645,Z2645⟩,⟨Z3639,(R (R Z7011 u44 44) u70 70),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5051 u56 56) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1917,(R Z5748 u124 124),Z1917,Z1917⟩,⟨(R u113 Z2956 113),(R Z6595 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3874,(R Z7132 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z162,Z4648,(R (R Z7448 u44 44) u85 85),Z162⟩,⟨Z1300,(R Z5210 u84 84),Z1300,Z1300⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5872 u56 56) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3264,Z6809,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z421 1),Z4854,(R Z7647 u44 44),(R u1 Z421 1)⟩,⟨Z1503,(R Z5464 u38 38),Z1503,Z1503⟩,⟨(R Z2502 u104 104),Z6108,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3464,(R Z6929 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4976 u56 56) u76 76),(R Z7750 u104 104),(R u79 Z657 79)⟩,⟨Z1809,(R Z5654 u38 38),Z1809,Z1809⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6466 u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3694,Z7055,Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1984,Z5767,Z1984,Z1984⟩,⟨(R u63 Z3031 63),(R Z6643 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z4039 u56 56),(R Z7154 u104 104),(R Z4039 u56 56),(R Z4039 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4111 u56 56) u76 76),Z7160,(R u1 Z4 1)⟩,⟨Z917,Z5104,Z917,Z917⟩,⟨Z2019,Z5782,Z2019,Z2019⟩,⟨(R u127 Z3061 127),Z6659,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z167,Z4696,(R (R Z7454 u85 85) u104 104),Z167⟩,⟨Z1317,(R (R Z5232 u56 56) u84 84),Z1317,Z1317⟩,⟨Z2318,Z5939,Z2318,Z2318⟩,⟨(R u63 Z3271 63),Z6815,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4859 u38 38),Z7654,(R u65 Z437 65)⟩,⟨Z1512,(R Z5485 u56 56),Z1512,Z1512⟩,⟨(R u49 Z2512 49),(R Z6126 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3505,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z671,(R Z4983 u76 76),Z7756,Z671⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6488 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3722,(R Z7063 u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4208 u84 84),(R Z7338 u44 44),(R u65 Z28 65)⟩,⟨(R Z995 u24 24),(R Z5135 u56 56),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u42 Z2089 42),(R Z5806 u38 38),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3154 127),(R Z6703 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4748 u56 56) u76 76),(R (R Z7484 u85 85) u118 118),(R u65 Z233 65)⟩,⟨Z1389,(R Z5258 u84 84),Z1389,Z1389⟩,⟨(R u42 Z2349 42),(R Z6003 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3324,(R Z6833 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z480,(R Z4880 u56 56),(R Z7678 u44 44),Z480⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5548 u56 56),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6158,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3553,(R Z6973 u70 70),Z3553,Z3553⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5012 u38 38) u76 76),(R Z7794 u118 118),(R (R Z722 u70 70) u94 94)⟩,⟨Z1852,(R Z5708 u38 38),Z1852,Z1852⟩,⟨(R u63 Z2823 63),Z6535,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3769,Z7098,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4452,(R Z7380 u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5155 u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2145 42),(R Z5829 u56 56),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),Z6735,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4773 u84 84),(R Z7592 u44 44),(R u15 Z320 15)⟩,⟨Z1407,(R (R Z5281 u38 38) u84 84),Z1407,Z1407⟩,⟨Z2388,(R Z6032 u70 70),Z2388,Z2388⟩,⟨Z3376,(R Z6858 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u76 76),(R Z7702 u94 94),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5587,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),(R Z6288 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3614,(R (R Z6994 u70 70) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5034 u76 76) u124 124),(R Z7827 u104 104),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z5731,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z6571,Z2912,Z2912⟩,⟨Z3843,(R Z7118 u94 94),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z141,(R Z4600 u38 38),(R (R Z7432 u85 85) u118 118),Z141⟩,⟨(R Z1282 u81 81),(R Z5181 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2229,(R Z5861 u56 56),Z2229,Z2229⟩,⟨(R u127 Z3252 127),(R Z6781 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z371,(R Z4835 u56 56),(R Z7635 u94 94),Z371⟩,⟨Z1453,(R (R Z5308 u84 84) u124 124),Z1453,Z1453⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6080 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z6890 u70 70) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4933 u76 76) u84 84),(R Z7727 u94 94),(R Z591 u44 44)⟩,⟨Z1770,Z5628,Z1770,Z1770⟩,⟨Z2667,(R Z6336 u85 85),Z2667,Z2667⟩,⟨Z3649,(R (R Z7018 u70 70) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5056 u76 76) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R Z5753 u38 38),Z1923,Z1923⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z6611 u44 44),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩,⟨Z3885,(R Z7138 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4140,(R Z7168 u118 118),(R u1 Z8 1)⟩,⟨Z963,(R Z5112 u56 56),Z963,Z963⟩,⟨(R Z2028 u104 104),(R (R Z5786 u56 56) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 Z3073 58),(R Z6668 u118 118),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R Z189 u76 76),Z4720,(R (R Z7463 u44 44) u85 85),(R Z189 u76 76)⟩,⟨Z1341,(R Z5237 u84 84),Z1341,Z1341⟩,⟨Z2328,Z5959,Z2328,Z2328⟩,⟨(R u127 Z3294 127),Z6820,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4865 u56 56),(R Z7658 u118 118),(R u65 Z447 65)⟩,⟨(R Z1521 u22 22),(R (R Z5506 u56 56) u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2519 49),Z6135,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3512,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z689,(R Z4990 u76 76),(R (R Z7761 u44 44) u118 118),Z689⟩,⟨Z1822,(R Z5676 u38 38),Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R Z6498 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3739,(R (R Z7071 u85 85) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4243 u56 56) u84 84),(R Z7343 u94 94),Z35⟩,⟨Z1129,(R Z5139 u38 38),Z1129,Z1129⟩,⟨Z2122,(R Z5810 u38 38),Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R Z6719 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z258,Z4754,(R Z7571 u104 104),Z258⟩,⟨Z1394,(R Z5264 u84 84),Z1394,Z1394⟩,⟨(R u42 Z2355 42),Z6008,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3328,(R (R Z6837 u94 94) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4895 u56 56),(R Z7683 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1622,(R (R Z5556 u38 38) u56 56),Z1622,Z1622⟩,⟨(R u49 Z2544 49),(R Z6163 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,(R Z6979 u70 70),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5019 u76 76) u124 124),(R Z7800 u104 104),(R u15 Z731 15)⟩,⟨Z1859,Z5716,Z1859,Z1859⟩,⟨(R u127 Z2837 127),Z6546,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3794,Z7103,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4480 u38 38),(R Z7395 u118 118),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5160 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z5833 u124 124),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z6739,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4780 u84 84),(R Z7603 u118 118),(R u79 Z335 79)⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R Z2395 u106 106),(R Z6050 u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3394,(R Z6866 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4918 u56 56) u76 76),(R Z7709 u94 94),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5604,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6310 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3618,(R Z6998 u70 70),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5044 u56 56) u76 76),Z7837,(R u79 Z753 79)⟩,⟨Z1901,(R Z5741 u124 124),Z1901,Z1901⟩,⟨(R u49 Z2926 49),(R Z6576 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3858,(R (R Z7123 u44 44) u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4612 u38 38) u56 56),(R (R (R Z7439 u44 44) u85 85) u94 94),Z152⟩,⟨(R Z1287 u81 81),(R Z5185 u124 124),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨(R u127 Z3256 127),(R Z6785 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4840 u38 38),(R Z7639 u94 94),(R u88 Z385 88)⟩,⟨Z1471,(R (R Z5312 u84 84) u124 124),Z1471,Z1471⟩,⟨(R Z2477 u44 44),(R Z6087 u70 70),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3451,(R Z6895 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4957 u38 38) u76 76),(R Z7736 u44 44),(R u15 Z630 15)⟩,⟨Z1789,Z5643,Z1789,Z1789⟩,⟨Z2679,Z6414,Z2679,Z2679⟩,⟨Z3663,(R Z7024 u70 70),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z788 79),(R Z5062 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z5758 u38 38) u56 56),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u58 (R u42 Z2984 42) 58),(R Z6624 u118 118),(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩,⟨Z3980,(R Z7143 u118 118),Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4156 u38 38),(R Z7299 u85 85),(R u1 Z18 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5117,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2039,(R Z5792 u38 38),Z2039,Z2039⟩,⟨Z3124,(R Z6680 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4734 u76 76) u84 84),(R (R Z7468 u85 85) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1369,(R (R Z5245 u84 84) u124 124),Z1369,Z1369⟩,⟨Z2339,(R Z5986 u94 94),Z2339,Z2339⟩,⟨(R Z3316 u124 124),(R Z6824 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z455,(R Z4870 u38 38),(R Z7667 u104 104),Z455⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6144 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,(R Z6963 u70 70),Z3519,Z3519⟩⟩,⟨⟨Z694,(R Z5001 u76 76),(R Z7774 u118 118),Z694⟩,⟨Z1830,(R Z5684 u56 56),Z1830,Z1830⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6508 u94 94) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3759,(R (R Z7075 u85 85) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4360 u56 56),(R (R Z7351 u94 94) u118 118),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),(R Z5145 u56 56),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R (R (R Z5814 u38 38) u56 56) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z3184 58),(R Z6723 u70 70),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4759 u38 38),(R (R Z7581 u94 94) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1399,(R (R Z5268 u38 38) u84 84),Z1399,Z1399⟩,⟨Z2364,Z6016,Z2364,Z2364⟩,⟨Z3355,(R Z6843 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4899 u124 124),(R Z7691 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),(R Z5575 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6246,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3578,(R (R Z6984 u70 70) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5024 u38 38) u76 76),(R (R Z7810 u44 44) u118 118),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),(R Z5721 u38 38),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6552 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3811,Z7108,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4520 u38 38),(R (R Z7423 u85 85) u94 94),(R u65 Z117 65)⟩,⟨Z1257,(R Z5164 u38 38),Z1257,Z1257⟩,⟨(R Z2210 u44 44),(R Z5837 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3237 63),Z6744,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4804 u38 38),(R Z7614 u104 104),(R u79 Z344 79)⟩,⟨Z1421,(R Z5299 u84 84),Z1421,Z1421⟩,⟨(R Z2400 u106 106),(R Z6062 u70 70),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3412,(R Z6874 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z573,(R (R Z4924 u76 76) u84 84),(R (R Z7714 u94 94) u104 104),Z573⟩,⟨Z1750,(R Z5608 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2634 113),(R Z6317 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7006 u70 70),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5048 u56 56) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R Z5745 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6587,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,Z7129,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z159,Z4636,(R Z7445 u85 85),Z159⟩,⟨Z1294,(R (R Z5190 u56 56) u124 124),Z1294,Z1294⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5869 u56 56) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z6806,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4848,Z7644,(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),Z5453,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2493,(R (R Z6095 u70 70) u118 118),Z2493,Z2493⟩,⟨Z3458,(R Z6920 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),(R Z4968 u76 76),(R Z7746 u118 118),(R u79 Z647 79)⟩,⟨Z1799,(R (R Z5650 u56 56) u124 124),Z1799,Z1799⟩,⟨(R Z2696 u84 84),Z6438,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3689,(R Z7031 u70 70),Z3689,Z3689⟩⟩,⟨⟨(R Z810 u76 76),(R Z5069 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4032,(R Z7150 u118 118),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4180 u56 56),(R Z7325 u104 104),(R u65 Z23 65)⟩,⟨Z980,Z5127,Z980,Z980⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5802 u38 38),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4741 u76 76),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u1 Z200 1)⟩,⟨Z1376,(R Z5254 u84 84),Z1376,Z1376⟩,⟨Z2344,Z5995,Z2344,Z2344⟩,⟨Z3320,(R Z6829 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4874 u38 38) u124 124),(R Z7673 u44 44),(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5532,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6151 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3525,(R Z6968 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5008 u76 76),(R Z7782 u44 44),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1842 u44 44),Z5704,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6520 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3763,(R (R Z7080 u85 85) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4416 u124 124),(R Z7363 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1181 u85 85),Z5149,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u42 Z2141 42),(R Z5825 u56 56),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u58 Z3196 58),(R Z6727 u70 70),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4765 u56 56),(R (R Z7586 u94 94) u118 118),(R u15 Z305 15)⟩,⟨Z1403,(R (R Z5275 u84 84) u124 124),Z1403,Z1403⟩,⟨Z2378,(R Z6023 u118 118),Z2378,Z2378⟩,⟨Z3366,(R Z6849 u104 104),Z3366,Z3366⟩⟩,⟨⟨(R u15 Z518 15),(R Z4903 u124 124),(R (R Z7695 u94 94) u118 118),(R u15 Z518 15)⟩,⟨(R Z1655 u94 94),(R Z5582 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2595 49),Z6264,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3601,(R (R Z6988 u70 70) u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5028 u38 38) u76 76),(R (R Z7821 u104 104) u118 118),(R u79 Z745 79)⟩,⟨(R Z1870 u104 104),Z5727,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2855,(R Z6561 u118 118),Z2855,Z2855⟩,⟨Z3817,(R Z7113 u44 44),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4568,(R (R Z7427 u85 85) u104 104),(R u65 Z128 65)⟩,⟨Z1264,(R Z5170 u124 124),Z1264,Z1264⟩,⟨Z2218,(R Z5857 u56 56),Z2218,Z2218⟩,⟨(R u127 Z3248 127),(R Z6768 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z357,(R Z4824 u124 124),(R (R Z7625 u44 44) u118 118),Z357⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5304 u56 56) u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6068 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z6881 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z7720 u94 94),(R Z587 u44 44)⟩,⟨Z1761,(R (R Z5622 u38 38) u56 56),Z1761,Z1761⟩,⟨Z2647,(R (R Z6323 u85 85) u104 104),Z2647,Z2647⟩,⟨Z3641,(R Z7013 u70 70),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5052 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,Z5749,Z1918,Z1918⟩,⟨(R u113 Z2958 113),(R Z6596 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3875,Z7133,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z163,Z4676,(R Z7449 u85 85),Z163⟩,⟨(R u58 Z1301 58),(R (R Z5219 u56 56) u84 84),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5883,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3265 63),Z6810,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4855,Z7648,(R u1 Z423 1)⟩,⟨Z1504,Z5465,Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6112 u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R (R Z6934 u70 70) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4977 u76 76) u124 124),(R Z7751 u104 104),(R u79 Z658 79)⟩,⟨Z1812,Z5655,Z1812,Z1812⟩,⟨Z2700,(R Z6467 u104 104),Z2700,Z2700⟩,⟨Z3696,(R Z7057 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5090,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1989,Z5775,Z1989,Z1989⟩,⟨(R u63 Z3036 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4052 u76 76),(R Z7155 u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4112 u56 56) u76 76),(R Z7163 u44 44),(R u1 Z5 1)⟩,⟨Z922,Z5105,Z922,Z922⟩,⟨(R Z2024 u104 104),(R Z5783 u56 56),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),Z6660,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z174,(R Z4700 u56 56),(R Z7458 u85 85),Z174⟩,⟨(R u82 Z1322 82),(R (R Z5233 u84 84) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2319,Z5943,Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R Z6816 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4862,(R Z7655 u44 44),(R u65 Z440 65)⟩,⟨Z1513,(R Z5496 u56 56),Z1513,Z1513⟩,⟨(R u49 Z2514 49),Z6130,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3506,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z676,(R Z4987 u76 76),(R Z7757 u118 118),Z676⟩,⟨Z1818,(R Z5663 u38 38),Z1818,Z1818⟩,⟨(R u49 Z2712 49),(R Z6494 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3724,(R Z7066 u118 118),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4216 u84 84),Z7339,(R u65 Z30 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5136 u124 124),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2099,(R Z5807 u38 38),Z2099,Z2099⟩,⟨(R u127 Z3162 127),(R Z6713 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4749 u76 76) u124 124),(R Z7567 u94 94),(R u65 Z238 65)⟩,⟨Z1390,(R (R Z5259 u38 38) u84 84),Z1390,Z1390⟩,⟨Z2351,(R Z6004 u104 104),Z2351,Z2351⟩,⟨Z3325,(R (R Z6834 u44 44) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z491,Z4890,(R Z7679 u44 44),Z491⟩,⟨Z1606,(R Z5549 u124 124),Z1606,Z1606⟩,⟨Z2541,Z6159,Z2541,Z2541⟩,⟨Z3555,(R (R Z6975 u70 70) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5016 u76 76),(R Z7797 u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨Z1853,Z5712,Z1853,Z1853⟩,⟨(R u63 Z2824 63),Z6536,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3773,Z7099,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z88,Z4456,(R (R Z7381 u104 104) u118 118),Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5156,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),(R Z5830 u124 124),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R (R Z3226 u94 94) u122 122),Z6736,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4774 u84 84),Z7594,(R u79 Z328 79)⟩,⟨Z1408,(R (R (R Z5282 u38 38) u56 56) u84 84),Z1408,Z1408⟩,⟨Z2389,(R Z6038 u70 70),Z2389,Z2389⟩,⟨Z3378,(R Z6861 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z550 79),(R Z4911 u76 76),(R (R Z7703 u94 94) u118 118),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5597,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6301 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,(R Z6995 u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z750 79),(R Z5035 u76 76),(R (R Z7828 u104 104) u118 118),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),Z5738,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6572,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩,⟨Z3847,(R Z7119 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z146,(R Z4604 u38 38),(R (R Z7434 u85 85) u94 94),Z146⟩,⟨(R Z1283 u81 81),Z5182,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2235,(R Z5862 u124 124),Z2235,Z2235⟩,⟨(R u127 Z3253 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4836 u124 124),(R (R Z7636 u94 94) u104 104),(R Z374 u24 24)⟩,⟨Z1454,(R Z5309 u84 84),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6082 u44 44) u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3436,(R Z6891 u70 70),Z3436,Z3436⟩⟩,⟨⟨Z618,(R (R (R Z4934 u56 56) u76 76) u84 84),(R (R Z7728 u94 94) u118 118),Z618⟩,⟨Z1786,(R Z5629 u56 56),Z1786,Z1786⟩,⟨(R Z2668 u56 56),(R Z6338 u85 85),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3651,(R (R Z7019 u70 70) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z768 15),(R Z5059 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1955,(R Z5755 u38 38),Z1955,Z1955⟩,⟨(R u58 Z2978 58),(R Z6612 u44 44),(R u58 Z2978 58),(R u58 Z2978 58)⟩,⟨Z3886,Z7139,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R Z7170 u118 118),(R u1 Z9 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5113 u124 124),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2029,(R Z5787 u56 56),Z2029,Z2029⟩,⟨(R u58 Z3082 58),(R Z6675 u44 44),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4724 u56 56) u124 124),(R Z7464 u85 85),(R Z190 u84 84)⟩,⟨Z1343,(R (R Z5238 u38 38) u84 84),Z1343,Z1343⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨(R u127 Z3298 127),Z6821,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4866 u124 124),Z7661,(R u65 Z449 65)⟩,⟨(R Z1522 u22 22),(R Z5507 u56 56),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2522 49),Z6136,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3514,(R Z6959 u70 70),Z3514,Z3514⟩⟩,⟨⟨Z690,(R Z4991 u76 76),Z7763,Z690⟩,⟨Z1824,(R (R Z5677 u38 38) u56 56),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R Z6504 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3741,(R Z7072 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4252 u84 84),(R (R Z7346 u94 94) u104 104),(R u1 Z36 1)⟩,⟨Z1141,Z5140,Z1141,Z1141⟩,⟨Z2125,(R (R Z5811 u38 38) u56 56),Z2125,Z2125⟩,⟨(R u127 Z3166 127),(R (R Z6720 u70 70) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4756,(R Z7573 u44 44),(R Z268 u22 22)⟩,⟨Z1396,(R (R Z5265 u56 56) u84 84),Z1396,Z1396⟩,⟨Z2358,(R Z6011 u44 44),Z2358,Z2358⟩,⟨Z3351,Z6839,Z3351,Z3351⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4896 u124 124),(R Z7685 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1627 u24 24),(R (R Z5557 u38 38) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z6164 u118 118),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3561,(R (R Z6980 u70 70) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z734 15),(R Z5020 u76 76),(R (R Z7801 u104 104) u118 118),(R u15 Z734 15)⟩,⟨Z1860,(R Z5717 u38 38),Z1860,Z1860⟩,⟨(R u127 Z2840 127),Z6547,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3799,Z7104,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R Z7413 u85 85),(R u1 Z104 1)⟩,⟨Z1235,(R Z5161 u38 38),Z1235,Z1235⟩,⟨(R u58 (R u42 Z2156 42) 58),Z5834,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u63 Z3232 63),(R Z6741 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4781 u56 56) u84 84),(R Z7605 u104 104),(R u79 Z340 79)⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R Z2396 u106 106),(R Z6054 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3395,(R (R Z6867 u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4919 u76 76) u124 124),(R (R Z7710 u94 94) u118 118),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5605 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6311 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3619,(R (R Z6999 u70 70) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5045 u76 76) u124 124),(R (R Z7844 u44 44) u118 118),(R u79 Z754 79)⟩,⟨Z1905,Z5742,Z1905,Z1905⟩,⟨(R u49 Z2927 49),Z6579,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3860,(R Z7125 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4616 u38 38) u124 124),(R (R Z7440 u85 85) u94 94),Z153⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨Z2240,(R (R Z5866 u56 56) u124 124),Z2240,Z2240⟩,⟨(R u127 Z3257 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4844,(R Z7640 u94 94),(R u88 Z396 88)⟩,⟨Z1492,Z5431,Z1492,Z1492⟩,⟨Z2478,(R Z6088 u70 70),Z2478,Z2478⟩,⟨Z3452,(R (R Z6896 u44 44) u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4963 u56 56) u76 76),Z7738,(R u15 Z634 15)⟩,⟨Z1796,(R Z5647 u56 56),Z1796,Z1796⟩,⟨Z2685,(R Z6423 u104 104),Z2685,Z2685⟩,⟨Z3665,(R (R Z7027 u44 44) u70 70),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z792 79),(R Z5063 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5759 u38 38) u124 124),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u58 Z2987 58),(R Z6631 u104 104),(R u58 Z2987 58),(R u58 Z2987 58)⟩,⟨Z4011,Z7146,Z4011,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R (R Z7300 u85 85) u104 104),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),(R Z5118 u38 38),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2048,(R (R Z5793 u38 38) u56 56),Z2048,Z2048⟩,⟨(R u63 Z3127 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z194,(R Z4737 u76 76),(R (R (R Z7469 u44 44) u85 85) u104 104),Z194⟩,⟨Z1370,(R Z5246 u84 84),Z1370,Z1370⟩,⟨Z2340,Z5990,Z2340,Z2340⟩,⟨Z3317,Z6825,Z3317,Z3317⟩⟩,⟨⟨Z459,(R Z4871 u38 38),(R (R Z7668 u44 44) u104 104),Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5523 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6147,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R Z6964 u70 70) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z695,(R Z5002 u76 76),(R (R Z7777 u44 44) u104 104),Z695⟩,⟨Z1831,Z5698,Z1831,Z1831⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6511 u94 94),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3760,(R (R Z7077 u44 44) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4368,Z7356,(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z5146 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5815 u38 38) u56 56),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z3190 58),(R (R Z6724 u70 70) u104 104),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4762,(R (R Z7583 u44 44) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1400,(R Z5272 u84 84),Z1400,Z1400⟩,⟨(R u42 Z2367 42),Z6018,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3357,Z6844,Z3357,Z3357⟩⟩,⟨⟨Z512,Z4900,(R (R Z7692 u44 44) u94 94),Z512⟩,⟨(R Z1631 u24 24),Z5577,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6250 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3589,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5025 u38 38) u76 76),(R Z7815 u118 118),(R u79 Z742 79)⟩,⟨(R Z1867 u104 104),(R (R Z5722 u38 38) u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3813,Z7109,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4544 u56 56),(R Z7424 u85 85),(R u65 Z118 65)⟩,⟨Z1259,Z5167,Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z5853,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3241 63),Z6745,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4810 u56 56),(R Z7615 u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5300 u56 56) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2401,(R Z6063 u70 70),Z2401,Z2401⟩,⟨Z3413,(R Z6875 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z576,(R (R Z4925 u76 76) u84 84),(R (R Z7715 u94 94) u104 104),Z576⟩,⟨Z1751,(R Z5614 u56 56),Z1751,Z1751⟩,⟨(R u113 Z2635 113),(R Z6318 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3635,(R (R Z7007 u70 70) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5049 u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z5746,Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z6588,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,(R Z7130 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z160,(R Z4637 u56 56),(R (R Z7446 u85 85) u104 104),Z160⟩,⟨(R u58 Z1295 58),(R Z5191 u56 56),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5870 u56 56),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6807 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4849,(R Z7645 u104 104),(R u1 Z415 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5461 u56 56),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2496,(R (R Z6096 u70 70) u118 118),Z2496,Z2496⟩,⟨Z3460,(R Z6922 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4970 u38 38) u76 76),(R Z7748 u104 104),(R u79 Z648 79)⟩,⟨Z1800,(R Z5652 u124 124),Z1800,Z1800⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6444 u118 118),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3690,(R (R Z7032 u70 70) u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5070 u56 56) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R Z5765 u56 56),Z1978,Z1978⟩,⟨(R u63 Z3025 63),(R Z6639 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4036,(R Z7152 u104 104),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4188,(R Z7332 u94 94),(R u65 Z24 65)⟩,⟨Z990,Z5128,Z990,Z990⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5803 u38 38),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u127 Z3151 127),(R Z6695 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4742 u38 38) u76 76),(R (R Z7479 u44 44) u85 85),(R u1 Z201 1)⟩,⟨Z1381,(R (R Z5255 u56 56) u84 84),Z1381,Z1381⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨Z3321,(R Z6830 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u42 Z474 42),(R Z4875 u38 38),Z7674,(R u42 Z474 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5533 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6152 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3536,(R (R Z6969 u70 70) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5009 u56 56) u76 76),(R Z7788 u44 44),(R Z719 u70 70)⟩,⟨Z1846,(R (R Z5705 u56 56) u124 124),Z1846,Z1846⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6522 u94 94),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3764,Z7095,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4420,(R Z7365 u44 44),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5152,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z5826 u124 124),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨Z3197,(R Z6728 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z308 15),(R Z4766 u124 124),Z7588,(R u15 Z308 15)⟩,⟨Z1404,(R Z5276 u84 84),Z1404,Z1404⟩,⟨Z2382,(R Z6024 u118 118),Z2382,Z2382⟩,⟨Z3372,(R Z6851 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4904 u76 76) u84 84),(R (R Z7698 u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1659,(R (R Z5584 u56 56) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2596 49),Z6280,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3602,(R (R Z6989 u70 70) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z746 79),(R Z5031 u76 76),(R (R Z7823 u44 44) u104 104),(R u79 Z746 79)⟩,⟨Z1871,Z5728,Z1871,Z1871⟩,⟨(R u88 Z2892 88),(R Z6562 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3823,Z7114,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4580 u56 56),(R (R Z7429 u44 44) u85 85),(R u65 Z129 65)⟩,⟨Z1265,Z5171,Z1265,Z1265⟩,⟨Z2219,(R Z5858 u124 124),Z2219,Z2219⟩,⟨(R u127 Z3249 127),(R Z6772 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z360,Z4827,(R Z7628 u118 118),Z360⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5305 u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6075 u70 70) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z6886 u70 70) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4929 u76 76) u84 84),(R (R Z7723 u44 44) u94 94),(R Z588 u44 44)⟩,⟨(R Z1762 u106 106),(R (R Z5623 u38 38) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2655,(R Z6328 u85 85),Z2655,Z2655⟩,⟨Z3642,(R (R Z7014 u70 70) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),(R Z5053 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R (R Z5750 u56 56) u124 124),Z1919,Z1919⟩,⟨(R Z2961 u122 122),(R Z6603 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3880,Z7134,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,Z4680,(R Z7450 u85 85),Z164⟩,⟨(R u58 Z1304 58),(R Z5222 u84 84),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5915,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3267 63),(R Z6811 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4856 u56 56),Z7649,(R u1 Z426 1)⟩,⟨Z1506,(R Z5470 u56 56),Z1506,Z1506⟩,⟨(R Z2505 u104 104),Z6117,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R (R Z6936 u70 70) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),(R Z4980 u76 76),(R (R Z7752 u104 104) u118 118),(R u79 Z659 79)⟩,⟨Z1813,Z5659,Z1813,Z1813⟩,⟨(R u49 Z2701 49),(R Z6474 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3716,Z7058,Z3716,Z3716⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5092,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2001,(R Z5776 u56 56),Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R Z6654 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4084 u76 76),(R (R Z7156 u104 104) u118 118),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4120 u76 76),(R Z7164 u44 44),(R u1 Z6 1)⟩,⟨Z941,(R Z5106 u38 38),Z941,Z941⟩,⟨(R Z2025 u104 104),(R Z5784 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),Z6663,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z180,Z4708,(R (R Z7461 u85 85) u104 104),Z180⟩,⟨(R u82 Z1328 82),(R Z5234 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2326,(R Z5955 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3292 127),(R Z6818 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4863,Z7656,(R u65 Z441 65)⟩,⟨Z1516,Z5499,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6131,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3508,(R (R Z6942 u70 70) u85 85),Z3508,Z3508⟩⟩,⟨⟨Z685,(R (R Z4988 u56 56) u76 76),(R Z7759 u44 44),Z685⟩,⟨Z1819,(R Z5669 u56 56),Z1819,Z1819⟩,⟨(R u49 Z2713 49),(R Z6495 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3733,(R Z7069 u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u84 84),Z7340,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z5137,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2102,(R (R Z5808 u38 38) u56 56),Z2102,Z2102⟩,⟨(R u127 Z3163 127),(R Z6715 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4750 u76 76),Z7568,(R (R Z244 u70 70) u85 85)⟩,⟨Z1392,(R Z5260 u84 84),Z1392,Z1392⟩,⟨Z2352,Z6006,Z2352,Z2352⟩,⟨Z3326,(R Z6835 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z502,(R Z4891 u56 56),(R (R Z7680 u44 44) u118 118),Z502⟩,⟨Z1618,Z5550,Z1618,Z1618⟩,⟨(R u49 Z2542 49),(R Z6161 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3557,(R (R Z6977 u44 44) u70 70),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z727 15),(R Z5017 u76 76),(R (R Z7798 u44 44) u104 104),(R u15 Z727 15)⟩,⟨Z1854,(R Z5714 u56 56),Z1854,Z1854⟩,⟨(R u63 Z2826 63),Z6540,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R Z7100 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4460 u56 56),(R Z7388 u44 44),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z5831,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6737 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4775 u38 38) u84 84),(R Z7595 u118 118),(R u79 Z331 79)⟩,⟨Z1409,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1409,Z1409⟩,⟨Z2390,(R (R Z6042 u70 70) u85 85),Z2390,Z2390⟩,⟨Z3380,(R Z6863 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4912 u38 38) u76 76),(R (R Z7705 u94 94) u104 104),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5599 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6302 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,(R (R Z6996 u44 44) u70 70),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z751 79),(R Z5042 u76 76),(R (R Z7830 u104 104) u118 118),(R u79 Z751 79)⟩,⟨Z1899,Z5739,Z1899,Z1899⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6574 u104 104),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,⟨Z3848,(R (R Z7121 u94 94) u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z147,(R Z4605 u38 38),(R (R Z7436 u85 85) u94 94),Z147⟩,⟨(R Z1285 u81 81),Z5183,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2236,(R Z5863 u56 56),Z2236,Z2236⟩,⟨(R u127 Z3254 127),(R Z6783 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4837,(R Z7637 u94 94),(R Z377 u24 24)⟩,⟨Z1456,(R (R (R Z5310 u56 56) u84 84) u124 124),Z1456,Z1456⟩,⟨Z2454,(R (R Z6083 u44 44) u70 70),Z2454,Z2454⟩,⟨Z3437,(R Z6893 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R Z7730 u94 94) u118 118),(R u15 Z621 15)⟩,⟨Z1787,(R Z5630 u124 124),Z1787,Z1787⟩,⟨(R Z2670 u56 56),(R (R Z6342 u85 85) u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3656,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z786 79),(R Z5060 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5756 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u58 (R u42 Z2979 42) 58),Z6619,(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩,⟨Z3934,(R Z7140 u44 44),Z3934,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4151,(R Z7295 u85 85),(R u1 Z12 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5114,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2035,(R Z5788 u124 124),Z2035,Z2035⟩,⟨(R u58 Z3086 58),(R Z6676 u44 44),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4728 u56 56),(R Z7465 u85 85),(R (R Z191 u76 76) u84 84)⟩,⟨Z1364,(R Z5243 u84 84),Z1364,Z1364⟩,⟨Z2330,(R Z5970 u85 85),Z2330,Z2330⟩,⟨(R u127 Z3299 127),(R Z6822 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4867,(R Z7662 u44 44),(R u65 Z450 65)⟩,⟨(R Z1525 u22 22),(R Z5508 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2524 49),Z6140,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3515,(R Z6961 u70 70),Z3515,Z3515⟩⟩,⟨⟨Z691,(R (R Z4993 u38 38) u76 76),(R Z7764 u118 118),Z691⟩,⟨Z1825,(R (R Z5678 u38 38) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2743 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7073 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4336 u38 38),(R (R Z7348 u44 44) u94 94),(R u1 Z37 1)⟩,⟨Z1142,Z5142,Z1142,Z1142⟩,⟨Z2128,(R (R Z5812 u38 38) u124 124),Z2128,Z2128⟩,⟨Z3175,(R Z6721 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z269 u38 38),Z4757,Z7575,(R Z269 u38 38)⟩,⟨Z1397,(R (R Z5266 u84 84) u124 124),Z1397,Z1397⟩,⟨(R u42 Z2360 42),(R Z6012 u44 44),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3352,(R Z6841 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4897,(R Z7688 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1628 u24 24),(R Z5558 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6234 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R (R Z6982 u70 70) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5021 u38 38) u76 76),(R Z7803 u44 44),(R u15 Z735 15)⟩,⟨Z1864,(R Z5719 u38 38),Z1864,Z1864⟩,⟨(R u127 Z2841 127),Z6548,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3800,(R Z7105 u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4496,(R Z7415 u85 85),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5162 u38 38) u56 56),Z1254,Z1254⟩,⟨Z2189,(R (R Z5835 u56 56) u124 124),Z2189,Z2189⟩,⟨(R u63 Z3233 63),Z6742,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4782 u84 84) u124 124),(R Z7610 u118 118),(R u79 Z341 79)⟩,⟨Z1413,(R (R Z5289 u56 56) u84 84),Z1413,Z1413⟩,⟨(R Z2397 u106 106),(R (R Z6058 u70 70) u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3397,(R Z6869 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R Z4920 u76 76),(R (R Z7712 u94 94) u104 104),(R Z562 u76 76)⟩,⟨Z1712,(R Z5606 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6312 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R (R Z7002 u70 70) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z755 79),(R Z5046 u76 76),(R (R Z7846 u44 44) u118 118),(R u79 Z755 79)⟩,⟨Z1906,Z5743,Z1906,Z1906⟩,⟨(R u49 Z2930 49),Z6580,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3861,(R (R Z7126 u94 94) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z155,(R Z4620 u38 38),(R (R Z7441 u85 85) u94 94),Z155⟩,⟨Z1289,(R Z5187 u56 56),Z1289,Z1289⟩,⟨Z2241,(R Z5867 u56 56),Z2241,Z2241⟩,⟨(R u127 Z3258 127),(R (R Z6788 u44 44) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4845,(R (R Z7641 u94 94) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5440 u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2479 u44 44),(R Z6091 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3454,(R Z6898 u70 70),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z645 79),(R Z4966 u76 76),(R Z7739 u118 118),(R u79 Z645 79)⟩,⟨Z1797,(R Z5648 u124 124),Z1797,Z1797⟩,⟨(R Z2694 u124 124),Z6428,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3668,(R (R Z7028 u44 44) u70 70),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5064 u38 38) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5760 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z3018,(R Z6632 u104 104),Z3018,Z3018⟩,⟨Z4012,(R Z7147 u44 44),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4172,Z7320,(R u65 Z20 65)⟩,⟨Z978,(R Z5124 u56 56),Z978,Z978⟩,⟨(R (R Z2051 u38 38) u56 56),(R (R Z5794 u38 38) u124 124),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u63 Z3128 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4738 u76 76),(R (R Z7470 u85 85) u104 104),(R u1 Z195 1)⟩,⟨Z1371,(R Z5247 u84 84),Z1371,Z1371⟩,⟨Z2342,Z5991,Z2342,Z2342⟩,⟨Z3318,Z6826,Z3318,Z3318⟩⟩,⟨⟨(R u42 Z463 42),(R Z4872 u38 38),(R Z7670 u104 104),(R u42 Z463 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5530 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R (R Z6966 u44 44) u70 70),Z3522,Z3522⟩⟩,⟨⟨Z704,(R (R Z5003 u38 38) u76 76),(R Z7779 u104 104),Z704⟩,⟨Z1834,Z5701,Z1834,Z1834⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6512 u94 94),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3761,(R Z7078 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4375,(R Z7357 u44 44),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),Z5147,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R Z5816 u38 38) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z3194 58),(R Z6725 u70 70),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4763,(R Z7584 u94 94),(R (R Z273 u22 22) u38 38)⟩,⟨Z1401,(R Z5273 u84 84),Z1401,Z1401⟩,⟨Z2376,Z6019,Z2376,Z2376⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4901 u56 56) u124 124),(R Z7693 u94 94),(R u15 Z513 15)⟩,⟨(R u88 Z1649 88),(R Z5579 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6254,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3595,(R (R Z6986 u70 70) u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5026 u38 38) u56 56) u76 76),(R (R Z7818 u44 44) u104 104),(R u79 Z743 79)⟩,⟨Z1868,(R (R Z5723 u38 38) u124 124),Z1868,Z1868⟩,⟨(R u127 Z2850 127),Z6556,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3814,(R Z7111 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4556 u38 38),(R Z7425 u85 85),(R u65 Z126 65)⟩,⟨Z1260,Z5168,Z1260,Z1260⟩,⟨(R Z2214 u44 44),(R Z5855 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3242 63),(R Z6746 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,Z4815,(R (R Z7616 u104 104) u118 118),Z349⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5302 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6064 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3415,(R (R Z6876 u44 44) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z579,(R (R Z4926 u76 76) u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),Z579⟩,⟨(R Z1759 u106 106),Z5616,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6319 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3637,(R (R Z7009 u70 70) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R Z5050 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R Z5747 u56 56),Z1913,Z1913⟩,⟨(R u113 Z2955 113),Z6591,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,Z7131,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z161,(R Z4640 u56 56),(R Z7447 u85 85),Z161⟩,⟨(R u58 Z1298 58),(R Z5192 u124 124),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5871 u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3263 127),Z6808,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4850 u38 38),Z7646,(R u1 Z420 1)⟩,⟨Z1501,(R Z5462 u124 124),Z1501,Z1501⟩,⟨(R Z2501 u104 104),Z6106,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3463,(R (R Z6925 u70 70) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z656 79),(R Z4975 u76 76),(R (R Z7749 u44 44) u104 104),(R u79 Z656 79)⟩,⟨Z1808,Z5653,Z1808,Z1808⟩,⟨(R (R Z2698 u84 84) u124 124),Z6454,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3691,(R (R Z7034 u70 70) u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5071 u84 84) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1983,(R Z5766 u124 124),Z1983,Z1983⟩,⟨(R u63 Z3030 63),(R Z6640 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨(R Z4037 u56 56),(R (R Z7153 u44 44) u104 104),(R Z4037 u56 56),(R Z4037 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4200 u84 84),Z7333,(R u65 Z25 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5129 u38 38),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2083,(R (R Z5804 u38 38) u56 56),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R Z6696 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4746 u76 76),(R (R Z7480 u44 44) u85 85),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z5256 u84 84) u124 124),Z1382,Z1382⟩,⟨Z2347,Z6000,Z2347,Z2347⟩,⟨Z3322,(R Z6831 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u42 Z475 42),Z4878,Z7675,(R u42 Z475 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5540 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6155,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3542,(R (R Z6971 u70 70) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5010 u76 76) u124 124),(R (R Z7789 u44 44) u118 118),(R Z720 u94 94)⟩,⟨Z1847,(R Z5706 u56 56),Z1847,Z1847⟩,⟨Z2806,(R (R Z6526 u94 94) u118 118),Z2806,Z2806⟩,⟨Z3765,(R Z7096 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4424,(R Z7377 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5153,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2143 42),Z5827,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3201,(R (R Z6729 u70 70) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z309 15),Z4767,(R Z7590 u104 104),(R u15 Z309 15)⟩,⟨Z1405,(R (R Z5277 u38 38) u84 84),Z1405,Z1405⟩,⟨Z2383,(R Z6030 u70 70),Z2383,Z2383⟩,⟨Z3373,Z6853,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z524 15),(R Z4907 u76 76),(R (R Z7700 u44 44) u94 94),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5585 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6282,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z747 79),(R Z5032 u76 76),(R (R Z7824 u44 44) u104 104),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R Z5729 u56 56),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2903 88),(R Z6563 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3830,Z7115,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4584 u124 124),(R Z7430 u85 85),(R u65 Z130 65)⟩,⟨Z1267,Z5178,Z1267,Z1267⟩,⟨Z2223,Z5859,Z2223,Z2223⟩,⟨(R u127 Z3250 127),(R Z6774 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z364,Z4828,(R Z7633 u94 94),Z364⟩,⟨Z1447,(R Z5306 u84 84),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6078 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z6888 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4931 u76 76) u84 84),(R (R Z7724 u44 44) u94 94),(R Z589 u44 44)⟩,⟨(R Z1763 u106 106),(R Z5624 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2656,(R (R Z6330 u44 44) u85 85),Z2656,Z2656⟩,⟨Z3644,(R (R Z7016 u70 70) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5054 u56 56) u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,(R Z5751 u56 56),Z1920,Z1920⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z6604 u104 104),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩,⟨Z3881,(R Z7135 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z165,(R Z4684 u56 56),(R (R Z7451 u85 85) u118 118),Z165⟩,⟨(R u58 Z1307 58),(R Z5223 u84 84),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2295,Z5931,Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z6813 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z429,(R Z4857 u124 124),(R Z7650 u118 118),Z429⟩,⟨Z1507,Z5472,Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6119,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R (R Z6937 u70 70) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R Z4981 u76 76),(R Z7754 u44 44),(R u79 Z660 79)⟩,⟨Z1814,(R Z5660 u56 56),Z1814,Z1814⟩,⟨(R u49 Z2705 49),(R Z6476 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3718,(R Z7061 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z5101,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨(R u127 Z3056 127),(R Z6655 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z4088 u38 38) u76 76),(R Z7158 u44 44),(R (R Z4088 u38 38) u76 76),(R (R Z4088 u38 38) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31900 ok31900)
