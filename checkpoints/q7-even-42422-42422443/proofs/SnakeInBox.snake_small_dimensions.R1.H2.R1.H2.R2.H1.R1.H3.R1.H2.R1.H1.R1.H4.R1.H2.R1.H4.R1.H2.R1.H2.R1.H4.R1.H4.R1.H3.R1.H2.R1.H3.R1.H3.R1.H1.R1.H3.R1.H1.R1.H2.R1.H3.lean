import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 103361072824328) (lf 57349)) (node (lf 4362346525) (lf 981863889644126224) (lf 990885383489945642) (lf 4362346525)) (node (lf 4899512329) (lf 105565330604086) (lf 4899512329) (lf 4899512329)) (node (lf 6778560549) (lf 1004421474092253204) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3211591) (lf 9002776796880513089548) (lf 5033271307)) (node (lf 33538124849165) (lf 85767544340504) (lf 990895279094595644) (lf 33538124849165)) (node (lf 61028197556295) (lf 8855337975369133785142) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 909832139498405930) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3375485) (lf 8117396136133673811988) (lf 9731956877)) (node (lf 66524816023607) (lf 1117010363385823256) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834326425623) (lf 1135017065582329928) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122617) (lf 1004421477313478724) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 8117450188125295378468) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 13825065004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224371956382669815962) (lf 108864469516296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 747678904554258440) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335431) (lf 3326245) (lf 990902974870536200) (lf 1335431)) (node (lf 417827) (lf 7379517363785671557136) (lf 9003001997752602951730) (lf 417827)) (node (lf 50033081294923) (lf 12885590080) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 1004406082002976804) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3227987) (lf 9002857861673805905932) (lf 1155085)) (node (lf 131403384971407) (lf 12214255640) (lf 1098986069003403332) (lf 131403384971407)) (node (lf 647185) (lf 9150449853951027707962) (lf 647185) (lf 647185)) (node (lf 8255332403) (lf 945860937054306354) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 8117459186528457113620) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 100066027552796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191327264458147414166) (lf 1135019264605585484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 122608834904134) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280084) (lf 963880282359513160) (lf 9003001990056021557284) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 900825483422728236) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 860277698176778252) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 846766893925957640) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8855337954478412857360) (lf 9002893914660080746552) (lf 10847144907794593103878)) (node (lf 129206509461643) (lf 117661435084876) (lf 129206509461643) (lf 129206509461643)) (node (lf 1958123) (lf 1099000915631702052) (lf 1958123) (lf 1958123))) (node (node (lf 112710479126669) (lf 3408225) (lf 945832894541742092) (lf 112710479126669)) (node (lf 11289920815357227327522) (lf 100061195714584) (lf 9003002018643323879512) (lf 11289920815357227327522)) (node (lf 102158438020456222141603906) (lf 7896125303430559924288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681444) (lf 945860937456959544) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10470203524) (lf 918823944650850332) (lf 6272640672762163413028) (lf 10470203524)) (node (lf 35738222026781) (lf 9150422815860589019164) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901657) (lf 1080983764853276756) (lf 8120901657) (lf 8120901657)) (node (lf 16980599003) (lf 1004423677276291154) (lf 16980599003) (lf 16980599003))) (node (node (lf 6936696433977169445004) (lf 9663873040) (lf 9002857875967457067046) (lf 6936696433977169445004)) (node (lf 1630279) (lf 981896874993221676) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 945860934504169484) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 846770192460890120) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 9002749775282748817420) (lf 11208351879)) (node (lf 25841543503883) (lf 981863889644453904) (lf 7453367414664683094076) (lf 25841543503883)) (node (lf 51132458639373) (lf 138552827412566) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063198040268) (lf 1004421475300212774) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 5301985295) (lf 3285391) (lf 6936723450620822208532) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 963882476215304216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 918844280784126024) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1004418178241675324) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 11678277678) (lf 9002812838871671652388) (lf 48929945329673)) (node (lf 105565801365660) (lf 7896134290838605381660) (lf 105565801365660) (lf 105565801365660)) (node (lf 50033349713947) (lf 105013292728328) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824769596) (lf 134155384815720) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319055) (lf 7379400270195359711248) (lf 7453331375972059414570) (lf 1319055)) (node (lf 8486466157489772093634) (lf 11677630510) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 1004396185324437524) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1098976173398310920) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 972885277557686280) (lf 90119)) (node (lf 270361) (lf 783705505637187600) (lf 7969822200036403380274) (lf 270361)) (node (lf 7047159881) (lf 131953610063926) (lf 7047159881) (lf 7047159881)) (node (lf 16443547845) (lf 122605479460884) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033385995) (lf 3342663) (lf 7231952416195958210572) (lf 5033385995)) (node (lf 25841409253391) (lf 105557411594264) (lf 891820485338775620) (lf 25841409253391)) (node (lf 131405532717199) (lf 7896125297933001785398) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 990896932791222314) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3539325) (lf 7305757411287486660628) (lf 1812111379)) (node (lf 1405189058732695606) (lf 819740897712635932) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12618104419557713690646) (lf 8855419050058031251528) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926621024313) (lf 122608700686404) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8043618171440365453450) (lf 981886984287633466) (lf 891802893152731172) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 16107044908) (lf 12953559225) (lf 12953559225)) (node (lf 8389369947) (lf 115461539381256) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 846758097832804360) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 990907372917112840) (lf 7158066364012550996100)) (node (lf 1466531) (lf 7379562399781945344016) (lf 7453331383668640809016) (lf 1466531)) (node (lf 58829174300683) (lf 136352327729216) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642313) (lf 1004411579561197604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3359063) (lf 8117450174931155845132) (lf 42334217707533)) (node (lf 1974447) (lf 13690830872) (lf 945866979402203210) (lf 1974447)) (node (lf 925773) (lf 900822185693216826) (lf 925773) (lf 925773)) (node (lf 16443662547) (lf 1004423675128807474) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 864780748316999696) (lf 909808495569223700) (lf 1220629)) (node (lf 103916399583387) (lf 112160655638556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 9150666036628746534988) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 1004418179181199434) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 103914386186381) (lf 112155823800355) (lf 7231889380094826070054) (lf 103914386186381)) (node (lf 97926681115943860034904130) (lf 1080969471201902636) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139103053766861) (lf 860280996711710732) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445859000902036996286) (lf 945846087204503560) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 666609717644263436) (lf 13221666949)) (node (lf 15503581351) (lf 918813494458548240) (lf 9002902921859335503928) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 138552156323916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 860288695038050342) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 3539297) (lf 9002983962463372509196) (lf 918813498284261508)) (node (lf 133603213631667) (lf 927847081589604376) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 927847081992372288) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250566740) (lf 990896933730746424) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3691175955) (lf 1335340) (lf 7969741127546529169444) (lf 3691175955)) (node (lf 68723570860061) (lf 8855301932278463594524) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564376776) (lf 1135043453861691476) (lf 14564376776) (lf 14564376776)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414155484147122316) (lf 900799095143333904) (lf 9002956955159259398182) (lf 8117414155484147122316)) (node (lf 98531217821735768226848834) (lf 113255335444524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585337443753328672) (lf 990896930777956364) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17248952513) (lf 945849385739436040) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 7231871351402665394188) (lf 13356032135)) (node (lf 90067113590792198824411146) (lf 9150548910053085855760) (lf 9002893916859104002108) (lf 90067113590792198824411146)) (node (lf 14832738507) (lf 136355548954736) (lf 14832738507) (lf 14832738507)) (node (lf 138554170441932) (lf 122606687420454) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 13892722831) (lf 3195253) (lf 9002758786880050085908) (lf 13892722831)) (node (lf 135802102669491) (lf 1135019264605519896) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672078421) (lf 9150503904843137646664) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130775) (lf 1004423675799896124) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210772) (lf 13423108168) (lf 7453313358275015016484) (lf 84628054252200188107210772)) (node (lf 138551351550108) (lf 1116978477548601372) (lf 138551351550108) (lf 138551351550108)) (node (lf 121510733439179) (lf 105014500835336) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 801717702841434120) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269903) (lf 8043483056850111528976) (lf 846770195413827626) (lf 1269903)) (node (lf 8486466157489704943750) (lf 7527172397661583638574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892515) (lf 860288693830090772) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 909828284765110280) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 909835981346619400) (lf 286739)) (node (lf 10805813393) (lf 112159850332176) (lf 8117450195821876772914) (lf 10805813393)) (node (lf 119310502125765) (lf 109963645616186) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1004393987374891044) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3260747) (lf 7969822179145682452492) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 5637505048) (lf 7969939303522319876164) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 9150512902146787754038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 1098983323848310826) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570256915) (lf 3441023) (lf 8117414150532183326740) (lf 5570256915)) (node (lf 136902151184567) (lf 918820090991181852) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415303) (lf 7896134317226884448332) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 1004413780866187334) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 918839888039215168) (lf 909817291662245924) (lf 51129237069837)) (node (lf 12953526433) (lf 864791188308672556) (lf 12953526433) (lf 12953526433)) (node (lf 68725718605901) (lf 120959097602056) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 945837291111350280) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 118754235842568) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 8855301925681393827856) (lf 846777891995222072) (lf 10773348923200854310916)) (node (lf 99740291233316286277107722) (lf 13422461000) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196226605860044872) (lf 1004418176631062564) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 9002902897670079692812) (lf 81000833945388945089052676)) (node (lf 1974417) (lf 14630469656) (lf 1098989367538286666) (lf 1974417)) (node (lf 598033) (lf 7600959383852160712768) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 860290895269298232) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 1080953530431176720) (lf 945837292588253204) (lf 10182728842672787832836)) (node (lf 138001260109979) (lf 119857237147676) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901719) (lf 1117005965339295822) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 1004423676739420234) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 1080977171206242382) (lf 9002812839971183280166) (lf 103914654638229)) (node (lf 97926681115943859833552900) (lf 109956800512044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138553297944780) (lf 1004403881369075724) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067521) (lf 1098968476816801800) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 6936714439023520940044) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 9298077826646756917264) (lf 7969939296925250109496) (lf 8486322024707295297670)) (node (lf 6241755211) (lf 136353267253326) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3309923) (lf 6789140490831622602772) (lf 1171471)) (node (lf 1089971177395601554) (lf 918844280247222296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056095482002) (lf 963875879145603136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1098983324787834936) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159251) (lf 102265520603180) (lf 7231889378995314442276) (lf 12282159251)) (node (lf 68723570745373) (lf 900805693018800156) (lf 68723570745373) (lf 68723570745373)) (node (lf 16644776136) (lf 122608700391487) (lf 16644776136) (lf 16644776136)) (node (lf 2072701) (lf 122610042863704) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 963849490866044944) (lf 6936804527508742930474) (lf 270351)) (node (lf 127007486189767) (lf 131948912214060) (lf 127007486189767) (lf 127007486189767)) (node (lf 876647) (lf 1098955282677489676) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 1098971775351734280) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760533807327459983364) (lf 3522881) (lf 6567806579146423091212) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 9298239956233342550032) (lf 9002920938456868274236) (lf 837765199679471754)) (node (lf 121509793800333) (lf 9297996782744185028662) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 860288695306485802) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7231925398996240449556) (lf 7600842263877932630150)) (node (lf 135801968320663) (lf 1080977167783411736) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610133) (lf 8043708267617806041160) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 1099000917242314812) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1335380) (lf 9002839860469435924516) (lf 6107144219)) (node (lf 516151) (lf 9298239962830412316700) (lf 516151) (lf 516151)) (node (lf 121510733373595) (lf 105015306240008) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050845) (lf 891789696731021320) (lf 17249050845) (lf 17249050845))) (node (node (lf 1564823) (lf 9664036880) (lf 9002893906963499352106) (lf 1564823)) (node (lf 40136939708425) (lf 927837186387722286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1004410478975811604) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 101162049536008) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 108858631045128) (lf 1204357)) (node (lf 1335331) (lf 131951059927056) (lf 9002920932959310135346) (lf 1335331)) (node (lf 118760746303684) (lf 138550948364346) (lf 118760746303684) (lf 118760746303684)) (node (lf 6912794663) (lf 1004400584444756004) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3211601) (lf 7231970430594467725324) (lf 11476885643)) (node (lf 11745419407) (lf 11677319192) (lf 8117540277710028996676) (lf 11745419407)) (node (lf 7583948877) (lf 7379562422871689527354) (lf 7583948877) (lf 7583948877)) (node (lf 7852679251) (lf 1004410480989077554) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 10939293740) (lf 7969876226739257507860) (lf 12013707411)) (node (lf 1531963) (lf 981870486713892892) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 963882476215369804) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 1004421477447696454) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537050976269) (lf 1080969474624847936) (lf 8117540260117842952228) (lf 33537050976269)) (node (lf 581699) (lf 918836583665713196) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 134153237331976) (lf 8389369941) (lf 8389369941)) (node (lf 2056415) (lf 1098959680723648520) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 134148204068872) (lf 4630618117)) (node (lf 1368103) (lf 7600959357463881646096) (lf 7748515317645549535288) (lf 1368103)) (node (lf 113813212455051) (lf 136352864600136) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960491) (lf 1004423674189283364) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787531) (lf 3490139) (lf 909804097522712588) (lf 112709673787531)) (node (lf 32439284424723) (lf 837769590141796376) (lf 990907373722501202) (lf 32439284424723)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 891817741928415288) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 89620667007004) (lf 9002983966861419020308) (lf 85771907383428)) (node (lf 9224227824150619963546) (lf 7379535384781250838556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 9298239990318203011150) (lf 8120901717) (lf 8120901717)) (node (lf 8255266875) (lf 1099000918181838922) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386137229) (lf 136347495596067) (lf 7453331373773036159014) (lf 103914386137229)) (node (lf 1026932878649893058) (lf 1135017065582231596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1135028616763637916) (lf 891817738975625228) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056881) (lf 990883183660941320) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 7748371178268217606156) (lf 2617368583)) (node (lf 1515685) (lf 8855364976076177129488) (lf 972878681561825336) (lf 1515685)) (node (lf 51132458688525) (lf 16107044948) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980517093) (lf 1004413778718703654) (lf 16980517093) (lf 16980517093))) (node (node (lf 3154239499) (lf 3228009) (lf 7748371182666264117268) (lf 3154239499)) (node (lf 31339772796967) (lf 1080973869248479256) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 1135012667535818816) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105316) (lf 891817742196850748) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429905047) (lf 117658683621420) (lf 765702103586127908) (lf 14429905047)) (node (lf 106115557187741) (lf 918820091528314908) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398278171) (lf 14966128703) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329235005) (lf 122610311299164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 516111) (lf 1134986279256260624) (lf 828755796904312874) (lf 516111)) (node (lf 127007083520135) (lf 102266258800686) (lf 127007083520135) (lf 127007083520135)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 909824986230177800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277828) (lf 3260741) (lf 7748398199865981878284) (lf 9740205143287027277828)) (node (lf 8633913991695749628042) (lf 864776894657298456) (lf 9002956967253887303740) (lf 8633913991695749628042)) (node (lf 1695823) (lf 864791189650931766) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 882810541734133802) (lf 16175194347) (lf 16175194347))) (node (node (lf 18143082815497) (lf 3506553) (lf 7305739396888977145876) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 119852807913496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 963880277192114248) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 1004413780731969604) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 16644595832) (lf 846766896878944292) (lf 10537361547)) (node (lf 1564855) (lf 12482723884) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029675210) (lf 105015977410568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 990868890009567240) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140627507527822) (lf 900799095143497744) (lf 8117513241818613563434) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 1116988373153251374) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1004413777510744084) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 909830483788398600) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 1098981670956531720) (lf 90117)) (node (lf 270365) (lf 1080943082922672144) (lf 9003001993354556440618) (lf 270365)) (node (lf 57730333745221) (lf 109963377180726) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007269) (lf 990896931314827284) (lf 2007269) (lf 2007269))) (node (node (lf 2885804043) (lf 3227975) (lf 6936777489418304241676) (lf 2885804043)) (node (lf 1351112876580225036) (lf 981870486713761816) (lf 9003002003250161090620) (lf 1351112876580225036)) (node (lf 12322920480632667160590) (lf 9150485880549023481910) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911055) (lf 945860936517435434) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3391869) (lf 828743702276407316) (lf 10805715085)) (node (lf 66524279136281) (lf 1135026961187029016) (lf 66524279136281) (lf 66524279136281)) (node (lf 12618104419557713788998) (lf 8855401035659521736776) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528306077785) (lf 990899682979577924) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 900822190994817082) (lf 882795693897973796) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 688172) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1810525) (lf 122608834625544) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 765693303332175880) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3162407) (lf 111057654333448) (lf 1204363)) (node (lf 1351843) (lf 819734302656217104) (lf 1098976173398753330) (lf 1351843)) (node (lf 58829174317131) (lf 117660629778496) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 882810541331480612) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3277139) (lf 7453367388276404027404) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 12482723864) (lf 972886378143219782) (lf 8781505959233624260750)) (node (lf 7583948817) (lf 9298023806540972556346) (lf 7583948817) (lf 7583948817)) (node (lf 7718199347) (lf 1004418177570586674) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 89619861700624) (lf 9002902902068126203924) (lf 14161240211)) (node (lf 103916399648939) (lf 102265050841116) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061571222) (lf 9150548943038434689100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 1098987173548294214) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736280076) (lf 963880284506996808) (lf 1098968476817358884) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 918839882200645676) (lf 1663171) (lf 1663171)) (node (lf 68725718556749) (lf 1004392886252634124) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958111) (lf 882795691481792520) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 7748299120674179547148) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 9150485859658302554128) (lf 7748524324844804292664) (lf 10847144912192639614982)) (node (lf 8634058124478226456770) (lf 119860458373196) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2056427) (lf 1004396186532397094) (lf 2056427) (lf 2056427))) (node (node (lf 112710479093893) (lf 3440993) (lf 9002956940865608237068) (lf 112710479093893)) (node (lf 11289920813158002606098) (lf 1080963973643681816) (lf 1098997064119681112) (lf 11289920813158002606098)) (node (lf 102158438002440724053245970) (lf 8855355995265201438784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 1004418177973239864) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1237015) (lf 927831143905607708) (lf 6789149506826970382372) (lf 1237015)) (node (lf 68723839311931) (lf 7379562406379015110684) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426767385) (lf 1117012562409111636) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980598971) (lf 115461539561554) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117288054694580748428) (lf 819734300642705424) (lf 7748515307749944885286) (lf 8117288054694580748428)) (node (lf 56630687948871) (lf 1080976068271767596) (lf 56630687948871) (lf 56630687948871)) (node (lf 761945) (lf 1004418175020449804) (lf 761945) (lf 761945)) (node (lf 17249050817) (lf 882798990016725000) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 6272640659568023879692) (lf 13355835527)) (node (lf 58827026571307) (lf 1080943082922999824) (lf 7969876248729490063420) (lf 58827026571307)) (node (lf 121509793849541) (lf 131956025983066) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554573144292) (lf 990896932522786854) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 9731956875) (lf 3482023) (lf 7231871355800711905300) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 981896874993221656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 7896125307828606435400) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 972882535489667132) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846101) (lf 12215148598) (lf 6936804524210208047140) (lf 48932092846101)) (node (lf 138551351550138) (lf 8043708243428550230044) (lf 138551351550138) (lf 138551351550138)) (node (lf 12765696388745191374922) (lf 122605478772744) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16980599029) (lf 666609712007053320) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564833) (lf 7600761199080276983824) (lf 7748479281151949111338) (lf 1564833)) (node (lf 7896134315035445444742) (lf 119858445107246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 846777889042399240) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 990899676335603720) (lf 155655)) (node (lf 4362346513) (lf 100065222246416) (lf 9002839868166017318962) (lf 4362346513)) (node (lf 5973286921) (lf 136351656640566) (lf 5973286921) (lf 5973286921)) (node (lf 16443547813) (lf 1098983322371915796) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3162443) (lf 7305739392490930634764) (lf 5033517067)) (node (lf 61026049810471) (lf 109955994976280) (lf 7969903274725300846660) (lf 61026049810471)) (node (lf 131405532684431) (lf 9150503894947532996662) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1004423674591936554) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3359103) (lf 7453331363877431509012) (lf 3422724115)) (node (lf 1405189058262908952) (lf 837755296490553372) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 119311441748167) (lf 9150666034429723279432) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 1098986074036666436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 9002902910864219226148) (lf 1286173)) (node (lf 141300197728441) (lf 16643981356) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241869853) (lf 122609640030216) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 882786895388639240) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3162411) (lf 115455700910088) (lf 1089541)) (node (lf 1351717) (lf 7527136352371890192400) (lf 7748479288848530505784) (lf 1351717)) (node (lf 58829979607051) (lf 138551351017536) (lf 58829979607051) (lf 58829979607051)) (node (lf 13282196226605860044900) (lf 909832139095752740) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957888517) (lf 3408215) (lf 882782499758440460) (lf 24740957888517)) (node (lf 12953444497) (lf 13825064984) (lf 9002956974950468698186) (lf 12953444497)) (node (lf 630801) (lf 9298077849736501100602) (lf 630801) (lf 630801)) (node (lf 16443662515) (lf 105015306682418) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 918823943845543952) (lf 9002920916466635718676) (lf 46730922074131)) (node (lf 138001394393259) (lf 113260167282716) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401685) (lf 963883575726997582) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315055288) (lf 972888583004946506) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572230797) (lf 1080976071694614604) (lf 9002776811174164250662) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 1116998268757737516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 121510733389981) (lf 860285394758287372) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067577) (lf 972867685371379720) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 9002677717688710758412) (lf 13221798021)) (node (lf 12282290311) (lf 7896125277042280857616) (lf 7969903268128231079992) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 13825114190) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 1004403883113906214) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379338) (lf 3162467) (lf 990868890815528972) (lf 918820095555379338)) (node (lf 133602945163411) (lf 105558753935384) (lf 133602945163411) (lf 133602945163411)) (node (lf 981902380672499858) (lf 8855365002464456196160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 1004423675531460664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 548908) (lf 9002758795676143108132) (lf 5838659603)) (node (lf 35738221912093) (lf 9150449837458353291292) (lf 35738221912093) (lf 35738221912093)) (node (lf 16644776150) (lf 9150566962934502342742) (lf 16644776150) (lf 16644776150)) (node (lf 16846250171) (lf 990910678095855704) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615890572) (lf 918813493921251344) (lf 8117540261217354580006) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 1080977167783411756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1004423672578670604) (lf 843877) (lf 843877)) (node (lf 1157563659344281792) (lf 972870983906312200) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 891803995751956615) (lf 3440961) (lf 7453232280287582666764) (lf 891803995751956615)) (node (lf 90068884478223274941366282) (lf 9150566924451595370512) (lf 891816087292264508) (lf 90068884478223274941366282)) (node (lf 121509793849485) (lf 138555109113976) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573095116) (lf 1098983323579875366) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 13892706443) (lf 3277173) (lf 6789167512429386874900) (lf 13892706443)) (node (lf 101717107859607) (lf 113255335444504) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076821) (lf 9298077857433082495048) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130743) (lf 105015977771068) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252200188107210760) (lf 13423370312) (lf 7969822192339821985828) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 1134992876326518812) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 122606686879752) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 828739301008310280) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 8855139796094808195088) (lf 9002857878166480322602) (lf 1564827)) (node (lf 1646665) (lf 7600959373956556062766) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 860290892853379092) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 945857082320945160) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 945864778902454280) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 113259361976336) (lf 882803390479368242) (lf 12953329821)) (node (lf 118760746303684) (lf 112162668904506) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986815079) (lf 860280998322323492) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3293515) (lf 8117396131735627300876) (lf 13624254603)) (node (lf 11745452199) (lf 117653515894808) (lf 8117513256112264724548) (lf 11745452199)) (node (lf 1071978770998018190) (lf 9298086854736732602422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974511) (lf 860288695843356722) (lf 1974511) (lf 1974511))) (node (node (lf 5570453523) (lf 3506559) (lf 846758100785922068) (lf 5570453523)) (node (lf 16711622839) (lf 927827290380140572) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 8043708269816829296716) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 945864786217418822) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18143888187405) (lf 927847087293972544) (lf 9002920925262728740900) (lf 18143888187405)) (node (lf 17248559289) (lf 918834384642424876) (lf 17248559289) (lf 17248559289)) (node (lf 51133398229021) (lf 122610311200776) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 972858889278226440) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 1098997064119549960) (lf 4630585349)) (node (lf 1315106069256880132) (lf 9150449830861283524624) (lf 9002857885863061717048) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 117661166649416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860028488) (lf 972882533879054372) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 7748542315054057996300) (lf 81000834017446539126980612)) (node (lf 16174817425) (lf 16107044888) (lf 8117540285406610391122) (lf 16174817425)) (node (lf 7583899665) (lf 900825484228100160) (lf 7583899665) (lf 7583899665)) (node (lf 16846315699) (lf 1004406083345154104) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981044251920580612) (lf 10939105304) (lf 9002956945263654748180) (lf 10182981044251920580612)) (node (lf 7010609527555859234970) (lf 131951865233436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973401625) (lf 1135020364117213262) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 111063493050442) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638221) (lf 119852807913507) (lf 6936804525309719674918) (lf 103914654638221)) (node (lf 125907840344261) (lf 981894675969933356) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510666272924) (lf 860290892316508172) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034801) (lf 828753594659684360) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 7231862344203410636812) (lf 1543577607)) (node (lf 1368229) (lf 927820693713305616) (lf 8117513249515194957880) (lf 1368229)) (node (lf 5167996941) (lf 138552290541646) (lf 5167996941) (lf 5167996941)) (node (lf 16980517099) (lf 1004410480183771174) (lf 16980517099) (lf 16980517099))) (node (node (lf 1140973575) (lf 3342691) (lf 6936714443421567451156) (lf 1140973575)) (node (lf 1089973376418857106) (lf 927851479636181016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076883) (lf 981890277923520576) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555110105330) (lf 1099000916973879352) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14429642899) (lf 105564055535660) (lf 7748398213060121411620) (lf 14429642899)) (node (lf 11658630518499585654812) (lf 8043681221830785957916) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1794139) (lf 122608834625599) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 1098997069152944216) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 221207) (lf 981863889643962384) (lf 7231952432688632627242) (lf 221207)) (node (lf 113812943986823) (lf 136347495596076) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 1098983321835044876) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 846774590507466760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 6789167508031340363788) (lf 9740205138888510980100)) (node (lf 1053944579064422562) (lf 9298275985030361579536) (lf 7969939299124273365052) (lf 1053944579064422562)) (node (lf 13758931085) (lf 7379562420672666271798) (lf 13758931085) (lf 13758931085)) (node (lf 7449960495) (lf 1004403883382341674) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 3375481) (lf 9002812830075578630164) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1117005965339246616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 8855365006862502707272) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 891820491177246788) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644171) (lf 14631067738) (lf 7231970443788607258660) (lf 3959644171)) (node (lf 516143) (lf 9298275991627431346204) (lf 516143) (lf 516143)) (node (lf 138003407855819) (lf 122607492284424) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050813) (lf 909804095508938760) (lf 17249050813) (lf 17249050813))) (node (node (lf 1826967) (lf 819734300642869264) (lf 8117459198623085019178) (lf 1826967)) (node (lf 5973286983) (lf 963865983540953134) (lf 5973286983) (lf 5973286983)) (node (lf 8929278100447367282850) (lf 891817739512496148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1098979471933243400) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1098987168514752520) (lf 1335429)) (node (lf 303139) (lf 136349106503696) (lf 8117513246216660074546) (lf 303139)) (node (lf 14497161414) (lf 109964048269376) (lf 14497161414) (lf 14497161414)) (node (lf 16040911047) (lf 860288694903832612) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3244369) (lf 7969840193544191967244) (lf 13624369291)) (node (lf 16040452263) (lf 819750793317302296) (lf 972885278631592004) (lf 16040452263)) (node (lf 5302231057) (lf 7527136375461634375738) (lf 5302231057) (lf 5302231057)) (node (lf 7852679219) (lf 891817741525762098) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 102265520676922) (lf 8117450179329202356244) (lf 14161191059)) (node (lf 33539064487979) (lf 1080949679992438812) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804116164759) (lf 981896874993287244) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283609) (lf 990900782491205702) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 972867686445547556) (lf 51129237020685)) (node (lf 614467) (lf 102260219002924) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 134155384815624) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 765702099425329160) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3440943) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 30239724199943) (lf 900799095949033488) (lf 7969876246530466807864) (lf 30239724199943)) (node (lf 120410282221707) (lf 138551887888456) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266891) (lf 105014367158308) (lf 8255266891) (lf 8255266891))) (node (node (lf 112710479093899) (lf 3539291) (lf 9002920912068589207564) (lf 112710479093899)) (node (lf 63225878470707) (lf 900819985864507416) (lf 9003002015344788996178) (lf 63225878470707)) (node (lf 50033618231379) (lf 9298059838636526469184) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 1004411580903374904) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10470203538) (lf 10940022812) (lf 990873288862040084) (lf 10470203538)) (node (lf 9224227823600260169882) (lf 7527109337371195686940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 981902372551442516) (lf 5973385241) (lf 5973385241)) (node (lf 8255135803) (lf 972892981051457618) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572181645) (lf 1080983768276009050) (lf 7969840207837843128358) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 927853678659469356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 138553297830044) (lf 1004411577950584844) (lf 138553297830044) (lf 138553297830044)) (node (lf 8657969217) (lf 1098969576328445960) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 7969732107153134878732) (lf 4764852231)) (node (lf 12349391012) (lf 9150512881256066826256) (lf 9002983986652628320312) (lf 12349391012)) (node (lf 6241755205) (lf 16643981396) (lf 6241755205) (lf 6241755205)) (node (lf 16175112397) (lf 945860936248999974) (lf 16175112397) (lf 16175112397))) (node (node (lf 5301723147) (lf 3260777) (lf 8117306064141126238228) (lf 5301723147)) (node (lf 31339772796951) (lf 1117002666804314136) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995625029) (lf 9150666030031676768320) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 1004411581171810364) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 119857706909740) (lf 9002776810074652622884) (lf 963870385950048390)) (node (lf 139101174472891) (lf 8043699236229295472668) (lf 139101174472891) (lf 139101174472891)) (node (lf 67626206978123) (lf 105012755791880) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619388) (lf 1098999268176199772) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10551816850932691550222) (lf 702640709660016656) (lf 9002839863767970807850) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 105564793733166) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 860278798225293332) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 945853783786012680) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3293509) (lf 7969759128750899150860) (lf 1138699)) (node (lf 33538124898341) (lf 900805692213133336) (lf 8117540273311982485564) (lf 33538124898341)) (node (lf 5302214727) (lf 8855301946572114755638) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 1004410480452206634) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 3539321) (lf 7453313349478921994260) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 131948912214040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 981894675970031688) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 945863686705791044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550643867) (lf 16912769148) (lf 9002857874867945439268) (lf 12550643867)) (node (lf 1564847) (lf 12885426220) (lf 1564847) (lf 1564847)) (node (lf 8191345281055680184474) (lf 122608163454984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664395965) (lf 76972793364488) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 918813493921415184) (lf 8117540263416377835562) (lf 1318945)) (node (lf 57729259986953) (lf 1135002771931168814) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 945860935041040404) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 945859281344233480) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 891820483057057800) (lf 155653)) (node (lf 2214797329) (lf 1116971880478507024) (lf 1098971775352242218) (lf 2214797329)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 1004423673115541524) (lf 1876165) (lf 1876165))) (node (node (lf 5033287691) (lf 3260743) (lf 9002812825677532119052) (lf 5033287691)) (node (lf 1351112876580175884) (lf 360472) (lf 1098981670956892220) (lf 1351112876580175884)) (node (lf 131405532717255) (lf 7600977392753112088630) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 1004418177033715754) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170764) (lf 3416479) (lf 9002839851673342902292) (lf 87970662170764)) (node (lf 66524816023577) (lf 1117024657037197336) (lf 66524816023577) (lf 66524816023577)) (node (lf 12617969311018801217558) (lf 9150548940839411433544) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66528306077753) (lf 1004423676336767044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 918836589504331834) (lf 9002893903664964468772) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 14362001452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241869909) (lf 111063492804616) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 801722100888010760) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3211559) (lf 1098989367538040840) (lf 1335435)) (node (lf 1368227) (lf 9150404794865009737744) (lf 7231970454783723536440) (lf 1368227)) (node (lf 58829979639883) (lf 119859653066816) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720617126) (lf 1004410480049553444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 3293523) (lf 7748515293456293724172) (lf 24740957921293)) (node (lf 1581231) (lf 12885426200) (lf 9003002008747719229510) (lf 1581231)) (node (lf 630857) (lf 7527172404258653405242) (lf 630857) (lf 630857)) (node (lf 16577896691) (lf 972882534818578482) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 10939924496) (lf 7748542319452104507412) (lf 14161436819)) (node (lf 103916399648923) (lf 105563585773596) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061472918) (lf 8855419052257054507084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 1099000917913403462) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86322065875085) (lf 1135017068199903304) (lf 6789167522324991524902) (lf 86322065875085)) (node (lf 1728707) (lf 927847081589604396) (lf 1728707) (lf 1728707)) (node (lf 68725718556701) (lf 860278797688422412) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 891802890870751240) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 7969660049559096819724) (lf 13221601413)) (node (lf 12282355879) (lf 9298059812248247402512) (lf 7969885253729721565240) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 131955086458956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925323) (lf 860285396503117862) (lf 1925323) (lf 1925323))) (node (node (lf 702640716170477700) (lf 3490145) (lf 8117540246923703418892) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 900825483422728216) (lf 1098999263142936668) (lf 11289920815357025861650)) (node (lf 102158438020455122562727954) (lf 9150503900445091135552) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 972882535221231672) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 981874339434151964) (lf 6936723459416915230756) (lf 3691192343)) (node (lf 33539064438813) (lf 7527136358968959959068) (lf 33539064438813) (lf 33539064438813)) (node (lf 136903762043081) (lf 1135026961187029076) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 122609640210514) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939732) (lf 837748699420622864) (lf 9002893904764476096550) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 1117004865827602476) (lf 47834057990151) (lf 47834057990151)) (node (lf 1056861) (lf 972882532268441612) (lf 1056861) (lf 1056861)) (node (lf 17249018097) (lf 891806189405683720) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 32438747488267) (lf 1116971880478834704) (lf 8117450201319434911804) (lf 32438747488267)) (node (lf 13758980293) (lf 136354072559706) (lf 13758980293) (lf 13758980293)) (node (lf 131957100675276) (lf 1004423674323501094) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 9731956871) (lf 3539313) (lf 7453232284685629177876) (lf 9731956871)) (node (lf 101717107957927) (lf 1080976068271767576) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158293) (lf 8043699260418551283784) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 1004421476776607804) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338296188937) (lf 12483584058) (lf 7231952429390097743908) (lf 31338296188937)) (node (lf 1135012671898730652) (lf 8855364982673246896156) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12765696388745191374874) (lf 105014366601224) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245757) (lf 738667307118723080) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826977) (lf 702640712344371216) (lf 7969840210036866383914) (lf 1826977)) (node (lf 8486430125394151096454) (lf 136351119769646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 882806686598234120) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3359007) (lf 107759119400968) (lf 548871)) (node (lf 270353) (lf 105562780467216) (lf 846774593460338738) (lf 270353)) (node (lf 7047028745) (lf 138550679928886) (lf 7047028745) (lf 7047028745)) (node (lf 15369543845) (lf 1099000914557960212) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3195211) (lf 7453313345080875483148) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 112155286667288) (lf 8117477227315245695044) (lf 11142328850567594852390)) (node (lf 1071978770998051014) (lf 9298077847537477845046) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211049) (lf 105014769811498) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570207763) (lf 3383707) (lf 7748479269057321205780) (lf 5570207763)) (node (lf 1405189058732695576) (lf 864776894657429532) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 135804250415315) (lf 9298239987019668127816) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 1099000917779185732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 7748542328248197529636) (lf 15944730714125)) (node (lf 12953559201) (lf 16912449580) (lf 12953559201) (lf 12953559201)) (node (lf 68725718605909) (lf 122610042732552) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 891794094777597960) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3244331) (lf 1098993765584617480) (lf 872488965)) (node (lf 1315075282931302404) (lf 7600923328666862616592) (lf 7969840217733447778360) (lf 1315075282931302404)) (node (lf 99739700883462732043010058) (lf 112163608428616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040712) (lf 1004413778584485924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3424599) (lf 9002893890470824935436) (lf 42334217805837)) (node (lf 1581201) (lf 688152) (lf 972888577166475338) (lf 1581201)) (node (lf 7583932433) (lf 981886979388637242) (lf 7583932433) (lf 7583932433)) (node (lf 16577880275) (lf 122607492726834) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 927831143100301328) (lf 7969939277134040809492) (lf 15944596496389)) (node (lf 102816351084699) (lf 10469670940) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 981897974504915022) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410180837560) (lf 1004421477716131914) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121508719730843) (lf 113255335444515) (lf 6936777503711955402790) (lf 121508719730843)) (node (lf 97926681079912863791333380) (lf 918844280247222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139103053766813) (lf 1004400582834143244) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 990882084149297160) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 882795696851353733) (lf 3359031) (lf 6125057699778824273932) (lf 882795696851353733)) (node (lf 15503646887) (lf 8043699229632225706000) (lf 8117477220718175928376) (lf 15503646887)) (node (lf 1679437) (lf 119860592590926) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 860290894061338662) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095354028164) (lf 3195235) (lf 9003001976861882023948) (lf 918820095354028164)) (node (lf 837769598262853778) (lf 963875879145439256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1089988771729391762) (lf 9150512907644345892928) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 105015709335608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659591) (lf 100066497314860) (lf 6789167521225479897124) (lf 5838659591)) (node (lf 68723839311917) (lf 7527172387765978988572) (lf 68723839311917) (lf 68723839311917)) (node (lf 136354006221000) (lf 9298239996915272777818) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846119099) (lf 1004423677678944344) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 927820693310210064) (lf 6936777505910978658346) (lf 270363)) (node (lf 98531217821732469624815622) (lf 117653516222508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 105012756545548) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 990885382684229640) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 7969741114352389636108) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 9298140877041540218896) (lf 8117477222917199183932) (lf 90068884532266470469812234)) (node (lf 13758980237) (lf 7084387493895012302902) (lf 13758980237) (lf 13758980237)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3309941) (lf 6936741465019331723284) (lf 13892706439)) (node (lf 135801968418983) (lf 963883575726948376) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610181) (lf 927851480038883400) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 122608163815484) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 13691543628) (lf 8117396144929766834212) (lf 1269787)) (node (lf 532543) (lf 8855419025868775440412) (lf 532543) (lf 532543)) (node (lf 121510733439131) (lf 105014769303560) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050869) (lf 846753699786227720) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826971) (lf 9150287701274697891856) (lf 8117450191423830261802) (lf 1826971)) (node (lf 4899528773) (lf 900815588623450158) (lf 4899528773) (lf 4899528773)) (node (lf 1925283) (lf 1004406080929234964) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 972878680487821320) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 972886377069330440) (lf 1106053)) (node (lf 12953329809) (lf 9664364560) (lf 9002893911361545863218) (lf 12953329809)) (node (lf 118760746303684) (lf 12482936890) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274567) (lf 1004396186398179364) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3342667) (lf 828739304229896204) (lf 11476787339)) (node (lf 11745452175) (lf 131948911886360) (lf 945863680867319876) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 1116992771199762486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 860290894866645042) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 3539327) (lf 9002857866071852417044) (lf 10134659219)) (node (lf 16711688377) (lf 85767544471580) (lf 16711688377) (lf 16711688377)) (node (lf 135804250415255) (lf 8855365009061525962828) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554777) (lf 1004418178912763974) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537319477261) (lf 105564055699520) (lf 8117513238520078680100) (lf 33537319477261)) (node (lf 9445602264933595545760) (lf 1116992771199516716) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725718605853) (lf 12818645000) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 990873288056143880) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 120953259130888) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 9298023783451228373008) (lf 7305793459875714990136) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 119860189937736) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1004421475165995044) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3391835) (lf 7969903243938975268876) (lf 81000834017453136196747268)) (node (lf 131954281660560) (lf 16643981336) (lf 972892975212986450) (lf 131954281660560)) (node (lf 925713) (lf 7896107289032050409536) (lf 925713) (lf 925713)) (node (lf 16309182643) (lf 882810542673657912) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046450943836164) (lf 13086588952) (lf 8117540251321749930004) (lf 10182981046450943836164)) (node (lf 9224227824150620029098) (lf 136349911810076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882073) (lf 9298140911126400680014) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255332411) (lf 122609103339594) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506840682637) (lf 119857706909780) (lf 7969822193439333613606) (lf 121506840682637)) (node (lf 112713432342661) (lf 1080973869248479276) (lf 112713432342661) (lf 112713432342661)) (node (lf 138553297944732) (lf 882810539720867852) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056889) (lf 846767993437601800) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 7305649320498383061004) (lf 2617319431)) (node (lf 12416508069) (lf 7896134284241535614992) (lf 9002956965054864048184) (lf 12416508069)) (node (lf 51132458688581) (lf 14362001492) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175161549) (lf 1004411579695415334) (lf 16175161549) (lf 16175161549))) (node (node (lf 3154255887) (lf 3178857) (lf 7231862348601457147924) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 109956800512024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 1080969471202066496) (lf 48933972369477) (lf 48933972369477)) (node (lf 136355885498596) (lf 882810542942093372) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12282159239) (lf 112161125400620) (lf 7969759141945038684196) (lf 12282159239)) (node (lf 11658900736126696767532) (lf 8855337961075482624028) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 51133398278219) (lf 122609103093823) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 1099000919121363032) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 221199) (lf 1080943082922508304) (lf 7969822195638356869162) (lf 221199)) (node (lf 127008023060679) (lf 138546787287084) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 1099000914021089292) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 882803388063301640) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205143286557491204) (lf 3178821) (lf 6936741460621285212172) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 85764859985944) (lf 8117513251714218213436) (lf 1053937981793255562)) (node (lf 14832738445) (lf 7527136373262611120182) (lf 14832738445) (lf 14832738445)) (node (lf 7449927727) (lf 860290894329774122) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3424633) (lf 6936804515414115024916) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 1135020364117164056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 9150512912042392404040) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 1004411581708681284) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 16107462768) (lf 7969840206738331500580) (lf 6107389979)) (node (lf 1581247) (lf 11677319212) (lf 1581247) (lf 1581247)) (node (lf 120410684874907) (lf 105015708942344) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224522429) (lf 945832893064773640) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564815) (lf 837748699420786704) (lf 9002902914162754109482) (lf 1564815)) (node (lf 7047028807) (lf 981880382318870574) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1004411578487455764) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 882808885621522440) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 945866977925742600) (lf 1138823)) (node (lf 319523) (lf 138548129792016) (lf 8117540267814424346674) (lf 319523)) (node (lf 14497161412) (lf 112163071557696) (lf 14497161412) (lf 14497161412)) (node (lf 16040911015) (lf 1004403882979688484) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3162451) (lf 8117414146134136815628) (lf 13624500363)) (node (lf 16040452239) (lf 95663149137944) (lf 9002983993249698086980) (lf 16040452239)) (node (lf 647241) (lf 864793388674187322) (lf 647241) (lf 647241)) (node (lf 7986896947) (lf 1004411580500721714) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013723795) (lf 113260637044803) (lf 882786897804951572) (lf 12013723795)) (node (lf 32439015923739) (lf 1116978477548273692) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 1080976068271833164) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 1004423676470984774) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 918844286085726280) (lf 9002983975657512042532) (lf 51131384569877)) (node (lf 680003) (lf 1080966172666970156) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 860268902083624972) (lf 8389369933) (lf 8389369933)) (node (lf 2023663) (lf 801730896981164040) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 6789068428839538032652) (lf 4630683653)) (node (lf 56628540203047) (lf 7896107262643771342864) (lf 8117450199120411656248) (lf 56628540203047)) (node (lf 129207314800843) (lf 113263388508236) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 122606553202724) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720901) (lf 3318163) (lf 7969939272735994298380) (lf 86321394720901)) (node (lf 63225878437907) (lf 918834384642424856) (lf 1098993765584797778) (lf 63225878437907)) (node (lf 63228026216531) (lf 7600977398250670227520) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 909832140437930040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10000416900) (lf 837759151358033948) (lf 9003001981259928535060) (lf 10000416900)) (node (lf 1548349) (lf 837755298235498524) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1080981565829988436) (lf 8120901705) (lf 8120901705)) (node (lf 16980599027) (lf 1004421478253002834) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730837) (lf 79167790186512) (lf 8117414160427787976742) (lf 121508719730837)) (node (lf 1026930679425286276) (lf 112155823800364) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827035) (lf 909832137485139980) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 801734195516096520) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4764917767) (lf 3473723) (lf 8117306059743079727116) (lf 4764917767)) (node (lf 1400875) (lf 9298086833846011674640) (lf 990893080071340088) (lf 1400875)) (node (lf 5167947789) (lf 16912449620) (lf 5167947789) (lf 5167947789)) (node (lf 16980517069) (lf 1004418176765280294) (lf 16980517069) (lf 16980517069))) (node (node (lf 3154239495) (lf 3309929) (lf 9002749779680795328532) (lf 3154239495)) (node (lf 30239992635415) (lf 927853678659469336) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 9298239982621621616704) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147495) (lf 909832140706365500) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759301641) (lf 131952334995500) (lf 6936777502612443775012) (lf 31337759301641)) (node (lf 139100906021021) (lf 8855355975473992138780) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398212635) (lf 122604941836296) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 1099000919389798492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 85771570872336) (lf 7231970447087142141994) (lf 1319067)) (node (lf 118211393151111) (lf 109962840309806) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925349) (lf 1004393986301149204) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 990889780730806280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812045835) (lf 3342661) (lf 8117333081340843999244) (lf 1812045835)) (node (lf 24741897609229) (lf 918820090991050776) (lf 972880880585080892) (lf 24741897609229)) (node (lf 7449731143) (lf 7527172402059630149686) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 891817740988891178) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 3187075) (lf 7748461254658811691028) (lf 2214731789)) (node (lf 1515577) (lf 136347495596056) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1080973869248577608) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 1004418178778546244) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698127515) (lf 837769590745808950) (lf 7453367401470543560740) (lf 14698127515)) (node (lf 1581121) (lf 13422362668) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675162) (lf 107764957872136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980353213) (lf 1098955282677071880) (lf 16980353213) (lf 16980353213))) (node (node (lf 2214830105) (lf 927820693310373904) (lf 972870984980430890) (lf 2214830105)) (node (lf 5973286981) (lf 8043744282121173909550) (lf 5973286981) (lf 5973286981)) (node (lf 7852564549) (lf 1004418175557320724) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 972880879511109640) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 945863679390810120) (lf 548869)) (node (lf 4362346521) (lf 7379481334988652527632) (lf 6936804531906789441586) (lf 4362346521)) (node (lf 57729259970569) (lf 12214501430) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876133) (lf 105013293416468) (lf 1876133) (lf 1876133))) (node (node (lf 2885902347) (lf 3293511) (lf 6936804511016068513804) (lf 2885902347)) (node (lf 1433647) (lf 100059182366744) (lf 7969885260326791331908) (lf 1433647)) (node (lf 113813078204559) (lf 918834385179476022) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 972882534281707562) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3506557) (lf 7231970434992514236436) (lf 1204243)) (node (lf 1405158271937331224) (lf 10469343260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12618104419557713788950) (lf 9298122893429356281928) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 107764958167108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 8117459195324550135844) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 14630469676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6241869901) (lf 122609103093768) (lf 6241869901) (lf 6241869901)) (node (lf 1007727) (lf 828743699054886920) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3260711) (lf 972892974139195400) (lf 1335443)) (node (lf 1400995) (lf 9297978747454954586128) (lf 7305757431078695960632) (lf 1400995)) (node (lf 50033081278475) (lf 131954281152576) (lf 50033081278475) (lf 50033081278475)) (node (lf 66527500755017) (lf 891817740586237988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42333143965709) (lf 3342675) (lf 7969876222341210996748) (lf 42333143965709)) (node (lf 1433745) (lf 13422362648) (lf 1098987168515031110) (lf 1433745)) (node (lf 5167980561) (lf 7600959380553625829434) (lf 5167980561) (lf 5167980561)) (node (lf 16846332147) (lf 990896933328093234) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 8117477200926966628372) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 109961632350236) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798001593970114710) (lf 9298140910026889052236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 945866985240674378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186389) (lf 927853684363739212) (lf 6936741474914936373286) (lf 103914386186389)) (node (lf 1613893) (lf 105558753935404) (lf 1613893) (lf 1613893)) (node (lf 68725718491165) (lf 1004393985764278284) (lf 68725718491165) (lf 68725718491165)) (node (lf 1827007) (lf 909817289648668680) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 8117234002149041668108) (lf 11074183301)) (node (lf 11745419399) (lf 7600977371862391160848) (lf 8117459206319666413624) (lf 11745419399)) (node (lf 8634004080183119200394) (lf 136353133035596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925291) (lf 1004400584578973734) (lf 1925291) (lf 1925291))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 972854492306014220) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 918839882200645656) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 9298077853035035983936) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798484) (lf 1004421476508172344) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838675991) (lf 1080953531236483100) (lf 7453232293481722200100) (lf 5838675991)) (node (lf 68723570860077) (lf 864776895999770652) (lf 68723570860077) (lf 68723570860077)) (node (lf 136354006221000) (lf 1117024657037197396) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 1098993770618060882) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939724) (lf 864770297587499024) (lf 7969903258232626429990) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 1135019264605519916) (lf 56630687883271) (lf 56630687883271)) (node (lf 761889) (lf 1004421473555382284) (lf 761889) (lf 761889)) (node (lf 17249018049) (lf 909820588183601160) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 6936723446222775697420) (lf 13355901063)) (node (lf 58827831894059) (lf 1134986279256752144) (lf 882808888037507132) (lf 58827831894059)) (node (lf 112713566560397) (lf 138553095848026) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554573144268) (lf 105014501376038) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 11745239183) (lf 3178869) (lf 7748380189865518874644) (lf 11745239183)) (node (lf 101717107957911) (lf 1117004865827602456) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076869) (lf 8855355999663247949896) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 990896933999181884) (lf 16712130791) (lf 16712130791))) (node (node (lf 48932092846089) (lf 12886237248) (lf 7305739405685070168100) (lf 48932092846089)) (node (lf 138551150198940) (lf 981870486714220572) (lf 138551150198940) (lf 138551150198940)) (node (lf 12765696388745191309338) (lf 122606552645640) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599005) (lf 765688905285599240) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269911) (lf 7895909104260166680592) (lf 8117414162626811232298) (lf 1269911)) (node (lf 8486466154191170060422) (lf 864786791604420654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 828743699524943892) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 891813885987192840) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 1098986069003108360) (lf 155659)) (node (lf 532513) (lf 109960827043856) (lf 9002857882564526833714) (lf 532513)) (node (lf 57730333745161) (lf 105565599039546) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 860278799299035172) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3244363) (lf 7748461250260765179916) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 113254932512792) (lf 909834883848290372) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 927841584434233398) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969257) (lf 122606955855914) (lf 8657969257) (lf 8657969257))) (node (node (lf 3422773267) (lf 3408255) (lf 7969840197942238478356) (lf 3422773267)) (node (lf 12953526455) (lf 900805692213264412) (lf 12953526455) (lf 12953526455)) (node (lf 119311441748119) (lf 927853679062138956) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 909835989198389318) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237069845) (lf 900825489529700416) (lf 8117477209723059650596) (lf 51129237069845)) (node (lf 17248559293) (lf 837769590141796396) (lf 17248559293) (lf 17248559293)) (node (lf 51133398294557) (lf 120952453586952) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 909808493555515400) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 990910671452045320) (lf 1409359877)) (node (lf 1315106069726666786) (lf 864770298930003984) (lf 8117414170323392626744) (lf 1315106069726666786)) (node (lf 99740291179273090748661770) (lf 113263120072776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 945860936114782244) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 891789699013197836) (lf 80999653353768227677749252)) (node (lf 1974465) (lf 14362001432) (lf 9002983996548232970314) (lf 1974465)) (node (lf 925769) (lf 7527172407557188288576) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 981874338628845584) (lf 8117513229723985657876) (lf 46731190542357)) (node (lf 138001260109995) (lf 117658213859356) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973401673) (lf 1080977167783460942) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 990902981514461258) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 113260637093966) (lf 7231925408891845099558) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 927851479636181036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139103053652125) (lf 860288693293219852) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056893) (lf 90166933094408) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1105927) (lf 3424567) (lf 6789140486433576091660) (lf 1105927)) (node (lf 127005875298439) (lf 8855355968876922372112) (lf 9002920936257845018680) (lf 127005875298439)) (node (lf 5167996997) (lf 131955220676686) (lf 5167996997) (lf 5167996997)) (node (lf 16846250155) (lf 1004406082137194534) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379332) (lf 3228003) (lf 1098955282677825548) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 1080969471201902616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1089990970752647314) (lf 9298086860234290741312) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 122607895380024) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 100060054863916) (lf 6936741473815424745508) (lf 5838921751)) (node (lf 68723839311901) (lf 7600959364060951412764) (lf 68723839311901) (lf 68723839311901)) (node (lf 136354006221000) (lf 122605479125012) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 118760074444888) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 79170474541072) (lf 9002812842170206535722) (lf 270359)) (node (lf 118211393167559) (lf 119852807913516) (lf 118211393167559) (lf 118211393167559)) (node (lf 942181) (lf 122604942589964) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 93465468026888) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3506497) (lf 9002758782482003574796) (lf 9739988966106397196292)) (node (lf 129205167022219) (lf 9150666003643397701648) (lf 909830485801779260) (lf 129205167022219)) (node (lf 14832738501) (lf 9150422830154240180278) (lf 14832738501) (lf 14832738501)) (node (lf 7584210991) (lf 860285396771553322) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3342709) (lf 9002776801278559600660) (lf 13892968591)) (node (lf 135801968418967) (lf 981897974504865816) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972254741) (lf 7896134315027861192776) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 1098983325056270396) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 13825761358) (lf 828752498369429540) (lf 3959660571)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 138003542139083) (lf 122606955347976) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719037) (lf 882782497342062600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 882798992432857130) (lf 1237135)) (node (lf 57729259987013) (lf 918829987132964910) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 990893079265738760) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 990900775847247880) (lf 1138821)) (node (lf 105563922071696) (lf 119856431841296) (lf 9002902918560800620594) (lf 105563922071696)) (node (lf 13490503876) (lf 136351925076026) (lf 13490503876) (lf 13490503876)) (node (lf 7047274535) (lf 860285396368900132) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3490127) (lf 9002839847275296391180) (lf 13624270987)) (node (lf 16040452267) (lf 136347495268376) (lf 9002956971651933814852) (lf 16040452267)) (node (lf 647245) (lf 9150666024534118629430) (lf 647245) (lf 647245)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 89620667195420) (lf 7748515297854340235284) (lf 10403094675)) (node (lf 136352328261814) (lf 963856087935975452) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116164807) (lf 9150512914241415659596) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 972886383981690950) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129505521677) (lf 981890282822516800) (lf 9002956954059747770404) (lf 51129505521677)) (node (lf 565315) (lf 900822184887795756) (lf 565315) (lf 565315)) (node (lf 6241820749) (lf 14966128648) (lf 6241820749) (lf 6241820749)) (node (lf 2056431) (lf 81370839941128) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 1098999263142838280) (lf 2483134469)) (node (lf 125355399856260) (lf 7527172381168909221904) (lf 7453367412465659838520) (lf 125355399856260)) (node (lf 129206509478091) (lf 131954818023496) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 990896932388569124) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321394720907) (lf 3440987) (lf 8117477196528920117260) (lf 86321394720907)) (node (lf 1466419) (lf 16912449560) (lf 9002984000946279481426) (lf 1466419)) (node (lf 12396716463577138528272) (lf 8855337980866691924032) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9224480056519836713138) (lf 1004410481391730744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 1335320) (lf 972858890352525332) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 138548935098396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 9150666037728258162766) (lf 5973385289) (lf 5973385289)) (node (lf 8255266907) (lf 1098989372571549770) (lf 8255266907) (lf 8255266907))) (node (node (lf 121508719763613) (lf 131952334995540) (lf 7231970444888118886438) (lf 121508719763613)) (node (lf 125907840311429) (lf 1117002666804314156) (lf 125907840311429) (lf 125907840311429)) (node (lf 1135028616763637916) (lf 1004410478438940684) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034753) (lf 945847186716147720) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 7453223273088327909388) (lf 4764803079)) (node (lf 1515687) (lf 8043708236831480463376) (lf 8117540271112959230008) (lf 1515687)) (node (lf 42336231399437) (lf 14630469716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980467917) (lf 909832139229970470) (lf 16980467917) (lf 16980467917))) (node (node (lf 5301739535) (lf 3211625) (lf 7453223277486374420500) (lf 5301739535)) (node (lf 1499191) (lf 963880277192015896) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908754148) (lf 1004410481660166204) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642887) (lf 10939433004) (lf 8117333094534983532580) (lf 14429642887)) (node (lf 11658900734477227884572) (lf 9298059818845317169180) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 67626206978131) (lf 122609640030271) (lf 67626206978131) (lf 67626206978131)) (node (lf 70926889558077) (lf 120959097700444) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 188431) (lf 1116971880478343184) (lf 8117396148228301717546) (lf 188431)) (node (lf 118210990497927) (lf 1117010363385823276) (lf 118210990497927) (lf 118210990497927)) (node (lf 876579) (lf 860277698713649172) (lf 876579) (lf 876579)) (node (lf 3260675) (lf 891810587452260360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205143287027277830) (lf 3195205) (lf 7231889365801174908940) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 10469212184) (lf 945859282820808764) (lf 1053944578863022218)) (node (lf 990904631520952460) (lf 7600923349557583544374) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 1004406082405629994) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 3449251) (lf 7231952420594004721684) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 117653516222488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 9298086864632337252424) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 909834889686761540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 16644333688) (lf 8117414159328276348964) (lf 10537361555)) (node (lf 1564859) (lf 12214255660) (lf 1564859) (lf 1564859)) (node (lf 138003407855771) (lf 122607894986760) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549853) (lf 972854491231649800) (lf 16980549853) (lf 16980549853))) (node (node (lf 1826959) (lf 864770297587662864) (lf 8117477213021594533930) (lf 1826959)) (node (lf 4899528713) (lf 1080959575597416494) (lf 4899528713) (lf 4899528713)) (node (lf 7852597349) (lf 909832138022010900) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 891816085010481160) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 972888576092618760) (lf 1204359)) (node (lf 352291) (lf 7084369458605781860368) (lf 9002983983354093436978) (lf 352291)) (node (lf 1663051) (lf 113262583201856) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 860290893927120932) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 846753702739410956) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1116988373152940056) (lf 9003002007648207601732) (lf 131403384971431)) (node (lf 925775) (lf 8855301948771138011194) (lf 925775) (lf 925775)) (node (lf 8255332435) (lf 909832140035276850) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 119857706909763) (lf 9002893894868871446548) (lf 14161207443)) (node (lf 67623924949035) (lf 1134992876326191132) (lf 67623924949035) (lf 67623924949035)) (node (lf 9076798002144061571270) (lf 1117004865827668044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 108864469794886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51131384569869) (lf 109962102210632) (lf 990882084955062308) (lf 51131384569869)) (node (lf 1614019) (lf 1116994970222805036) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 1004384090159480844) (lf 6241755165) (lf 6241755165)) (node (lf 2023647) (lf 828752495148040200) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 6936642381429482881036) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 8043681215233716191248) (lf 882806689014251576) (lf 10847144912193109418018)) (node (lf 120410416439435) (lf 13690896460) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 1098983323445657636) (lf 7181262891) (lf 7181262891))) (node (node (lf 112709673787525) (lf 3375457) (lf 8117513225325939146764) (lf 112709673787525)) (node (lf 11289668611578869858322) (lf 927841584031383576) (lf 990910672257384536) (lf 11289668611578869858322)) (node (lf 50033618214931) (lf 918839882737614912) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676557187077582389332) (lf 1004413779926663224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 85771907383428) (lf 864780749122306076) (lf 1098959680724336660) (lf 85771907383428)) (node (lf 35738222026797) (lf 8855274910680699322396) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973286937) (lf 1117010363385823316) (lf 5973286937) (lf 5973286937)) (node (lf 16980599019) (lf 990907379560972370) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730829) (lf 783705503086870544) (lf 846767996390572070) (lf 121508719730829)) (node (lf 1026932878448541828) (lf 963882476215304236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 828755793682972680) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 738667311682322444) (lf 4765048839)) (node (lf 32438747504683) (lf 963849490866536464) (lf 9003002001051137835064) (lf 32438747504683)) (node (lf 6241755149) (lf 136353804124246) (lf 6241755149) (lf 6241755149)) (node (lf 16980418765) (lf 972882534013272102) (lf 16980418765) (lf 16980418765))) (node (node (lf 5301723143) (lf 3342697) (lf 6789149498030877360148) (lf 5301723143)) (node (lf 65424633258023) (lf 112155823800344) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995624981) (lf 7600977402648716738632) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 945860937725395004) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 136350381572140) (lf 801730900605157412) (lf 31337759285257)) (node (lf 139101174472861) (lf 9298077833243826683932) (lf 139101174472861) (lf 139101174472861)) (node (lf 67626072694859) (lf 81368088477704) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227422780) (lf 134153237332072) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319063) (lf 6862891436130552741904) (lf 7305757423382114566186) (lf 1319063)) (node (lf 127007486173319) (lf 112161863598126) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 97863514603528) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 765688909446594572) (lf 2885787659)) (node (lf 33538124898317) (lf 927827290380009496) (lf 9002983988851651575868) (lf 33538124898317)) (node (lf 5302181903) (lf 7600959378354602573878) (lf 5302181903) (lf 5302181903)) (node (lf 16040943823) (lf 1004411579963850794) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 3219847) (lf 7969822183543728963604) (lf 2214731785)) (node (lf 35737953558553) (lf 1080981565829988376) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 1117002666804412488) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 972885284470063172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 7748515306650433257508) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 13690830892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9224371956933029609626) (lf 122608700391432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 738671705165299720) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830097) (lf 79170474704912) (lf 9002983978956046925866) (lf 2214830097)) (node (lf 7047028805) (lf 102266795671606) (lf 7047028805) (lf 7047028805)) (node (lf 7852564517) (lf 972882532805312532) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 990895278289027080) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p39522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139427090e2a7670d2c9d8c59b19414d7e2729292a52b13e42729294839f1ed49d784bb116622d44868905117e22ac9af81cf0a0d32861078ca0a75f05d439d93ad897615929d5c7430669151e2df8546a75319ec33c85f291eb23dc47a53a78406166c2e453a5a74a4e9c0ce819f1ec54e9e7ca81991ef14e967c48f6d03363ffa9d1c29304e54e8688f929d09b24a5a5cfd13d253e138c95d4b4b872e00f40999369075d133635a84cc96832e7c5a58b41067e2c728e4c5bf0de20f5429251c5a1d2472427191c4899b04942664ca18f7a172499b8384973f32845d58341173d4c4e020931288e30114238433786ee0cda1dfc463077d4e7e02583bea73b046c267539b8b7e152a9ccc5bd0b7e13229cbc6210c3a1ea2161c221058532861a2834b19414e561d2811b09994e4e3a18336a7231f0c1ca538f874a13329c6c61500ae18bc9c5c075271323743f4c8bd0fd14e1e108835d0b5e4e0a19cc37706714e161bb874306714e0e0bd81c6a703194404e8276846f088c3058236a6ff17e43174269843e01fc13446818d0a1a042f943ab872e0eaa9bec21f00fe09b29bdca37169a02945d65287a6f64a6c1fd9286a6f7101c1f892a2a6f3101c2fc83ae9817117c22e845325192a86550937918020c14605537985fe0c0c6144aa1956a2a841808aa4a6ef0ddc35386ab06694dd610f808b04d94dbe111936e90f722f443d53738c161b429b8c10d0076139498e931702651fee45e87faa6df010c11b536d8c061de4368536b8ef61b4a9b4c87d0ffb21943fe5367a05240dc270900aa6cb4d9427b84df20594d9681484e5206d4d8e2ee85df0e9d4d863cb8799079e12329afc5390b914d763d88382a6b71cfc3df87a8a6b30e842e085bf07d1210e47e8842a6af03a40825355824a1342170c37105c14d4e01983ad00e24d463f18876a69f14ac2998adea66b0db499a534d80660eb29a5c3a100c603bc1f442cb80524ba416582f6a693024c22253478b7e19ac014817703f14d1625a849f148d4d0e4338837921a20da9a0c1e303ea041299fc8c1100f2414403473f8e7e1cf42f940cf8c921a22065c0cb002e033a99ec093088d12462e080ef09214cee0498448a6731914332533790de231646388c4a66b083c1c3532d86ee1d2c33c87a8a65316f41bb874d0f51496e35a812505a1072e35285f30dce1b520e4c1c903ba072a928c4f9021604d2119c5fb0465482696a90ff80e621fe40c87e391fe1f8a2f0d2590c0e096c30285e08fbb062c2a987510b7117867f6860722d6086c92885f50bc208ca3e7c1b9026d17867f6923b080e180c92885e124960e6c92d85f5103e1f7443d83ad075e115c22a84f90f9e424492b90ff00d201040dd920902711f3e7f6860722d649442fa93270f9e21fa993c21b102e08ca43fcfed248a015c91d840724a21784925839b10fe11ec97c472d8e861ea2394c72d0f1a1ca2928c03300624cd491d45e18bc20e5c92845e18bc24946302923a8bc349447f6860324b6101c2f0887b0fba207c30385f522d64c9610d82328bc317d42f085dd075a0ebc22684f309c24cb422452519fda180c92d85f50046024c848802d0c0a48ec1cb840726524c941d7932724a2495a994cfed01264244016809d23aa4ca42fa887b0fba207c30392d522d54cbe07d80b2a64f118422a932ea4a317842ef84e1264d4826083881f0fba21ec40b87cf113a0e5c301925b0bea046408d920924a21a6c27084c3075e13ec99b4235843609ec11a53378bc2176c1f583ef07ce491299ac60d22d54cce43d87dd2663207c96a532fa496024c848532da4ae15a492847d98fb223ac363532b8dea056417b532984fa181c8b55327a4a215a4267488b911623f443a42318072087c13e860104614c961cb932321fe008c00b83a9075a13cc01c9257212206ec09c53238bfa00f427c83b088e311c41df53218d661d34169531f89ca043409a531d8bfe08d298dc6f502b2148a98cc135262f20743fcc8e10ff14c560a386df02d61c4440188c711f105063a0857c8277050400c813aa62702440625311a5fa04da987c74b06694c36048829304e94bfe09b802325fa040c06252fd822e04540fc4823a5fe208a003c61525fa001a248c68709214c2e2e0868709294b7e11492dea61317042484887917a221a983c8fd11154c161cf83bea6071f3c43f530190fe4bfe47e88d4a5e70e7c979482b91fa20aa97ec8870c5e1f7446e52fb91022232451c7d91145001e003800125f318541e552f788de0efa46bc62f0fa71f4c46b48478fb2211a440c7d311014bd644788f111410ef61cf83bc904b23fc41252f38c120efa978c119027d224e3ee8892908b23f4411482d908a23c441652ef844608da976c6170c5d4bae08d813e8cd7054c0ab80288ccf19ac2ee8666a5d305540a88028a5cf1d040be857ca5cb16f421a849083b307640ea873306421d7c971c859121a24021c2c36d07091b6608c82d08da71b642ef86d2a5c314ec29c852b16014b7e08c86ab05a14b760ef81e7038d348e57385331a454b6e0f081e9038d4b6627984db24a94b5e1728316a5ab086c11852d3844a179c1648250a5a312d451b52cf89562902966c06100ca07e2965c041027d4b2626a84e7225d4b1e96392c9005a00c481d52c9a58e3dfc01b8f62a58f00bc01a803b1ec9) (ReplayFast.packedGroup 6 0x30a43de833d0b121d72a22d4330cfa0abc61487bd067a160c3aecca118b61d74295848d079e317aa21c38528831d7ca1fc8eb10d12f969f38b8b06ba305ca19833d286e3194154873b02ea2f94a1ec25f064150ee4689439915a1422a19d43318d150de3a0943582fa501aa19d3e7096a12a424f8a1b188e3144a18c211284b03049ab53e7a84a4f9c63482b1143650be255865d188d4f9e25a8a1b055a4f9aa16d3252857208443e54298706200c0b55427a5d20be2a12c36928470ab4a10c2af143612d4634541f8e9a1602a0ec5bb0afd506e371814f0a11031e02080c6a833061c2bf480f900e203aa0bc1750e760c829f7c83710b24fbc147475d883e10d463287310ac61d7426b8c5aa69b0f3c9a6541598ca1d34a0354138c0a0ee2a08c7b10709503e0be857ea81b188c1f3540b83d20412a04c1710b2a4fd63988566a7cf2cd49f38c29067a4fd46505407886a15faa02c53b1569500e21c809ea80310d424841d98e661d7c0ec8901106e0a3a9ffc43527fb061c3a6857ea7f70f3c24753f9879e124c9fbc79d0a494fd69b88ab4a7e708049f8c7bb07094fbe3c38320850b0a149f6c83310d94fae3de8384a67f4cfc0d153e9918a20fa9f3c59b18b54f9604980cca7a3125c2548c5118d203a433e82b3092630a41e793d119414f8e3a0857e91cb21c44724803900621ba9d6c1710e624eb29f0c67705214e8e2e4875f274323ac460538d91d61d7a9bcc0c103854d369a68c5ea6e314ec62d535d82fa31929a9c095013a4c229a6c52b18b54c760ed88d2a62b19f4249530d8bfa4f2a97fc3cf0a494be609286b505a5494600a801f027d24562fe93269227010497f42cb86f20b2a0e7c6df039d24461fd938c921f0e5c9a9490d80624822482c5352629240e9db93a091ff00cc9bc48fd844a4e8a1dfc3a3077d23de1b6935c91e3086c9b848e3872e4d32463c39925f122f601d931c846b17fc11a4233843608ca45cc03d24a121ce113930c857f088415f422d843608b21c3c36d070d0a3e1b9828e84db087c136426b843e09aa219c39b08650f261cc83c8879b0e641e642e386e20b8a121c21d048508fe10e823e84830874120429186e60a42217c39b085d0a361b9828c845f086c11742c584420b12160c22105810e0e1b6838287030db41c0437f86da0dfa1d6c39707590ea61cb83a887630e5c1d844c3873a130a1e5c399079513061ce84c0902321cc408487190e621c2430c87310c121564398854908321cc420483590e620d2402c8731009076e46381da9017231c4054897918e225a432c8c71171200e463880280272194009482190ca20823f9c8650fe51fae43287ea9097219442547db917a1f6a3f8c8bd0fe1229645e88a4907b238c41e483391c620ca456c8f7115923ae4828902916b241445a485b920a216a418c9051061233e48688ce8fbf24343ef48b3921a22ca454c90d115121664868858909b243442648e191c223aa431c8e110c5215e4708856913723c444d488f91e2223a3f7c8f10fdd226647f8898919723f446547cd91fa1f3244ec8fd11391e2648a87889217243c3c448d392261e22468c9110f11233e48587888bb3233c2ec48cd919a1762465c8cb0bb1205646985d8902723442ec41db9026076a408c81503b5203640881da8fbf20340ed40138fbe004a3edc7db00251f5e3eb80128fab1f5400947d18fa2004a3e6c7cd00254f7e024930486430dbc190442d873610b2218c39b086113161ce84c4a59313bc96453c5844e4f1297bc39f25ed4ef62de93bca773083c9dc53ab86ee4eaa0a0c5bd02814e461ba939088e30e7c238539f873e4e7a9c9c37727254e1e0609386a73b0e949ce53dd8f7a4cd29bac63f26e94d261d19348a6ab1ad49aa533b87464cea991c39726454c861149320a67b0e8c99e530f86ee4c3a973c5ad25cd0a8e1bd82a2892b170424a4271844e09c213ac22704e909ce113827287770e7c1dd45798b7a15e21dcc39f0771112e1d1844a888b0e8c22244438746110a36cc2290db1123e2e0848e891b170424644938b82124a17ac37905e90be61bc82f885f70de417d44c9874a132219dc37706750cd61bb833486670ddc1994251844a094213bc22704ed0b3611482cc85a308a416844d1874a1342265c3a509950f9e1d083e68a4f16fc29345258b7e1492291c5bf0a450bce1bc82f285ef0de417b42d584520b52167c229059d0b4e11482d284f3089c13c43e987420fa21f2c3a107c90f861d083e087c70e841f144478746111a224c3a30891133e1d284ce8a3f16fc28f45218b7e14821cac37507294f6e33e92e48b0316f42c0457d8b7a15f22bdc5bd0af515fe2de857ea7770e849dd5399874a4e629c0c22727014c6e2df931aa4b708a492d532b86f24caa979c04925e54f662378668a7af06f409d53d582d24f4e461880191ee2002407c80f03b54f462998c5ea79f166465053cd90a622be46388ae909f23dc42753cb8d8a4f261d793c790f623b28e2c10b1695439e87391c4a78b0a5404a8274a7871fec47653c18c421c9297bc60525ed4efe32986590be54ef60c28140a77701a431183e8875f0e5c1d753b98f7a17229a2c4a926894ede9db84d709e213b488b53b7a76e13942709118a76f44b427c9290a76b1d042d6877e899b0e9426650e7a76a439c27c91c2a76b)) (q (ReplayFast.packedGroup 6 0x7ac1ba95092a1f3934a86c1c10332542e5928b2306862cdaa84c37706ea0d8aa83c09104e1541609993170465540e37c8316aa03181423783b8a9ff0fec30a8057079953f601d94fb826653e698b9324a9ef0fbc30a937ea9eb0dec1ba82b4a9e7142c9ca54f1823604f2a77c22b04b553b61bc837529d7300c55382ff183553a655094e78f261e8439254db81f62702724c37706f20dd4167925b18b61aac72d8ddb1cd6139401d85ff264a207447094db0df20c5c5508e48a9cb4b54a71c6c529c3238440e54df8d361b12a6ec77906c5536e1bb8379059e1a5c35586c51cd55366354939ca96714d4a5954d798360d0c6084a41909a219a51cca41096a127c51c4a419482128467954d5898e149aa2cc6b328b1534e60e84ab14195346399875ea99f00ec11654cd83c24c22a65c7cd0fea04caa64c0c10422071aa63c0310bfe531603a94c390fe4c92a60c055006601d49a883aaa97f1b7c0a3820902d21ffc45494bd8a120f0420b54bb830e1d342be54b981c6039401454b78de60bea171c6e3029e0b8aa5ac35104be5112a59c1470dbe141a547c49f151d52c6257849d16c952be24f8b54a67f080c0b8858b267e17225c5c203171552b618181450dc20b8aa4fd49f15fa14dc56d54a7a94e3412a55c19d033e4112a53c53f294d52a60ac852682d708240b54d05a95234142a08ad6a95314c42998adaa94f14f42978b00a94b1b7c38641238a82348a08fc123023e07e2a51c59d0b3e161c5b754a18a7e14ec67f549f8a7a14e456a4c89828a051c644549d8f621cc42c89442a9370ddc0bd81f8a8eb03b433e9474a93305ec19c5497842203040728104a92b34c42508a64a927166429d8ca0a92309141515481829e1b8ca1cd43910d529be13a867f2901296e52d8a6f094234da52dc4b5093e296aa47c68701de124aa01c0eb2805523619f825f282d522e024813ca8c30c84a308384a8cb083c9f5c25f067e1cec0ba93eb28c70c84a30c85b10d150de0488832a7db25dc1d6486da7da0a0a419c64704e920be337833f04be0a0c4178833106e21b414781d127e150be1ae9464a84b083c9f554238b5250da3c1c25f067e0a0c4178833106e21b41478783070933d667a8a5b093a290a67ac4b1094233d2a0cc4970956129451c540582f64e4a9fac6ab0da930e661c818728320ce25c5c16f0e76162c1908b8b0345214e0a786e303b6214c1704c6598ca060416653d18c061b429b8c0550485319692d8c65059d4d76398875e98d70b4c99086b50af931a63ca86ef0dea4e542be4c658d6615f262fc15105e5316e08c82cc98a305642924c4790aa1e220ecc25f03b130e621d81850afd30a63c5878f182f15fc0f493089717202c42f480d9002203259ac04101892ad60b88564943702cc4bcc7f310f925de317875d8fa621da2b1c75d12f225dc59a856318be2ad461c8a1b04220acc6348c2918a217040748b8b069a0cfc6358c170f820ddca304c39988e30e46354c47a85e317a61ccc5f28c62ad659a856318be1d744bc897718b608446348c510b8203a433e849318ca31ac32e8c47094a30e41e983cf269a02dc05e802902ee071497e8ab50a964dc4771534d84224d5a632cc5b18ca311c2ce84a527a230e2632cc5b18d231440748c5f0cfa4c2420f8b350ac61d741598c29041e4fac4378865042203049ed81c726ba31940b693f498d32cd410885630eba125c62380c125b6041262dcc5f1436316ca178c6a98b7286c106942318524fac43788c5156a316c2cc853b2771317e63484b51436127c6288b35042212a4a128c468ac72cd42c19405188e523450d948f056630a49a6948b18d616b46328c5b094a125c10787bd18723144074867d2612124c20f83c1079e317c25d852b0b92230c45f88ad1166140c3c28562a69b523ca468a1b056630a4a028c470b06125c62880e90cfa124c2528ca1269a30e2a47d405188e12a4634548da80a12ac623546397160d34a315421808a4bdaa02cb350b5e31aca029421291a31a4a45c2b32915523659a80c10422127c9ab8c50a843501459a94212919516e1bb945aa91b16bc635948b98520d345c55405966a16bc63585ab18ca1cc462d85832809522693f910f09f2498aa02c7af280a2ad410493a2a90f4e842e45485869651baa41c80110d60e1a59acc5b166a508c614940527662e2aa40c65126114f469e88ab4a80f1d04a03547f87a6123aa3ec5dd0bd61b52a0cc27504e21944a0c547b8562199aa3cc60725dd51de45688c2a8eb0f4c2495473916a2302a38c8650acd51be1c281a3101621baa36d42b075d51ae35786f6a8c305ec9c1874303f20cdc0e280b7017a51843bf5347817a4d1aa19c16f286551a60bb8179005150ce1a49432a8cf1aa49ca546582f64e12a31c2af1851518697492dea8bf182436a545d8dda1ea2a2dc747066e516635787a8a8af19dc147545584264e0aa29c04725dd5146317944f8fa62062a26c69b1195512e3a58338a6bb1d742c1858926ba071aa24c7cd288f205c96a5411869e5042a22c16f28671ccc19054158c8e09ca9f3c60907791d76a1982b10eb92f963d894428ebb286ca1993e7067a083425884a1095630e46288c47055e30a49f5886f10ce21a4432885911d61d7463585af17c91d76a1982af27ce1d441b1817b288a5054a19867d055e) (q (ReplayFast.packedGroup 6 0x1c7c7a754678076057ca624c338d725534acb95772b3656141f895631c0e30cca8c8ecd2b1239347464c3383e21e8429284191e9e30cc27e94671e855626ace8e451dd5558e01f83970c060de41ba9591264a558c3bb881911fe1f4ca7b86f9062e1b5455086a91d92136c76055858d7255dc301954d06ee3c7c6f984071c9a39f476c82fd2a325624ac284192b313b66aa68eb92b3a391476c559d86ee0de41ba831b181e2ffc17f8aa2ab3755346ca8d810846565aaccc31b1821108e1f79569007e0e5c301821b0f3607ac1bc837b264a205c40f8819260621ec3e983ad29ee1be436986d50eee179c34b85eb0d520944465857d009e00741e5844908463612acbd54d2b2b3bccac9cf071afa18541bc837500620fec99288190fa618bc37c8aa1062e3ad2ac8c6150c060fec99288190fa618b4317868b0df2563e330958d8bd61b42ac5c6032a9a389c6b28057006638ec1f7861503e21e84a8c85251c6656243bb8e3709ce0ebc43a9303079a13f4a338e2eab130de41bd86d70bce0944ac3c015003e04f2ac2c03f2a9a1de43bb8eeb1db23ac477383ef2a323b8c27383af2ac635e2ac1c7790dad55deabd954d1d5e55dc7559585007e560c96a558586ee0dd47268e6f04f6537474a558387de180c40f881910f61f4c1d794f70df21b5436986a90eee3a8426d8ea6ab0320643e994f6aaff51b4992557d80ae057c03a557b86ee0de41bd82cf059a179c00f8250aaf30ddc1bc8f0b1cd63a5aabbc37706f23a6c7358f22aaeb3bcc1fd8d7caae70fbc2038d80aae301fc059556f8fa618b2ab6c8152ad7208496a5569aa9a18546c05567918e01ccab2c4a30c59558e018861507f6015c1bd837510fa21dc3f587d300e618b4079868b056955861bb837b2abf194404e8278aabb22bc4694f0f8c0a3c3aa67c0310465348ea27862c8247348c0918ae0877700541dd4f0f9e1e285ca678d952a9a36040fa87a509260ddc1bc837b273e4c146b28015002e00ac02282510466356c2f28817088e09e49838d851ada11ec040955b8c7e10ba573cae7198b33146455559806200bc6eb55518f9a4c9a691c4fb0a62348a787ca172a9a1e940fa837906f6124c7879305002a005c12885e5088d3c3e50b954d03ea1e94249955909f6533c3cd837703d60de41bd939f260a005400b8019005601240228251268217942f3827905aa4e3caa885811e1e557478980fb149212ec5265559aab2533c50b954d06ee1e940fa837906f60dd49cf93050772005400b801900560124022825109264d042f285e7088e09e416a95511e1e556c2a282571542557a662c2ff06063312aafc1f50f4a124c75c955d81f611ec523555b81f6292aaacd4cf0f42285caa681f10a4a3102a67d4cf142d549e2fb9526910b228c44254518bf6514411955578bfe4c92aaaca690a66275a4e3c8810fa1270e4e18301138d54160859504aa4f1a6ca9355538bfe3d7aa67d54d06ee1e940fa837906f6124c9cf9305002a005c00c802b0092011412885e50bce09e422382d52aa2114c787cdf71e1e3a046c28e2b1d3e0e6410f827d00fe015c085954f299d55466e68d9d1b7236ac6de8d5b1b4236a41cc82210216015c04582332a9f1f6c40f554d86f20decaa5c62300d20942aa4c03b02be5412aa3c5e5003a0942aa2c1b90efd550e322933aaa831814982553f90424c92a9ec7510b7554ee0409539903e1fc405a55378ad24ceaa9ac08b0c7e10c2a99c081016954c634b84c4aa5f1df4a96c1bf06c954ae0df837706ea54a63bd8364aa4f1c0c27886c4aa4b062c1b2552386ee0dec32392f7002e09e2a90c60908e1547e40e88e10d8154762399304aa371aa4367551586ee0de4a89c1250d6a0b52a87c6450cc1541e0229304a9df08b4733c81b0165000e001800504da20b41624c7b99b60c0c63d484190821e225d5c37706f6541a5cacbab05fe2e52726c37706f65052707c30105fe376e09993c30d8936960dc8360942f399c1bb83751c9a0d8c7268a171c1e538c6d28ddb06ee078c0f583752a1d39ae35582ce9c9b285c70794e31b4a376ca778e4d0332078c0f581c106ea39ac59254efa9c60ddc0f181eb06ea5452735ca171c1e538c1bb81e303d6393473581c116460cfc58354e38c0e4dba735c37706820d2c5bc4e67942e383c731c04728f1397e1a08c189caf0ddc1ba8360846f011c11b4e5180fe02d240dc7ef103539261bc8375062d39161bb837529b935a698483e89807538c9924a17a9de39247228e670bf6285c728803f0466207c40e881910f623843e995131806101c6b44c0386ee0de41ba83af075a300c60882bb1cae39ac27c84f31bb6398c09d8317037a1be472694d70d81395e72b8e5f2a330de41ba8e5b8e3e0c5a72bc4ef09aa139c2768ddb1cb6398c735811b0d524e742b48e5708ae3694a8bc1bb2595544e728837906ea544c18b53cd8eee1b4a171d3cd05c5544e1f583ad089a0ebc73386f90c5e18cc2e9868b2a261c7c73586c10ea2199aa89c7930f42397c39184d509ce180c72d8e632a231aa43bb86d6942f285c02480452a21285e6b486050f3607ac98292f708e611947318da5268215fc07d8a170b0a2852a88c37703c607ac1ba95112a263934a8ac77d03860d82a89cddb1b4a078c0f5833d03320a040e08b06aa23376c6d2837703c6) (ReplayFast.packedGroup 6 0x36d41f88617056e08741bb837906f60b3462d82cf2af2041c0118def0d2e17ac01d84e504f208cc73c8817113a232c262863f0aa63bdc50bc46d2a85108e2aa843087e3564c74d83f1007e00c4acd8d7c87e3285caa38e7d24123a6cac9827d08460fc4239959687e3564c65385fb084611341198817103e206498187e910f61f4c1f88d7d1de70ffc1d643f1ab26329c2fd8a172a9a54941f88ef29d37564c65385fb1d36559c01892d5102e207c40c93030fd21f4ca925567ab26329c2fd95672ad22224410822eaacf329c74d83f50c2a564c2fd8423089a4b5440f881910f61f4c1d6862d0d1635f4211837b06ea11cc9a082b49d3739f450b954d1d3554962069566a41355ec7374e9baaf63a6a740c0572b4939f6ab9842308e655cc211846f1d0256c4ac98ca70bf6113450b837706f60dd49a095471cfa0ad4345865d25aa207c40c87f10fa65674728952524115676ac98ca70bf6285caa68db92b3e56a2904d5711ca203ec6c8819f1af139f674095b12b26329c2fd8a172a9a36a473e8d6d07f6015c07d92089d0355ccac98423142e55343cd87a503ea07ac1bd83752a8e566cad3959704fa39f423784650afe3a2424993411d020ad407d847b0cba295c2c48a5cab2f285caa38ca708461134aa68db91b52567cace84651b7a11ec0459596ab4f569cab955a180e64e24316559b884656cc2398d5aaae75684ab9959b1ab656ce50b95472b2609f46b6559bab265684ab98a172a8e55d465385fb2b660fc2abacdb504fa39e2ab9d5a12b62564c65385fb0436285caa6836b2ae64b5440b881f10324c0c3f4887b0fa60fc47798db52b3655d41cc8615186656141e680730c5e08140a387cd01ea043c0898811116252caab9d5b12b26329c2fd92d52b62564c65385fb0846113450b954d103e21ecab98d7cab6f1c2c3175573aae60eb2ad0d5b12b42285cac98ca70bf6108c226954d2ae656cc1d655b588f610baad9c87d104256c4ac98233194d568650b95472b26329c211844d2a9a3bcc73c846d1dee08cc045863f08f6568440b55b1ab2600fc01b80311ab635f4ad3c473084555a650b8ca72b2600c4ab48037007e0004211954d2b623bcc6da846d2b4e3bdaad8ca17194e564c0189569006e0004211954d08e611946dc95a71b7956b620d83bcab4f0fd4ad2c47b07954fae0b18132994f285caa68f1f2b26108c3cd83770f4a07d40f5837b06ea365401895a52b4e11cc23a846d1e0e15fc24a8f330802105c1f8847b17d633c46588ca710fa083c41093eb25a9569eac9822b084611cca7655a59b2a3734ad285cd2b5956966e695b12b26365401884232b4a569c746863f1e66119478392d528560fc2ad8d593142e09f4aa38e8cab5b285caa68f1f00ae564c1158423089a172ca7684651e660fdc23d808125f60f2aad2cdcd2b26365401892d5142e553478f8423089a205c40f930710f60fc478384651e6611ec040842e87e3564c0188423089a0fc41d65593ab5a564cad28d65005a3682001c31b000556b6ad2959308463ae4ad655af911e2362accd599006600b46da55999afa00e46ad5593ab32564c21195a52b5b11cc71155ab9b5255846de55a98c2a18b2ad3d547142d566650b95992b4a551c70955a584a6285aaccca1704a65662ad1c7ed2b434c1c217559f9ab60fec6dc559d9ab6015c6dc559b9afa015c7795599ab26108c2268a172a9a38ec7138e231b42119403f8e2b07ea11ec31f842f111a220446380571ac9565e31f88c725f74bec2175595802a0ef2ac9ca172b26094c71d55938bf2108c2268a172a9a55cc1d688770fa621f43f588752606094c7138d652acf015c30a956687e3285caa6840707e23c7aaacc03b2ab23582ac8c6a9271d563e992958ba8560eb275cc03f1d7131ce6398303197156269a883aeab0b01fc0408e792ac23bdaac0c033075e4d440394423942e094c2114de9821637a2abbc03310fa21dc3f587d300ea0c0c9bf4b9186060c145c855638bca19a2aa3c37706f20dec139954704e13c3e3f48c3288473c3c21194eda9da17ec2fc8e22a9db3c1c3008e3a88473c3c2118a16a79b06f41b2533d8bca19828e2c40726fd3d3e34586649e47180cac74f1b8bb617943324f178eb21b1a789c64526793ae60198d649be717ac33444998c061ddc36744238846388c6f984992a9a389c71d83ef1d72562c38f8d651bae38cc20c8161154d3ae6211954d1c4e388c71d83ef1c36105ca76449986f20dd455084989be738ec1bc83751c7e3c5c2b1870509330c5c70d4423aa9a0de41bd842309323c7c7798f23072e00fc75c86f91b02101c992881f103221ec3e988ff26fe138427c860f1e2637cc128811b002a04f275cd54d06f20dd42b18705062e3ae224cd59309323c5c1bc837515420c5c7664f178f261e8412b87249c9313e48e244998932392437c8ed9807e56049924c3380ae01d224cc3ef0c2a00fc3c987a10e4a158c6198057264a205c40f8819260621ec3e983cb075a12643164c339b321c146ba4423aa9a5654619803b0d7255341cb957708463c7c7a79325103e21ec47f8e4d09de13d473e8f171e364f3476c4f4faa9a3602211c42307de0fc46ca44238d7255dc7a784231b293d3e08580572ac6519c7669585169613bc27a8f4f1eae4f3638f93ccab0b0de41ba8161062e)))) (q (q (ReplayFast.packedGroup 6 0x37ee3ef886684cb0fc41bb837906f6301c60a826517c1378e0858601007e13d427784f91b9237146e98de31b5e37de38f936a9bc70fc4404c2d9264a205c42288430586174c12180551ab5150e1bb83750a8620246f184f509f23a9c7738eae9013150c4048df71bf613d47034dfb8a8620246fb8e071eae13e4a958f5e9bef0fc430b8e571cfa380c6fb952b1c1537de300803f072e0fc410e869b09c24c946fd8817119618d431f94dd1bed39f627984e71c1637fca8c95669caf0de41ba84f509de13e472b81bf1eb63d2c72d95669bbf0804a37480997560ddc1ba8ddf09ea13e47448ee71d21150e300803f0a8639f45d58e8c8a87150c2d3cf471d55150e300803f1cfa3914aa8833d1ebe180401f83f1264a1a6c0858817103e207442187fb10f6238416182c5117204cc1d783b10d8e1b1416c82df063a07f42a185a70f56068c38888f5101155467a38e0684cb0994aa84f478c023d1aa16c601007e50b2adfc25f17055546300803f072e087411d9550a9f353e409a55bd8ef2550a551c113154556ee3009593807e4b52773c1bf2a512a8e35184c491f7020c15b88fb1daa2a8c6d94edd87e208741bb837906f6301c60a8be10576564a551cdeb007e180474a810b264a205c40f887b1af22eac73a839707e2087402a87cd01163b743228aa308020eba551c4e309ea3b7ca6e8ee691f7020c15b81e303d623ec6da8dab1b3a070401f86012b664b5440b881f10421fec55155a787e208741bb837b2b792a8e085839707e2569c16c8daf2b762a8c18d95bf1b512a8e1bb8c15025e2a8aadfc3f1043a0ddc1bd837505760d045ed95bd847a08ec40a87cd0c6a01ec13c55bb86f20dd459688b909de374c72d8dc4ab730ddc1ba8b7916f60d0458355b384f62ffe7268da891f7020c15b8bff11f609ecad948fb856e3a5c1bb8bab11f639e2ad9cbab1cf155e60b08074aa87180c23695378c8a19a2a96c81f10f60ec25ffcbff06ee0dd4750cc1518420cfc5c14bff97fe378c27c8eaf09c63a8435484f51d4e386e3bb8cad8c061b5a5ffcbff195a138c27c84f51c3554461a18b7a9c372eac7488e831d12385e3019510995b2eac6ef4bff86ee2f6613d88fb86362de247cc87111f5020e15b837906ea385c7118da111f2386c0418cad1bae2f6427c84ef1c7e396c7194bd99c3e388c1cb83f106ee0de41bd83751756384c18d8bd917fe08f4a768e3b1aca101c47f88770fa638be18b86f90c5d32b66d08041056e388c47c80831c3e386c70b83771756384c18d8cad0d361a8c71f8e2f2a32046c7198c15027e139c0dd8e36995b0ddc0418e1f056e385c7118da111f2386c5d58e1306360de471d8d65080e304475c94ed06ea1074a8c83171c7e1be49e5804119595376235953698e31edc38688fb10e20e1a3d3c7b7070d020e15b8e171c4623e470d80831c5e044c3518da118e20ddc3d3837517560d8c1b08e13037e4b9c71b952d2a8638ac7a1c55518ad020e6d095791b4231c40858f4311da391471f869b01053d0e1bb83750ff63d0ca6e8e3e9e870ddc1ba88b903160d82041c5fd007a0ddc1ba86c70ea20d940c581bf026a38dc3fc887908b60ec202cc21d010601640094c71ab7213542708e332a3238fa47ccda111f231c4ad9837706ea56ec6eb84f51e8556ee1bb837503720d92638d5b31c2e0fc416c837706f20dd470f8bab1c260c6c6368c71069a2e3aad9ce172b66387c1f882d906ee0de41ba8bff18020cfc5bb52eb80824baaad9d5b32b7338bc1bb83752b7254bc71b55b989ea55e66eb80412af156ce27084db1c7e1dec71b55b18bba5632ad3c37706f20dd45ff8c0106822c82abcc1b925d5545e08d9516995b13842798e2f1c6e06ec9754ca786362ae247cce1707e20b641bc8c06856f23e415b8ca7195a3682a96c44d08ea11b471b8e2b011618fc2aa84c525ea10c27a1d52d1c6d32b6a8a837706f20dec1ba82cd18b60b3c00c80230bd61aac13c8e131e860d8c7178e231bae138c1bb87a706f60dd41b081bf25ce38dc50b8e2b0aaa32b45fa825f179d3d0e71f8e2f1c46375c271803d0d2e078c0f58e1f1e8637cc23a8e37038a1d640ce8b369e871e6c3c987510efe1b1c23a88ed019a1fec0c5931e994f0ddc1bc82cd059e00642ef92ee96830ffc0af8b4a920b1c145a042b7856e17dc2fe8f06856f0adc2fc95b0856f0adcabc48f9845653b4482957b194e54547038f432b62138c086803f264a569c47c55b19cd63d7aad3c81f0ff604cc0af8d94ab4b006401180c8ab3f0074064559d8032566e01180cc98f30c0c1828c78ab2f015420095809cd70ddc1bc8e6a920b329c78348f9a64a1a64272810d073a0fc410e836b102e207c40e889d0ff6238426184c5263e04cc36286c70a6a1b7c0a387310b2a05c40fe87ab0e22241447c805510ca076c3e680850acd01be02a815f00dd564e11e8267119555ee1bc837718b555cea9f88ee9be7177c6f9556980aa01d2653c37706f2316c653554789c23a6e38286c4994f329ca8a837706f23a6c6fd954709c239ac705556787e2553611c825aaa8f00fc1cb8d6111fe21f4904c82104653d1e01f8e7d8466207c43d8e7c9d37329c01f8233103e21ec74d84f91cf93a6e01f82332a2a0ddc1bc8e9b1cd63d1a74dc81f10f6138c73ec3ff075d329ea8a8efb073a) (q (ReplayFast.packedGroup 6 0x23bc26186c51e9e04cc47887f5050209f4421890b1ffd3d3e37c84fb0a6a15348174d5f84361a6408687fd10962084ae088bd1ffe09f4485cfcd0c8e09dc18c8323058a3f72476c4e50d3204340cd8555263e2296262889d0fe921260868fa71f5a02040cd8555098a229c45087f3111e02c433ac4a1085917660248f9700923e6434c804b1efe17fc10d814d076a1134022802b002e00541ce846508de3e3c7ca80810aaa137433a88490862223c45085d90982183c30a84fb07ce3e32424c6990c6a18fc7c1827706320c8c7c28113058a2a8c45288488ceb3e249d288ec829b01240a686751f311b76261800b079919d602580491efe18141dc83eb005619d426b84dd1f263e542088f8d1f2e185436e8f8320663e2414085ff25aa20643e986471e9d1b7602484d71f2610447c68f970c2a1a640258f7f0bfe086c015839d04fa55b4024802b07d6012c7bf84d71f263e5c2088f8d0c2a13747ca8605002e18d431f8f8f088e11e4334877d1f1208d440b881926061f4c1e5805f1f0217fc317870504ae3e1a33ac699009601247bf860500560054ad98f8304fa569c33a8bbd00921814334877d08be3e5233ac07f04fa18d42f286430c8a3e3cadf8f950efa1b7433a8bd48dbb3e3c34c85ff0436154ca23839d260e22744658433098211e41e184fb07d23e3233ac33d0d3217fc10d8d5f073a2f3c2af92d5102e207441588cb11c209ac36286750f561b749c6890aab7f12e42c195beab4f012c0248f7f1f0609f42ff802b1f1208d440b881d1056238436387510cd218d4322937d1f1e0d24ad355b3809601247bf85ff0c0a00ac00b84b90c8e56cc7c784490aa6571445388212b923e24ae5c28125a957263239033297609daae2c6470d322a8c7c295c51f12571e1918276ab8b191c2ff95c4ab67191c34c804b00923dfc2ff8605005656cc7c495c585024b5440e88e10d8e1d4433455b3883e12e4ada8769206615e4ad98f94ab4f020402580491efe00ac22988eca0671df4ada48ed8bfe0a04a9c92d4829b1814025802b002e40cc272814d11da569c7d38453187d569e2728699021a19142248553098a229c3fe95c12b4e3e82ae0c199263d23b6025814d1ace1394302801709723eb40cd88ed2b82571422492e708be2d62ae2cfad09723e9c2aa84591a36570e3a08578ab833eb425c86430c8a3e9cadfc5792b67155422c8d1a91db3eb425c845f0cd2190c3228fa70af21f762aa8d1a829b139434c810d0c0a00ac10d85ff0fba053498f87f50ff21fec44e881d11da131445e86c704fa1d4433486470c8a3f342aa8fc6829b1f742ff821b09ca1a640868605077200ac1ce8199032606340cd8d8f2b6656d47e6827d00fe23c445e8817103a22743e688e1098613140a686c70d8a1cc43d585350ebe40bc483841103b6016c80b55b58c8e19a2ad9c5ff04361d4436388ef104222f40568c3e8fbb00ac3ee559b8c8e19923eec7dd2aad54be14988328fbb17fc2728699021a1f72819c60507720fac025802b09723ec481c85fb2b3613649b290330822406c30a952f2b56205c40c93070fa656cc7a7cf4f0c5956ce31a86470c8a3f44812807f08a656d2a97c27d2a5e191c7e8559ba072012c7d886050056005cacd55ab8bf64b52acdc5fb021a566c32386451fa2409413e84531779566eacd931920062ef422f90372b4f1df4334531983324c6496a559b850209f4a97866920063f4481b82770336117c1ae8b58aaa31914223552f850219a43be90028fbb205c40f881d113a1fec47084c5263e1f74363406d80da02baa95c55128de1f143d455298b6216eca54c17d0b0151be2a886e90a913d1e3db931c9e87185c02a82408b73062c2dc4f038c2a0fec02b83ca9d0318541fd8e80910b131444288c69dff185c9b84ee78c2a0fec3174edd89f61be42a64e898dea52a273ec41d07c137de01b80311edd36e608982c51bee4b525ffc0412b3604fa132cdab17fe36cc73e8dc90c0200fc1f88e892b563b746e086a904ca139c6e2951929e636bc6dc82d90c32017c9928243104a2062132c37706f2301c60a82b904c93b7626d811304c93a266e4879b03d6107c2bf94d91b82136c7a14e7d86ee0dd40de952897ff2ffc73e95191b8a139c26a8dc91c2e370273ed5b3007e180496a88171056210c5ff8e7d1b52558442283f10f361e4c0f587a11b5e0b6474482c30ba61a5c35182431b82017c9ce8db90afe53cc39584989d130fc400582430c2e373273ec3f106364dd46de8e7d05b236bca8c8dc509ce13546e48dc10d5215a49ce4e7d85820afc2ea800f04d92ffe01f86012b664b5440b83971dba2ffa6f1c601007e4c9247dc37706ea54ba404c0c10ccd150e04182b711f6150c74b8def0076042c4048de31cfa205ca7693249cfb0fc442288430586174c12180551af9395e2ff869b264a0b0c6fbc843102d378e6f18eff056e3a5c1f882d91d6a36d41bb83752a323c2c27b952f1e05378e6da8de306f62f82404cdb506f620245f08de3975639e41bb95bf182920266f7837706ea13c42758f0b1dce3c0a2a1c8fb01060adc1f8803f0c02150c6d58d9d0216378c4048dae9bc7378c27a84ef09f237246e28df71ba5378e15b8dab1bc636a40858601007e0e5c1bb837906f6301c60a8be105764c9440b88212b4d378e0858de304c9) (ReplayFast.packedGroup 6 0x35642df85bd1e8a0e949aa8ead2bf61a6c3fe85fd072e22e408586c70d8a07f40b8940b058a0b0c2ca85650692051445b88bb109e218440894ad00b2511206bcf610bfa0ec443c88e110fa1ff42df85bd01ae3d141d293551d5a1a6c3ef8f592bda382445c85a10d8d1ffe4e987910b7e1e7c2de8f510e4615042998d4a8fbf3d8443c88e110fa1ff42fe87df0ea216fc2de83a526aa3ab4af685b51c12062c45c47df9ec216fc2de83a526aa3ab434d86bf0df234ec2a5960481af3d842fe83b110f2238443a889d13a61a6426084c5021a035c3ff87df0d7e1be429a95ea8fff274c3c8879f05fa1c9429995ea8fbf274c0a382090a661ebc9ea85c881af3d842fe83b110ea227434c84c5021a38240888107001e274c260814710f2238443e87f31ab21e443cf85bd0b82346c6969605041214cc9cd86f90e4a1afc17e85a102d204ec09e87ff01861f7c6e780d701612bae27c84e115d63822b0cc2371c79585e3ec8878aac7176cab156159652162c62153c38b7a11d4a1096030b6216cc7848751031617f436393c31171584e2de877708ea16c2b08c47325e5583e16c8eacac1b03ec23d8a56ac1702840f281ed0b7a04a40cd81c30aaa137c5b3560988de578ab03c457076158162de87910f3e3d4439185311a8556ce2d995b30381580e2df85bd09f213947848f452c034bdc00c84caabff179c16855fd80964bbaac9c3b12856564aafdd5ed1c112c0e2de8b6b0b16351257cc5bd0b820274328844a95db1aac1694add88c62a0a53ec0fb13c9274e57681f703ca16f453e8f4515ba373c0828d9701f6274c25d89ce956303ec23d89cc94fb29f456e8dce94fb16f49cc85eb0b8216fc265802308963cd41cd85e7003e4d6479095ed1c1213347568221020e2ac453e87510b6a062c01a808102621fd43e680571b2d2b7656e847515612baeaf68f4495cb10146cb4add94fa1d4455885bd0b612a0e2de85c1088a110c00b85dd26092a0624b849f15c929fe56e84a915e1037e06d80df0f9929f65588a7d14fe57ec2d7813a94ff16f42e08a7f15de125c5714a7fab8a3cd453e8aed0b8257b453f84bb1e8929f62de85c11c122a04ae28f3514fa2c0c57a842115d129f67048a812b8a3cd455885bd0b821ddc3be8f6114fa508478484f915f229fe56f842115d529f67768e0903ca07b42de85c11b9e07040cc8a7d1506108453f4a81956211bc23a8f091b9e57ec2d7877d2b9a3bb40cc8a80abf72ac423a81f703ca170457a84a1020a2762a1fd43f0eb557e6305936eabef16fc2de95d8abeb0bec18b55f388c20ec2af8c119027957be9e186c6abd74e6c7a84ab19eb216f455885851559579e35586d6a8af0384a2b4aed8b7e170457695e709420ac44e855d58b7a0a0477687772ba9579e2df85c115da127c57f55e38c0a4f7aad3c03f2b4d34462df85c11a56128452f4a4b8b7e17046888a4b092e2952688c5bf0b8212842558d10ab9b13e42718f612bca3d12ae3c7ef0fc9569e12c8e3caadb14f4aaacf51081a36326d6cdcf0bf255b4aaa8dc71b5a578cad395c7075e21f43f58dcf0b7e17046ae95e7277657346dd55e79aba369c02a854100e9569eaaa8dc71b5a578cad38dceabc71354af68dc2aba7046c26855a7872e569c46e887b11fe35726d6cdcf2aaa367c01e956d0bf2371c27783af10ee1f4cad38d9f007a55b42fc8dc709de0ebc43e87fd1b8e367c6d68541026555566e7956d0bf255546cf803d2bce574a6d6c5bf0b7a041c086810b1b8636b435a84d0aaab373caf186032aaa00fca298da2aaab5554ab685f90b7e07940f685bd0276152c0e386f90eee569c2d888dd089a21ec1d655e3abda370c6e7956d0bf216fc6ea95eb09c20ebcaf18876abdb16fc2de95deabd700fc7318da2abd31c949cd55d3aba60ebaaf3c4f909c637546e195e58d524e62af1c7d32bba569aaf0c1c10b65577e08d84caa79716fc9e595dd8df2152aaedc71f0a9557661d29354abaf1df4aeac1bd0b695556aaa956d2b8e17e41d695d390ee1f4cad395d18df24e6aae7c389062d573643b87d310fa1fac43a93032a4957266dd93bb1b4d571e01f803d1b46398c6cf5555889a5714aaa95b31b9557162de85c12b83191422155b38b7a1df42d855a78bf216fc2e094f71b764eec6d386170c5e55b62038d5caaab11542308dbea963199c331864508ed1d863d78760a95f2daca23c58916cd510e3a68187067150363d887312885502e350873305894e96034940ca71b52c4a578b4ea6631f14395472d8f821cb298cc75d0c5940ce20185f92b6d3d3e08f938e9abf0774a0548ed8a825552452c31904ed212602f82408847020422c84228bb31754262414d897205342ec884908de4d92424c04b10923ec42ec810d029a00ac00b88a50b9e1a8c7f088bd2006357c47684652049357e13e8fd10c8e571a476c8490bb205346af819b11d9357e0408849005622942ea814d089a02d43f693070862155447648bd85024c62452c849117a40942ec810d029a00ac2379037033615544528134921717ac13b48ed88de40da45ec4650299229e3f8933090931764086814d076a1134025802b002e1a64272846508de212410d88a7033623b498f87f50ff2210c40e88bd050209f47fc8fc70c8e09dc18c8323058a3f62453c5ff09ca1a640868d5f114e))) (q (ReplayFast.packedGroup 6 0x3a147708dcf8ef256d2575c45901422baa6cbc4db2b7d352e22c95e501421e640f281ed0b7a3bf42aa95bf0b32166c6938d4b16b5356605084769a43191c3314d11abca02847948f311df2118426d847715d707940f685bd1a3616242c58d211a962d6223ec60900920ef41f595e508fa2f3c5758f4d1e8202247a680a103ee16fc0f2853b0a5604146c980fb13a10226040839b0b7e170468880891e39344605081f70b7e07942de85c1277639940828d93043a0154688802d01f601cc53087e1097e1f32575d5e515d6170c79e4d4b8ef2071a575c0a10aaa35042698aeb01f63632575c0a103ee0794082859b15d535062aa8cd383ee07942de85c11a5a12840828a60979f3cb42e2c5c31e6111f6050860900920ef4af281f70b7e07942e08411020a334c6aa8f291e62361c7888bcf01f615642ab858514a6297c2e285c708fa11fc27f85012639334e05081f703ca04143048049077a1044af285c119a63d04213cd93084e3c72669c0a103ee0794082860900920ef420895e50b822f3c2aa8d8b1e2a03ec23d858514a52f3e05081f703ca04140f685bd1a82352c5e78aeb19a6071c58c4bcf8b7a2f3a6a5c5bd0b362f3a6a0c0a103ee079408285bd1a8202942cd8a609a8302840fb81e5020a16f42e08d411a5a12845304d41814207dc0f2810503da16f42e08aeb19a6071c2508b6299a71de42de85c10b32128469a4aeb83ca07b42de89e9038e16643bc8a6c95cb579405081f703ca07b42de8e051bf2070c6fe855515ca358c08280fb13d12b966fc8e052bca37f42aa85bd033e37b42cd85a10ef235124e9c5fb136700dc96a48c98aaa2a8a45dc60f26b23c7245bc6ab078f0464169421f846e38b206fc4692b8901f6104821e80b716f423a87770b6d016603e8f51078e037c02c805b1e1211bc1df47ffab8e01ca1e1c5410b7e14cc69f43bfaa4207940f685bd25e6578203ec05900b63c2430495e51e8a07dc2df81e50b821524208807d1b2e3c84704804907863d64a9083bf1b9e041479a842781f611ec52a8a528787016c784951d0b0601646cb80df1dda57947a281f70b7e07940f685bd1b9e071c08280fb033e279c4f484bb13c9037e02c805b1e121824af28f45073a037c7048049077a04f409d83eb020e04640dc8ead1b9e08846cb802d07863d442088f2101f6015c03987e10f9a020403f88b687870f0c1e3c5c31eb1037e06f89d2878701644e985bd0ef616d40de8e0901bf01f47a881611b2d022627e847b1a5501f602c89d30b7e152c6cb871f02be3b3a02dc07d1c7a180401f80592bca3d1402d84db1eb2573470487ff0b7a584c3bb8dcf0b6257542268087ab164b5203ec05900b6573411b8e0880b7016403e805b007a00fcb0c8e0880fb17d43008e3d04b207cc3cf807d1d5a0bdc7678c0705b2094c734407d80b207940f686ab0dae386ca7187791eb2373c77681c7033e2cb202dc7ff00b257947a283af10fa208402d8107021a382409e8047264a38f202dcaeb0ffe0ebc43a84271e4201642df8529113a57947a2839d0b7a170402d8d2d136634ec26280df078a1a7c3e6807d0786021c04488b687870164af28f450b7a16fc69d84ff13a6051c2e08d2d0412356410fc81108fa17143c4407d93a616f42df8d3b028e170469682091ab23d6403e881111924ee4250849f19a629841598d4080fb16f42e0807d0112373c79a846b2691016e57587ff075e21d42138f2100b611ec02c95e51e8a3cd457c8e8f043e2b941ce84bd0785016e57587ff075e21d42138f2100b214a4af28f45073a16f42e089ad00b61f3403d83c71e6a1586322844a878f0164af28f450aaa02047ac96131b9d016e02c95e51e8a17042df8d2b09fe12f44e98147135a08241ce8d5900b60f1c46586350ac220440ed88c91176352c2aa8f590b921ebc3bb8d329a971cdc6ac8f350ace2be42e28e8f0c72234a2b0c5bd0b8215642b08f591e6a352c22148b7916e3cd29e1c05f0c320f2a213c0590b7e274c2a5871f1d9e1ffc0f9879f0b824eec73482f91b2e057c02a95811c12128496f960f191d0f0e2de85c1078a0f0c3e688cb00f6109c31a844b1e693d8622695c495d73d444e9853315cb16fc62a47ff8b7e0fac57285491ea101662df85bd1ec2016422687ff1e1257142fe8f3508aa115c7ac8dcf15d616cc2d8818b03761d44704803d2b4e3d141d2935527323ab434b93c2ab4f1a64af7931e8fff0164226951d1b9e114cae28f3480b3016478487ff2a3b0114302951c8fff016478487ff1e6a502e2328a828faf228c3eb47ffab4e365c6e780591e12502c0fb81e5020a03ec23d8f210ffe57a47ac846f149157ae2df85bd09964e6400f85e726b157a62c185552bd23d123ffc5bd0ffe104424e8a3eabd33d646e781e503da57b470481c303362792ad3cd971b9e0164784940b03ee07942e0810501f6294aa05cf612816382427b96031eb1502e7b095ed1e8a1374b048f5894ab16fc2de85c114aa12ec52b40599ec22bac02c940b2b4e3b3aa05d40b1ea251163c8879f05fa57a2a05c0591ec21e443cf85290e46569c76787070ac5352e2b084691e6922de57c8e8e80b3274c02c86f9273615047a847df80b61f3202ccf6100b21a642fe83b110f2238436240d7831604ea02cc0d71ec217f41d8887911c221d4421887d13a6) (q (ReplayFast.packedGroup 6 0x3c546c5847b01f6294c2c28a56884f11f4044801100e2036c0cb8483084e137424044838b7e1522240c0a103ee07942088f25020a366c23fc47b01f62952213c47d0112004403885550142334a0cbd5ed0f221e7c39185c30b7a3d5479e84dd15d5036e044847d002201c4af695d101b503d607d8a3e81b716fc2de80db1eaa3d242698d1a81b7028402c87031e7a13746a0407d80fa1c143818ec680fb3d543858ed280e301c406d8f392bda3ca426e8d55014207dc3c885bf03ca1e7c2de85c10e4615242088f111b0e041407d8a53139e298452f847f028e1cdc2ac84ff00f9036e2df85c50a963cb2038cbcf2bda3ca479c869900b217dc26e839d029601240cb8813110e1fa43028d55014207dc2df81e50b7a0ef41f584111b0e0414788802d01f6297c02b8f030a0213fc23f807114c215642ab807c8023022423e8059084e57b400883970bf200e423080db01ea3ca479c84db0d320ec443a814b1196065e10d8e631c59052e2df85c10c2e185472c93bb1e2103d6230803900b217e41cb95ed0b7e170404084831aae3d240cb84f3080e23fc07a887510fa21dc9818845260e1fac3f987d3086210bc07c855b02963c549dd8e5d0c2e015477f8241298218bc31686e10cde051437f84be8297185402b84810295120e230803909b6108c44583b0832f57b46c541118df253da06dc08908fa109c00880592bda174406d8f291e92020431b863b1b1657b407d811082970f3431780750df61bfcaae94b28223118427980f5007217e41d8887d0fe603e420388770fa6355c0588191238a560437d86ff00a64c7207ac4070bf2014407a40db8baa1744044847d084e0044230803900b217e405085bf0b82136c1d88875113a1d546aa8f391b0e101c06d8aa309821314007800b0222052c2418e592776171a07ac0f52b0103e62308039032e03e405845c7814207dc0f280fb08ee041420b8a368907101c43a884508c200e477f82410fae55dc0708852829716f42e0889081b7101c6aa8461007217e426d83b110ee1f4c43a8845260617442df85c10e6e156406d8f031e224eec72c80551dfe0904a60862f2b0218b4370866f028a1bfc07a80f92639036e2038d550ce2156439b8461007217e426d83b110f2238443e87f310ea227498185d50b121afc37d86ff11a6225c06d84830b8e140436e40db81b6052a2e3c5c703b5224e40287888dbb17542e886dc8297118401c858b0295224623b8d128eab022423e84270022118401c80590bf2136c1d887551cc6390443e8821007208ca3aac5d508fa0224213801109b6118401c80590bf20ec443a889d0aaa13142608107260e020421688c90c7e21dc3e9887911c221f43f986350ba2028444886bf0eb247146b98d7b1ade1d54191801704ed224638286f90a5216fc2a784770b7a52fc5714755826e062c0a5c4a101610046af6852900b216fc77c8f0d1dfa17dc34c84dd0eaa1be42a7889f029615541cd84231122224c45188130022131244fc5bf0b82185c30a87ff9ca64eec77a414b9aa2016437d86ff0ba20fac26e85550d3217dc22c80810296227c45087d3111e18b424f842c829718dc31d88d3115e155426084c5029652f23ebc19701f21ffc05847559e1a57b477e84dd0d3201642fb8d510a521f5c7318e2504361d542e888d78d8a235c474475589ba155434c85f70736108c448889311c2228c40986bf0982131430886130c2a1d4c3aa814b287534467318e248faf3c34af68efd09ba155402c87910f3e0fac2ae87250fae3bd41fd8d7e8faf57b477e80810b7e17049dd83e107c6394c2f3804f043a35fc01687d71d320c4c36c47d78736232408987d6884f022423e80590f221e7c39184271df23c34780870309d215742aa95ed1df915762de8d42897f15742ad931c884f1e7c23e87910e46022402c85f900723444af98875260612fc21387031a96363402a956d01f656026a5c0591a763cb47408d8c9a7716fc2e08e6127763c6225fc0591eaa100c01c85f91a2257cc79c887d0fd61e7c3c88723084e34ec25f85e71a9615046198d9a9a9716fc2e08e7d1e4934ee7aa85bf0b7a3d2468dc5550a6234ea688c4f309ce3d525e0c5bf0b8239b49dd8f24884f109c79c8f5509ce57b42de8f4915d715546a144bf8b7e16f4ae94427807217e43cc87910b7a13ccaf9887911c2109c6a185890b161afc6a48b690d2e1a6c34c877f06ba0f1c751442789e617e42df85bd0236134434b86c4811311f404443c58b7e0fac2a74089811200b46c940899eba57b47a0869900b217dc798808101122bacaf18f0509c2115c2df85bd0b82346468d8d0f076212fc21283c510e902267ae95ed1e823cc405081f703ca17045e08f05009218141de83eb01123d342088105084d022626b8088978302841d3847695d7086c7318e3895cb16fc2e086170c2a22ee73293bb1e3911f6050805915ca11f46888aeb1e0a11dc45d49a98ef23ba21e2d30707360f1421748bb88ae00e402c85f92bca3d04040839b0b7e16f42e08bc11a32346c68789a9076212f425f842510ea0f163e688cb009e0f1445d4bc19a96115caf28f410b7e16f45e084bb177d352e11b8e3904fa0a047458ee90c06373a575cd11010257943cc84591ab2352c2fc80391b2e2bac1ff83ad10fa1fcc301859b016a08dc718827d0502) (ReplayFast.packedGroup 6 0x10446e384d31a8129569cd856314aa3c02551c03100aa531252ac5bf149714c452548a181b657b42df88a11dea3bf42b1939b1e0213f4525c541155d272e7a084551e5124366d68db69143036c00885bd0b8257b4b0492f308ca58446e18dcb1b7e36ec2aa847b1899036e02c80111b3e036c45048e98c061b5206dc3eb01b637c4451c605112522860088d9f00b2087c6ec88a12a3a37c2450c5bd142e37e42fd803f089e563a44bc5bd0b82024c2254893808a0ef2448c5bd0b82119c9a4485387f20fbc78047d188220ef237dcdad2c1236da240c6fb16e1087e0088e6329c6367a03dc2b10cc500462de85c1002201ecae2864508ca112c00b87d10902087c7318d66843f03ec10f47d784fe067c05a421fab8a1704232844d00b216fc10f8e631c4a0ffc779887510fa21dc98187eb0fa654940398e2900aa4eec70847d1a8f237623aec75d26fd1d5612c8eca8e6f015448646fb8b16353222bc2b504ae0a8a03dc03700b217ec0088af90b7a1704ae28645089a1194225807b08ae09f46f08e7b1de621f43f986fb031602c407d8d6e8dff1de4af346fb8b7a1704322844b0ce3008c00b813e88af0044ae2844d006e01642fd845710fa3bcc3384457806e115c02c46718b7a00442e08645089601ecae28465006e01642fd88a7113e113401b85fb016612d42588d2325a913fe08982c488fb11ec9e143c5880e238a0a4c4072aed03e602480d78c1a4bba008c0f90022582406b84811cc616f4aeb84ff078a57b471880592c12087c710827f1c2a11f40a48e4110f2138434c88e10d8a1be4381939b1c6911f6323879903da1ddc301847d0cc60cdc1548272878b13fc02c9609043e1e640f685bd04fa0a041e287770c0611f42ac85b5089a06f47798e77066e21dc1ff864711fa1f4c3318e4f0d16171630b862c878b0a0427f80592c12087caf685bd02920f14aeb8ef0878b21e44708059078a17142ebc1bd0efa171e1c483688b8b21dc3e985bf0b821714a7b8edb2776393c30b91c51af5171637c870327363b921e2c0592c12087caf685c51dc20f1475945c58b7a575a27fd6090b7a13fc71282812bae3b5a27fc22b1a21087e2fd84fe81af004407c960900b2035c240821f09ff17e42fb8e25046e3c32240c039005a35fa10fc01101f2035c27f887d00b2398c3f9821f2c1257b4240455d8c8e09da10fc5bd0eee15642da844d031602d4040821e8ab316f42ad44ffac1257b42de84ff089a15640a4855b8eee16c22acc4531df113fe06b9609014201640fb879103ca1e7c7798e25046e096478687251d6e35fc082870501f6281206bd6092bda01642de85fb006e035c3bb85b10b6a11340c584ff10fa3bcc77c8081016a206c4e944ff806e115e2fd956a81af00dc02c85fb2c12035c999814881af00dc02c85fb0436035cb048ef91dfa227c74c839b0102044c35189d3102e210c3e688cb058a18d431f83191cf623f472980551afd052627f81491e52138479c414980b21e442df879f08ae05241d687230a030fac2a444ff88ba0ec2260c6170c2a12fe70893bb1c51035e23e95f72c12016406b8e63090317047128e411c6238b42fc803909c2020422b9607179221f43f984a10165035e23e960901ad11f63558e1a81af035c02c43c58d32551a0a4c45709020eb41e2814881af17ec01b92d5103e21ecafb80d708f9120622b8403075911f67948ef91b0e3ce41ce84e111fd035e2fd803725aa207c3f88817043657dc2de85c10736035c7868efd113e1a644658b87084a2e0206bc08108ae035c05a43bf841e1ef41c39337277105267808f2d1eaa3cf4270960681f3004402c8df901f205246f885f90072115c1f783ad10ea4c0c23d8f031ac50eee0f281ed0b7a56ca0cbc5bd077e1dec2d8414988a611ec2378d63014207dc0f285c101f6041452340f99bf2004405081f703ca37d407c8df11ac6181423781490822380408280fb08a6272c2998a4a829316fc2e083bb07c503e60088df90102016422b80390bf2036c1d6887d0fe616f407c85b5031602c407d8d6281f3036c2fc8039075a21dc3e980f50c5e1be43bb8e0d0e064e6c70040db880e358a038c7770b69004605080590b7e07940f685c108fa00447028df91a9e070c706839b010211642fb80711be200e427995f310ea21f443b8845260e1fac3f987d301b614a407a81970862175c31b863b090237d49dd8ddd1ac6015420380f90f9a4dfc03a824302921bec38286ff112605a2240ce0d1c0a37c427985f7007257cc43a930708b2020405081e503da070c2948197084f11ec216419781ea13cc2fb80392be621e4470887526060e6c6a785bf0b7a15542ad8dfd074a4d546f282210d36537c37d86ff119618dc21288d3115e065c281850707de01741e541978b7e17042c58b6081eb16fc2e086170c2a37749dd8df481b738347028df109e601643c8879f0b7a38043918703011302246a140719c1a01643c8879f00e23804391870309d21574044c58b16d101c60388dfd0aaa02840fb81e50b7a02246b18105081a03d2044c0a103ee07942de85c1082237d46b181052c1901c61cf8081073616fc2de93551bca4e6426582210bce041c00f93591ac637d4016847b00ae1f444408f02802311f405081f703ca16f42e08089002257b403880db032e120c2088105084e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2439c13300222f3c6a580310bf6086c069839d1aa22f0434c8b411caa21cc44bc8cb264d21ce31a889710e63c425a0cd5117821a641ce81331682036c0088bcf008217ec10d8d4b01a61e643c885bf0b7a17049dd8a171cb2355c46586350c7e390c04882771ab2207c43d88ff0ffe582430284730cd203346b7c35d0efd3566a678d4a9aaf352c01885fb264d354609980db00222f3c6a896110ffd35460998d511a951ffe2df85c10ffd2d060088bcf01b6352c2df85c12bda03d45a093bb1aae35646a88ef49ab300445e780db2bda03d42e085bf16824eecb088d57978213742708f1d28423bd25a0c0db2bda03d472a8b411782135c2708d3b1ca6355620884829683036caf680f500222f3c0208d4b1682394c6a8c407047d2d0672a860908e20ef4732841109a634ea099c5bf0b82354469d8133168203d427284e309be2f046aa93bb1ca61044304959507c5355677a8f1d1aa711bc0cb4b418b7e16f4af284cb27322f0400c801f0bce13dc27c93591e3a4bdc77a41338266354469d8d4b2a92354c12b8d12826704340858b4101ea1ad40994d539caa0e846a580310bf64c9440c87d3103a238440f887b0b7e55246898d5307d6153c37c871f178222943624d5381a616fc1d7862f1ca61be4208854e9aa3352c01885fb02c2189ca8281332bee03d408694fa9a9b17ecaa4800b28cd189e27884d90c4d35063bc83689807348c9924b418b7e16f4083810d09a203d2580c7790cc522962df85bd0d321a6c07a9355026521ce31f88731cfd227e01d93248fef043426c93ea861b139436242e59086088446582c50c6a22920a5c1b9027504ce2df85c10619034e30a86170c1e04cc69d814b113e0b9472a825701a50b962df85c108220f820a5c6150c2e052c17284f909c6189e3fb8bc085cb185430b81331a76034c1728bc10e3e0f0e9cd8d3a85cb185430b82e5080e352a172c14b007a185430b81331a76172c2e993ca8297185430b81331a76034c2e5821f01b60b94af689cb007e03d45e084e12afe172c2e98627180504ce1e186150c2e04cc5e087030a521e7c3c8872302962bf21e1c79f0a521e44099872302960f0a099c6150c2e04cc3fbd5e501e904ce0a585bf026614cc62a41339602052c06986150c2e183c6a58b4105ca087c12a810d005e39540998d4d0fc61fda5a0c6170c2a352c2078609029614a42e5860f00624c9440f87fb0fd201d46a6800b1682036c02495ac968300ec0994b01913e100c0a585cb1602087c6a082e49603172c2e9810d007a2d2c1d78875113a14cc2614ae5837604ea0a5c6150c2e2b945e095e5029603d426a889e95cb185430b84d709e22c0407a414b8c2a185caf280f509b2134c0088ae52a422f3a069c6150c2e034c69d814b00222f3c5a080f51aa2134c26a84d715ca227ca908bc09aa3185c30a8d1301a634ec385879f0f221cac1e18afc9a8300fc201957e9683052c580d5ed01b50c3674e93bb1c8d052e06986150c2e34ec68981630f3e1e44395870b0b7e2c042958afc81a7185c30a8d130b9616fc06995f71a9634d40a5815f01ea1524186889f155a10441f586170c2a352c01785cb09be354457282e52a424c946dd881f01f61fa403c430d821a138c5a040f58b7e170472e93bb1e29034e30b86151a26350407a830d01a600bc6c140d38c2e18546898d4101ea352c0af80d305ca0c343c8879f27361c945568d518c2a579478a84e309be227c5728d4f80964bda186c6170b96183c2df85bd0b824eec1f093591c8e35ac1f58411003e042c0af889f1696138c2658e5c81a7350407a86170c2a344c2e5860f0b7e1704992881f0fd2034c9dd8d6b02be3532069c6170c2a344c2e5932510321f4c40e8857103e1fa43fd88171086350407a85d30b7e354c74e810b058a0b0c16d8d4b02be04c49cd854902de1be41f58633061a01e4a3387bb068208040698dfb070935362df85c107c24d641f5804f00e9352e2df85c11b064eec6b54d418252052e10f82e50b7e34d42a483eb029534d63c885bf0f3e346e392854a9a2716fc2e08ebb2776392a688d5ed1cb92f3e2df85c12b912f2642287e096e3036c08c801115c636b4a458db695c704642e3c0410279130601f957e85cb16fc2e084c0847f036c10f801100b216f4af6814b1c62368c50b96112c2638b47128e390bf2115426d83a910ea211444e88c91c3222dc96f8ae305ca384430b823f0f3207b4a1b85c706712d860488274847f4b7c1728e1105ae08fa571c0db25be1aac45b8011043e368c3cc81f303da1e7c17c8ae306722bae323887295c7180cac146fb81b6004437d8dca847f0a1c11f45c78ef206e42e349cb8e3e4e6a3e7c0410f3207b408c88b7005202443e7833891431fac444414b81b657b4301801100b222840a58aeb0df636dc6e18dcb00924bcc23283bd1b7e15544e5847b15c636ea575c6f92c22227c2fd862f11be208499280311afd272e2de85c118991f7669685991a69052e45086f9002201642de8dad142e052a2acc4db08aa1f720a5c03f0bf64c9440f881910f61f4c1d6862f089a052c2ac845515c9228602c85fb01b657b400885bd114200fc6d69325142e207c43d83ad075e11342ac89cb09b629562278f309143036caf686030022228452a80492c124bcc23296111b960ef46df8dc315c7) (ReplayFast.packedGroup 6 0x12f61f7823e846304cc02d8231097a03d41f7823f0a8f00cc07a83ef0bf204acac4957c897b03d41f785f91aba359c0088035264a04aca36423182660bf4214805b01ea0fbc2fc80d3043e04ac01e810d075e21f443b87fd0fd61f4cabe862f1aba1be49b58547033604d2099c42900b603d41f785f901a604cc01f89cb1b620044095810d075e22f443e88771d6620843e982310c5a39cc34582e38c06191c580413380b603d41f785f905c6368c10f812b007a04ca171c0f5002204ac171447f833204d2171c3ef01a617e4008803505c510a602d95e50222370c23f8011006a03d41f785f902560ebc43e87eb006a55f46c5405b81ea0fbc2fc95e50222016c214812b007a0ebc43e882104a64c94718447f84ae3b0a214c5f90b7e087c06d95ed085238c202dc0f507de08fc23f803d01ea0fbc2fc812b075e21dc3e9887d10421ff443a889d01a618bc37c805a8857180c9b687790bd6198a02dc5bd142e043409a9325031638b402d8e3908561554a98936c88ff03d41f7821f007a17e40958133875e21dc3e980d30265112e3da933e885738e40ce8e20877734bc2508a6285c70ebc43b87d30267574431741118222087c0998e6101b600446d395ed1cba10ac1718e6d09c213741dd8e52885704cc730811101b600446d3821f1c2257b472e85fb01ea10ac73686992a3a394c1f78627279510ae088821f02663984171c9cb04b5044609580f505c6394c1f786270bf20ebc43b87d302663984088939a884b15542ec842285c70b8c72e812b025203d42de85c1084a396423d8d2d0aaa3994a8e8254884b35ac09481f703ca07b456e88911cca070c6d38105033629f21e6c0570732034c2df85bd0b8211ec4d68d2b1a5a3c0c25e88891102004c21588cc85c704ac0998e6101ea07cc2df879f0b7a17041d284b926aa0becaf29399099634d42f5802305fa112c72c847b1a56323c371814f05c6141a099c0f507f204cc1e68e5308fe04ac2128d6a88ff16fc2e0801101b6369caf688911cba396427e847b19dd0f3609980f507f2034c2fc862708fe004410f80db1b4e384410d8d11073216fc27e84d51342268c1d788752606227436e83cd1196013c34c86a31cda1f3c723447f8c4e17e409980f507f216fc09583af10f2238423f8e5d09fa33e223fc5bf0b7a11fa313c03d007e087c708447f874a4d54af28e472a4e39b2099c13301ea0f042948412877750847324133826654746d341338266004409480a104ab11bc1dd41338b863992095c2552bca04cc2fd80f50b7e04ac27784e308523cf2095c2552bca04cc01d85fb025603d477e84d91e024c94ae888190fa617ec06983f50c5d0956099803b025603d406985bf0b7a170423f8f0d09ca3bf42659399020e008c34b85eb08963be412a8d7e88ff04cc2fd80f50b7e13e42778f550853577476c42558bf6086c1cc8057264a205c98187cd119610a47814133825604cc12a8e2509f2390212ac47f0c4e13e412a8e6c8c4f0954729447f88fe3c342788d351e0111fe27c84ef1a6a3d52099c47f025603d4af28efd1c6239742fc803d09de3cf412a8ec30266362a23fc12b01ea138c26c8f01078216fc1e1c4170a9104ce9cd815f0df22442095c60501ea16fc2de813308fe11c4b00812b1b1613946a98d9a825704a49638add03ee07940958da31c5a0f0c718412b80ae0fec1cc85fb0256530c619412b8bf6086c069816102564c9440b88190f9a1f4c31786f927363cb40408dc688ff11fc31386bf0ffe137c7188d8b00620fec02b887300ea057c4e58ec290e71f849818f0308f6502c79447ff88fe1afc0698e391b2617ec1fd87ff0fc21fac98188df1e06127c31647ff9396151a35fc6bf1eba13947a046bf89ee137c7a446278b7e16f42e095e509964e6401185eb08961afc27b8e411b36189c79c46bf9c72364c798862788f6533c7818887103d11fe23f95e50c4e3d742788f4c8c4f13dc2758f5488ff11fc2fac4eb09be3cf223fcf4109b23d32099d39f01ea04cc23f45479d96364c017957c88ff11fc2a384f11a9e39947a682551a69151e02592f71eb911fe3c885bf0f3e13dc2758e6d1eaa095468d41338096579409992f703ee07946c98f412a3a11946e58f310787041423f4133abca04a40fb81e503da17042c184df1b16547423281051b86070c794847b01f6066c4f140f5826612fc1e185f90ffe012c2fb8bc10bea087ca8e93050a8e4bdc5e784651e3a3c44af2960b01e90f0e1e18e550266094c25f442582c22b521e1c133097e087c6a585bf0b8257ac07a839d07862f0430584250d7e005402583e30ffe0fac31346bf826612fc10f83c31782182c21295eb01ea0e746a585470ffe101c313c8ff10ee1f4c313939b1a96101c06986f926fd189e6a58d3b02c2107456a45478b8216fc9dd83bd260a104469d85c308de3992212d5eb01ea189c2718d3b0d7e1ffa1e1d5eb01ea04cc25f821f09ca57ac07a839d084a1be438183c2884b0e8445286b90b8216fc9dd8133097e352c06987910f3e109439185470c5e237443d88ff0ffe1f4630686bf80961f422a3c5bf0a0110966a580d3084a18bc1f5840f0a8e34ea212c5c11a6216f46a189b91a96034c46a88dd11b6232c43d88e1084a23fc35f8e590ffe162456e8e64897f16fc2e084be826704cc06d88732bda)) (q (ReplayFast.packedGroup 6 0x2e569cc8e88874b0e941d0851e97232e445ca539984520e9435a85f2926b14e45e98a90926724cc49a85f2a6db06ac066536b8a76082409793d5274d4d667ac8a848f0319ac29247138d521b52387c7130f021c3a9aac01504a14d462d4857ea67f27f424e89f8a66f025413a5333a71e1602973c6bd17c14b7ea4394d0a5132dec1828a84a50f16b4a0751c5864609ca8c4c0a7161d40ce011801f01e1141e0ac82fa829f053c2834f59960e04bc5c14f51896a3d42188c3110e493d4624f89fc9e9f015ca7f88a1914201ca3b0c8eb0ec13d361ad82d29e8b1ebc2cc85c8992f0c1417f8c969e6b08443e74f218b420d3c1c048bd804605e445e4f1d83ce0bea170c14505c134de2bf857903024e3a694cd37092e34a2284c6df0a113c469dd84169e131854a284d3d8a6634f277ac03f07613bce02b8e1b2b512f4e29d854117a53bc61e78688901b20340b44eed824207e2772c2ff16ed3b6e0c3817f099d3b660188d7b07f6015c87f4ed382b20be2043c03f010d212630c88489d9f15045eb4ebf869e23da759c8b510d1229e01b88a72ae13ab60e981a09d47313c2508a189d3b2b44657830519d13a6e2b189c10606282a747c56318120c0c5594e7f840e50a273eccc3092e332a73bc187067539ce9a880789cdb3eac206919a9cd301546fb4e618c2e3d0c411c8230c5929063db82071481296652c8497149d39762508cca9cb30e0c47c87109cab019c28983e69ca70c941694d979b2e527a727c7e100e5392e41182429c8f1b840a2931c9c8714c45494bd7952e14cc5eb4137808204da71ec08f035203325dbcbb7060a2e82520d4ad14820e0a543c301150d38860df80ca87034ee499b83809c374e240394e1180ae37da09bc1b9026e383601180c49c13091417c4dfb8e3e15426fbc0331bed37e62508bca9bef01cc9a888e2853f0a7c34448f386862e8a426c84d11e52f26019840700aa3d0c5e480729beb08440e04ded8d36042c1624de5a6320eb26f0c135001e02d2479c8f30e19377614f8272897b1ec425e4dd989ca569a6dcc6a31b7117beaf28f4e859717bc1654c518dda31426e7c5f71d35099615b82648faf01fc3eb4c398e9a30e20e7c531039d140630085008833162c20c4b018c062c026ddc0392c0d1cb61bb872c9b5b16bcaf14da78c2e40ca6cfc0392be5365e2a094a09b07163c9d64d318c0234c246dc15511b535ee01895aa9ae700fc6fb4d6b8dda53526acc22b2ab1355e10094109aa316a4a034d4b8b5650d247fc39711fd0e063de83809a8704a410f4d418b7a4b9a698c03f075934b64b7849d12d134ae11482271a370d8c688c36902f60cea1e2c5f9078933c6022846727c933be30084f50a0104ae272812a991f15a4224406d8736020403687cc98a317c42f7866b00520f5c2924bcf8dea3142170c6e105c1295e52b8a3f094233c251cca6314712f060be857c94af12c424e8a569683019c1f14a83a50e40541f6900894fb079c0ef81c294c712c4257849d14b126e630d83e4935b1e943ce85bf02ae14944d1c06303f1268625284b1093a291a483c4b1095e129452748db84960be245ec13d038521ce10880e503f1214e43988bd10a60fd480648bd917a21ce2008872917b214c80248a587ee4622443c10b07dd220630b824090e710341fb928890a70ffc1f6901884cb09946da47ffa8b20b4a3e7c5c101d207e236ec20702d11afe11283a10c461cfa1fcc53107f1189e5928c21025e2a922ecc651013a16bc2d684488b2319fc2f9454784061ef4a424501807e564a27ec7bf0e4512f62c8873126ba527448381cd28e111fe1098394883305c420c44298406068220cc20303450fe63da94a4846318349cf412b8076569a088c69b0585016e0f281ed0b7a016c08895e5046204ac6e38f3d002204a46a981c31e9a066c1fc84192b8a3cb220cc55508b22d6a1fcc0111e9a582c2328f2c82570444af285c30256354c7a0412b81ea0fe40958129047d04ae07a805b07f213f41e085bf01b604ac20d8cf8879b0e246a04231aa3a044602d80f510a6044411f4133a6923cb2088c1110256016c07a88530bf200f41d788770fa621f43f58875078216fc20c8133046214cc67c4231a60600f42fc805b01ea54946c6413380b603d41e084190256214c56a41118222579477e4111822203d402d8f0109fa04ac42985bf19f203d41e084128223016c78080f5043e036c71295ed1dfa13f42fd8f0101ea214c1e085bf1afe10640188cf90a7614e4488405b8b7e016c280823e80b7044402d81331c4a17ecaf28efd0256043401d82311b6e22f476b8779079a0fbe01d94f8879b16f40c5819b0b6a3c12118c05b02660444712803b2bca3bf4086812b0bf603d42de8a171df235fcaf283cd1df904461f78231026604ac07a83fb022207dc0f2951d020a10a423d940b1c5a353412b8ebe88530fec06985c11e06294c98180fb096a23546d185fb0c590fbe07a823107f608fa118c2310022036cb088d5c846357946c58609085201146ae83ef032e2a0c1184429a60a0fbea8e846f08ca3574118cd932c16361a099c2530221016e11881330852016c07a83ef0bf212f410f812b007a04342a383af10fa1ff46bd847f1ab912f6118842900b603d425e80f507de17e4095803d021a0ebc43e87fd10424c94710847f1b45) (q (ReplayFast.packedGroup 6 0x2104148531780764c9498b81308e1f082c387558d8c06563433156538d52132295ed2bd2541553e5be8c1b069a30eaa88c5db0bca198aa30c3e107ce018c98453f196f254445c6485b8c86198a0e8c33f04be1eec337885b051e07440ea946090b720e441b885b10ce0c840e693f0a983016c02c5405843601549cfd54f04594b8627c946c825717fc095406f805e01ba0e7c585039d0a7e325829e85c30c0c17052878dea4e7a6eec64b1bb93b4e3a092869d9f1bd47694d6b82a635aa721c35d280901b6016806c97af2f5c7678e429a7f1ed42e44b91806e2e425e6d2e11a7e1504a604a91952214cc5e64a938a5614ec54953e588d64f92b28cbbb093e2f0ab0dcba32c362c42a50d4a12635593e25784a5093a3452ac7c3cf179d454e48193b709de13548995079a2f2427c13e91e8a0ef41dc83c915304fe41642709060a0f30a0413d907909c242028a8c601007e563a852c4e5214945062279056a09b413413f9140a0ef41dc8a852bda57a138c89f507784f60a0483b5627ac9e589c86e564f89c213e486c400f833604d400780b0ac9b17f401e84f927921b2269ec09308da033257fcd3d15f614ac57f4d3d8a7634f214fc61d053d592e5da849f175d59262fd83fb00ae43fab23cfed081a4962b22d53127590ec627983b0ac87521456c51efa3de339ab20c3bf174d556e045955aac7f17fca77563d89b213ac95d512f89e213a426b912e96170c6c585563b967e2ea28a8d15104fe414a5cdcba7162a0d045cd5063850209ec8315639a13645d413e91e4a2b70c6c6dc4f6784f63d9a8a9d15b22a213848a953bda77a5542b1bc4f309b640b27cdc27f1f3558d630293acac6701fc0cd80b0936f26dc24f89aeac63465486d84e52341343e68e849f1a1d51b6add8601007e51b2b17c5fd234543f687b910509c243f2b16c10d09c62d2ab15c03326194956b1584f909c64952b15d24109ca48e2b14d6291f163e442708f98ac5358a427c84e3205958a680784e5200d589e2719196ac4b1a6c36356238d321b1a445c88b085d43568bf90d509ca4612b10ccfd093e33b2b0ec3412c39587e25284af135533ce24b8cf2abbb57746744fcfa23a10047cb4cb7996e3f0c1ff8fce996f103465b55c7ab8e40041ff8ff4ab8f10342009266957f0c0455f54ef80aa43fe01890ff2649033e24280ce9ce7238c0198e72993308a4ae34c978c0238425cbc6b5192d2e4603f827d29dd2ce659c8b4317420d1464c4a8997222a2259ccb3906960d045cb4b39961e0cfc59c561d82de377a63bc4a9092e2d9254bc30318ed2a1e5c88a87152d2d7668e859b16b9586e1a0834b17311c3e3db870f070d58661a28c9a8f471e943d18b9d823e132a59fcb9d16360cfc59f4bb7803600940664a8b976e2a2ab07d12f09c2446a214c1710b1610a2b06c0572a8d582e3008e68ac0f17ec45356058f760e1aacac601010d47be24f8cde957b0c041828abc98ff320424f8c7e99970894111825a996f10048f74cb1996e12bc24f8cb0996f32dc24e8cca9987330c2579594ac0716bc6af94c89987330c2528cb6ac0311d40824d3f9a7e14cc57e55fb8c2e5142af9c435091d23966af8d508d231eec34888e527e12e761a58341173957be7788416abd302e405f92e8914f09f445353eba7564fac9c94f93a26e10347c950c7a18e10347bb549fa93e4afaaf3c27d233157860ef81ef020957762a08ad0abaf2a2c0978bb0abab575422d845124c15756936844f24c9564e3cb817f2b260cea72cce591a513bc630d8ef0aba752a42d8549d9426127450748f9894232c2387c8f90e1d017e02f8242a8675274a1955d1a39217caae6c3cf0a4d1ff63fe88de90a320f442855c9a82254c436a55c7ab2600a25cac67f079e2e5264bc125099d28ce2b18a0d060a2702512d419134228da50fc6e10602325a4e1ca2513860c141818a1e944b28cc4eb82ff144956fe50e834f13b956ce1ee806aab5b127452e55a787a601aa27fc69b09fd521625794849ca71e943d1879d05f607e4ac98e52a5bf168496f5595895232baac9c7a50f460474776558b8c0a105aac4c50b082d560e30d83e8aaff0f3c2a5557d8d560b42abbc0e9091d3966254849f1a2d325e3db8e58959f03940354ac395860c045674c7b992e31ea951c03121fe08b280ad2a3081a0fd480a52a3a0620fdc9514a79841e29e2ab6c10b0f9929e6101820914f155ae61d8589186955762c5859b19f555665e794a6900f1ee440355318bb654c23c0c8db05950e961d28780aa930c1455355478bf237da73ece7d093e12a465e55318bba1a22a6ac7a50f2e1e8c3c794d4a6e71aac9b95527811e02340fc5505808a0312a7dc06307c953e63258274a9ef02640fc54d5a72e0942a62c4e311fd530e0d280cca98314c457b54bf85a60beaa5ec0270be2133aa52c015003a0332a50c15927320beaa4fc7052581527697194d0a90f050c17d48af915e21baa42c49f15a551c63cb878f08ea1dfaa1dc22905f550d6258933ea853510c2d954118bce17ac3445407960e0d045bc53eb830609d25e9d3eb05f524d649a8bd3152d4fae0f3833aa7ab0f3c28f53cb8c82198a756c22504520bd2460c64b16c1201e0fe85c91186230440088071d5a05a29d6c6410cc94e9e01890ff1af516463418590a73f056474486b505f5) (ReplayFast.packedGroup 6 0x36d4ac2959907e23c1c30b87d51d2e096475a82d91afa01541218829043a0ddc3c983790f4225f43ed810b1bde08dc78587250e0a31ba448c19916451f563ea82591d691f6612c83f11d6a1f5474b82d91cc635f475a837906f637bc0af8a9a8fab0fc41bb83792a260adc735957b1df656147858def073a043427280351afa087402a815f29951d561bb837905990fe61be8a8682d71504258886b11ea22b44008305096a1ed428481472caa0fe40b585f700ae231a09fc61705b218bc46a88451086090c00582c2810f364c02c87d91e0a1f541e288770fa621f43f58875108a4c0c2fc80871c72087c017813f1602549403a80f52d0a1d523ecc7d9010e38e410f802f027e5a9402c80d31602224412982591e623994765839b043a057c03a87e1108a1f34120808b050e50dc74547d9810e38e406b8dcb01f604fc02c8b011e0a551c3eac45d1352372a172c04b2cb1021e02c85fb0faa021c3ec8f0505ca170450d83eb14aa11cc25496509437021c3ec96ba8fab1f543458a1b00b2295617280d30c5a237c4108d7b1b25286e04387d91e0a0fac45147d9810e1f644d4c5bd0b8211349a48a54810f021c6c947d58bf60162043cdcb010e3d742ff87d51e62571457c8e8b089a22ee07d88a6912f286c47147d5810e3d742ff8dcb01020e6c09f803705ca086c96a88170f9a5a940084087810e04fe2df85c100aa015c45d40879b96021c7b084531e61021e6e5879903da225c7988af91d1601fc0438f050c1257947a0839d0faa041cb528113027e381244bcdcb073602043ea96a5112d04fe7548049116e1aac09f96b706711f5601b82e504361f543f7932e912f00446e5408785ca1804774808685cb0b94798889716e23c12172c2e515f23a2c13e89a92a86372a774c40700b1225e44b8b0180b210346c9489785ca57947a0839d043654746e5803704fa0a047458ee915f2191c5808f310d160164a608011010217ec069862d2d4a2354b5e87cc85cb0b94745827d112e372a445c44f111634c244bce8b0b7a285c798863f07363d74b5c85ff0436364c018889696e3113c3ecd1510802364a172cf5d15f23cc43ec8b7105ca372c040864700765a94b5c85ff04364c9c57c8f310736210c3e6962311fa3994b5ec0551b25588e18c8323058a3aa2172cf5d16e25a943ec8af91e620e6cb5c85ff01225af475496bf2c460b92b5fc03b0bfe4c9ab5ec09100762be4798839b2d7217fc10d832304ee18d444bc8972c47034c02c55738bfe55ccb114b718fb2016470280111b96024402081b9019a11342398f052d7a45423eccf5d0f3207b477482811b9602443238277066e57dc7a087d916e15af61f583ff2d77228c78247d9ad7217fcb52803b09ca4c941f7881d06a21f624d4c27b13515a96086810b2d495ae634d86992d4b3aa4afb8f40aa1f043427286990989513e302950ea70717ec6bd944f1dcd2b8e721817b27062b8c0e24ab58b1e2ad245ac6e90a3d22ae45a88aa8d0b0dec34287a8830b0614b52490992121d6ab5bc35d0dad5ad63a283a30afd5ace9958b97263551062469441261119862ef85eb0cc15ac61e78416ad5f178c33456ad8c06198221ec7450be610f42bf4909921221c41c256ab87fe4542b54c6a907450ee630483b8ad4f18241de801b0be55a6e34183db09250e8e1d186032d355a960c08028a88307a42438580870751041c1541f891a123c3ce81ef0a4d1d260c3941e8e8b1d143a485f2ad4719f498456a181d2124ab4fc04907795a763ce84850a4d5a6e32285f2ad33106c1dc56898d261ea244cc0932d11223644c888cad2f1f143748722ad2b121ca7d569380924bc269ec0411a795a46049804101915a3e236968d81260322b45c01f271d5a2615880c8991f19146479687802e4c12046c08d01264c22ae8c473019523661cf83b32ba1226e44d88d89a7b06e469e56858c2e103477f83030c5d5a0e35182c2a833136c2805353805a01ca0a4c61700aa21d40a4884526e1035e02580d699bf19f49a98832944b2894a0c84a119bd5a0636586cd0b2159fe1bc86eb0f5159e60349678acfb1ba4392567b8036009406452cda59a09428c4c0a9231159e631183e4acef1bc42925675987652cc61854e58bfe5392a59c6bd0ac54f8635886ad0f514c0637687a90d62149a8bfc4dd22fd4b8e27091949d8f13cc27c90da9d8b4b8c19048858d4e1a943d441a383fe0d4405281a28c17182c36b48038e860cea388c0e127c1155e7638ec503f10db63de820f070e21ac47a86df0e221c340a388030c520c1436f87bd041e0db424f868d077e0e1c4358867100222b446786dd0a1252cc34f8557021a015c4424803860a200a463c86b115a142425095a92602231ab39c6e70dca17caa41c7bd041a520c0b456718f7e59bea378724acdb1f149df86e50d961c92b2ac6df0a6a1c42401c16b10064f72386c1470dbe1edc1c3886b100222b447a86dd296613943864509828e14d42844495856a03bc3439654887f10fc24a566b879e523ab34c30527b9599e1088df52ccb1df40e156639b5e117475a56618d9613f2b2fc1c30142150a03cc51900ce0f9a03bc6e90a49000603c800100ed2fae30f87a88cdb19b43378beaacbb11dcb2dc6050779596630683bcacaf0894151565589224e04151484184160e1233bc3730cee)))) (q (q (ReplayFast.packedGroup 6 0x5a8a2dcc49f183d04fe34d813e8a0f1bd42834501880e1d741e24471879e5a82230c74b06750e7630b95b686d7188c12b932b04a10d568c489f886a74e2431742698c9a15bc224409d813a194413a4267a7c2133a11ecf0f103d08d69818f02845f4a0c27c9264833b0d049f941958bba17ac36b412b832a0af41a9812b1dc639147a9819d0bfe04ac7718e4d1d0e065415e837b06ea08d4a848b7f0cba11cc15a8dc501e6229a0cec12b1dc606747078f4a833b3d4c2ff8e4d1d0e0fc410e837706f2160c0ce823516f2252c5bb858704ce08f45c3822f18ca205ca268ea4846b39347438195057a09f4a8e8dc4833b160c2268e4d1d0e065415e86050f3607ac1bd8b7504fa161c6e28be3008a15fc32288990cc904ae0ca82bd03c607ac19e82351bfe04ac1aa8269033206746e295211e950d560e29521038109a61bb837516462c9419f95b8825704ac134835482570cf40ca82bd0f361e4c3bf860508e21e6c19e87930efe1d441b58e33046a37fc7a98195057a0ddc0f181eb1b8a07040cc8b2302563ceca8a8ea52a460c6c743436b832a035c15e4355846a37fc19e837703c607ac1ba950d1b8908d60ca82bd046a0d4e06b8e32846b065415e83530b06065415e8355067a078c0f59611046a071cadc435586ee0cf43cd879306ea3d4c1aa8f4b0efe1d641abcc1918560cfc5c64355832a582415e4353ac123d2a134c1952a3a0af205ac081033e116405a423584f616e20cac1951bfe08d405083a703c607ac1368ee3038209a40cc8ea51cd654547a993b7165909a611a80a1032a09b47718e4d1d0e0c6c134426d86ee078c0f5837506c259941b14269832a37fc11a80a106ee078c0f58ee3038222420cace63032908d60ca94e31b89065611a8e45032908d60ca8e33073a3a9401f86011dc609a411a85b905024b5440b8843105601fc18d826d1b724dd42ea8f3b1e560b143548569020e133a134c2691c660e747528ee3032a180c01f860106f63714a1b8e87063609ec6dc8f3b0d521b5a134ce33073a3a947718195007e18041d3837b0ea21ddc11a8dc50a8650dc9928e87103a0c6c13d88631b720d5c79d818b25d508d67a58e33032a00fc300879b03d60a0423092d5283233bc40f8f3b1bfe1fc4a6c87d70afe558474341959c660e74752803f0c020fc41b58f530d3608d46cf8ee30502381440b881d1056210c470886306a61d4436085b90d360c6c655937d04d20b141ab835505ba0b7c31c863d0512043c0ca8f4686a70a0428083530b73393474343538c0200fc702881f10f623ec7a5881d10c61fc440b884310560a041ce8ea50d360fc41b5807f063632ac9be826926ea0b1416e82df0c7218f41448f2b021e0d4c2348e890b71367e7a9803f0c020ddc1ba8e4d1d0e09f496a881f10f623ec7a5877d1b3e13e49e68dfe9b3f3934743827d0a0123ee2798d9e846b38cc01f8601074e37142a182351dc623ec69e8f4b1e56378c27984552a5908d61bd94371d0e0e74752869b007e180413d82350636205c40e8db91056238479d93751e56191450b94dd1d123c5c7a54e0f8efa54221ced5151e7639ac7a9869909c20e9c15b803f0c0207c41bb81f503c607ac1bc837b06ea316c16782cd1bfe17ac0838023180e308413c8e0f1d0e155c13e839c8a0311742804e8989c213cc79d85691e9539e62df945c85ab516416a4ddf815a377a732c1590dea091417d4ddb8d3204346ed451d8a3a0fa271cd2fd0279388e19282d49c0b17fcae54b0584220712540cc7b160929fe5408a7e9bdf0d049f9816f28c5372e02a8db58bf2101cac04afb95f60ab44e74afb855e2bea6d2c17d1da616b40e281c71b2711b4b484afb896a2bea6bec271012a53da655c69b06360b02637d25521f92dc661f94b318912c065cb8e88953742fc8fc827d23292a262b1830515512a1e08996829097212c46f4a5588a611748be4a1b8e0a42c24d4c645089109961328da092fb17b4b57497992f24224227908c92f311742299236929f117401c83ad12f202c247ac56108ed231e4638bc706862e62463c34d067e32aa1fcc3f91511206e30085fb247d12f62fc962e815f00dc96a881b015d108621084bc904f089cb2b47d98f8a0c4c39547d586f2054477687578dd60bda1a9c357015e0d4c3ab820b26390e76272950329c90af615e8e23104e1f543ec9585006e23d46f788c7073a3a5a463c3f106f2231a47ac2bd1c461f6401b95850faa209c1f8837706f2316c74b88c7918e2ddc10e82b90476252c9cf48c786f62dd23ecc827057a0ddc1ba8db5056e150c5d58e971cf20c6c6d28ed48fab0af43ec87d50a850e761bc83772a263bec1ce82bd1c460fc415b80372b0a0434a028d7c904f0af441385430fb20ddc5bc482786ee2de43eac37706ea1f543ec8ed51b4a36d23ecc2bd1c46028472695748fab0af4711827b1c9a39e215ec3f10faa3a5c12c8f071afa3ad430b805505b2090c4138847057a0afc160810b0d3637bc11b8f0a857b1f641f88f070c2e1f5474b82591d6a0b646be80550486209c42382bd2bf2044478547d987e23c1c30b87d51d2e096475a82d91afa015412188290fb208741bc8db52b32561446382bd0fb60e6c4a78ef704be558473c42bd87e23c1c3ea8e9704b23ad46be82bd021637bc11b8f0b0e0a17dc206813e918f) (q (ReplayFast.packedGroup 6 0x8ec8f086730025159e2d0893c8687168449f41cd8bc617b433182b1104e252431c825f044e266c4be85e30bda198c0b8858312f64fcc2f886930686159c2c485c3132e47940be81cc8acf0d0c11382231336209c4a4863904be453c2f691e90bf625f42f18663045247344bd873328e605c42c182190f625094433886910b220c4475948d06420a0c3ad810f02e6028401b8e5725b64c9411d93db102e247c3e64343a7e62524413863904be266c4bd817106865094433883728ae16644d74343925212844c941cda7b610d424681e10af653cc0e2417192fa209c4a4856704c2098c9f982dd039a26040b8899b12f6088c1a1917704fa4274940847308da0304932926d124e0ffc250888a8acf4fcc16e81cd130205c44cd897b044e479c4be83438b562624107940c839b266c4bd8949104e088c2f185ed044e097ca39914f23ce198c4be846f0d1611348ee860123d2185c1ff93191a61068e15889aa82e30b744cd897b12924fcc4138171127e24f412f87330f620d0c0e68be482e305c416e899b12f625249f98827101e260412f816f296a217c42e8859101620f448081a3273e24a44cc856712fd203e4a4882712f6355c4338859296a18e616e89648acf03a49ed897c82e34fcc4a4897b13360b740b88827127e251449e873104be52340ba81d110be217442c894710ca20f4433856728ae528420f8639128505c616e899b12f625249f9882702e2265c4c487b104be50ca0b8c2dd133625ec4a493f3104e1cc40b8880f1302097ca5a885f10ba21644058865107a24040d18567273e24a420f89990c7225fea2b8992901f266c4bd820128191d7e2d0880e85bb01ec16e897b0f6208a41138333066a1cbc0bd8d291336528443488eb0ebe4dd4407c58912890b761148227066605b40bd8f1d1a52266c4bd894927e6209c1b98025044a006c4cb897f127e165403d8929018a4df4052880f20ce0b74841499b92f625249f98229044e0d341a8899b0fbe24fa03dc5e30bda01eaa50c7b11082355c4905489845208941898f52911f223caad54878db6521a4c6c98d0b1226226dcc6df119d000e35180031b713c761148225044e0cd419987951e3951ce4138225044e097c1a391a69363178c2f6866292c308a4112830f05ea0bcc3c681df072924c649e80a5124d24b64a48965068a24ea413c961054e24b441384a1055224c2413c827055226c216fc31f05ba0b7c98e546f8b36255aa31c80306c124b64b08827096a127c496545d8b16166c4da544da89a24e41a08950a89b0cfc1a5893c9337254c4cd834713014ebe4ae8999067e262a723c01b0bc60ef2413c0ef0d0e209a3d9c2050f66391a455c8ab275d51261588664a83309f47e0512589c24492a02c51107cd4fce2f185ed055e198a9cfc7ad29a134a60c3939e9a2f345c24f8d28a7a7142c9d253cd866e0ccc3278b60a7931c5438d87a8818f06ec04980c6a77311bc98253b786ba0712802c4b514293cc63ce878f0e453cae373862492074edc4818f2b1e612a0e54183fd08160fcc80244d789da135c94953a189d2139c2699296a73f08a4113874d06754df610081ff12514dd62d0875ea6bb16042bd87410b754d2662e834f165943f66af81c092d717f41d7439fa1fa0e7c4b546e38f8a1c8a0a7c6e3029d4cbe3bb8668a64f1f14392530ba60e556a975c7970efd4a2e3e387c5056949d637582f8a0c71ebc2e4480f81aa203c0d1504d88ba138485d4ec5a4ca138493a4ddf8f2a1dfa2c9c1710b260d2c6ef41cd839a3b121d0d0632099053e25d814e873f0e7c1d08416a4ab42a485f84e1219946263d7834d27724e849ae4d3fa7a634fa8bec38922293d367a69390a2a71364949513989a6445a87ec39f0742214a7b3c6a310593d868b891db04fa425a6ddc6011b753d760f687a89ea71bac17a482d82260c6c162882d26e91f7e0bd8332810b02143ef4013802622542194f4b843600dc04094489dab1d2c9458453214d397e76a8e5e9e8f11e4aad4f41889e454279dc14907891f6637587d88c331554a9a405f8c32017a798d13909c64ada795c52922a507661a381d89b07168410187af0a56360ca3985c89e2f1524a3785269e27084c1af93909e1f3db47b38f649e17079c0ef81c49e0f4acc94c84e125813c1633e848c9df703bc9854ef7855209d2776d10b222215548864ee98d621322771c5452d2d3b561a7950a9cbf397ca854ecb8c06199275fc7a90ae6099a75ac7710ece1ea229ec53d0a822a9a754c46926110d0e1a194d096cf161c2cf859716cd3a963df85490e551d862d08ebf069e1d844344e978c82190c3d44e8b88b6117c8534e8987aa3a1e37a94a09bf31efc3954a039bf2280a719c1252635383e2d481409813302455982ff184d381627784c09bff054c4a54dc58d52133a6cfc79d0f1e1caa220c0eb088133be36586cd0be532ae2558a1898cb5224632910709da4452632c4ef09e249a260cd11f09d2446a5f1c27504e2193c19b4b878fa617125bac61f0dd20fa257dc45d00720eb2565d3c90d8d252e374852291f711b47894899810202ca263c3a107aa054c26348918cd219144bc48638d360b12263c523098e17ca3ebc0390ebb17e430b8de48e97113c22e90b48daf2bec565444188824c22260c601098119462508af08c7b4be4995463981d2) (ReplayFast.packedGroup 6 0x1a41b54343934228920e8c5f103a10b7e695801282eb17c40ba42dd8c3e1472165c1211c450ae63a093508567180425e428b8bf6227a144c465289d0a1623a8e2084771b94b3042198cfe1102007c035001d075e3d792de83ab00fc48a41d18dde1e020e6c683172906861f59434833b0fec7a741758dde0b2a06cc4f12c7902ae07695a681470bfc520407b904e259412f89488027004c051865d033a209c06c81a104be089c05580a300f6004c0e681752cf60abc83a892908be51948f385ad125d0736158892a833b209c06c81a104be089c05580f3033a59ec83a80fb1f810686051819d056225542558922833b028c32e801282eb0ac40514171904e26d44ca946512ad028e2f685e3014601ec0b880c10cc905c603d8013004e006c08985af027a072206ed4c90182357a055c07b0452089c00993ab015606740ba80c101ba0cfc158817081bb0734055807b02ea030415880dc82eb0684113807b002602ac11493ab039a4d340ba82b1275d073615680aa834301ec009960301550676055807b033a255406080ab00f6004c0ce960312a9067605584a9056225720bac4a9093e269a0b9c0e9261105c64c584a91309044e4ba84a912d903764cc84a9132102ae06c80ab067e2522055c0a30026197406e80ab0956264206ec0ab01b224a419f892281b308a4113801327562592055c2af014708a411380132756028c0ce8926814701ec00980d904263694789882706e624944ba897301aa19bc0ba873b062a0c3c2b189370f66258a03dc07b0452089c00993ab125901ee0518939040608a41138013275625440b7807b104e0dcc1118225015645148ae828b051203744ae87b905be25344b0817081bb08a4113801327562544111915d063e209c112914505120a2c06e894d03a2209c1b98229044a1ef4a12886f10ce076ca4388ce81bb209c144828b06e60752055c0a31272080c114822700264eac4a8816f00f6209c1128113015646b418f80dd056608544ae93910cde1ee417e946f02e620fc14881d70be2178c2f685e912ae4dac499417390ca202c46287b9040608a41138013275625440b78225095246f40d085c912aa16a44ab895b09b22ad206ec953104e5094433883701e60894158895d0cde0a4406e84af25463ed2055c82706e617c42f185ed0bd20a240b9894d055a254ca12886f0156076a0b9c82705120ab40b8c229044a141c4ac882706e617c42f185ed0bd2254ca12886f03b6051c4994113814624e41018229044e004c9d5895102de01ec012801b124603140898173039a05c484141cd904e0a2c49180d506e60c7c0e6894d03ab0b7c3de81d1855e254a0e6c82706e608a4112850712b20abc4a987bd284a52244338db912bd05ce00d8025018a248c49c8013044a419c0b8c0a70cba2552055c1451265028e03d8229044e004c9d5882704be028c055827d02e2249c0b9819d896a262a0b9c229044e004c9d5865d095626120b8c2b10452089c00993ab127a178c2f686650452089c00993ab02e605c4114822700264eac4c5942510de127c4058987083223944c441738452089c00993ab131617c40818101055a2604a12886f093e12bc4058987130610644c487410b5210d460b8c290efe123c2bc87a5079e17ba055c0a30452089c00993ab104e097c1308025003602ac05080c5050a50940b8c2ad130102ae114822322ba08948a2822700264eac49e891b0432414449880a5015602b44c2865d13160ab44c0942510de127c257880b130e357c7d08d5100aa4d4c4c487e12ada10a2051c229044e004c9d5882704be24f41a58981055a249c25a84ab131619744c2407b814601ec15682af0227248c25a895c8147028c03d8229044e004c9d5882702260ac44a9891912722574a268def0cde05cc0ce41138452089c00993ab104e254c49c8923289a05bc06a942527de219a06cc827050e0ad2051c07b0452089c00993ab12a101ee114822700264eac41385f1004e088c10c82250146246c0b88981289a01eca1291a7239a453c0798867106e515c4c382b1131619bc14780dd01b212bc4c18fc1006201cc3f093030f9a4f0c08991df23c60f3c9c741718452089c00993ab055a249c25a82af1315028e0b882ad039a028c0b8417390ce1ce439a8837051e037406c817281470d1415880a301422edc5c581d11376265c3dc945d2c39074611380130b52479c2cd899510da5092051c967044e0d1483a80a30bda178c158866502de004c413942528ca219c41b885906421e1c39c8735051e03740e888e5123e05ca0e8c827284a219c41b828f01ba515c48e8172839b05c4114822700264eac4968227104e0ac44a38225234e19bc48b82ad127e3f04a1281d100aa219c39c873502e620dc06c828e82e7089c111914f0452473411291a7043247a47e086170bf600c440988cd0fb6209415c937082e3004c012801b018a05c449084b5128e12ac32e894082e3089c1a29075014a249203dc01b004a0314114822700264eac413828706fa513483a82b50cba01ec05280ad125501ee4a084ab1241004e41382290446009410c822700364fcc4a4897b13360b740b881cd12fa01ec062875f0686159c2a987b12942097ca39873310ce21a48e6914f20ea20dc42c88eb006e515ca5a83210eb6245c4a181d5021e05cc72b8435051e))) (q (ReplayFast.packedGroup 6 0x4c40c5807086a716fc1f582e50a9224ba0a4c259043e350c02d823f010e353c6bf405b80b6034caf285bf007a17e40a48d8b0fee138c2a4854b07d625320a4c5f9007a034c2df80f5080e0d4c0a4854b0df24dfc46e87e910f601d447f815f09c63b0a0a4c1f703e607940f685571e7a0524a6247f7807a35dc6c58d8d1b4e1ff43fb49538bba4dba4a8c87f12911bee11f80872c261bea4a6c6f912ee0eba472c0111ab90d4e02c840f01ea034c2df80db11ca292c1a94949806255a24a3c02304ed250611f8087043e036c0088ae51b4514c64e8853113ad24ee0a488fe884b4c1c44e842482c7058c5a5458f83ee07cc0f281ed0b1d000e18d8002925f3c042078d7e905b03ec44b47dd8bfe58923ccc6990d3638c4afb8e188d4727bc2c489e88beb16fc5e6458f8aae36340af8e0089a7378c300942b1de9130e0b081631aed08fe4a087dd0b1e134caf28947098607dc0f285c10cba08fc3518efd08e611946e18f2908f63c5400881050bea104451c46a389a6579411f87dd09ea37f435192cb125d1a8e4a384d30ef2579411f84f51bfa130c11b8e311dc2195c3ee879903da16f40118119066e09dc74285850b3609ec58c423f8986251c32b865d09a61de43cc81ed09be136c49d89490046036c11b8119066e09dc11f8ed71df2389474c8e7b0d4620b24a4c4df128e130c32e84d3129208fe23981f703ca17040828a63047d252626f84db1276251c26987790fba16f476b8ef91be2155411b8e2512924b2c6db49498502067c58c493b928e134c3bc87dd0f3207b42e08af911f6502c19c8e7b1dae37c46db88b704fe067c5858e9889a716fc2de85c109a61584a0580230996250449d8f4909b63c3249dc4dd1275251e3ee8949128e2c0a4a4c5850b7a166c2cc8b6e89a71f744a089490b1e11ec26985850b3616f424e8b528b1f25342c7895092933ce426e894892a316f42e0859b16c5134e4a884dd09a6136c7928f5508223c324a4cf292bda25224a8c95109d213cc4a495ed1e7a3c542088efc92a33d24af58f24929b16f42e0858516c5252627b80da928f1f742de85a1288d25063ee85bd121b315c2c58b2c8fbb130c2c181e503da170448681c301821f744a0894690cf170447d47dd8b0607b40f2890d0386219c26180c10ef21f724a3cc4b094228524a2c03b28a1250ea6780589283160c0f681e5121a070c26180db09ee13d42398f0c921b219c6a195ed037204a44a0890d19a52506af681290022370c26984dd1b8e3754a6089cb2a9924fe00b80230279243649785550986160c008890d08ca36fa49dc4f31df924be0088dc290cf219c2c181ed098653243eec5c10fba16142c48d330942299a3eec5bd0b82249425087dc924b29842cc8a6c90cf160c0f281ed038a130c0e394c90b8219742398a6310cd20b613d882c90b32a2460e44c3898616f442c490d83ca07b40e1890d02520042433c7990f2204a4008823f2a8a243242fc2b1068521666218585187d20fe9a78ae10a763462405cd250b0a34723c3c78716be16245ad47878b161684693475f988a127c61e45ed8bd6177c33244c3ab8a1144261845b1df1130e22f951d1b7d03d602a805701e9106600a959e87430e848d3906704fa451216dc6952d110a3e32a865b0be507fe32b865f1079076e0ed8a9d0a822fe20edc5390a762a7a0b8c15f1bb505be08684e30985050e300803f09c22b2a03dc92502e224bc4138373002608a40128225044e006c06a894912f610644b3835b06be01ec4b2893b018a05bc0ff80a5051e41c41c481db20e6050c16d82f312c510663de837d1292004c19e884110de219c40588590bda24ec1b080a51a5210644b945ed9292209c009835d12ca52344b99423095625b2147c82704be004c19e883f10be0a3c3c3943c82e324940b882af096a25d20b8c93f0ea224bc009894102e20d94694875e82e305c469485ec82e312c44a187510b3225140b8898c928b160c2f88027086a05f46a589450af5250e2cc899e928324fc4978941128616ac21a817d1a9615ec397894d0962251a4a6c013067a082c5f249478be2009c4c78945a6c24e3a4a1c96712e6082c009833d28192506009875106d124fe3a8897c927b0f9c42949378a0e0c5a499d1352592446a498c389056924be49284a112dd24b628383e892570abc1b4492983d6078cb2f491b8b5605f448d4927995a1c8a491ca931521248603389a2923f21b40e1491d82f64eda48dc21126f124660768028922f024c0228467019218143229448898b04342624915811e530a480c79d0f1e1c92475c0b9020918ce02494f08c6318cc2e5863091cb00bcabc48ab8c362faa0a7c8ab029d0e7e1cf8cee919f0e7cb5348cd873e5ad221ec39f08791d161cf8744830b0e7c0c248a5873e4d1a436c39f28d121761cf966c907b0e7cb394837873e509a412c39f2d01204e1cf8c98901f0e7caf44591873e16423edc39f29711a061cf86808f670e7c9df4781873e4ea23adc39f26b5072e1cf81ca8e7f0e7c39f473b873e4ba2335c39f0cd500a61cf80288be70e7c2f9473588d25702339c8a51f5d18e61ff8afa8a8f162c2a345ef8afa23d22f6c58912e5178e01c83aa8acf1a4c34a851d83d63d7226bc54b0835075e10181d6897b13a426b444186fa397a214c0e91d5109b6a71826c86d7) (q (ReplayFast.packedGroup 6 0x15e24bac0350ff61fc46f04973823a056a4b7d539045925b663d8ac31501259e66682ff192106860d084a1175d25963cd857e913f17fc44f49638c8e471244cc03711310016002932489ff210c27f4961882a0b424adc95b093a256c2578c4e92bf318c24f8c4c8aef15dc28e48f991f228a24aec4b12b591fd63a2857e884b04340cd8035084a1fd409a443b830a10ec04f495b986e127c61749598b4216245a941838306255e0bf80288137026c224495585fe0c14645495182a2049a4a6c7db020925266888334928b0ab45bd494384220db24a0c0fb200524be20893d292430a4c04e416f8d3205ba416c03308ba20b2487c05707f6243a489c5f725d9243e0af802f00e92396196818c91bb3b3c26648b989f222e49b4896a8c33115430c48d78a46054c09e48ab9156235c89984f3222d235e26d84dd223d22aeb07913c910b1d0c1ad877e90e7552c189932a90cf19f49848491266d1ffe04c818c86231bac18847fd8bfe537c4778821113d1fe60c6886d0ab51fde3018cad032a1a9435382db0cc51f9e37485450e55004600889208fc7004445542db80220b6a3eac01127911ea60088e968f3f004475f42678022099a3ccc0111d691e460088e388f0f00446be42d580220b52342c0110d091d6e00887d48e6b00445ce472d80224c0237dc0110ffd17d600895268b8300449f045bf802222122dec0112599163e008967e8ab7004498844c3802221ca25fc0110e59120e008952a882b0044a2c436d8022526a08fc011023d0d4e008945a84ab00449cb423f80221d6a0fcc011265907de00892fc83cb0044489419780221ea20c6c01103f1050e2958acc826712445374109802224841f240f5802208943b1876d0cae4e5c2f940df8bee235a06dd4a30f0d034e017845f01f658ca057c109031a04d2043c5d1085d01f62ea842e80e30c141b6405b9cce274a02cc199050202ba008c05b002217d46c64011a73601c400880d300b1004600882fd0f221e7c392407187d6120c1f5805b00220bf43c885bf0f3e130c6c6405b8022016c038944480b7016c11f808700fa11342c7955522a211bc780407d8f3e004417e879100e21c9c02d823f010e16fc2de8bcd0b6216cc7aa9555031617fc06d807d1c02531c005931681b71d4411f80872bda36b479e8f010d32050a038c07101a704a437d407180e208fc04380f51aa6037a02cc05b2736016406d86f901a6251207ac5bf07d61524aaa40df847e021c02d85bd01be4544226855a81bf016c0088df102be1fda038c40b00b600440b387f680b7004417e80710f2216fc3cf805b06a638d202dc0711ace004411f808703ee07942e0894102be016c6aa942115ba38a46d18105156238b202dc19700b1004603880f501be368c02d8e25002204a412a405b81ea01c406f8da31ace04cc02d84150df21c7c02c80111c82101c3cc84f92c5510569cd8132843f03ec22e890e81bf037c018813300b2034c9cd821f0905037e07a84bf0252037c6bf8255847e095404340df897e03d46ae8415285a037a25fc0f511c9037e11f80871b76037c6c3441589f2138c6cd95e51b15087e1f586f928a1065e71285f9080e58b471895e52bee390410f8e1881eb219c11f8087284201c40cb8d871df238b4200860100b2034c07a94cf22a243fc40c84ad2add065e11f8087284201640698071082a359c71280330802065c22785f9075a21d443b9303108a4c1c3e9956500e2359c781955b097e38547a18091050e20ca20ac415089e5aaa20ac5fb01a635fc20a840d299e20643e984b50c5910560388d7f1c4a03d420690fe832f17e41ff844f01ea37da099c23f010e07dc0f287e30fce04cc7808197284204120cbc7e702663c04aaa8d8d00e238d411f80870e6a371c0cb80df1e59065e07d8415047e021c2e0846f032e291c7aa847b0bfe53bc69d47358fce04cc780823f2842021a20ac23f010e1054a108dc6882b08fc04385bd0b82114c39a8f2c826755546c680711c6a0e9c3008415078234eca77915101f604cc6e347e780e238d46c695550fce0162099c5bd0b82113422781328fcf170406980f5299e17ec87f881901e61f4c316868b14711f8e2c785f58bea102402c45f58bea01c46b386f900b2034ca288945007e358c6bf823f2c12021a2c7c5f50df2102c03887910f3e016439180d32bca155c718894102c213645564557806251420f9c52b0a762b5a0f6ccf90a662b5202dc1f703e61e442df81e503da1e7c02d83eb0906155c261c72b294d016e0f281f30b1e35dc0388e1d03ee07b43f184c30aae1f9c75b812900b2016c69a47e7847e021c6aa942100b23aec6d880fb2c911f8e3f387e31032250a3f3c031129230cc689458f80e238746bb81f703e616fc0f281ed0b1e155c3f3854a8fef0164a608951299d1f9e37c8031047e021c02c801101a636c4a289421080e3ada2c7c7910b7e1e7c29483538e562f3210fc5fd1c9101f60b3858e80e301c412c85bf043e350c2a58bcd1c02163c7aa8d8d005e01642fb807d12222bf478c84e52bd63cf210fc0710f3e09643c88724829314ac557407180b2096410f8d4300b608fc04380711aa63ada038c1e504b2350c10f805b06a6052411f80872bca07dc0af80711dfa54846e1810529b501c610f815f01ea00bc03a87e70ff208fc04385bd021a) (ReplayFast.packedGroup 6 0x3c9619386fa9aef05f46bb494386d2250c1b14f1d82ae229278cc34f160d3c561fa901a9aef07ac28e817b1aed3c3610880c102093c065dc834f161d3bf67fe840d24f93be622988a69deb518c1b4405b806e016a779c8ed0c493b86a5d84cd1af909561f882549daf06a42814ec3951a2f1c5d19493177932762329536968f17dc4c64345993a0d145a34ebf981642a270ece1d07c93aee1ea83d716d525960f589649d6f417413f91569d6b0a0413d907c884b137c2124ea9a45a45ac14090909d3345448bd4e9783ce027c39d4b37964a0d3459b4df19c9a37c2742c34516492cee19f834b167532deae389d104f632da73dc4cd12052c8e19f834b164539de843916304fa474273ac6590ca61a5441e8ac30ec60b6a733c33902fe258419a4e5fa3ce427413e917684cb09942a14e5786f21cec014818d02420bea724d6391c9241ec13d905a9c9309fc14091549be3387c6d9827d1ce919de011955081c3038433b4a5594aa37c48294e41889e42e271cc45324dd2d462d08b508f5f1ebc9d14e35818238ce6af8d329c631fdc5614e2d8c0639146418b4a9c53117c228845b21452d9e5b396149c4b14a420d8cee9a7734ec1b2480f901e5782711ccdf1066388600e83e89c3b00744194e198a96107270ac72d2cee17ca708c6f10c4938062f98c8b8de2322a6fed1fb2bce43126f8ca55228137be22d845d212537968e9908904fa45926f1c377031925664ac955d16ad2dbe2c28b6e9047185c4118efe9bc317ec4c64ddb9bb61034200923e9bb73f941ff8ff09bab17ec0188ef2911b114c4464dc7881a3e926e1c3f507ee3eba0b8c02f02e136fe200960a911b11ec25b888d2ab536ee081850300220b726dcc63f011611ec97d847c9b6f0efc60e4cc59942306a3c3c27116161e1a4c9c01113260632651c5072cf22f3a573cae72a15326e9958aa0918f231c64d8347198d2b9e1a58351068a328a56dc24d19492aee5738adb15760c045624ca58ca6196439f8d2499071da4321866897d333945f48caf28ca3292639c2c706c52b9e63982ff060a320a55ed67704a125565738955157a2b1a4aac955198936c632293089b5b23b417b4da78092596a6d2c1b10319314647682fa898f31442638d6a9b4732f419d49f3972a44f24abc95713e52db665d8362922b010448a4481890216842c48b6c9b3738cc9954cbb86ee065c0fcc1f9197536363d081f10a492c0e58187869b1720f43914d87889e42da6c1c7a90cc535fe9e087250dd60942452c0b7114935563278d549afb1d3473b4d778f521d3a6b3c65f0cae23b26b1c5bf27a12c2e00e8b0a9abb552c99593a49aab0cac1394d538b824e3a21cc4392611352624b8c1e8c7b18f498d4d438a22152a69dc91b0e9d0c463e383109a6b57fc1f24d338422070a695c795064e0bea5dbc2550b791dae3b58bb69a5334dc2644d278ca61f0432c87691a4b23b40cb4d1d8f2a0c9c17b4d119a22105a689c5e7271d344620e85452b0534163df858e99df14a4aac4cd989ea13e48d04cd389ea22aa668c8ab09f22e7a65ec64319771d1c2f94c999cf21bc42f94a0b8b1246224e0ca0d13820bfc5054c91acde15420a1c1430dae14cc6684c8b87aa1892535c4a11979050e29d814294d329a44f68a731b0629aa225cb511a0a33fc2258cfa98f71814ada4925924a16142c48a6698c70e7c4804c4d893e294a61ec4e309f2430a619c5c11853047c9c74beba082412c2709042976f1dd40cb4bafa1221c0c84a495592aa0c0c63a4b699a9216845b44b738b322dca5cec4f909ee4a625cac4ef09e213ac94f4b8b86c20da43b98961100523b637986ef0be514c6476853096d71d145b1c1850afd2d7e28893ba94b34d1452c464d8c9a065a5adc6cb06d129662558a5896971c5c38e81969693191c2f94b0b8046056a2aec4150db10ca619480990ab92c0e194818c95f31da43b9819695c31c64390819695632d241a28c9e8e0f2ac457092850e0e49f2570c7050e1649fa56ec70524d12b5e15e8d79080e3baa566c6690e7a17ca565cacd15964002566cacb07ee49aa565c3f5081a3fda561c83d0e492ad605680a913c12ac691992310e0648b209fc7050bee04fa54fc77f0f2a189439f48b99f6a46dc8d690e111724702549c7a90f3219a2548c4170a261072544c091279a09c2540c6071a41262e4c5909e94c738449134a6184720fc420a82ed148f1ea42f94a41811e4db2512c50b140b4d742d948b9806622e24f9c23907e2063439d85bc93df127451649d783d207840e249d38f2a1e2c39249d193a23e8c206918293a30ffc2008fae932b27444ca8b4293a30d341a58b568a2b06d40d5818c85e31454178815a939712fc99485b0937726ec1a6834b16d526ee66c8351168d26d68028c58935f0fec77949ab8c064cba4d3c10d07dd268e27c84c0933720f411f49998eda16fa4cbc04508e603224cac3511975264e28983e2932317e46f2498f8bf24c6457d498d80aa185cad0498b8e0a42824c4c03300e61f84227930a930f17d4064498584aa0942459d3310e52180c41e4785a0be1c148304505823200a2281c103020206320e9c8c3117e22b445985030a0a1e140e98564930728544e0812f13b926064fb89f3060228120d0c1a1267d25fe335852692fb07ac0f181c292f7007c26849778e8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x376c91d909108ba4b32988c25b16da38e4158868b00865a3c2a88ddb1fda46d491d925918324c423ebc2b10d161f5c51b5065a0ca42529b4c09708912b4e1828ad313914d7e4e184b1157546966ed87d696db2db48d2841c9d2f07bc74b4b6d882e10749a8825b0c0e4bbc00b8b6d089a25e4abf955096db096c30382af26a2105c20e86950d260fac345934f26d24c642a582b100f60f54288935f16d94da612d868b07d64d449a7860728a60abc20e854b082e107434a8693056201ec1ea850b0a224d7c3fb8c6f19763a823ebd3690fae41927d9c02d168d1f5e07d8fe50fae3eca9afc2b100f60f543d950659ed64224019935f20c94da67f880fb21294d8604b818ca6bf185c84a899121114d6e4cc87630fc640129a8d4e304b54d3e1f882bd1d9a1f5c6d75347855202724fbcb0d014e27da99fc62519754cf628695d297772eec25089fa92e7011caf848e592e62392997c65d06d14cb64aa84ab138546962a582af1d9e2a82479d1d923a6469459a875c918f231c4795319a4623f8c91291b3262300cc3ae530b806600fc7cf52fda47a45448b64e398a520abc97e930b1b2e4cc43ec86e91c7253aa97ed30b25fa14a498893310dd207b2988cd97261714a420e5301a71618b297ed2fd247e103c7f252fd880610147f84ceda60a00641334bd58b821322535cbd514d507ce51d84a119d907b60f981ec8a7314e42b152fba47656548b54b5996b202b405489e496b32d640528a488a37146c6144b41acf22d02976c11d05a14ba623a80ca952b51b49124a8f951e2a5296fc8ed05f12d0676783e11682187c17c529b90663922077c68701dd402694d903107fe402294dc40d08024a6a966d1b524b242443eb923a81df03bc15152c9a89617ca569c4a115a54a8e0cb87e30ded2cd6019803d1f0d237646e95128d934b2c3388117022a140c59a46c3876a02fc02645cf8d92173c3614baf975e425a94bc1b917fd079608081e4a4c3185c28051ef96ca32b28a9c29729f144e62c88172a1ab0ac45074ec38fd212d40394e418dd24cc271cc52f0a7e2aba073c0e7266d1f26090833888ff1f2423f4649823a0b4a2bac2150f8e0e52223c649088e15d4244818c96df164424649338b3616645b7473387e2368401f95fb1b9913ae964873309d644e2399d2c922a624ca38ec71d0b7e1cca276c4ed13e52d962f58b64982b535c61d4c03833625d25eac4ab092e28b25e3d62721a92e662fd8a718c2e300a52eca71093e12d452e40778a8a01da479cb99178e23cc7614ba79c72427a3a7d03f08a6442a399c74f16951106173832503190e0e6108c1518ba2cb422087330b420e0a4ddc45d1c810d3e4dd8bd5174e0d3c58a5099a4c2114c84c51e78eda1d8c6924f4987a210dc2f941b789224eea0d6c1b7035a06325e5c49d179527364ca8f488ca3273425a8650a3cb1e843c987229ebb06cc0d4818c96032c042a54a7194e2128469c4b3f892e2f2a08ec11d1eb92ac659f8ab12c75478e4c78666a3c3322c39f4cd3851e19ec3124b9f8f421e4c39548ab973e22ac27b8cd2a3bf1bac3914d878c061ea43b186628aef15dc6c34de3824204746f182cea3bb192422451cd904a3cc28dec7bf0e491936a0885be8c93192432651ad895e3382578d643290a12745784d15877e3082527d345149e128468a51a7ac9e47ba751cea3096a127c5094c4f892e313a8c4cc4b093e31628aec3050ac5455e11f8af9002545561a8834b1855453e3ce817316e94506366823e939b275424f89cca267193c3258b4a97a32f444ff511b86f21bac3d45119988a12d450851178bb64cf285bc6670f7e263c3914e15a7ee3852851c7bf15853c067808ba0a1271efc3bf4d2586f23492841c7bf1b1541f6862819922693d5629f8f54a0f7166c2cc8b5684f305ec13c50758f2a1e2c3914bd1896a2f42838c79d0f2e1adc2c8504d89b64ada79cc7bf1e713cb61df8a2e96cb177c33149eb96ca12844f545738b22124a2b5c5730ad611da4c7c6030eda1ea433242f187fe263a032c06505e120b6200882c81eb197c07a421f8802087a0b8c4e502e102161cc80848e1b081c3864b239646501a6eac3fb1ba92e762788b9c815f00d405748eb81c623aa442c6b31e5911ae3e18884851f413414740c788d6031a136ce6304d90b7603382dca09b0ac403d50418ad2118c2ee84490046177c26750058cb2194c158807b0be5095611c8254912f00cc44b4f4b87363d2a744c44f20992b8e1ae8ae28e1b14b4386476184061d8229ace89179d01c629a807094d729ac5154c19a476113c9254b95a122114c92544ed89ce13b24f9c9f3172a30624f9d299253a13dc88c44ed89da27ca29bc53703e538a617b8ead0e7536b66d6822505e5302e7148c0a99a7137c66992969e335544ae08023264120de75688369bdf37bc78c845f21111c9e1cf87269ebb04840c64f558a6e2b7a7a7c6ab066d3c666f7923c870708043d8838291ef1ec4a1f88f69d7f17044bb4cd184122b1a13cc09904f12e7e5cf8cd126be22aa6c3c11f04cd302e75f8c0b1b0d37e63748df89cf34a242b147b38cb21f043d9873f1cf12b6e3e0823907e2089456d4c999932065a1a4cb8d1e322dea0ebc34903ad3d265878bb91e422e8279ec79519313ce641e8d8b0ec6065a796c327059d3ca605b80bd0051) (ReplayFast.packedGroup 6 0x134c8bb52879232124a84cce892131286625784b11431455e1bb82cc8b0306142c044398052246421c4a318c3e51aa516ca2d14613cae7959156a50716b450b526186ea38e21c5c38b0f950fb615e83ed08023602686cd0d07fe100481c4117822e072255bc56329662ada908d10702c23fd28f0c3cf1d453b1e2a59287062d2c0618b8b01126d24b692883c712592dce76390dc96d32da42cd8b72a38715042b15065a0ca12a49674e399c7232628d7c13b18c9469e6328c30836f06dc20b4117827a045c0e351a58c8e089c311954b197a3492679d1a7095233ca8bfcc2d095230da326c64d0da9456e9d2931b2a954556570854a9e4330ec60d8f21164d44c628584cc94b3142c9dd4a4f94b2293a88ec313126d446619988aaa16713cc88350aba22a13d49344937926e152a1ecc3d90051403e6288316a01307a40f081c08a3b025caa843fd87fa4022198c2e705d20cc428e818c9a1b403c20692a0945b127c25a8a2c99ef343424f8cf6a14f0f6c5e74f079e0e065a48cc0eb123142960308492a0cb241c9688ce6a09b0b249d5500d892603ac4d450078f1e4baa7d9cd730bfe4b54a7087dc85ab047416a4ddf8f1a377a4f1c49f13c53d9e9de95c09ea70f6c708467789924e3c33b8d36880b0af409584050806365279ec4b5141d3a2622e844f1d11052629d814887fb102c1fe840920192ade6158c610e1a2ada783c2550d113c0604f866a9dd33df422990249db711747a0906a80b301fc07980589d8b03ec6b24e9da35e46dc8e1915b23513a56947845321553a2674490b28d67316c36c86b329310cc60c683310c913a2e39d82fa9cff142c5ea4e7b8e823ba2725c2b30bfe17ec9504e398f2e478226dce3909b6392a73ac5c127292e4e90891ed25263d9c94644bd972612f2725d17f230938e68d092e3230138c676292829c4345dcaca92649c3f58dc80384dd201d38369908bc09bdf31742c48c5699ff315c2c38c3e97274e8467f84f3172533fe9d0904d2539319e2c2859918cd310e2cb858518851ac63c68cfe8667510c5cb8332897b3c1c25e929f09aa4aea199c33506661ac476d422f845e44426f1c17d0af5351e08e896099ff1e543ce8c9899af299425a8d46998f2e5ca2192f889b713cc26d9196995730845968c5d18ae08049a4940c992b1324a088bd4990f1c0c82f4c3d8f2a1e743d08c988137191404d4beb9bc60b425c9c4dd25212d3e3f185f2968b44642548caa967755446054aab8ac62aac1828c1e928f06bc4c3464fa57a4a5489884e122390cbe327832f128e0b522c0c7450b012cde5f58c3d214a42b2581cb3b2c322d12576c4a1169d2b9e02a861726012b5e8aa8b3695771c2c8674ab5807a00cc7c447ff98fa32bc1808ce8812b02543ff4a8b857a45440414a6b86a64b22515c0191c19265699b8b0291e7046437d48918c0e096a1aac35526f51d2e4aa89c3094e2aea0b8c7050bee05c2395c0191aa519ee28892a2843308647104679932a3c021aacab506a9182e64a82ff19ad118630584610e961f147a992750dd63b3c0aa81510e561c9433c8aec88c3182c3a587c5056201ec230460b8e96182c12d867b0e961be4158807b0d161a4ca718e63055e224473a885d0cba07ac0f18377173e539c7358ad71e5607045748b2314d5224612d860725de006400a82af1cc6538c349867b0e961f1471c82b100f62244b3e872529ce274c56186e70caa1914479893d29d523ce20b8d5307820fa451594410b62302a448c74b0df21a2cabe87f703d6078c1bb8ad703821f5e57393f08cf71d2c305867a8cf30c9c2c7867d1a221522305c6eb1ea61f14392927502a22bb433c86ab0c16096a33cc679097d19ee3a587c5056201ec33d846184b61a4c13686071cea4bbc15482af06d20d8c00b801902f620cc4b084611c6119ee3a582b100f619ec12d87d71cea538cb3147d784b619ec226860729c6224233dc74b0df20ac403d867b1cea1a2c54582af05521d2c37c867b04b61f1415886930c0e538c7318ddb25de4694832801700321f5c419896111e61f7c13f93f08cf72e4c15e4679856201ec33c867b18c531d61f88eeb2bf6387a56bc3f11af22b5c7758e9500aa18c430b82d91c952e4e1f88d7524c23b32574c3d107b61522515cae9145631d417f8c87172633061a6949298eb2a3456f834d279d28ae5158c75197e33045638205191b506ca3b8f4495d3331c64682ff15d124263d8890896db027423b4ad599ee12845224a8ba46248947f184072631287e4ed84a11625055e0ab8a1e9443306caa48562943f03b4ad947d7ab7e28323a5ce3916da1f5c157874b14422a2a3a5c2af04b6181c34a86930fae2db471c82b100f64d4450f935f06f23b3c2a790091d3a3a2c56a80a9214e43143a58a930c8a23b256aca2914860c144e44a1f96da096c3eb82af0c0e38e4158807b0cba195456a8ecf11da153c17a900928a64dcc50f4ad5957615448044a2187f23b3c2a79008943f39ec47bccff15aa0c1465947d784b62db471c82b10d160abc34986950c0e376c98892cd0a9e1f5c22688f7234a27e23ebcddb056201ec3eb96631bde25e454986451e7923de3458e39259a153c7678ddb056201ec226865d0caa4d3c83291a5193228845148a431392291439781450f6a08241a688f71cfe028c7d98a1ea59b)) (q (ReplayFast.packedGroup 6 0x4d244cc429d8cee3d9a0d6c41d035a0704626877d082e2de415a94f5062e152c37a81592cd6142c57c83bb053a22ac09d81a71b4906b620e81c116ca23143e5892906c60da412b82b5082e0ddc2a58317126e1bd40ac966b0a160c9c1dd8197053a394c0d681b1115524a60e08c4c918b07045bc48afa0d209f48d4486fa2a2336426d939516e50ea61d4915110f221dc47087d310de468ca6f915e90df18bc2e986170d8a452a175cec70a960c5c17585268f630f3c5b747338a1622aa2b3cc8720c10e1e51684b51cb9070603d82af0d26107420b8387038215141ea8a61062d070620e8929115e0e1c20e86930552096412b82af07d621bc38c84bf282a1a4c38c84bf0e3e1be4329865d0a521a5434582fd038204a409d893f257a316c2b38af9057a1ccc22e8aa91422307464494828acf4ed462195df08921ec46db41c18d261c6425f871f0df21a2c5388e7b15c2159c15e8eb90a8602840e0877d118907060f181c1164631d2457c41d115e24a6189854a915f0e1c32e84170782107429482af05fa22bc52f48c592520d82457c4ab187d21be20e83870cb2194c34a869304ae01ec93047b1856626ec52a90991ae64c9483b88190fa618b430b8edb1d390e1e20b83c1083a14a417e8c0d06261514600820f070e2f1c45793dc870f14a417e87b1070e21ac43788ad118a3d142948c552836301a600c2af1856107460685450626105c1e08529055e30846008c2304963232606cc49082e107434a869304ae0abc70c83d5126e0c5c147837908292f1e606941b18c129c65e39629006229c2624c41d055e312429482fd077e534a538c2b314e1297e52f8a2e92c3455c4b052618a96498418b4947819601044a34b4f8f522d3a9c5c3bf16f54dee1df8a0c96f30e2462641d7971a2c1c0eb8b7894bf288c52f948127b929c65e3864f14e2439a33dc6430cf61ea2379c5c125451a163798684a65335f417493289593005400f8eb6957f2afc56446bd94ba1af41dd53218f523c1a98cc39f107a1a12975c25504a149ce37592eaa3d7125c2558a529427125c509500b827a53c498c4c49a01630fc2cc8c48a017165c2ce8c5c9e4720f49934e95a4fe49cc272910e937726ec74a49eb93d60eea04bc0970ae53bee88990d321da3e2481f85fb117537be3f4800b00e91c5679196ad0e361c543d44c67a01603ec8544a9798ce37ba530c37914c1259e54b8966800709ec00144ed8a5213b2679d64f19e5018677d806089d714a42754f258f163c928c2c0ed28fd3d4e3789184994b0d64a2a464b8d063d4a150c64b0541141611485049693089c5a441a3834601ea263c5df098d2626200898894c31f0465244ef845229820b1c4ef02c5233630188cc9e4b1e5c7924dbb8f4236ea499c933295d47868f590a0865f454c1974c4da716035c8f043bb877612d462651e1968a4e2c239860526f647849cd82a5273e14e4990539fa82a11ac690539b968a4e2c15a846526a94e5e75b8438a717478420e51eba3d609f48bd537daa624dca74cce9924d14c867249320a6f747845a2937988de107274bce9725bd4a1e65e94989ea3439c5e394ef2c512a5e1828a969d6f0f4c9434a039ea2280a75ac4770822123272fceb51d6e397a780c1e703de3c029bac8ed25d52cf619f8b3ca6e7401c9e549eb93c6169452e49e393d612d44f189eaa6db411c86684e5217d3e6e7cd8fa092df00dc4b7536b9f5a3ec42798fa290db21b40e353679d4241dc9f85361a83e3a8a9afc1ef29214d562488ea2a6a32e342d08b06a69f095c07782b4a6975ac42a551e1968a4784237841108ca4d2c803848d1d454d2e5a291e108ca1044302807b16ca2dbc75147c985a21f2416751e18a96478420b5349854a57ba990cb89096a27c298cc1150a4d4c4696c9240a6034cac2a54b039606586a975ce9705ed4b8e25a89da95bb2b7493352d1814e27fa967c64727d65052197c32f032d0a8e15182b4a59b144420b409b81362c2c4d4412185a20b3c09093849d0b091415a4b239646303c7428b7a8f7702945bf4593965a2e0c62c8c3f1842315c3dd8592a59302a44ee42a185424cda04dc09b26c226a267fcc4319fd4af602095a502793ad675a8e5ea387091476745398a72470c55649138e0a244a95dd1712b2a490254cca990ac530f63c68c3ca55f28cc2558858849708345064155849605540554a95952a458a950c70522f14a7e302841ca53b32f419c4e1f9c3e4d9a94ac24d05f14a4e895845320954a46126825a95332f6c1828a98a51f2c941828a76a17b105caa5825a859b04741665045a08a432427290bca30b0f5428f5027a30a3bf27bbd027029a3dda93cd09d01f63ffa151d34b27760a8a8ddc1f50f4a4c228c2c409081640028c1c3d10d06123275fc179013d25962f389651d7d45d63218377261e399c6dcc37905d21ea24a0d49928511ad64a090a0824b1ad40928db89433286479ecf3d186d42ce982825526a9419620689e09b732464612c59126110186246848f00c2535226cc4d909e249e2597d17524fe46ecb1f8ffc92ef114c6dc4907920e41920a7cc0f184a30040a78c228e1b2cbc53b870d164915ee95784532191093e89a92c109ca4aca0c2c9770af6093c0c24e4b8dda235a71bc4f721650ace72582b3230a17dc8c14dd79c6e066c6eb528da4ca) (q (ReplayFast.packedGroup 6 0x4eaa173c2b3056203cc0c48b230e82571c849882f0b0615b420e81878a52112a0add59d294a040c08082b10a062d840ad8cd51522571c8bf40cd800a004c0508259055a095c153810102060c5c1c1811d05ce0ba428185f5019a02fc0148acf08e60acc027844d02da03cc1968b23030e0f5c1fe841d0a8d0f5e2a583d70aa10cb6ae381571bee45447d040cd87060c5c19682e70bea028417e80cd008a11041fe841d16fa306c593834b16f111060b685290a9611040c38b671b6e4e2c65b8547077e105c1e78d4888830ac42f68648878712a46134383862e03cc2838937179a2cbca1b8cd482af3f0c8b940058156096422082ad06261efc1b08257054e0404081800504520c9408e8beb0a06258411d8157017202fc23988130cd600441e14157856217b2002c1030202001427e86e902ae11cc1fe841d03da33220abc36101425294ace815702b6011428183fd083a05b40c38546800b0d843a183190f7e1d44050871915c223044018d7d02da0e0c239877d0cae197c0028545082e1e8c3f186b7115625c42f940058df215242948cc9000a1ccc42940058566151c68689d1181a173c47388ef10862084002886288973d4468a438386c21d0c57088c11006023c6be87190f7e0ac40ab91dd008a0acc3be96452aee112c1f585450e6a0e0a225d4a505623bcc28588ab0b25110605582b1055a095c153810102060d8418b87430882141c3b9943717a635f43ce8a1702e624dc2258d6708e6455c4db444b86c2055c02283fd083a529c66441579c7a055a1c1c2b101e63d442c94331812229ba0abc0cd0122200a055c2ad07060ac4080810301560c4c5b28bea81570e0c5b980ab0202040c08e947b017208a405f802904ae0a9c1a480a105620c5c5b2847508e60cc4324937d07fa10748d78c3902ae112a5bcc0f31b2e2cba055cb73070608a4158947b017202fc61183130e421c6412b82a70202040c1978beb023a0b345bc87470052055c19c81e701561522611d47b16e60e0c153810102060c5c96b82e9017e02e41738c230a520d2417e82b108e6571c7908475066202ac9be4383855a09645b9838301e60d2412b82a702022cbc678911d1b0e0c5a88ec0f3165e409c22686f908e60acc20e8c65075248445534cf181e60d245978cf10626361e2838bcc99e30d2405082b1062e41d479890270ebe02340b98a6f19e20cd420e882e870709641588b730cce2d941568257054e04040818349286e447423995c7056611b405f80b9002614a417e82b101e60c5c79084170a8a30a46c38f5107a605cc1c1959300512f1612b8936951b0ac454684a923512a365468bc4a42712a45da51a98b3e2c6a87ec0c11edd2cbe77e8b2e991b54446908c8c9f8746dca778ff49edf084487e4f15894a46a25e1c7730ed2195c64c48afaa2218144d88d211b45186e457861a977f0e045d048afa2a222bc5c894ef1f85186e8a888af29de3dba067c61b019d2e8e5d1840d1e292e8e95383f720712a361588bc3151a2e8c0388bbea35312bc5e1515f80ce056a198cb650f960cc2196c2e7065a063215cc2b92a221fd28abc54b1866240a8a5c54b2b121542547c2b1151d143e2878c28866f0cdc3ca90752be925ee4bd83e8a0d3185c1214b758f3216cc286935c8e473cc43918961003e2dd270dce1b0c5d20be5be8bdd186e30444178c1a9fbf2f5cb204d2f892e34ba7eace49160d3d161f88d990e6e38fa779c7e307cd3b6e28394b707d11dd661393b116650e2e3ba838a9d8f01547f14b939726499274ed0cf240a229c8d14e99a1f2492427292429cf752cc5c64e5d8b36166458f4e5780d2096a5b0cb61151217ac5f54e538ec61db49514cd599aa0d226d2c46d28e24c226c3d51d0ebe46242268475045e38dc74c4d69a45648cc270922499b70894034802899b30a9c85e4cd5a7562c8a567cacf18453336304969e99932c9c5be8c1b276630c2646c01325393226666849f19b5321e664849f19a9319e3b98c66960f2c8c5c18b0727622dea63acfb520063f8c09f8fd298cf08e41f887a918a93186303866498ab1dcc3b48af905363c1a627c0130e7e424a485c34926a232845bd432d81320cb44858648989332846134c43987a149a5bcc11d16f12fa65f48bac984750ec72b4b4d96aa12a45a64c0d981a3f7c1ff8fd4981b10342009212980320cc77a4547983630d45be8547164d2f1e9678d2086932b5c1a44b79a5da50444b04b73855a0da2538c2b114e12cfe2fe961694e34d5c6794a5f854e027252ac7950f16361a516d25d2206066c84a475f8ebe12a462749bb866e2c8a4c3c6052b352316b2884a9167d092e107824a8cef07bc0938918836b032c0da8986838319643298ef314c106b60e081ad062a107438c867729ea0ad4462886f15f123160d6841d0e321c840e0867704ae1c7c18a88c50efe1d0c494c4951d45231618a82b529ea1e64437c6871d4519de0e081ad082e10742a287190e4219dca88866716ca1c7c18a82fd07d60ad446289b5089a14a4494958707d21244a00846d10de2a5c633937a925322ac26494011d45231623493548cef544430392ef0cc64f2c6c180150c8a07d46b441ad883a06b40e0958d0ec61db4301807b0a961b549fa85eb0d4a1aa433b831705d639947788d248cef07040d686030a961b542f5958d06ea) (ReplayFast.packedGroup 6 0x195c3b4865f0ee61df40bb80c12862069c786949701c6009c2f7811b027a006c0ff8d8b15f214a468889b910a632c4578820f06fe21ac40086dd028a31fa013d38718b61dcc3b494310cbe195c19e86330092350409e802703fe362c35b8b4f201614a40a74381974a127c5d4414f8562257c8c483810b0a053a1c0c58507010e0e1588b6506d20d8c36c80c1286206f40d382a71e1a22bc23b80e30ac202746be42fb809a001415883a905f6357c153947b1e360e2c09d8211269a071cb22876715c20e0a17dc00505f62ffa1d4c313055a0ac494b95e11abe0a9ca3d85ed0db20ea4108934d09860414b22851d15f2453caf1841714e10ea63388c00871758243028c4e8707107453842fb842204040fb85c6859b01cc9c48ee6809b01342268005055a095c12c82fb02ee0374b0485af059a10741fe954f07050b360bb82fb009a03742d58005056216bc5b2939d055a0b34153893f106658242c1825904ae113417e85290aa20fac1c18d1520ee4e2a1c1c0f302ad0bee1568317000a09641538257059a013409d893f2b0e4f5ca1881a72bc20bec1c181190a0a3c9402485ef083a44c420b43838a0e3b6c26b42fb82763c34af0893f106650c4ac38317089a0ac40798da7056623d463482fb023214147068c6b00561334a1784fb2a2253ec42996751d3a30c45be861b26d606748c5432d81821b22166c04d01821b24002404d809a001415895e11abe0ab412b82a7062e199c2f6817704224d34261810501c614744198ed3285e0f1c2838edb1c4a578c20b885317d2153c76a417782760012026c177002600140208bff122a02dc156804d0a0505fe78a9213175905de94b800481cb0394a55907c81cb443c84d819b24f5013639d8316800b01340728177000a14a429c801303fe13f2002c00501ca0ab40268177054e095c12c817f1ede11346af95e105fa0ac407986570cbe0cb46ef9007059a13f4597841d062e158c591846505f614d461c8173172e46244af824f0b161c32196c65f0cae0fac226858308de1d9c3b88d150566105c0ab87e31ea24e644dd42cd87d60bf40798ddf200e0b341968b970706104415988ab121a112a1c1cf2b16010b368038ddf07d603cc9c9893716463cac208815682ff001407282ad1ede0ac466484af1712309c59993b318b105de02681770a520ac429c84fd0dd205fc41f4177800a03947b7804d054e0ab46af825905fa0b340bb432d8e8215fc2be809d198d0b3615882cd05be160c3af87410afe401c849809d08e22a342a58e4885bf2d9c166c3bf078636da0bbc00501ca3dbc02682a7055a357c12c82fd0562330c1df858316ce1d042bf857d212602742a883331fa90396026800501ca05dc2d78e3282ef05dc2948005055a039412b804d1abe0b3420e841b076614a41b087430ee6195c3f182df062608ec798899b1692009c5c542df8a520c5c7438bcc859b05dc0268005055a0d8407282571abe14a43a187730cae197c16682291b160c5c67794a70fc63a1a166c5290676089c6c583170a0e529a0adc15b161d05de0268005055a039419e8d5f05fa0ac40bb8b33164a2cb424f8381165616146a88b3082ef0ac40bb82cd1aa20b7c5528c270c4e30842cd880685bf0e049d8858b18ad0b368c48775276616e20bbd38b0b362e0a072c005055a03940bb41878cca191489c40e5abc20ac43af80e9269a061c166852901ca10747988605267205ca166c2b1059a12a459942cd867a0ac4254859f1891061e5948b7f1552061c294853327f231020c3cc1d276630fa0bbc2b122fe033625284af188901360028259009a0334a3d415b895e2c6a066c44d055a3dbc1a4801304ae357c15880f302b60faca88815708de0a2430287f51a42033454b8e5e82af0acc0ab832d22a2451402a8fa082b73dbc1568a7906920bf4158815b0a52365c4ad90271e6203a461d8c1b25ca170ca068c3482b70d241588f212b8e256c23782890c0a4dcc0b940e5862e563c5e6404d800a0a9c12b82ad2bc209644a1836901ca03a4026947b02b60acc48d82b101e6256c8c483eb083a105c6888f510e4239fa0adc3691c6611bca3d40cd97062dec5c69493150901361b48e332bc2250c07481e106c6357c15883171a560b7ca3d891b071603344a6846f0099033616389510a0e3252002c25905fa0ac40028211018203341568257054e04041c18177062e1efc9da951d030e06ac6ef9007216e15dc2948cff02b5061e1598211020205dc1668e43002602dc05e80a101e6140c582866b07ae160c1f5841d0e6a061a1b6c1730ebd05de0098101016e02f4060821105621cec281851506da05dc6ef85ed297d0e0e08082a704ae0ab400280cd016e02f406080a104b20bf41ae8ed707060c4c1d482b3042203cc1eb83eb083a2a4420b852922be047c6a08cff08950f5e158882f07fa214c2898548875302f4060954087070ac418b81130e750b9eae38cb727e10b361668beb02f61d1c5b0833882ff12a457f415b91563452066c00501570ac4404400584b203cc0558005019a1be415683130f7e095c15381010206056c2269471017202fc23994371a8e0acc009817f19aa00a4027832c82ff047c1738cd5164605fc54442e78566571c0ab8f510751056e081810105fa0ac40ad85ed17d5056ea8e959d0142056c04782e7286e)))) (q (q (ReplayFast.packedGroup 6 0x46c430b8fe1081a17ec486920f06fe1a2c3168e6111be0a1c4108d7b04f609aa1bfd2231fc2087c8b08245236210342fd839d1cc20a1c1bf439da4463f8410f9161048a46c4206803100aa0dfc14388811d8620a21bfd2231fc20b84879821f22c20914206890d241e001415a943704b6473c18a827b189a0dfa170c21f22c2488c12291b11fc2103402a85fb28ce185ca678aa30aae205c40c8161108a1f4c9b8862d05c21b84347884c860f18142328664800b488c002921707ea09148d880f3043e45842fd94ef1fc10016911839d242a0c1c0248fe1081a00121cec0f3048a46c4911821f22c23abc1ff8fe1000a0c0cb05908508b6151c9104307a4460c1c2068fe0800b087c8b090f3048a46c491185fb1d5e3f8402a9467000a482a183c307243e1044b2d430b913612da183c0f3048a46c49118617043e45842fd8eaf1fc200c402a80730fd6237c317839d0df20134905430388ba03ec6df426ba86e473a122d22306060a4c8e78287043e45842fd8fe104ae482c15282a7048a0c1c84288ef04fa26cc40b881910561f4c13585d1081a18bc37c8862860f0c0c153825724163f8414991cf043e458418390f3061609ec486920e86170c0c12b920b048a0a945bd8ee515090c1e10f916102be0a2c3db881f031621ec065844d078a574490a43039fc21b7c8798303210a488c10f916104ae482c145815f103e20743f4887b10ae243c90b954b06d64e9418382d7155e0fac90f830b0a5a353236fc303210a087c8b086df04fa473c49f952e8dbf3f8412b920b06064214409821f22c2488c6bd881f10f61fa476c86de90270c0c43590848dbf485c1b593a5060e0fac90f816700010c1e10f9161244617ec1b593a507d6104440943039fc2488c10f91611d5e1b7c18194cf10321f4c40e8857103e1fa440b93030062483c2fd86c921e62104a92921704ae552c90582d702be2a141a583068607062c911821f22c23f8436f920f299e207442b8841034a2a249e691cf04f6095c90589152a962ddc90b938306062a1248ac2d726562e1448a8e7927e2246e37591bc922b0df4038830890833f8491190f30f6e057c12b920a8f6f087c8b0803b0bf6533c98b881f00161fa420680748dbf095c9059223043e45847f0833d0bf62434879828b02be207c40e87e910ae243c90b862300d2552c1b582d707ce2abc183830b07d61b7c3db870b28ce00040299439108124360dc8eaf0d9123be040807f243224848e7421f843e538c842421fa4463f8412982592416035c90a8e6321e6057c2fc91b100aa087a220c2590881239e12988c184621182142c28508ea1df4a3d48898efa11bc333486b81f63f82431c0fb1301204e57d9214901354fc444480784f60a048f894372159200e64c8ef290032df425889f08feb065c3ea947d03951f6629496b317991dd65568563060a308239ac91927f51cce9ce85228e4f12c4524472180f6006400f95a5123d1c3615a829904b5143e287818c8dbb0abc18b46d980263c7496e46b38f3a1e944c790068cff00dca9d89b28cef0ad430dc3151e25173e2ff951f264901c654285cf171212d44f880711289173e1578a85056227c43268b7a8b731f1425d4593a5a22ef2292cb8916fa12cc4f844719c9211c2290c5250a421e343ca857f04cd0bbe13e91d885ab0bbc16a4559975e2aec864453386921c1a295cc2d0152283a238c1c901ca056a0ebd229245648bc2ac922483a708e41f882252281056e0ad8b1b0a564b8a0adc2b102b624e423885b903ae287c58883b503a651d421c8a2b0c3514ae2388b1505622c6c0ad85b9093e2c4458981d301d216149728b1889771c9437286e7051d056e53a84bb02b62c6a25dc2b10cfa287a0adc4b513b60ac458d815b093e16e45898b1101d20ab458684bb163a15041828071077e2c5c1e795f30b9d12ee1588b1b093e2c4c1568b0d0cfe1a0c3d28939162a14ec25d82fd004e0efc4128e5c89772c3449c8c63163e0d24a494471961e056c258859283a716e4588852b086a2c6433b81d716361ee425a89db2d4211c453a83c1162e082429985c903a612ec58a46778b721194588452b8b722c440b9848d13b60f0410684b1096a2c3c58d83cf03ae2c5c2088b150cba14ac58f9063118622b4a0d8b0914ea14243ec8b1c83af0ac44ed84b10b7229d4587841d161e2c441588a1f082e0f3c58b82b1143e19f41578b0d13b60f440eb8b1d0c9b05acb3441d78cba14a449c828f0f8a177c3728cbb03ad186e2c1867d1272173c2f7c43508ee305c8c183b30e89173e58c8585162916e625484ab1636164e15889da8aef1914765456d84ea3bd22b0d341004d157e2a082091a7e05a22a3c1bb03c914d67aa8ce081c31b84070451d841e334228ac7bf03fe195c39345078dd225fa262c2ff1809130ea98864c889745f4882444184a61182219d33726110f5e31d855f098a4bd421943c38a26457a1d4c5af03910e2e23793728707552c852825086ff2ed425a89f885f707a433b4177a05205347bc40a3944e28d453980a313b1055e92883e4829f13cc7d941459e1e04a67cd82812831009e17d844d009a0c4c1568005056203cc7318027054e05dc0608f0d01ba038cb0485ab0b5e095c4198b650d661f7c9ce82e726ce055a013c00505f6013418982ad02520bf4158833d0706) (q (ReplayFast.packedGroup 6 0x11f2225c40d0bf600c402a93a7095a56aa122c031081a43a430b85fb04560154225904b01f626349d380730d160a043f0884504820a1c122444ba1d2112ca8e911e8897103430b80550f120c0c121824120960b5c14387932b2a3cec28091050df20c5c225943704f643ba3c9c0550c2e1e2412082870606412c20685fb08b644f4a1b828521de445413d95bb274e12b640c84ad170d1e2602a85fb0062103441488450fd221ec46a807311c612b42e2478784a643723bdc8fb22551ce602b89c729fd1cc61a495c68e5703ec734434193ee029c1a089f48e134fac59146e181f62d1a36fd205219e09f48d146b18f820ac403d93bb00d21afc33e8d2505522612350c7310b121eba34ec4b129391a3e0f481e103851a36a66891e8b4f0d841b3837515f10f2e99584ef1d9d021e983930300ae11ec04383ca8aaf19ac6214521a7760bd2269d54b1579101601480110cd626b429043ed8f8a35fa0ddc1bb2622497a0ddc1bb24a6138491e41bba5b2137491c41578f1a1e543ce87f4826f055c9eb81572a3a0af409b840507da134c2d384e12a2e3b7c0ab81bb0aad169e15e80a1010618047778bab29ea3a440798d0d04f63d122abc37706ea2c8a269c1570376547415e840507e2010426982591da23d7c6cc93e51e76113c79b44d397560fb40ab81bb2a3a0af409b840507e20de41ba804109c20964a7394f527ca03cca8b8ec11b123c9c741896d00aa127c4c443ed82ae0284a8e83ed0106134ca8e82bd0bfa06ec09b840506ee0dd412c94e729ea03cc2ab8d951af224146ba44d3aa3a0af420283f104b23b447af893b1b310fb6a8e82bd080a0fb426084011b310fb6050951d056e0af42d3951d057a134c226951d057a00fc0ab81bb2aae2074470953d0fb9055e050951d056e0af409b840507e2055c12c94f501e60fb46c88f5b1d4e3b247ab8401027d0fb61f883ed0d1a36647af845b1e751a361f885fd09e6155c6b88d9507fe04fa2abd59707e10fb61f88ed11aea3b342798dca82af04dca7a951d01420adc2ab8405026e5474050879b0f4a1e4c3bf947b2a221134060846d151605cc1f5815707d9184e06b825a826f04dc1f882390ab3547423041378f260ac42ac84050f3604dc3bf87a503ea364c984825917561a2c1f8837706ea184c2268473057a06b41738eb90eba305477546138562578c308c1ad068515660dd92e8880b08dc20244e7aa3a06b2202d5672a3210140fa813b09ce53d478692f30839139e49f82b1132e1072202c3f104721014095951904b510160508ccd010614a42028ccd057a139c2604557975607ac1ba81b91de9139e27384d500822b94a788f3e86af454474484c0868f0d5c3a893f1068e0d346074497977612ac24b89fc85431234150848e8a8f0a4c12d452d84b60b94230451f8f860dc225bd2311fc636d476391b2887b2b74912439d9cee2a521bfc2b114fe39f41828e58830f0ac40c34371842a0e521b7c56720b5060e0098787061a060c4728be2864300dc13e9570863f367c79c43078c8a0c1a131c26311950b560c6833905aa065a038c56300e22e120ecc66f03b10c763bd91bc861b2c2c04a42e98f1a0ba44b043098d320c32162c4750eee26ac6f995630c820aec24c40b588be0a0401b847b010202d43f687f1260e207c21785cd25a90aee301815d0fa90a4651d84ab19c109ae80695c082db1194a0941678e564c120b2c6b10a3d05763218acc821f0464114894d03624bc207bc609112501d61b593a480030a2c0af887f0001013e301885b27962d2cac6400da99e205c981881f0fd217ec01888190fa6549440e8857108610340028291048a09ac006860f0ba61844309804f00e601d407980fb01fe03dc15a821f04ae3744858837d212e552c0ae82d706120b0416187090632043ca0a931d063e4202027c00b009e0b0c16282d706320944a0a91ab04fa41ba006c40d0522091413594cf102e4c0c40f87e90bf600c440c87d32a4a21ec42180050aae18b40b3868f0d1a0e7441390ff00020034005805100a60dc41b78319282a0aec16186970d3a1a844688789115a2184284816504fa2bec8fa91ab282e0c848f8862306d62ff40b688890c0a10f49dd4165906a0dbc837828304ae0c747b0816510210aee1b78221057652b437088cb10aa1ce43c44371857e0b141b894ad0dc21a846234291867a0a0413d9081282a20cc04e92cf013242ec4578f41100d059e206824504d60dfc20685fb00620014a678557102e207c40c93030fd221ec3e995250c5a1a341ce80010522097c84091f523562bec12b836b23e2476c9d28167082247fa1ced4cf102e4c0c40f87e90bf600c440c87d32a4a103407980fb095a087c12b8559216245441b590ad08224e92148d4cf103e1fa440b88430bf643fc000800b00a20afc148885129590dfe20682450bf6001412e94150632533c2ab8817103e206442187e90fa618b4346828d107620e44278831050603ec9a98001001652b415f426ba3c22f1c04e860524e23d049344245881a17ec12286b529dd091611c840d0bf6087c07994ee843f0ad41c4825a800b087c8b082452362488c2fd80051fc200c4206805504d6421407d935306064e9c4c687e1242a09f4140868b108a473c9078f431112181414382e1a73e0ad2135c2e121e6087c8b09223048a) (ReplayFast.packedGroup 6 0x11dc04a8667150250dc13c85290bd209742c186e303f608542b0825b04720d246248ca117b630ac337828d0f5a4fa42e442dfa5a617cc12682d0812b025416f87090ce250542f487432126191c13a801d1c9a005c378470985be17a404a864704ea007472685510e12566c78d860704a20136026825a8e13191c13a8099013a4f8ca0a801d002e3934a1b82270cbe578423b8411009a152c62186f1172e4b3a378c7430ee62614368d47904b50b7e2f48529286e0254a0a846b0c8e09d404c82790ce2246c00b947904b6093404e93e30da2181432f8c0b10b20b7a368c647044e17cc16493008ce317a47268026812b17a404a8379004e191c04a82750efa4b3c04c94150592008c00b809d06f209e433892f7082e1dc43b38647044e1f8c2f9865f0b66289499946718bd21dc464843c3987a20f42a740958efa50dc13c85e90c8e09d4a0a809d259e005c04a92f70a9213343a485b30cbe4bbc2b090bc812b393432382750046005c3be92cf013a09e429485e9044e19c497b86d10f320b4492d94112aee1cd41e18095042a009c66486f118de12bc60446f1895e3162368c0990ee2191c113879d0de212745ba42798c8e1b44153943704f209d449f96668da30a9c36846e38c8e4f14b0046d1a86e084432382270cce20cc7269337002e0074b008791123d1ac63238e4d13291a2672689990d560a5c96745e9854e0b8c3018d210bd24fd45e345e9844e180c3df86470ec64c641cf8255178e09d400b802325de55f4189825a8ae30ab451b82af096a339a2accdf1010609fc70945098c0a0c1c89c41d98f5a0762280d05f22b209fc83c449d8cbe1cfc64c44338c821a221efc4af17950bbe177916e878333dc24e84af1a710dce3028c9c85cf0cf40e4834e838b19f43e281ad0cb61954232847308de20f475a9183237617bc3718cbb0e39063e7cb83ff1f1505a61b182e6828f1a0c24691bb028e176c2f485e51e7217942ed86630c3e179c3e28926828f05a4341848d07b6460c0a383fd0bb612440b99309294e03ac30f91bb0bd2179c2f284331cda3e4c0c781c506e6224c86341c58316541486381c50332066c2068efd205e1dac1b44373838a103480f8fcb08a609f433f41c5a0624ab48fe80fb1df1063e2ff85fb2586140436841698d0612341ed9183028e0ff4248817326121564a5380eb055e0e2429288a32535051e24891830d0605cc24683c107b64c242ac82fd294e15c40a381690b06063c15781c50f6a1ee468541c5841a172446188ad096a1ac20c7c1c5041a0efc2e494770a1105a68c18169031e07163da87bd1971063e341930903c207bc2ac82fd0922460c0b9848d07820f7c1ed94a70c4615c40b4814701d607a42f4818f03860714219934f09560dcc32e80c300520c5c63994b68a1332e42848ac4831f1a0c248817302d20ad40c786832612156417e8491230605cc24683c107b6529c2b88169028e4cbc0658355216a43142288373995e33a4568816b2669063e34193090ab20bf4248918302e612341ed94a702d203ac30782b50d1610cc23880c5019600ac022844d0cba2734931899124f905a68c1868302e60abc50c414785fa034452189c9140e051c28482090f6a0dcc45888a910e2201440888bf266a05a42e48a290b06063c1c489d713c11ac656c85091a1515c651e85710d6232d425a83bf1a061974683859919f11ac615784b51a0515c62558ce28ab31a0c246862304b514068f38e5288671a0c2f2809d08650b563018662858303641274245880e17e42ac400d801a447c16082450c0e3e641298259227e43a48828f3b089a113c332864522550916006911f0f26437412282d522a10cc6149896285ab003488f82c1089a1174227845b0cce412c895913d2506032a134cf472cf1091686e800d223e1e4c8a88245001a447c3c982c1089a1174227845b0cce412c895913d020223ec50b877d055a0a9c1989443105d091686e8245001a447c3c9825b082e09a4226915084d34374311850120962bac0818101054e0ab4006911f0f2651ec8a8800d223e382c227845b225644f447d8093142e1914242877d04d21dc42b885ad222a0b5438442459f321dec89f400d9f320b0400683072255003689f80d721ba00346bd881f0fe25474825841f0d61003689f80d721ba0914a8e904b058209f414090ef222a191c14991c50019021e040802d01f6021c727477b84b2095c12290dc8ab337dc004889685831e1c8258f99227e0b0412290dd04b21562160c78720960aa4a1b90ef055e44fc7cc840d0d2a1a4c345825304ae43742fd877b2246188c034954b07da533c40e88190fa618b431885d30f6e211c16047b7a20a437488a827b25110b0688282b100f6298416b836306320b0400292af0cb613ba3bdd13f1f3210343c3904b0d1656a446a93031e0611e423d877a8f0f1edc86e913f1f3200b4158868b081a03ec3c390e900aa185c03987e10fd6211446f82430c62096415782d70df2270c88247878f0e1ede89f8f990d16091407d8dd52246188c280479387fe44fa280d13f0a0210347cc45018a020284115827d050243bc88a8293227e258c7cc836b1c460032280c5fb1c1626cc40f87f110f62bec88f86b108ca1402358c0a122564a4c44c80fb1f31140630282250c8a0c1c33486930f661ac2256c5fb1012))) (q (ReplayFast.packedGroup 6 0x57f412d40b3843e03ec01683f100aa0fac03987e50fde1f84981805926821814345807b03e21e8412c81370256106c05984650c8a0dcc98280172aa24bfc1e88531073e4792059ce4d01f600b41f880b31bc23ccc7468453064102ce72680fb005a0fc471d8e131c561b8403f84531c7e02cc722827f1be104de726821f07d601641f887a503ea1044249814f026e26342fd8e2708fa38aa10fc059043e356c9a08411025636541f5837906ea39346b694f50d160adc46f8821057a359412c8b9f1aea0afc232932c857f016410f93411b2a356c7268d6d07d6104409594f50d160adc46f8821057a359412c8d75173e012c0f881f503d60de43d083751b0a027c2298bcd12aa4724263828e857b17ec13e89b2856f0fc42e286310bf61c2c6b282591ae9087e6ad8e4d1b0235b40fa87a509260fac1f889771b0a053e02c860508ca5a1caa841379e3e37347998e8d01f62232041c4630e3901660418d95029e04dc10f808300b20af46b28d6103e2078c1bd86b11c8a35b46cc827d07fe4b820a7c1370142087c0418059057a07c41bb87a503c61e841bd957b1aca35c435885a72a1239146b681bd0ea2366413e814f1b2104de10f80830a8604dc6ad426d8bf24fb2132cc09048b12bca75421f810601641bc837504b235d410f8aa1048a57e4a73424586ee0de43d0837506c22a841b1831d12f9087e1bc8375046e53a2041c05904da0af401983f106f20dd410f82b704ca020c2a181371b9a374c6d58407027e57eca818dae843f0fc415e823906f20dd4122821f01e6126437c831704b5087e15e94ed00b2091415f83f104720dec10f42bf87e2101c30b80330d160b044c6862d0152237c4108d7b1d89091640283f080b30afc7268059057a0fc420082450106150c09b8dcd1b6636a413d844b2b29091615e83f106060c6c07d845d048a38ea02cce4d1b2a0afc15e8eb91af235946b6827b2b56207c43d8059026e18e46ad4059857e35946bc8e4d1ada3654a7682bd0a86358402c83f10c2e53d434582f0863702843f68558857f0af41f8837706f20dd47268259088253d407983f908aa36546bc8d751ada17e430b827f056e356c6b8813705b20c6c6b08c6d1572042c1ff8305057e212c3174455857a096422094f501e60fe4726839707e20874019805508aa3b347388eb1080e2f2413f826100e60adc6d787e11d2604dc6f487cc88ab0af47268259088253d407986bb07e20fe41bc837512da11542548f3a88ab3bac746827f056e373409b84548d770fc437c94e7046e39ac24c84551d99126602a80330bf2185c2038e1a88ab0fc41bb83791dd6126474643f99c9a181c1f8837706f20dd440384551dd63a3476683f929ce08dc73584999c0e3aac0af82d9194d11561f8805500660e5c10e837906ea17e430b84071b6a37dc039844d0fc21fac33285ed11be18d4322862f11961be435d83f91da23af424c84551d91201e1f8837706f20dd46bc8d751ada0fe4a738e6b1ae20b6418d8b8e8c7317e431c4805860638ea132c265026e150a3f6c22b050237c23f4c60311661e043ea47dd8a1656423dec307262a55423dbc919091d00f601e84f90f6d0ebe1d788770fa621e447086c50ba64dfa160c4070eb9073e4f289df13d227b40e789e681b30b0406c84f709be4ada3dcc9f3173a13b427a92c08f6f2cfc4b547ad881a1b823c9c46504610b361fd8057059906d6520850303691e1e81f91130dc243820c7cfcf081a063a363c6c7278e23fa3bdcd9708e11dae15683608e6b0c4c4428ae0810f015c043471da082323a24bc8c50562125a384c03b113e53f46f7881e8de316b45cb443b804a10ea263c5eb098d1576abd855c8d131de4344451b826e251a010c0210a35110e0ef844285d31e74174443f81d610fa371c647278901c615880708d931e5499e44478f3a111a339c64122e9061611281848ce3004c535466f86ee399a2f4c211114910ee00e843a8b93363470a44c78be2131a28dc0151d6d08a6009886c824b08a409245158f824d6a221c1ef0a350cde09b86c885bf0ac4038930f2756198a155c43502e50a363bc8777222109e625584a9141e0ac461b4275985e256c25090d484bb2a9c1588a0f095630b432e8b7d18760abc60d8cc11861025e2248097088508562548d2e83f719cc6e18dc6820b4db4082800d09be430a082c4dd09ee410a073c4dd1f210256b18809521ba137c8cb409589ba13dc86c4071854e07ec32380e700e2025432f8f0d16e50256a1b95e100e2191c8e294151a4239342f4802704ea005c00e8dad0de101c6153864701ce097404a85e9286e09d4a0a8017003a008c04c947900e22d94a8882d104a20414af0833704b501c632382750046005ca1b80e704ba39340fd80950bd2089c32f92cf24b60b443578071042a58049cf40718bce51e401385151542578429c85231d5201c212ec1fb044e17a412e865f101e39343238227054e09d4a0a92cf003a008c01382df25bd097672681fb012a17a43238d21253e18141fe93c51e1a041433c825d0b06009c3948d97198904161558215286e041212ec647278a3c341fe825d14be11da12ece4d03ca469a0fdc0950bd2191cacd929f0c0a0ff49e281fb020a08543388729054e027451085e112f257720fdc2a7286d025615380950cce0274a1b8d210c0a) (q (ReplayFast.packedGroup 6 0x1e2600293208f0f00145ba4755800a31523a7c0051ca51cde0028b4e8cf7001433d46f3800a1bca396c0051a4d1c560028714865f0014197409b800a026a38ec0051ce91c2e0028f068df7001473f46d7800a38e235dc00511e51ac60028bd48a2b001428a4443800a110a223c005088d1a6e00292a28c9300146a9462d800a192208ec005023918660028d828bd300142f4460b800a29522fac005226517160028c288b8300147ae45bf800a42da2dec00523c5169e00287b28b27001457c457f800a32622adc0051e71156600289928a87001476b450f800a358a281c005176d13d60028b4a89d3001457044e1800a2662262c005133512660028a9289070014281447d800a1fe2231c0050fed0426002810881eb001407a4011800a004222ac0050fc50b6e00282da889700143ea4415800a1ea2203c0050f3d099e0028266880700143cc43f9800a1e421f8c0050e590e5e00286fa86f700142fa4379800a17021bbc0050b7d0dd600285bc864300143e7431d800a156a18dc00509050c0e0028414823f001408f423f800a08fa0fbc00503ed065e0028196831b00140c64301800a30ca178c0050a1d0b1e16389ef11f10b1e25888f8857f24cc2c5859b0b4235120b6c4f502d90af62018e04856f0014ac380f10f2107e63ca81f88543217c6794297852e2f1a146c00526620aec993420184022b1a131c4c5183908b600c82c71c51013e002804e843f3d24612421d80e2032a0fad54b26364eea0f8c3eb1279078ea47809d05410756233968c82db13cc006414f9f12078c81f951d03c640fc8899107072e17e40f8814f04b2095c86990e10436185c0b6844d0896116c22787892222442c7a18645050e26aca6e9437001a443487681d50d32098a0f8d1072226101c0f881f522a2434a0f8d0f5220e00cc889840703c640fc226911308b6113c888910b0c8a26aca6e800d221a1c1434c84e12619078e88981e321a607c4883845d03eb096412990f51e7643820f8c1e301ae434a0f1c1e3222617ec11580a1081a03ec0f8800d03ea43b477d827d057a1d3c39b8819060e43843e9868b04ae18c438290f483eb07c40069113081a078c01680a103ea11343a78987013a1a2c149878683eb01c437181f1001a444c20681e30c0a07d4885808722120874acd8d2108de401c888930914720eec20884e9221d08763719113081a00b4050868b0d2a1a4cb51878727760a4c3118257042b0f2caa541f5a68e0c1a0f8c0fb222610340f186050bf608ac01680a103ea3bec0f89109135e021c3458307221507d6050845f0e9e0a341b941f1800a444c0f590e1131a1a2c52a8d210d121db43f18b4883d7191c009952f0c4623f404c85f3197a3d3a0f1d113220e101c0e1c45d22a1067e251955a82db3e241e28ab510ee1f4c43a9307108a101c2fc861705823bfc7a1960b05ae0a1c7178571094603ec81f846d286e442caad90ec829f105c0a781ad07d6441c0cf816d2225067e0cf825921a5067e88383eb035a3e2403890ed01e6582c69890e110ea21f498387f3064240fc23a846d2222442c30c955b221a11e452c841c82db0ac40b68577004d05b600282b10bda199c78d85f91f12238c43a930700e243b488595352ab6154c23c80270eee478c776851712f5009e0028026829f06b4883814f089e442a0a7c0050562113433386450cca4a7c22e845b207e444447d8767079e12148aa413596fa306c1a58b2682632d642c9815a8257085468740f781ee31e456083010dad03de3058afc8167366c66d406d800a1ddc38a40058256001202cc81d11c20c22002c00500da01640598ccd1c76078c0f58d6501ee3684a808dd703864d04762906481ef016405980f680db01b400280590166333430483bd11260ee46ca8d59002e356c2fd9325103e1fc4098844d1ab601640598ccd1ac20ddc1bd827102da053c6b6406d80b2001430480b306ee0dec1de8893002e01b413881311b52391413d8df0826339143f6406d8166016400283b90c12224c7358ccd06ee078c0f5837502da070c036815b1b3a380c0cf83611bd501b602c86090166224c1dc806d1af6207c3f885fb089a00c41bb837b02623a9c6d5819b1ca219fc737955f1d3d04c66bd8817113a02cc02c83b90262119402c86090166224c6e483bd00321e6c0f58dbd0afe37146e084df119104c60858d7b103e1fec2fd8059016618241de8019077200c41f880550f3607ac7a581311e5e15fc0cd8dc5026a137c793413188ca0162036c44d00620fc402c80b3199a08741bb837b1c0e3aac6e6810b045a205c40f87fb0fe205b47ab819b1ca204c40368e8d2abe3cca0b6c46f00b1053e728819b1b21001600280b32cb60162002c05907e200ac022814f0d1600146d08d651c7e1eb471d4005829e0164059816d0056016402280490d1607c4726800483e30fc46ce8e071ac21eb4006400583ea0164022802b07e208740f8800502164c9440c88210fa6087c30b85c5081a36646c28d6d0d360e6c31f8814843f016402283f11b9a36547998e8d00aa09f47a541f58bf6554a002c3f11b5635c475587ad000907c600c8754829f0164022934129e904de4b38abf15e502ce059951d00b102ce1f583f1043e4d0405994f50d1637340958da100622e62095c0d700b102ce9a094f507e2016411c86050166) (ReplayFast.packedGroup 6 0x165498f43f787ee021a261c745032d09d634e8274876317f41d8432f810219fca9985cd2b45048609086ab11d104863bc86ab0e2e1efc18982d10242008c19743a984b60aa4975429795da27820ebc7770eda1d8c3bc86030286065c16d93ad03ae072414b86ab116e1a04652938705690a5e00181430ef21ddc0eb81c925ba135426183a9052d130e3bc80130c061d8c3b686a90aa24e5439b96770f650ea600187630eda050c1538603032e0b6c9d6943109850a5e3b1876d0286065c3bc860305b60a5c3bb81d703921354001823725ba0ea415a8213072a37ec29194a71c92149226ac7770ef2075c96d81c90ec61db40a1819705b6180c9d68f0d07520ad4109839503ee522c0d643a98ec61db40a1819705b621ba0ebc7630eda050c0cb82db0c064eb406084730176454ca1781d7035a3c4c3f1892883af000c3b1876d0286065c16d8603275a11cc060855107fa3cf20a1c6a50c061b54001c6cd0ec61de400980030ca620f416d40038ef2004c3b187770d961b343df83a909ea065c3d0858f1e2637e4373883d03fe2d241d18635285e1f24769965303ae050c00182372bf207220a1ccff09aa050a0ebd51d2bc607220a1c1431cc6075a26ac83f074e050c73195d51d42135490d91f917b246520ebd2651726460413d91ec800733fc93d929923324afc959921d23f617e40014143828613ac75087e903ad0ea63bc80130eee1b2c3668681104a19dc10893ad01820ea4a6481170c9605f402488f48d5b5a8432646a781ae1072340c287104e1a02325c0171179184608083f88adb1dbc3b281968abb141471445038cae1dcc0d381b10ed21c2c6b385028ab31d0c6b744ed9a4a20f418b44bb8b0a2802224cc4d0aa110fe09d8f131936152a117c369069208bc71b90aa845f0da41a4822e82db13b44f987b902da44d2165c5290e52365a148c291094a1c9a0a0c373082e1074046957f11f5025e3498659056201ec3228593107a1da42bf872d0efa0abc15482cb013a025c379954b028235f45e08360828319141588449002e00749828791035a118204bc5930efa191404b86ad1ece124c0f4814126d1025e158807b0c8a19643b4877d0e5a164c16582a9055e15fc04b829d087e124c0f481e102821c7432487210ad90b2e41e857f060628c426682cb0afa025a0b4c1a10562592a078d07b16a23402046c2b100f602340b480f10d96194c20cc7630f51081635382da82d3023407881078f8a1c5c20a871f0c060ac403d86cb0f02156a078c463011903461a682c6811b547434987c5056201ec22082b301a2023418180f108ea11b432a84bb0cb606b4189855d1b16496c16887351156041c51589d703164c240f989d107de063a078c3032b4a03c4189896081e31c9437582d081a30aa43e282b104ae35fc25d8418811b0aa4a1b8693055e11043e282b10c221e544e99075035a023406880f10832197432d827510a605a403187df02f60812078c0d1011a18444e982b1035a41d43ca82a9286e1a4c15784410f8a09d442983e50bb6179c4d0865d017605a46bb80f1279a0816158807b06c606cc2ac933e81a3184483a852913a60ac40d682fd055e0342046c61120ea14a44e982b1035a0bf4157808d01a3032c32e87311e41023630889d3056206b483a82a9286e1a4c15784410f8a01ec050808d08ea11b432e865b2612123412580d115d232f43a2816906c60d1c37d8205152e38c2102c1c519522ec43c18cb2811b18444e982b1035a41d404680c98c961522046c2b10d260234064804120ea14a44e981ad05fa1e541549437055e11043e2807b014205742ef86591aee08146be93cd142e0a1424686fb11562a5c68a420582d22df45078bdd154e306c60880d5040a1e0a308c2a9286e1a4c157844105620b6c37286e70dd20a3c80284190c220234064804108c207c438c81ad12920d8c1a391a68c23184412d480988224f9a403c6452d1e11b4a24471b8c061db432b84550be5101e374871b080e149a402d3cb089656321d7c5fd075d200e6af809e8e630da439845e981d217a49a6452f8a7e14bc57b44d9829e136474a47f991da0b6a326d48f0569015e23d805688431fd461041db987e317462b8c4b084230820e2c7f7141212c45f681db104e12d425084ab17ee2fc45f787c50caa197432d8463038a2b0a0edc8050ff2201440181db153a201c5fc87f7141212ac2508bef17e2197432683bf17f62fcc2c483cf17ea10d47824807900a2fe454e83050ff120165fb87f7096a2822401cbed0fee12c450447f9855e2f9a3fbc2a717c11fa63f48aac8feb2e0c1a68c5c86fb0df45cd834b16791fb663184c48fd30bfc60340579e06015c450445780f60ad434084568fc70a6c15a47d5a1f2021c87d424fa49e021c92440d9849e0364897800c8f9f34944b0449d9a4a1c2c30e829f0d020b246d140e7a6ca00340738f94849f0364127800d09ba44b211ed4cf006208f2002c00509391cd60028734836b00140da47b3800a291a3d4c0050fd10136002804c830700140c14157800a055a202c00508091e960028f34861b0014186431f800a0c7a0b3c00502cd1e8600287f48f3f001440142c5800a0b120b2c00502c90aee00282ba865b001419646d9800a1b623cdc0051785079600281e48f3300146764791800a3bca261c0050985))))) (q (q (q (ReplayFast.packedGroup 6 0x492c4fc80571d5249144b18d5c8947424407d8053114e09f491d8b9513f20ac4183404bac8e010c8da85e104a62bac8b591d50096228c91d84a3245a09ec97d844d1832116c3228807142e495c3348665002a15bc3e0869315b60ea2251c043236a1784129916b0bf6012c451923b00622bac8ea8225050a495c22d83c510ea21f443b9303260e1fac3e99525248a4e94b3c84792ab6492c322846d090a19a461e85928097547420e40438086107c206804b0c02187ca8e923b18321d741e284a310ea21149838f432ab60a1ca1b91d48c0300cc300461f8086012c20f85e10c3e1134a838c188c3f0154206807300961fac43e83c50c03547491d404baa9a1034021841f00aa17848488b95005a03ec04080730fca1fac3f7887d016218e491d804b0c024ee492b4601833617667318050808708e412d840d249601542f08043212200b407d80730fd621f431c87932475010e02188068abf1a9c8b5825b083a106c665925901e601c40f591d52a3a42445ca96068abb0464a45412d860e58d4246408781e6125c1bf8051145a04b42ae819b015a493492380871fdd1576846908b00ae3daa2a1c0b70e761702299d02508f6406a290c3930f9511f6208941286fb009c12d434586fa0d12222c60b0eda0ddc38d4321895225b2160c25b054e097a138c5330ac5097e9dd851703e908763ca8d36841300dc6f041d5991630f465d41b58d620de4700419f857e397a022c04503a901fe33581b480a301fc81e8051064101fe7c3807f2205064624882e080ff03ec02890f71996181403f90d104b617ec0cf8dd521f207ac87d84531176064487582a90d261a548d2941483d7188c302864504be09c4476954a833f014487b868b0322114c18390fa832301fc86885fb04b6014487b8605081a22ec87580712b36151ca0a8d21056a0c1c237835b08d607ac3ea407f80a2035c87b40519f0e100488185f904120644028903d01f60872028d1030bf23e1c200819111c621d498388450412181c028804300fe201c10e90eb033e43ea10ec2531cd2437a0c8c20908ba064481e420980a212a48688f870802454203fcf87286e2bac1438f4321bd014603f90eb00a240f41d38aeb08c20824226844f08b6087433390fb0bb24402104c051207a01fc8758aeb21be1114881407f80a240f403f90d1041209ec87a82851f0e4404200845b22a1082603f8051207a43447c384012b2a3e1c20090d1074e1134227845b21f6440432294dd135631bca36407f80fe3e1a0c8c043032101fe028903d008601fc0c8c44f21f6181c403407fa20600cc160825321bd0146028910280a701fc300827d105901466f38f8707fe17e407d863910ee1f4c43e87eb08ba18c49a98e730012014402985410abe08244a78191101911167c38b350581110e3b68196887f4e646d643df8d2a025a1aece8108f6223c4414321aa3a43da02bc40d00ad0be66f993d0807300e4019803f1ec90b4e340869d14f50a761ef816884e31194302830702ba0b6a12fc2a9060d0936767824d079506fe99583e90c3e14820d3c5f7122105e62508136817706fc0de8b36809b0bf402680bb056201ec20c40bb85fa3c4c0a8804d0006246c05d8c09096a12a45084151809a0bf400191bd0dca274c3df967d017605442d68d411da605f422187a50539054602687bf00060bf448d82a702a2332c394890113a602ec789817902e62b249a6859512a64cea0bccc09095229fc73e849f05fe32120a8c04d00060bf439480032ce102ee32f8657009a000c17e90a305fa332a026c2fd1e261c240a8804d018602ec060807b0cba359c7428836809b0bf43848151009a332c6b3415981ae1102026c2fd0e1205442d7804d02b2077c325415982f2005c78988db1d5a16bc704865d056a0844071847d1a65013617e87091d5a05440d385af0cba0564153804d2862140c719404d8b5e0be441b8a7d008e1de4026415985fa1c240a88f130cba069c1ae85af056a3a148e18e0902b220dc17a8a7d2bb201243bc87750a9612f20d3c5af1e26050c96e92db05f23c3432e8e8482b3350476992f927020bd4179879d26bd050e0a18dde82a30bf478992af03ae0bf478982a715321dd442c85971cf21c2421f877d06ba0cf41588f1302a21bd40388bcd0a9647ec650825f0952327a0a8c35d054e084475688db02a2192c1388e33034e157400c804705a605645e6854b1bf90b4e15882f705f20c8416985eb0ea910fe17e8f130eea21642cb8e7904220ac4384843f1bbe2b8c2f688db088a275c785862d05ed1116038893f1cc6157405e8e5e887f004c17e8f13054e39e442c87750e1216b42a187d90e16236c7b7893f0aba011c024929b0aa210fc2a586f102b25734222909900e241da385c78d0f3a1bd4358854b00e2392406b8e631205150e0d580bd016e1cec24141518a860544794470985fa3c4c550441990ba194c32c85e70832428a37dc4150cd11bce41e8402877f0efc31346e7899a3b3c92d46a38cbe195c3f6469d825e2a9a340c12f164d19de90190cd04fa46822e6c5f70e1116862c98c4c8b2b163c27492eb04b5162e460825a8a471e5437487908213079c0ef81ef2d460422261c2670c92143426141f9856201ec1b181f91a35135601d84d489d71a8c2d0858b14d9135644f881f0ff6205c44e95732a1e) (ReplayFast.packedGroup 6 0x1974982437993c604bc32843458e521c1c2b1405980b2227a088c843108a0b64088800b20d10a8e0b084f1081e173213bc7051e11084e1a28b9a83bb1c141d741cf827611c2072d48f056a039432f831504b21b5407281e30ef2075c3bb86a90276073ca0f84d71431073e183846d035a15443bd40e583c61de40eb87770cae01ec326939103ba077c0f08d51270a124c247868318c60c1c23696a90276105cb4e854b294e2a0c07281cf096a2d520d8c37701e9045e38f93d0822b1d8c2214077822a14c403b82130d26106c0d88795022d084e0d686052796216c20d81b189d2152a08bc531035a158408a855f01f20124302837300f60bf409d94f12be224fc6f182a30caa1a4c34a8f05083614a413b8117071206c41fc8363056e0a6499f4117822e084c1bc42778d2a1a4ca97933f04ed0de654b8e5f27150a8e690885b054615a496d42a39a422d9430c839308ad01de29881ad0ac204542af80490c0a01ec03b8655187a402a03bc1ad08c60124302837300f6348478080770a420de430c41158a6206b42b0855f009218141b9807b0822118c08a8ebb07aa0a8c77186e91a422d94780873285470a8c34a8520854706b423180490c0a01ec1518655082a0de637a83788ad30e2468d4379ab9e3132151c6630be61a4c1bc8e4a822b0a8c29881ad0ac21a54302804908221954157825700f6118caf8813d1b16045480742a38a6206b42af80490c0a3484a8893cb05460e241c8811702750a8e9a782a28ac314c4af181ac8abf139c298c2b10cce0cb415891ef0ac1016e02d8b9123d102a629882af06420e3c48340a7814e02a40ad4531807a0c84277838f0efa004c29884190e9514c6190803d09de53ac60484b31381069e0af81a689df1df4009876709de196432987f889df0e3c190877d0eee13bc626890689df1ddc48d44bb8d2629820dbc417036e552a201cab1095e2ce21c7c65d064228643be865d0cbe195c19080130ee21ddc5618c4c864300142f087770e520c8432280050cae17ac2ee877d00260dfe89c82a08643001401e877d0a3e0c8432f8a21094a2162190c2b10cca11bc002877d0a3e00f41fe8a20800b0ac4002877d0a3e00f43bb8729253e0c849bc93ac86434a7c3be801308060c846b386ef030e0dfa190c2b112da0c844aa8429093e04da002c77d0562004c3b887670eee0e3c32b865f08de428c20b854b08aa00141538ef0871f0ac403887670efa250401e81510a52147c2c1813b16463284313814e870f15d43af41998a9610440cc8ef0835704ec02880b785a630c201ec55f0efa004c3b88777007a195c32f8ac3016e06ac626436d93c6280c1a58386835702dc3bb8771007a195c3be80130cbe2b0c2d7846f0abe1d9c20e84170a960f541e7857f086604ec0ccc2870c021fda05bc7770ee200f432b877d0026197c561807f8aa2365c021403d80fe1ddc01e809b8596010a03fc777007a1ca4021855f0bda1df400987710ece2d145e6841d08364a7c2ba823105821cda01ec7710eee324401e877d00260db404d854b033202f405b807e83331df4009855f0bda0db401e809b0a9615d415396451ede100cb0492cc813700f41b68071285e08442d68f1303321df43b88777120246f448d967d09761ac404d81730356425c843908f20e609ec750904f09ca17620d5d51d035636ec20b436d8abe2d1201ec77d03320db484390950abe13bc01e86052c1208c423e959b00a23dac827908b20e609ec7ac823c807b1ddc0cc836d09de1d44298803d071d14c62af8b450b6615a43be819906da421c038851f066625e4581436d8abe17b43b887772a3a56741b6938f2cfa452a1b6c77d0eee032cace92cb0a3e54742948c6f0b06345201ed0972112423c34c803c83331dc43bb81992cfa15443bb877d0abe1dc40cc967d06da2d1400985ed0aea14c414387f7027602846af8601060e58d43c34601a29631ba2bac187079e562a298c36d0abe06645a280a12c8a100c28685111abe28141dfc307082d0db63bb8771033259f4050855f0efa0db41088c91054e3dbcb049357082e5914288840286db157c3be8777089106660cc87770a96246c48085290b5a3c4c2af85831b6e4e2c054937b0422026c1b641998eee152c294855f09de1df42c18751094604ec02886f9014214c40cc83bf0aea15ba298c531130e08c473b45e18ee21ddc6484531a4665934912412397ae048c05485308b1f1974473456f96524b240ad455f8abe194c32c877d00261d9c16d8c3d0832152a2afc0430ca619643be80130ece0b6c61e84191799151ea53804289df0faca808dda897713bc3bb890108061ba43df87670b1e128c10885ad013612ea277c7770efa0ac448084030dd2147c03881510b66510c4918b06897705cc24b44a3a6b20e3e09d805083d704ec0f542e398fa12a464041eba6b239e402840578cce1bac2de891a80970e3c27740439fda496402191b50096424407d80570abe107420d82e323aa07ac5ca960704a645aa0f5c22503d50b8e11281eb00d2188c11285e1172a0b8c4fd83b508de27fc92b8b6b09750b8e31185e11692191c034822504a60a4ca9786e311fa3aa4aa5809925a606fc6d6932b19be4c240ef866511120ae417187a320e1015e025909101f600b4b238043236a094c8b585fb09464754490854700e2)) (q (ReplayFast.packedGroup 6 0x235c98d86e90db90246048865d03720abc15880112a3a023427383fd179a1b4cb3a954f24fd024615892bc802300442a5871f004e139c2a440459cca0c5a008c01102a6171a008c04129e206942418041035e0dec0dc80130022141c2a895f1178a0a9415b8417008a507a008c1a5090600442a884110359004618a8041034a120caf881b9035e0044048818d178a151414c80ef011a0ad2077c0ef055228e214cc29910e5093e84b824f1fe5082685086b52382400c8bd8209250915a645991ee8ac338c49464035806a41748669573217d157e50d90ae8a633f8c91491d124620d7491345238276260c0a78a0d13e20d2c4ee43018f7e0c02221c227088506c63b681b089bb0c4c48d44d584b2163a263c4dd09a90a2e2f8828a8877005c21d425f8dda131a100cb5f04bd0546158815083fb07f4100422d804608b2290c6090e25008600f80208a3b401c54f4519867a33521a0c18b068114268ef872289d70ac4284439987321ce2272c4e10e9d12062f5867a87af1a7c1eb43e78cbe1e6a19fc013250d0aee32386728517177c4b242058d4a081212ac4eb12b212cc240417d9a460a2a0b5c715056201ec30195630cd20aecad841618a1a0b6a03cc16b05620584150858304aa05f403c833f2d420f9cb0f89a5133e168c4ce43e78422004415885e9222e0f9a19fc58302c205ac12a807902fa0ac43cb8bc1281e198410882a101d21e942c185c50db20a84032934c80f305f415087a5042203a41588d41023e01e476996a10d66019453840798a32344c03c425582d60ac412a859f094a2d3212ac16b05622ca45ae859b2359068e1bb83a282d705841508583120e19f40b58741182e068c148859b0b2e075c59441a38f82025c3bf416b82d612c42558ceb0b3233820b5c16b0b3a1294522416b94a21664524416182d60ac40b084a5095e202a0b5c161094a12c45268585149105860b08ce50b0a33820b0c4ab0952161c51f82b11a1102b63dd8a10814f15bc05380ad13e1035606a81610d2a181434581a302d61064334911b0c864c141188015075105ae06a81610d2a18140b58717020e1bea0b5c0d502c2504c7718259011a05ac15883eb0d161a5434986052bc64c149638017003219241548257106628445bf8c3f028a0fe41d080fb1732139206ac16b02c20ac4a0986950c0a0abc15480d5260a541c00b883304aa0cfc334867316e2231c35a8a10867f0aa43029305002e20cca83825704b20abc1f5868b0d2a1a4c329833f03461222272d0612076139482c433f80562dfc0a283f907422e6460e8c13067e0bb68f087ad20a109560b086050d2a1a4c1bb86d484172e6483340d58462058434a869301aa0ddc36990050ec6095412d40d582c20aa4157816b05621a5434986052bc64c14a838015002e28445bf8c1d17be30fc419825b01aa051410580fb0f06304c199810509321e5497582ed0669141615884e689e31a4c16d862502b90b7e6dc856882d705840b586052b6a1a2c0d182e919060b6c982823100320b7c12d416b82c20abc34581a328260ba4158860519060b6c1ef86950d26194c3be87790afe20f4af1930504620064324825b05fa13c423e80d90a3a292468f8cbf1a322b7c0b587a689e308c412d95c31602106a174c60519060b6c34a8693055e0aa4174872d21650ba63108605190656d4982801504a20bb468d42df85d215a20b0cb450c0a17b49d686650c86058416f802709d21b5216fc1612bc651eca8e8d5f2cce2ca430286650c860c1c9d68321010f11f4a8e8173054e0ab453f964f260a08c404380150f7e16520b0c6050cca190c18393ad02e651ec15682df0642578c73e8a7f09e2010c02881610b863fba278c4f105fe341460242dfa8f60c1c30293ad02e60ab4013812103ae1de497982df16522c0c0a7850194fe04bc0954025804a008c00b87db100512263a18d250cdd121ea0a8833259e1d0c01187ce82f305e44e14447ac1201da1afcc2722ba2aca131c26315510c06366931885ef1e5468e86bb05ed0a1603483e4807300e46b98fa3005a414a0f8c7bf03fe065a0d9c477071e16d201ac035007600dc8234035a0ba00d486d416d88c6362a0a0cd971442010a032c28508da56f469e891700ca0ac434a8097028206cc0b68290836711b40328695012e0504049c08d0aa1019648b8093082e11b4322866501264a7c3338d3d11f6285c1428487090a0f3c2c981f12b4a032c0d9891d0b820d7c032849483e31da43b9828500e2040c770830117821daa049c46d122e34f4ade828503e2024c0b68cfd09523382049c46d0cce1da42f68f1b11f6285c14285010a0a122404981e703be0bc42be409391f612243b98a1708da024c2e080cb0206111cb4e85488a0b1ab4b50835f0195140647d846d2d2a395424285c10b265294a0241f188da0f7c2ed88fb07d60ff442996951caa12142e080cb294a0ac40f886670a22164a1efc6450cd20f7c332414b829601421f2c3e50a8a0fa2059cecf01660e92278c2b114fe345c18282ad1cf90d0e4838f05068504de09b849f12d9115e303860b08561de49e5844a888717d41cf41d38f7e4e9429181d32cf9103e73d8b8287f341e4280827b050241fa14ad233245e48ac26a916283ef12343db811920e102460099313012206940d7850500522a2414a81f6875f) (q (ReplayFast.packedGroup 6 0x2da49a8843d07f2478427981dc827b0bdc69d408981de0084017800505620094ac6804500e21814232885b01ae0ed4156844d06fa02241a380b301ba158c208813b03d614c44c5928f029e066c72f40ef80420ab46af802f000a0ac403880ef0c0a0ed442d8089191903be01082ad005e001415880252b1a107420b854b22960f3ca5d88f5002e008c475813d04222a5c4558caa805f001415880252b1a5444010844d008a0fac038858308d211bc23a841d082e57841568529054e152c8a587cb079e14440d284330c3242f40cb802f0b564d8c68e80ef07f2061c8f08e7719421c146444187a0ee1fd464340ef9cf2103c95d40919ad20e72017c72f056206cc53c874d0fae32843d78ccf093e3372012c0050042113402283eb00e20ab4012890113a6021c01786070c0a0df47889431085205cc15582bf08da357c1b483391cbe1f5c710402f808a0094394852913a60ab4158800513620084038802f082e11bc23983b501de51e404480dd033e242a044c3691a3657c471a402f856200144d88b650cc6191489c8045004a1ca4043951107ca4eec1374025856247bc002c021008a0ac432f8657000a1efc66581ff21461fb4305811508aa187420b83b50da1001600282ad00490016022800500420ac40eb94311c6a03741538ccb1cc6140c1be40258042195c32f804500e200bc20e841b1996119423983b52bc200940448bcd00862a8496f8091277502261da825f11b100be158854b005e03a41e783bf27f500be022854b005e02240108213030e332c1f34187805e1da43bc8045000a152c010865700e20ac43ce83610276066420b846508e64ff4af08d5f0a4e0ceca5e81f481131da43b980210cae197c02282b10dea4cac7678ead0b2607341b08325093900be02280050a96004c01780890402061c208813b11561dd2109c2b1026d0806009854b008a07d464d4089808a00142a5802f002600842268071040202248eb925d1fde084c8a5850b08ca491c1ae924c84270114002925d24be17dc7f78751030e494c208869903761b1c91e4201805e004c02280050a96008432b865f00e24cac76781f5030e10441ea81bb0be64134109813b029e094c14a41f58042452c0778b96811314a4022802100e202248a5833308e62c1c06b8b231ced022602280050a9600bc00980210cbe01c40c3841107aa06ec39f87f7050e552c04480bf0da102260798d5f1c1e0ce40448213096e10f20c3c0210cae197c20b8c4308e65782017c045000a152c01086570cbe004c61e84fb00e20ac408a813b0daa07ac35486ab26ee2c8c995814f154248bc9188fe32456481c8e8802f09be043411087f7050e09847788399244d008601082b1030e107420b86030c1616f49d6844b1a85061e010804500e20ac43338f1b0bda044c275800503ae1de4a8e8d5f119a08c4100412ba13a114c93640878a8a1ca2010c2b10226011433380050bda008494f841b0cca061c20e8645054e547498282311abe006412d93e3099e07d2010c2b10226199c02280050bda0b243df89012cfa274c01085dd0c8a061c69482dd06f60bac043812a85d70ac433387bf24a20baa043c045000a0ac445580d5010e31da1bdc2b10cce17b408980210bba061c02282c913a600143df967d0c8a34a40a8812b03765474af18e3285bb0ac433385ed022600842ee8187008a0b244e980050f7e59f43228d291cc608c4455812b856204aa010c0450562199c08982c913a6240478d87ed0c0e181420b87bf05ba0084175c2a70b290b760228e5707c90b2615885ed070e152a022c045004d0b0693691771e824992077c2b10c0a5474183846f1abe0ae2022c2c10ef2004c3bb81d700e20ac40228f1b0d6617b42bb817301de0964a8e8d5f119a08065b38e5f092d03be1608779056201142bb87770d6605cc15685bd0bda180c3328f1b01de1c7c03881210ec60cd40eb876d082e12045af892d1646053caea850116510116077871f05821de400981210562195c1008417088a152c77882ad0089080630182c10ef2004c38f86570822517c29081cb055a0baa077c2c10ef2004c09087630eda180c03882b10836107422a83070402195c23983b5073e072c156802501de0c5a100c41d04b20ac4183841b05821ddc3bc86b302e61de415682b10b7a0b743bb86b3054e08043b184f500e204840eb92f30a420c5c98d8edb294a2f3423842c18562013a15bc77505290a665e6804284df0054368421f87c20f8c2f3968a84330c846ef41d9855a2a820dfc21f0ae506e62558a12815b15bc05380ac835f4c6c5e7851714c212fc85392f9194505d620b80eb80f618141838491091e12340968b6f01d61e743c781af076a24c403d9185005235ac0ba8725179a152c0218e9b096a3a3a0d7c1af0c0a0e2cb1a41af835a240462641a58c0e18620a9c9d513b226f44e281d9137d050e6ab8eb32811038e2f282188167089420e841b07660ed40348623016602e42338cdb054e0404081811f04a207d40ba91388167106c3118069083a0ed41d982252bc20a9c1288091037e0b049dd81f5016618f45cb843f01c609bc21d40919abe5784034822501d2087c2f581751b5a008ca0182c91bba10e2020c143000613f2008c01100820242077c2571d1501060d780410c2102462738a1880230044020809129e2) (ReplayFast.packedGroup 6 0xc2eb823a806b000c03582af006a4cbcaa0403580060ac403595d104b24b1c09183eb0c0a095c349869500f61a2c00c83b501aa0f7c09687510ca61b5c3be8649040204140a284510069051683590b91732415a096c00300d624aa093c14f024e05141fc83a117320bb2093d5d702b5048e00194130caa18141de80171dee01ac09180030cba0abc12c82b106d207d440041238006504c32a8605077a005c77b865d2a020ac403595d1055e096417e867901e2048c2948bbf06d2397a091c0032826197403580f1055e19e432a86052a02048c6cb836924f5048e0018695056201ec0b6411797ca0b1a081d0510416427a05fcf631eea3df42638f64813f3da47de827d1f3901ae001806b013e228c30294132a025a7c32e865514fa072405f825700060abc02783631a560c5a05fc0030d2a0ac403d8102813f000c03588a30c0a0ac4b4f95010d1e01dc1b996a304e902561f789a702163f6a03bc003056201042a8406b8c0a095c00186930d2a0964158807b0d160fac035865d0ca6075c36b84e7033e035400b80191dee19246a089a900ee1044278883d0a9501de9ef807b21064b1c2b18077017e02541b78123013d02fe7bb81230e063dea04ac5ff0ea2062c5258095226e376495a409597320254229906c80ef15ec7748bd7024615042b386df20de17ec573406b8c0a000c3498695056201ec1b9806b08de0894ab1815d00ee033c1e781672a5102568e391470546439203bc06b00ee000c23795630c0a0ac403d815d2b6a1a5434984991be608941b983eb04ae0abc12c868b05fa025420d81170d9213a40b386f729520b7c15d834704122adc0ed409580d6000c23795630c0a0ac403d815d0d2a1a4c24c8373033e54a400c85170c9101de282800280d7000c15884e70006111c1b9860505521a4c34a82af056201ec34581c90d1e5a8c03b95631be6035463d866902ba061c16f841500d6104404a869b0a1207e204ac2b10a2e03648f5406b94fa1a3c12b8259083601ac2ca86f70a1a125c8f58597012901de001844706e6181432a83b500ed027e8a48fab23361b848ce407780060abc0e48a7d0d1e0aa412b86930d2a0ac403d836302f64ff40da804f0f2a35541938cbd267e3afc09383d8809f000c3498695055e0ac403d84ed05b5009e0e58114800702fc012802704b20c1c302807b000601dc273809f08de0ed40968b651a42216c9e5804f088e34dc69480d907762f442488221057e24c472f412d813e01dc05f8025004e181403d8657025a0c5484181d3056904b6013812d1d4504be07280ea825b02fc0128027060e124415a80bf004a027c32b8605004e01ec18391830be646141da846f09ce01dc0018259179a0e241c88c4d04521a240e7409f800602fc01280270c0a01ec2f68f1b2c6a293cacd815d025a4d3c1c98315061e1a6a03bc0bf004a1044013807702ea3a8a03bd5db000702fc0128027060e000c03b841126c101de00180bf004a009c302807b013e079452783bb08de0ed406c807711ae195c61e409f804e02fc001931b013e0094302807b0da651f436a81cb09c24f5418b82a52b91027e00180bf004a009c183860500f615146ff88b50dd2252c7a983cf0b7e079c0ef81ef077611bc1da8473080a192c18e809f01b2110c6904003817e009401383070c0a18cc120831503fe013c35480030ef204ba0ffc0bf004e07fa120c0bf004a009c29081ff9d4607961e78174825f01ec3d8865106da278c1dd812f029d048633381d70195044e285821e8023004419b40bf804e286205cc081085e10b42e8855504823eda013c0270c06013c05c81ff09c21b5205cc005004e044c02787791146075c15680710242182c19a8b232b8e07940a782d30026095c301879d275a02fc05c8e8b1cb60c5c8e6962082270014013860304c2044c2f6857706fd098601386032bc2095c00282ad04c21de432b81210026314418b81ff04df20944ad4261809e009a12fc61704d909265d08bb9281a2eca123cb4316ae50345a9423b804a578c32e8076845f0e4410b42258c0a4f62081c1031b1508868c2868c842716643d74095812a039c082827d01f648046ea91f28403114c22f91f704fa463a0ffc60b09e907d665b847303490776457836483a71d8c18040418c36000c3df80411472241c2d78559056a1254343948f0492091c12b81d28083197403d82a10cfa077408f808d0cb2194c02092db098a5a6c2a441dd854219f403d81cd8cb2194c37941b3864e0d8a0d6d56b198906960a2840d07f1067eaa080248333089432b823b01ea420a0c3c7790cd219043bc8e2d05f104f67678548823f1964329883d0b25040e001846281df29944e78305145d033e2ee85eb0c8a2dba060c31b0a92154420389d28113113459d404596f6158c4f8840f0e1d00be22983f6804b00140d6402188ba1caa002c2ad0042001415880252b1a0224a8e8417017202fc4d89511008a00bc060837d1cae0a9c080810312ad03060108089017e51e2017c021000a0ac4012958d0112547420b80bf005e0114a3c80c106ca1f5c05c80bf06fa0404081832d19b608bc0a7811f056d0226017800505620094ac68b650042113402283eb00e2578415682a701de022420e841708ee1914067854b22961f2c33185110c0e065c85e813d01ba1f5c04880390ac2)))) (q (q (ReplayFast.packedGroup 6 0xf2481584fb2bbd001e000846508e618140018f7d1eca3dac7b985ff00365a7c7bd83eb08221c147b8847b000e09da00dc003000211cc7b58f651efa4b1c00d965b07d61044016401b800211cc7be8f6500063dac963846f1ef202fc7b184f700323dec2ff9325103a23843828dcf0ba61a5ca28938f07ea142c7b840018006547423e80010036540497b8d4f07d600ac04e803d002e03540188453029a407200dc0012bc6035423e951d000608c4a0992c707d6006c22f803d9efa3d947b5802d9ef609dc7b8401baa3a18149828001013a05da000c2310002578c06a847d2a3a006c022803d08be467c01691a0807b547423e95e30002035400d803d008b4b1c82f9055207641843c281a6807b547406a80012826006c3029305002e578c2298031232202740464031800a020c1b989a91a8202b200dc003209e117c229916d22d200f41b94001813a0004af1847d2a3a14a430293050036005c11580d50006096ca978031012e01141fc82e9111101163029305002a504c00280d50006018433382af05520fb473c804480c3001400184ef13e2018424d8b808063000c3029305002e096ca97801b07be0dcc18387bd055e0fe420c900903d5000604e95e301aa11f4a8e800328260fac00280010d1603ac0029344800317ec01880a7000201449218e992116269c0c58130800300c411988190fa618c42af870501f6000400640a7ab5226bc46a849b0469027630293050032006c04e80a71be6558c9c7815d02c1029e04e8605260a006c00c87c10ca61a4c3cc86490e8215fa04ed413000a1814982801b0032199c78d85ed2c6a4e3c26185450ee6112204cc3fb0479025e04b90cb24ba44ec90092b9258a057c13e88f0812f025c22c90c12092131c8674097a56244a426392a8811b464c8c6817121ad00b6a8e905d005a11f48c385f70e0a03ec1664077832a15a2035cb2514ee0bfc590404f8daa51f435481648083209411f403f8bd610dc3d84035904a15b2012c549008500461ad93910007000c01a803f00061a4c03584e9055e0044020877d06c61d1c1548d550e6a35f438c8035004a095c15885b1051e334c57482748083013c020806b806a00942a8404f808214a4008833d000600d40128693055e0964158807b011a047c38f873509d20d8c195874d0632013c0d680390562214c4e88d0d181a142caab8a971002205c27f8a9a809f010401a80250a9101060018035007f0ff401f401180060ac403d80110cb61a4c01a80250caa013c3ca869500820abc03595c7068e32ec1fe8257019209d2035c003006a00fe012825c802301040018035004a095c157825905621a2c0088317011a00e401f954f16fa14ac081403f800600d401280412ac609641588853007e32dc40040118082000cab1803504b20ac40088853007e32dc4f884a716fd00fe01a802500060aa466f8e1c8023000c1578035004a0104616868b04ae09646f98cad05660b5caa7803f00d6004422e909f1046419a035d267104646da008c00305625694154943700221a2c12c8257006a01046f98cad004a0abcaa7803f06260b5c159806b03161a4c34a844f00ee208c45c91b91b720e5c994933a80ef00d40128003055e0104aa78df3195a59d4942403f9fea3e848008fb5007e2e62020c06b000600d401286930d2a0abc158807b00821974329865903ae4ed403b804f062e1cf43b381af099212f4148406b800601ac32e82b1006a009404b835504b2032c01c8257055e1a2c09a8102812f000c03586590ca600d415486930d2a0abc158807b2b8e121c2448b2280d704ec12c8035012e029c01c800305520274035802504ae0abc34584630132571c09340a780060ac423680ca81331f5c88c834e812f000c157834904b200d4012806b2b8e03c4160406b800600d401282a90d261a5415782b1042e025cae380a700d6191c66f86e3106609cc23185b503e602641a9874905e23192053c4690b75025e00182af069101ae12c803500060ac49748039004a095c34595c708c6049a01ac0a7020e191c12b86050246000c158807b0d261a5404b95b5006a089415482731872075403595d104b2111c96383eb0d16152c5e682bf257e472c5cc9198820f181400182b100f6191c34986950246095c154827303aa20cc00e80170dc600d403582af0626085c0c140a7812e000c158806b2ba209640918447258e00d41f58257055e1a2c1a48523029e040c9ac80fb0251025e12b80030cba0ac403d8123012e104434981c10ca6059c00b8ef700d6574401a82590d2a006401580d507d60abc3458961014e14640814097820e025c001865302ce005c77b8605056201ec12b869502461a4c36b803500d6574412c8bcd1c91041e0018653006a048c30282570d261a54158807b020e07342ad84110a39025e0018259055e1a54349860500d6048c01a8653056201ec12b86d70cba578c0b38019002e3bdc0ad864901aa574417e89350a96167c20d84711fbe14543b38941208a0d0426c4035825a1da4001865d0d2a025c3be86930c0a194c158807b04ae048c36b8167003219242bc811f00d600d40a283cd055e0bf45b3854b01b23f7a01ac003056201ac09186050552095c349869500f600d4323883304e635540ea8d25045e0c320b3c605075e000a01ac14500d60f3401a41458246) (q (ReplayFast.packedGroup 6 0x197406a80010d26032420d83d104b60aa425d8382819300140dc401b803602e400180270c0a1a5404c841b0e52096c31182af05520dac71181f9068a09c419f834681330ac41b983eb00060004208844d08de11cc2dc8f0505520abc12d8007047202fc07d80ff01be0324006824f219e4184858815f0131037e2508c528193158c3d594b325ce312c1738c210e224d0c1c240bf943a285405f94b3258a4a94b2491a0817f28742cc8a148173006c01380b90006504c2dc85508173504c23286550562000c30282750cfa3c1424896a3028e0424a3080ed1b5a134c12d401b851218144d88b65003602e489c895a8173286400dc66708de18145b2885b13620a240138005076a3a8c0f28d290035009e05f80ad01720c1c002807b0c0a000c24880c90ef2075c96795d1168a0ed432b80e51012009c9ba8ef100ed03263058307000a01ec302800305aa563433393cb1a42033c01f844b08e60ed49398076817f02b405c80051d4502e6056800500f6181434984630ca6009a05ac95d15a902b605686930d2a0ddc65686950d260ddc0018115200a188412d40ad9432181472380ad02ae47bc08a826f0aa102b64518d5f282602b4a8088a30c0a504c038800323de11c430981991b2d02b615680ac815f000c20c84631e4502b6237800505621de46668e3503b9029e00280032aee12440b980750f3a240417a81d8813f27845148a45028628fa02cc5ff00b1027604e84f92249027600684e32555025e03c8ca0812b02dc0a7408d86264a52042d4a70a9e010a041c3b9000101f630286cf040a563203bc25b008e188c9dd849104a1018615689b480bb155c2a5404780d2106a022c0030ef201dc369403785a225843e28b6480630014626402d808e043a015c475064251ea00dc2fb1849003e30586031009002ea1b8b6c800f0004237846508e61134001800700364b1c015800b005a17fc992881f001e00dc7e3827d006100de96385ff264a205c9838411006e011413e8fcd033613dc21288871f9244c47de40458cfe066c7e6955b08f200f6b3c825a806f3e547c1955b0c7e11e421180451f2100c68108f8f09ee300a007c00108e6006c96380030056001c005802d0bfe4c9440c87d3103a238440f87f10ff610442378465089a00f4b3c804501ce00dc0188f911fd640a47db800f20561c1430b8913096618aa018c0030d320174212803100a101767f78dcf206901162088112807b191c038846f08ca18144338190805b1044000846f08ca113481b800d204a066c212808112de40b413e850b1fa2596c10f86e3002e04ca005c02b000211cc00d92c7000e11bc232844d0c0a002c81b901b001a14cc812819b084a02d4197902d200609f47e882270c8e078c1949039174617ec30a817d095a1a2c7dd8663053e0ae43b983e70d61002e015800108e6006c963800708de1194005802d204213dc7c7402d81ce000c2ff9325102e4c1c421844d010200b427b9017008a11ecaad842f085a3f3431a855311fa2e5c18c8ded1fb900b604080030bfe4c9440b9307089a01447ca8f8d08f610bc21685d50b1a173c3828f9680170004239801b258e00ac2ff9325102e4c1c003846f08ca113401680370102002c7ca8f911f1a1554213400b81020e6c2ff9325103e1fec40b9307108a086c00180af00163fbc6c79017205211ec086931f00b20f5c21787cd010a064c37e87010c6e017498e400b8bfe066c21283ef12ea0254809800b050209f423d8ffb1f92258c1438293017100de8108f8f098e4072016c00108e6006c9638003005617fc992881f000e11bc232844d005a40847c7819b110e25d47ec827d172e3f1c9fe864711fa2372016d2c7000617fc9928817260e21140408037007a011401680511f0211ec05a884900be556c0a7828705b23e0c4b18f84808b4c1c4228fef1f7211ec02f842d05b2154c5cb8fdc807b405c7c6819b12de221c140827d1fae3fdc7e2832311b900de04085ff000600dc80b8f8d033625bc443828104fa3f5c7fb83311f8900de04084b9258e17fc992881d11c2207c3fd8817260e00dc7f78d8f1f2a02bc23d842f085a175431b863b0aca1b1443286fd0e02234a01bc081258e17fc992881d11c2205c983802d00a211ec21785d50063373c7cb402d81024b1c2ff9325103e1fc43fd8817260e066c007896f110e00b45cb85530ce900b604f847b03c6312a015c0010036001c23784651f4e3dfc7d88fad010210947d48faf08de3eb47bf84f708ca3e9c2268003005600b40fd402b8bee3e7c382802d1f4a185401595af0c5d00b6497825a8057185423d807d01bd006e003800108de1194226860500065a7c1f5841100363e7c7d78fa51f4e3ec47d687050bee1854040847b0c5e23549819307079210b427d85530aaa577c7d4401b8c0a5a7c20883eb000e00042378465089a000c01b801b1fce3fc47f78fe90c2a020423d8233102e4c0c98383c9085a13ec2a985552bbe3faa00dc007006e1814b4f841107d600042378465089a006c81c9025010200ac90488948057000423290250c0a5a7c208853308de40dc226842d0aaa18cc816401b806e17fc9928817103a4c1c470801b2032405c8088705010251442e885d30862373c2c686c0803700dc2ff9325102e4c1c9818277204640d4040847b085e10b42e885530aaa) (ReplayFast.packedGroup 6 0x19a41b980e32d46265c804960925b5021e02e804b000e000c043804b000e026cab182b101961a4c023807b0d2a4a7c20e82af2b6a05741b980d52d4607a4338941d0fae16dc06d812a8137012c158869300f6196404c947507a2298439f87c1000613541d4409980ba012c0038003010f4eec2c5405d80960ac403d83d500ba1a4c2d3405d8096000c7208007008e37cc9e8805d055e09c202ec047000611fc0258e41079e0ac429c804314661284555404b8096017203ec0d103410176001852c80970aa4023967922b601d466f8cc6808f012c02e82e50552012c001804704b50176154804b00061184023d3a5008e456a025c007083a000c2c58007056201ec1744047acf219f428b85930d2a59e433e82af0552065c0d98074807f0aa4aa540238cba0da400185b900461e5c3c58007056200fc023805d037a15441338903009501762dc82b10f2e1e2c2a88267097a012e47b84b101dd011e32e874d06c500fe2dc85510135008e0018007056211843cb878b0f2a197432d807b06c632ec11693c10c462a843ca855100460064158807b074a151a003c6550cb60ac403d80af000e10740258416800f197400184630b7200fc1578006807f0ed4239846f0cba0dcc32a865b05624ff4349869500fa0a2c147804705521044a0a803f04a6384410e8624807f4ff403d8003007e01741678e97198e0612003c0070cba01f415486950d26011c20883b508e611bc1b986550cb60ac403d84d70afe021c6aa8f0118860fc40da939d04a60262043c1c925ba310c1f8939c800f197403e8047082211cc23782b1057e021c06b8349000e49e405f40878cba0dcc158803e808f19741b983b50006196c158807b08e6195402386d080ef188c00186930d2a0aa410a404b8cb6000c230854b0552552c3498695049901166678c9305fe2bd201fc0d72a3a006c022868b0c0a000c01f930525ee1954025852908223c1423185b90d261a5415782a9000e0da4001825b047211341f5833d00f6135c126857f02f2355403b8003014e021c92e92471baa45b2043c925281e1cbc1258213014501de0e2949501ee1ed412780a71e5a299c5298a230ea60382025c00304b6006c302803f260a1954a8e807b008f1a5434980470006106c31182a90be60944181932b1c464dd201fc01b00f6000c1da803e808b006c03d80030cba08c401fc2e904b5006e50c8011807e006c025812f0822000c0228605003600fc025812f04b60c1c1e7807700f611bc1da80110f2e46145b1859103a23a140118f130272132c06486ab01b226d2025c04500221e5c3c7879d0006096c14d8788808b021c01f4011807e0ed430292ef003600fc00180df00ba157400d803f0cae11bc183807b0c0a000c064801126120eec022841101ce428c02540e78006037e0d8825a809701ec62683e709ad011632b80030836096c222862327320362008c0c9007e006c18386050cae01ec00180110bce138435786a30b410046001807b0be6460c38681e100061f0c7a69391002240cc3b48685059d00fe183801b0c0a000c52793ad0bda4c1411893df2612006406481e11e9a1c32017c2e50d56233c5b78ae9028d006e01f8a391b4e0b9400d9501008a228c14486052796216c6908525182e00bc12a86ff1cbd0116333846f0c0a4f2c01f88a30512369c3479309147100fe025866708e611bc302866327960a2403d8003008a17bc75a803f057e47bc3948bcd00864afc96090c5205e1c1407d8a6919ad011606f866708e611bc3028d2110b64f2c03d83bb14ba280c4f1802f0b4a563422580451cbd037e33380878c0a0ed4977404b8c0a199c1da92ef0c0a4f2c33383b508e611bc144807b23de00bc50193970442046402e402f85121814333846f005e11cc9e58ea326121a3c02495f100b900be333846f0c0a216c9e58289005e0afc60b89ea805f18141448d210cce11bc239805d2d2654449e580030cee397c025965b005e0eec0f28eb50e522f346fe404b8c0a000c1da8a3909224c240f481e10e1a096c0258374805f199c239846f16ca181442d93cb0512000cb2d802f1d6a049406c402f8d7a296c3948087082234a41bc80e7224204140179126819b3dac7df827d1f3d029e07d9095211642341ae907280bb009c31980cd014e01ec02486050006037c000841108ca07dc75186550b7224fc02e40df804e18149ef80cd004e000c3948633014e582423280eb1d4607945e680430276013406f40eb88ca009c00187290c66582432e80df8ac604ec29c8de300862a5ca4f40cd9b4e009a053c027000a369a013c01b0192037c01380d5019a09e2013c01b000603ac06480270c0a119432b80a70ac6240485181731a59029e23280a70036032407586f90006009c06f82ad0a7a18144ad957702e603c42068629000e0d7c02140f192d2288483880850a16010a053c01b08ca03ac06480df1146009c053895b01e22e242578b7c81e301c400180f0814f000c84a80a712b503c605382ee81d7006c0648a1901bf1974a0940c98192001403d801b0006009c30280df0002104432b80eb214631340788c3d18ce096a078c01b000a037c0138003000201ec30286572146152a06fc0c9060e001403d801b0006009c3028b451d4611bc2398657076a05d40f2849100ee0b849ba40c9800a01ec00d8003004e))) (q (ReplayFast.packedGroup 6 0x1de400280d70596324402183fd0e522882016c2b107023b945474021855a00841568253074e0ac401983fd08ae0ab4129803308020ffc7bd845d074e0ff41f582fd1a1a17f4034802d031e4c8c43a8879113a2384373902b06123b740b7406987d60bf4af082b105e60992019c259074e5784019806924ea38645104069800a53aa029c7e9184100ce1588ecf29d6107420b83cf0a8a04da010c00504a609641d380692b8e00cc2fc8021074e571c510822300a653aa010cfe3210e00848d9406f9abe01ba034cd5f00ba01a4037ce631be901a6158840280bb0ac40388607270a323202dc3491286571a02bc219237901561d1913880a70ac402b880f24e9013e05e8542808f1834b4f401b80a6011c000801b2b8e499c027917900aa364c7a0926e80ab011c0a789a322a24a14226812080a7011c000801b2b8e499c02791790386427a027c0d70c0e0004933804f089a113c332864524dd013e12995c72002499c12c804f29c6427a027d1bf00aa48c407d802126a6172c2fe87e10fd64a14422887d046e090c2f1814f05b2138c90686e724ed0136000801a808f00cc025804700660ac484f8ba708be0a2494080030641011e0198047213e012e00288a2808f00cc023804b00e247a2025c04b155200cc026814f04b248c480080f304a646fc03787e50fde034c2379280809b03e4019404b80660964918860d2002057ca29814e8067000c01982b10cce0c8402592808067499c079844d009a46fc80095c72c1645e48df80550066100422680f3000a39a403985fd0fd64a1443e82370756053c87e82d2809b4004027926f000a014c933840100e247a431f808b11160132029c47908f659e4935404fa4ce094c4909179200247a4029846d213d01361299178809701e400080051689011e8bc90010142000406a846524de020400d80fb00e20fe402d403f8a6e14bc0f6402f8002199a011c0010c0e52c2003c003000e008c017803f2cb60b9466680ad00321aac07a813d05a100fe01780070ef2075c3b680010006214c01f80e5147100fe1b8813b016e04d40a7402f8022105a011c0070046104c008c00500020042011c7790026000400186570046214c45184652cb60b9466680ad005e005c12d952f034a0a72011c7790026000c32b831f004600fc00080030a3e28e201fc7790006004c0278a210109008e3bc80130006195c000876d063e03941b88140800f1de40098001000e106c15080cf0cc9001e0eb8b2901aa1d8c3b686b90002000c2948853275a3c6c2de844b0db6001c67485710a9a07f465783cb0ffe31c2003c001275a15dc2468005149e000602380230002180c349800b000e00fc0b59698808f008c000800b000e1a543498603007e0ac403d80030ca610643b1857f0a965a62011c00b007e105a000c00b000e00fc20d8001082d002e023804b0562000c005804d008601ec01188b319ea0abc56982c6808f013402580470cba196c001800b056201ec01188b30d2a1a4c01f8f050926078c21a846508da11a40f785c90a1e1ac425e8d01176233ec51d820d0b121a848fd827f21890136001800b056201ec01188b31b2d012e01f804b08160fcc2049018809700fc0059014808f000c00582b100f6008c4598d970562000c005807b004622cc02182af255d008e01f82b100f6195406782a080170174026803f00d2017432a865d0cb614a4158800300fa0abc34982a90882020c23b80770016092c16d872f011202d4163804b008e24242b586b90b72008c0434089892607bc3478f1702360302023c05d00d2196c32a803f10a60abc03b82db0e5e0ac4125865d016a012c0238a570b1a07ca041c65d007e0ac423485ab1e0a295c0d080b514160b1a03ec07d007e01a4429805d0cba0ac4041858308d23c1414b81a1016a0d4415782c704062f9439782da81071a4c034805d08ee107c01f88530cba1134158807b00060abc33c85510df21f142dc844b0d72068c220872f0c1e00e4044843512b2027c04190cb04da42a2044c297016a0b1c1018908810719e407e8247014a092203ec05d0caa196c03bc2b100f60f0a034c05d0cba0ac401f83731e0a09d202ec083007e0ac403d800305420d0c33e948f092603b402e8df32ac60e8c23083ed0aa1017601f82a10cfa0ac41a1826b00f6033c32c87c10e820f0c0cb404d800e024a025c07d0169011e1588117016900fe0ac8047007e1044048403f8006118403b804b007e011c15880030c4601a45af9679277629641f280070a2637cc15486930d2a0abc16d954b06d6017478c80890ac601341a38421139622aa044c2b10006146c1e3893f1396022442c81bb187d0246025803f000659e45a084612cb6369c00a80191a6a02e203bc03f08c5012e0238003009611843e8825a8097011c02593a50a22188c33e82b100f6000c03b865b051a1542026d5c70099021eae38a210121012e34a804a809b10f402684c11e82027428d835680bb34741b1404b8cfa001c0258795056201ec1e88003008e0a34abf404da2f64a848b1404b8006011c2088461055219f412994750b2a55fc023403f808e000c32e847d009619f42308adb007d012e023865d08fa000c23080470cb22d7c35f82da808f0ac403d800300ba021c02384190006013414c404780960264043805d000e011c158929f083a) (q (ReplayFast.packedGroup 6 0x166002817480af00240f8405580121112027c00501c9012e004871a809300142244047800a3a12022c0090f3d010e00490a2808300241f3403f800a286201ec0090b0100ee0028b448073002461e403580123d22019c0051d4500be00289b4805b0014492402b800a4a2a014c0091199009600483a28037002439f4013800a0312008c0050569002e2f9800980f60016001800509520022002c009000a12940054009855a006c00482b106be127c5558011002650c41b0800900362a8401980491996096c059802507664d2a012c80f02aa0a9c01285eb25a636b200dc013002200cc00482ad0052006c66582a7217a0ecc0159431004a2d6c01d402b80120ab4014801b00260044019825b016614a402982b11812127c19e802d183e32849d9859900d6054402240298026522401a800902a2084401786eb11b60ab4008803300560d8c01c822d005100d6156801106d21de426e402f80260ab4008943129121bac1b480351235004e008803300260ab401786eb01aa522401e9291083a096c20b8285007e0da401a84dc807f03a4027934c807b0ab45548011067a011c29d8534805f0024156885880270ab4554801100660cf400480d519b20ac4661809705fe14fc1714011802600240088151055a0ac41318c0901ba50c42d5849f0b0600b460f8053008a083c1a68cc1281a2bba009c011055a004c00482b1005e43f4a18802b00720d7c24f8aaa8073203c375808d0eae49d44b9855d082e0a14059402f8022084415680130012216401f86eb01d24d3446d875b1e510046002802f00220ab400980090056012407486eb0f7e1c9475286cd2d360102017c2ad0012006c00882ad00260024158806b1542098c60480570f7e1b2c24f80530d9a1f9c2cd8025005a307c1a581491941009607481be80370ac4132401180861be4017803908f2009400880090036103401e8005055a0912021c02f03b20022017c03901d200941568013056200140178b65101e13ac02d804280930ac41af84af144100f6079830b0c6100e6002802b8562256a012c2ad0691002600480d7001200ac00280390096009406a4027a2da494c02c925e804b009423782b1060e391c6af95e10562597402483b70572009c5cb86ff1e2e00f44808172804b391c0128d5f2bc20ac44a5860511120c1c15c8da7172e009a025c00500fd00e6a8e800880570014004951d0012035415682b11abe00ac038846f1cee532456b9385080500ae158829d269a128a004c2ad1bb600e402a804b001201740388005005645948e9924100ca48dc01e84792ab62254410889f029500ae01c805500960024015805d00e20014079930b22a23e7c8a6917122da01941d885fd22d221d4734930704d2450a01cc03900ba48948b18ddb22a1015601c805d01e6015491291630022376c64b922680ab376c1588005186e00e400480a1054e01540329577053a32c4578866d040e58143488869106245441418fe5246a0d7491b404b8072002402e800505621ae4665825b054e012c02f95bd0ef255dc0558cb107821d849c6405f9bb6332c02e825b054e012c02a881b01e6489453180108073017403880f3067a004c6ed825b054e00e4025805522a248fc7f291d304f63b6491a405580ba03cc8b28f9f22de58348b3404b8c060014b3c80750c461aac02a4039801201746ed81010056001401c916d00be04d201cc05d1bb601c401c92bb04f6476a01cc05d067a376c0158071000a0ac48a892fd23a61d6413d8bb9175a369414e40098012376c19e8d5f000a04d4aa782110642071a004c2a700ba00e46af95e100e2001415880f31bb630dc034818b00961e946f280cd19622bc433682070d2200941e285f909f6096c43e8df7033a59e43f980090162422a034c0050355017600282b101e600cc15682531bb6538c6af806f00ba100c8d9801b244a00442fc8e68805323ac361802880bf3c3403c404b856205fca188168808f0ac404b8cc2807f0ac43af403b8e52240420896a0804b00fc01240218c064f442c88114802300447d082590096571c7fa801b008e00840088fa104a600ec7da8c750eba08dc55a400b801630da023c0111f42035c0108fd30036000c7f180111f42094c7da82d90c2e011c0a7860702161a2c0098ff52b8e17e455a803b02c609b463a83ad1ffa1be43058875108a210c02f82c3150e3fdc34b8ffb2a361f7428587770e361acc62f84e4808f00840088fa10036000c129823718ea0fac02395c6804300447d08e630041012e00880d71f4100860088fa10096000c7f194e301ae00847fa404b809a3fd455a95c70036012c0268ff500223e8401d825f00d1012e00d80111f42000c7f186070df21c149fa9002807700040088fa1089a113c63086451ff10046008803b00e20132008c01100773fd4ae3915100063f8c22e845b089e3db47ff8ff9007600ac06340119f82006c001804d002203cc0258f6d2c0e113422f947b01523ffa01dc01b029e0bf401d8ffd068a0af4a908ff4807700ec00d8233103a238440f887b102e17ec039806d20061c141848ffb0a1613347e987fd022213e47da892f1fe901b6a908ff52b8e0eb4226800100d901ce00d801315963fdc13b82c5200501a61298fb4808704ec04a40338562181c01993cb0cc619140b9800512b500ce00182ad0ee6) (ReplayFast.packedGroup 5 0x3b001200340018001002200cc00780050cbe0f6c00d868700ae01540208048800700ec004800d0cae197c019800f07b6002c003800500061b2c2a840038076002400680330cae001c32f800f07b6006c1ee87c3008a00142858003071e1214ae1848b1e26002c289803900b21dfc35b838d023a06340c48017011e5972007c003001200ec00680010066523c008804f0f8659f401d800900ca001e0198005089a00041e7800700b900360198001007e0f3c026400980760004009803f00662d9402680152796216c01a804b092207840088009001a0014000844b08550036009803f00022d9401d8033002a012c0f0804d006a12440088009000600149e5841107d600bc007844d004e094c9b79479004600642c184d1003e0c4403085b5006e58a463790e70c9e02ec1ac8f3b005a0032004c0330002000c1ca878d0f8e002401840158056004e019801f0076197c32b80030042010a007c00f00760004001803f00260054023801d004a191421a86631e222242012c00116ca000c69b89d300610076007803f002600ec00a80012a222d9430580251a6d00563a0803300be10d46a8877f2b860604ac84013801e00ec01e804700a2004c21a93ff08ee0d9c000951116ca00ec06181a928f200a401340138002544400193bb07d2096c00a801d00ce018c01185c100250146007803f007a105c023c00116ca0a24302885b1a6d00f601d80030ef2195c32f8043003f152c002400f801e0064a3c801e805b03ec0af805a801b0034878813f21c5007e01d85a9001e007c70b8026801f001401d85a900022d949c784690006152c007890113a65104019401f807611a42d480012a22006400f803d0057180c3038027800a00fc0008069000a00fc01980010cce0134208802f07a60f3c5b280030df224044e9802b2802124426484691156018462c825b008e014c02884b5005a009a015c02b0b2900be01f800500660004333804d08220f3c0018e6300d647bc12d8047036e11a4000803f0cce0014019804d1cc6000c035813b04b610441e791ef008e06dc2368b65127e54bc4e98d4b056653cc22683eb005d011e1888046805f2a5c01784db1c3e495445d915123d901ae002803f000201a6019957f009901962a8800480670004019405f80021db43b987bf0061001e3018007001d0016002803f800200fa02cc003071e11aa01dc00100750016002841c801f0004007404d80b2017c16a404b8002198c9e58db08043000436587630096013a004c00900410016002804c80bf0024067405d800a079202dc00502a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39522 : (runProg 6 (evenMask 217) (s39522,get4 s39522 0) p39522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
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
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R Z6836 u68 68) u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4794 u86 86),(R Z7483 u116 116),(R u15 Z761 15)⟩,⟨(R u40 Z1831 40),(R (R Z5510 u26 26) u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2551 49),Z6152,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3644,Z6945,(R u1 Z201 1)⟩,⟨Z1093,(R (R Z4914 u76 76) u106 106),(R Z7727 u116 116),Z1093⟩,⟨Z1989,Z5614,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6318,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3873,Z7114,(R u88 Z382 88)⟩,⟨Z1401,(R Z5045 u76 76),Z1401,Z1401⟩,⟨Z2204,(R Z5773 u106 106),Z2204,Z2204⟩,⟨Z3084,Z6552,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z657 79),Z4470,Z7253,(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5332 u26 26) u86 86) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2347,(R Z5994 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R Z6732 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R Z6859 u68 68),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4828,Z7629,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2635 113),Z6192,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3701,Z6991,Z247⟩,⟨Z1171,(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z7767 u116 116),Z1171⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5661,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2930 49),Z6426,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,Z7141,(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5102 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2237,(R Z5801 u106 106),Z2237,Z2237⟩,⟨Z3116,(R Z6592 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z694,Z4566,Z7289,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5363 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2364 48),Z6034,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3259 127),(R Z6753 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,Z6891,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z4865,Z7651,(R Z940 u20 20)⟩,⟨Z1913,(R (R Z5553 u26 26) u90 90),Z1913,Z1913⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6232,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z288,Z3759,(R Z7024 u116 116),Z288⟩,⟨(R Z1257 u26 26),(R (R Z4984 u76 76) u106 106),Z7845,(R Z1257 u26 26)⟩,⟨Z2104,Z5719,Z2104,Z2104⟩,⟨(R Z2987 u26 26),Z6470,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4154,Z7173,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨(R u48 Z2261 48),(R Z5844 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3153 127),Z6660,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z718,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7352,Z718⟩,⟨Z1765,(R Z5385 u86 86),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6078,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6782 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z6916,(R u65 Z126 65)⟩,⟨Z1026,(R Z4884 u106 106),Z7689,Z1026⟩,⟨Z1942,(R (R Z5576 u26 26) u90 90),Z1942,Z1942⟩,⟨(R u118 Z2800 118),Z6276,(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7057,(R u15 Z320 15)⟩,⟨Z1364,(R Z5023 u76 76),Z1364,Z1364⟩,⟨Z2144,(R Z5754 u106 106),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6512,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z580,(R (R Z4314 u26 26) u90 90),Z7226,Z580⟩,⟨(R (R Z1547 u86 86) u90 90),Z5166,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2313,(R Z5958 u68 68),Z2313,Z2313⟩,⟨(R Z3203 u54 54),(R Z6708 u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),Z4758,Z7436,(R u79 Z744 79)⟩,⟨Z1812,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2528 113),Z6112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z6817 u68 68),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z6843 u68 68),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4806 u106 106),Z7573,(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1835 40),(R (R Z5518 u26 26) u90 90),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2575 113),(R Z6160 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3651,Z6972,(R u1 Z212 1)⟩,⟨Z1141,(R (R Z4941 u76 76) u86 86),(R Z7738 u116 116),Z1141⟩,⟨Z2019,Z5619,Z2019,Z2019⟩,⟨Z2855,Z6334,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3879,Z7119,(R u1 Z411 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5075 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2214 u47 47),Z5780,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3089,(R Z6560 u116 116),Z3089,Z3089⟩⟩,⟨⟨Z669,Z4494,(R Z7262 u116 116),Z669⟩,⟨(R u88 Z1643 88),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u48 Z2351 48),(R Z6006 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6737 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R Z6870 u68 68),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4849,Z7635,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1887,(R (R Z5540 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2664,Z6200,Z2664,Z2664⟩⟩,⟨⟨Z263,Z3716,Z6997,Z263⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z4970 u26 26) u76 76) u90 90),(R Z7805 u116 116),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5665 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2946 113),Z6436,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z4006,(R Z7149 u116 116),Z459⟩,⟨Z1481,(R (R Z5106 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2242,Z5814,Z2242,Z2242⟩,⟨(R Z3121 u116 116),Z6608,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z705,(R Z4593 u106 106),Z7297,Z705⟩,⟨Z1733,(R Z5370 u86 86),Z1733,Z1733⟩,⟨Z2382,Z6042,Z2382,Z2382⟩,⟨(R u127 Z3263 127),(R Z6758 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z6898 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z950 84),(R Z4869 u106 106),Z7659,(R u84 Z950 84)⟩,⟨Z1922,(R (R Z5558 u26 26) u90 90),Z1922,Z1922⟩,⟨(R u113 Z2738 113),Z6246,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3764,Z7030,(R Z296 u86 86)⟩,⟨Z1274,(R Z5004 u76 76),Z1274,Z1274⟩,⟨(R Z2130 u106 106),(R Z5725 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2991 u26 26),Z6478,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4258 u26 26) u86 86) u90 90),Z7183,(R u15 Z524 15)⟩,⟨Z1510,Z5145,Z1510,Z1510⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5852 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z722,(R Z4741 u76 76),Z7387,Z722⟩,⟨Z1786,(R (R Z5390 u86 86) u106 106),Z1786,Z1786⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6086,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3299 127),(R Z6787 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z6922,(R u65 Z130 65)⟩,⟨Z1044,Z4892,Z7696,Z1044⟩,⟨(R u118 Z1958 118),(R (R Z5584 u26 26) u90 90),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2804 u86 86) 118),(R Z6284 u116 116),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3843,Z7067,(R u79 Z335 79)⟩,⟨Z1371,(R Z5028 u76 76),Z1371,Z1371⟩,⟨Z2148,Z5759,Z2148,Z2148⟩,⟨(R u127 Z3050 127),Z6520,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z588,(R (R Z4382 u26 26) u90 90),Z7230,Z588⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5176 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2326,(R Z5966 u68 68),Z2326,Z2326⟩,⟨(R u118 Z3212 118),(R Z6718 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4763,(R Z7441 u116 116),(R u79 Z748 79)⟩,⟨Z1817,Z5464,Z1817,Z1817⟩,⟨(R u113 Z2533 113),Z6122,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,(R Z6821 u68 68),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R Z6848 u68 68),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R (R Z4817 u26 26) u90 90),Z7593,(R u79 Z786 79)⟩,⟨Z1846,(R (R Z5522 u26 26) u90 90),Z1846,Z1846⟩,⟨(R u49 Z2595 49),Z6172,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z6977,(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7754,(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z5630,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6346,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z424 1),Z3883,Z7124,(R u1 Z424 1)⟩,⟨Z1427,(R Z5079 u86 86),Z1427,Z1427⟩,⟨Z2223,Z5790,Z2223,Z2223⟩,⟨Z3096,Z6572,Z3096,Z3096⟩⟩,⟨⟨Z680,Z4518,(R Z7269 u116 116),Z680⟩,⟨(R u88 Z1649 88),(R Z5341 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2356,(R Z6014 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3251 127),(R Z6742 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R (R Z6875 u68 68) u116 116),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4856,(R Z7640 u116 116),(R Z887 u20 20)⟩,⟨Z1896,(R (R (R Z5544 u26 26) u90 90) u106 106),Z1896,Z1896⟩,⟨(R Z2672 u20 20),Z6212,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z269,Z3724,Z7008,Z269⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z7816 u116 116),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5709,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2955 113),Z6450,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4038,(R Z7160 u116 116),(R Z480 u26 26)⟩,⟨Z1492,(R (R Z5110 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u48 Z2248 48),(R Z5821 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3127 63),Z6616,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,Z4638,Z7331,Z709⟩,⟨Z1737,(R (R Z5375 u86 86) u106 106),Z1737,Z1737⟩,⟨(R (R Z2395 u106 106) u112 112),Z6056,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R Z6763 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,Z6906,(R u1 Z89 1)⟩,⟨Z969,Z4875,Z7673,Z969⟩,⟨(R u40 Z1926 40),(R (R Z5564 u26 26) u90 90),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3773,Z7041,Z300⟩,⟨(R Z1285 u90 90),(R Z5012 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2135,(R Z5732 u106 106),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6490,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u86 86),Z7192,(R u79 Z550 79)⟩,⟨Z1520,(R Z5150 u106 106),Z1520,Z1520⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5914,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R Z6680 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R Z4745 u76 76),Z7423,(R u15 Z728 15)⟩,⟨Z1797,(R (R Z5400 u86 86) u106 106),Z1797,Z1797⟩,⟨(R u49 Z2514 49),Z6097,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z6792 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z163,Z3619,Z6933,Z163⟩,⟨(R Z1070 u86 86),Z4902,Z7711,(R Z1070 u86 86)⟩,⟨Z1968,Z5597,Z1968,Z1968⟩,⟨(R u63 Z2820 63),Z6302,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3854,Z7097,Z349⟩,⟨Z1387,(R Z5033 u76 76),Z1387,Z1387⟩,⟨Z2152,Z5763,Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6532,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4394 u26 26) u90 90) u106 106),Z7237,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5191,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2330,(R Z5978 u68 68),Z2330,Z2330⟩,⟨(R u118 Z3217 118),(R Z6722 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4785 u26 26) u86 86) u90 90),Z7452,(R u79 Z752 79)⟩,⟨Z1822,(R Z5481 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2538 113),Z6132,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R Z6826 u68 68) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R Z6853 u68 68) u116 116),(R u65 Z21 65)⟩,⟨Z811,(R (R Z4823 u26 26) u90 90),Z7611,Z811⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5531 u26 26) u90 90),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2610 49),Z6184,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3690,Z6982,(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4952 u26 26) u76 76) u90 90),Z7759,(R u88 Z1161 88)⟩,⟨(R u40 Z2033 40),Z5653,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u49 Z2920 49),Z6412,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3911 u86 86),Z7132,(R u65 Z440 65)⟩,⟨Z1447,(R Z5083 u86 86),Z1447,Z1447⟩,⟨Z2230,(R Z5796 u106 106),Z2230,Z2230⟩,⟨Z3107,Z6584,Z3107,Z3107⟩⟩,⟨⟨Z688,Z4542,Z7283,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2360 48),(R Z6026 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3255 127),(R Z6747 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R Z6882 u68 68) u116 116),(R u1 Z42 1)⟩,⟨Z917,Z4860,Z7646,Z917⟩,⟨Z1901,(R (R Z5549 u26 26) u90 90),Z1901,Z1901⟩,⟨(R u49 Z2713 49),Z6220,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z277,Z3739,(R Z7013 u116 116),Z277⟩,⟨Z1247,(R Z4979 u76 76),(R Z7837 u116 116),Z1247⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨Z2965,Z6458,Z2965,Z2965⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4126 u86 86),Z7166,(R (R Z507 u76 76) u106 106)⟩,⟨Z1497,Z5128,Z1497,Z1497⟩,⟨(R u48 Z2254 48),Z5836,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3139 63),Z6628,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z714,(R Z4665 u106 106),Z7345,Z714⟩,⟨(R Z1759 u106 106),(R Z5381 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2399 u106 106),Z6066,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6775 u68 68),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z6911,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4880,(R Z7679 u116 116),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1933,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1933,Z1933⟩,⟨(R u118 Z2790 118),Z6264,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u15 Z314 15),Z3795,Z7047,(R u15 Z314 15)⟩,⟨Z1343,(R Z5018 u76 76),Z1343,Z1343⟩,⟨Z2140,(R Z5737 u106 106),Z2140,Z2140⟩,⟨(R (R Z3017 u90 90) u106 106),Z6498,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u86 86),(R Z7199 u116 116),(R u79 Z557 79)⟩,⟨Z1529,(R Z5158 u106 106),Z1529,Z1529⟩,⟨Z2302,(R Z5942 u116 116),Z2302,Z2302⟩,⟨Z3196,(R Z6692 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z738 15),(R Z4750 u76 76),(R Z7431 u116 116),(R u15 Z738 15)⟩,⟨Z1801,(R (R Z5419 u26 26) u90 90),Z1801,Z1801⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z6810 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3637,Z6940,(R Z167 u20 20)⟩,⟨Z1075,(R Z4910 u76 76),Z7722,Z1075⟩,⟨Z1977,(R Z5601 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6310,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z364,Z3863,Z7109,Z364⟩,⟨Z1392,(R (R Z5037 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2156,(R Z5768 u106 106),Z2156,Z2156⟩,⟨Z3071,Z6540,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4416 u26 26) u90 90),(R Z7245 u116 116),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2342,(R Z5986 u68 68),Z2342,Z2342⟩,⟨(R u118 Z3221 118),(R Z6727 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4789 u86 86),Z7475,(R u79 Z757 79)⟩,⟨Z1826,(R Z5492 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2544 49),Z6140,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R Z6831 u68 68),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z6838 u68 68),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4796 u86 86),Z7485,(R u48 (R u15 Z762 15) 48)⟩,⟨Z1832,(R (R Z5511 u26 26) u90 90),Z1832,Z1832⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6154,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3645,Z6960,(R u1 Z206 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4916 u76 76),Z7729,(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2003 u47 47),Z5615,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u127 Z2849 127),Z6326,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3874,(R Z7115 u116 116),(R u88 Z393 88)⟩,⟨Z1404,(R Z5050 u76 76),Z1404,Z1404⟩,⟨(R Z2210 u47 47),Z5776,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3085,Z6554,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),Z4474,(R Z7254 u116 116),(R u79 Z658 79)⟩,⟨Z1629,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z1629,Z1629⟩,⟨Z2348,(R Z5996 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R Z6733 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z6860 u68 68) u116 116),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4831 u106 106),(R Z7631 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1874,(R (R Z5536 u26 26) u90 90),Z1874,Z1874⟩,⟨(R u113 Z2636 113),Z6194,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z255,Z3703,Z6993,Z255⟩,⟨Z1181,(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z7788 u116 116),Z1181⟩,⟨(R u40 Z2040 40),Z5662,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2932 49),Z6428,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3986 u86 86),Z7144,(R u65 Z450 65)⟩,⟨Z1478,(R (R Z5103 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2238,Z5805,Z2238,Z2238⟩,⟨(R Z3118 u116 116),Z6598,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z695,Z4568,(R Z7291 u116 116),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5364 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2365,Z6036,Z2365,Z2365⟩,⟨(R u127 Z3260 127),(R Z6754 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z6895,(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4866,Z7654,(R Z941 u20 20)⟩,⟨Z1918,(R (R Z5554 u26 26) u90 90),Z1918,Z1918⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6236,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z291,Z3760,Z7026,Z291⟩,⟨(R Z1259 u26 26),(R Z4988 u76 76),(R Z7847 u116 116),(R Z1259 u26 26)⟩,⟨Z2107,Z5722,Z2107,Z2107⟩,⟨(R Z2988 u26 26),Z6472,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z512,Z4158,Z7176,Z512⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨Z2262,(R Z5845 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3154 127),(R Z6662 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z719,(R Z4738 u76 76),Z7356,Z719⟩,⟨Z1782,(R Z5387 u86 86),Z1782,Z1782⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6080,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3294 127),(R Z6783 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,Z6917,(R u65 Z127 65)⟩,⟨Z1027,(R Z4886 u106 106),Z7692,Z1027⟩,⟨Z1955,(R (R Z5578 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6278,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,Z7058,(R u79 Z328 79)⟩,⟨Z1366,(R Z5024 u76 76),Z1366,Z1366⟩,⟨Z2145,Z5755,Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6514,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z581,(R (R Z4370 u26 26) u90 90),Z7227,Z581⟩,⟨(R (R Z1548 u86 86) u90 90),Z5167,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2316 u47 47),(R Z5960 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u118 Z3208 118),(R Z6713 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4760,Z7438,(R u79 Z745 79)⟩,⟨Z1813,(R (R Z5426 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6818 u68 68),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z6844 u68 68),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R (R Z4813 u26 26) u90 90),Z7577,(R u15 Z766 15)⟩,⟨(R u40 Z1836 40),(R (R Z5519 u26 26) u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2576 113),Z6166,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z6973,(R u1 Z213 1)⟩,⟨Z1142,(R (R Z4942 u76 76) u86 86),Z7743,Z1142⟩,⟨Z2022,Z5623,Z2022,Z2022⟩,⟨Z2859,Z6336,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7120,(R u1 Z414 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5076 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2217,Z5786,Z2217,Z2217⟩,⟨Z3091,Z6566,Z3091,Z3091⟩⟩,⟨⟨Z671,Z4502,Z7264,Z671⟩,⟨Z1645,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1645,Z1645⟩,⟨(R u48 Z2352 48),(R Z6008 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3248 127),(R Z6738 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R Z6871 u68 68) u116 116),Z35⟩,⟨Z864,Z4850,Z7637,Z864⟩,⟨Z1891,(R (R Z5541 u26 26) u90 90),Z1891,Z1891⟩,⟨(R Z2669 u20 20),Z6202,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z264,Z3718,(R Z6998 u116 116),Z264⟩,⟨(R u88 Z1216 88),(R (R (R Z4971 u26 26) u76 76) u90 90),Z7807,(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5679,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2947 113),(R Z6438 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,Z4014,Z7151,Z463⟩,⟨Z1482,(R (R Z5107 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u48 Z2243 48),(R Z5817 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3122 u116 116),Z6610,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z706,Z4610,Z7306,Z706⟩,⟨Z1734,(R Z5371 u86 86),Z1734,Z1734⟩,⟨Z2383,Z6050,Z2383,Z2383⟩,⟨(R u63 Z3265 63),(R Z6759 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,Z6900,(R u65 Z71 65)⟩,⟨(R u84 Z951 84),Z4870,Z7662,(R u84 Z951 84)⟩,⟨Z1923,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6248,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3765,(R Z7031 u116 116),(R Z297 u86 86)⟩,⟨Z1277,(R (R Z5005 u76 76) u106 106),Z1277,Z1277⟩,⟨(R Z2131 u106 106),Z5729,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z6480,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4259 u26 26) u86 86) u90 90),Z7187,(R u15 Z525 15)⟩,⟨Z1514,Z5146,Z1514,Z1514⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5855,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6674,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z723,(R Z4742 u76 76),Z7388,Z723⟩,⟨Z1788,(R Z5394 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2509 49),Z6088,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u112 112),(R Z6788 u68 68),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3616,Z6924,(R Z139 u68 68)⟩,⟨Z1046,Z4896,(R Z7702 u116 116),Z1046⟩,⟨Z1959,(R (R Z5586 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u118 (R Z2805 u86 86) 118),Z6290,(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7070,(R u79 Z341 79)⟩,⟨Z1375,(R (R Z5029 u76 76) u106 106),Z1375,Z1375⟩,⟨Z2149,Z5760,Z2149,Z2149⟩,⟨(R u127 Z3051 127),(R Z6522 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z590,(R (R Z4384 u26 26) u90 90),Z7233,Z590⟩,⟨Z1553,(R Z5177 u106 106),Z1553,Z1553⟩,⟨Z2327,(R Z5968 u68 68),Z2327,Z2327⟩,⟨Z3213,(R Z6719 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),Z4765,Z7443,(R u79 Z749 79)⟩,⟨Z1818,Z5465,Z1818,Z1818⟩,⟨(R u113 Z2534 113),Z6126,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R Z6823 u68 68),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z6850 u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R (R Z4818 u26 26) u90 90),(R Z7594 u116 116),(R u79 Z787 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5523 u26 26) u90 90),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2596 49),Z6174,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,Z6978,(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R (R Z4946 u76 76) u86 86),Z7755,(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z5631,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6402,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R Z7125 u116 116),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),(R Z5080 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2224,Z5791,Z2224,Z2224⟩,⟨Z3097,Z6578,Z3097,Z3097⟩⟩,⟨⟨Z682,Z4522,Z7271,Z682⟩,⟨(R u88 Z1650 88),(R Z5343 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2357,(R Z6016 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3252 127),(R Z6743 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R Z6877 u68 68),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4857,Z7642,(R (R Z888 u20 20) u26 26)⟩,⟨Z1897,(R (R Z5545 u26 26) u90 90),Z1897,Z1897⟩,⟨(R Z2673 u20 20),Z6214,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z270,Z3733,Z7010,Z270⟩,⟨(R u88 Z1228 88),(R (R (R Z4976 u26 26) u76 76) u90 90),Z7833,(R u88 Z1228 88)⟩,⟨(R u40 Z2049 40),(R Z5710 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2956 113),Z6452,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4058 u76 76) u86 86),Z7162,(R Z483 u26 26)⟩,⟨Z1494,(R (R Z5112 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u48 Z2249 48),(R Z5822 u106 106),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3128 63),(R Z6618 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z711,(R Z4653 u106 106),Z7332,Z711⟩,⟨Z1750,(R Z5377 u86 86),Z1750,Z1750⟩,⟨(R (R Z2396 u106 106) u112 112),Z6058,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6767 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z6907,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4876 u106 106),Z7674,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 Z1928 40),(R (R Z5565 u26 26) u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 Z2781 118),Z6256,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,Z7042,(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z5013 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2137,(R Z5733 u106 106),Z2137,Z2137⟩,⟨(R (R Z3014 u90 90) u106 106),Z6492,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4270 u86 86),Z7196,(R u79 Z551 79)⟩,⟨(R Z1521 u26 26),Z5152,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2295,Z5918,Z2295,Z2295⟩,⟨Z3183,Z6686,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u76 76),Z7424,(R u15 Z731 15)⟩,⟨Z1798,(R (R Z5401 u86 86) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2515 49),Z6098,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R Z6807 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,Z6934,(R Z164 u20 20)⟩,⟨(R Z1071 u86 86),Z4903,Z7718,(R Z1071 u86 86)⟩,⟨(R u118 Z1969 118),Z5598,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u63 Z2821 63),Z6304,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z353,Z3858,Z7106,Z353⟩,⟨Z1388,(R Z5034 u76 76),Z1388,Z1388⟩,⟨Z2153,Z5765,Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6534,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4402 u26 26) u90 90),Z7238,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5192,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2338,(R Z5980 u68 68),Z2338,Z2338⟩,⟨(R u118 Z3218 118),(R Z6723 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4786 u86 86),Z7457,(R u79 Z753 79)⟩,⟨(R u40 Z1823 40),(R Z5488 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2540 113),Z6134,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z6828 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z6855 u68 68),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4824 u26 26) u90 90),Z7619,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5532 u26 26) u90 90),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2632 113),Z6186,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3691,Z6987,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z4953 u76 76),(R Z7760 u116 116),(R u88 Z1162 88)⟩,⟨(R u40 Z2034 40),Z5654,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2921 49),Z6414,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3927,Z7133,(R u65 Z441 65)⟩,⟨Z1452,(R Z5085 u86 86),Z1452,Z1452⟩,⟨Z2231,(R Z5797 u106 106),Z2231,Z2231⟩,⟨Z3109,Z6586,Z3109,Z3109⟩⟩,⟨⟨Z689,Z4550,(R Z7284 u116 116),Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2361 48),(R Z6028 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3256 127),(R Z6749 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,Z6884,(R u1 Z43 1)⟩,⟨Z934,(R Z4861 u106 106),Z7647,Z934⟩,⟨Z1906,(R (R Z5550 u26 26) u90 90),Z1906,Z1906⟩,⟨(R u49 Z2717 49),(R Z6222 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z282,Z3741,Z7015,Z282⟩,⟨Z1248,(R Z4981 u76 76),Z7839,Z1248⟩,⟨Z2084,Z5716,Z2084,Z2084⟩,⟨Z2968,Z6460,Z2968,Z2968⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4134 u26 26) u90 90),(R Z7167 u116 116),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1499,Z5129,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R Z5838 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3140 63),Z6654,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z715,Z4698,Z7348,Z715⟩,⟨Z1761,(R Z5382 u86 86),Z1761,Z1761⟩,⟨(R (R Z2400 u106 106) u112 112),Z6068,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z6778 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z6912,(R u1 Z101 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4881,Z7681,(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u40 Z1935 40),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u118 Z2791 118),Z6270,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u15 Z315 15),Z3797,Z7049,(R u15 Z315 15)⟩,⟨Z1344,(R Z5019 u76 76),Z1344,Z1344⟩,⟨Z2141,Z5750,Z2141,Z2141⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R Z4294 u86 86),Z7201,(R Z562 u76 76)⟩,⟨Z1530,Z5160,Z1530,Z1530⟩,⟨Z2303,(R Z5954 u68 68),Z2303,Z2303⟩,⟨(R Z3199 u54 54),Z6698,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4752 u86 86),Z7433,(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,(R (R Z5420 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u113 Z2525 113),Z6106,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R Z6812 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3639,Z6941,Z194⟩,⟨Z1081,(R Z4911 u76 76),Z7723,Z1081⟩,⟨(R u40 Z1978 40),Z5605,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),Z6312,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3864,Z7110,(R u40 Z366 40)⟩,⟨Z1393,(R (R Z5039 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨Z3073,Z6546,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4418 u26 26) u90 90),Z7247,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2343,(R Z5988 u68 68),Z2343,Z2343⟩,⟨Z3222,(R (R Z6728 u68 68) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z758,(R Z4790 u86 86),Z7479,Z758⟩,⟨Z1828,(R Z5493 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2545 49),Z6146,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z6833 u68 68),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z6839 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4797 u86 86),(R Z7487 u116 116),(R u15 Z763 15)⟩,⟨Z1833,(R (R Z5512 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6156,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,Z6970,(R u1 Z207 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R Z7731 u116 116),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2015,Z5617,Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z6328,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3875,Z7117,(R (R Z401 u68 68) u104 104)⟩,⟨Z1413,(R Z5054 u76 76),Z1413,Z1413⟩,⟨(R Z2211 u47 47),Z5777,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3086,Z6556,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4478,Z7256,(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 Z2349 48),(R Z5998 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3237 63),(R Z6735 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z6862 u68 68),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4836,Z7633,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R (R Z5537 u26 26) u90 90),Z1885,Z1885⟩,⟨(R Z2645 u116 116),Z6196,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z261,Z3704,Z6995,Z261⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z4968 u26 26) u76 76) u90 90),Z7793,(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5663,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2940 113),Z6430,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3994 u26 26) u90 90),Z7146,(R u65 Z452 65)⟩,⟨Z1479,(R (R Z5104 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2240,Z5808,Z2240,Z2240⟩,⟨(R Z3119 u116 116),Z6600,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z702,Z4586,Z7295,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2367,Z6038,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R Z6755 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,Z6896,(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4867,Z7655,(R u84 Z948 84)⟩,⟨Z1919,(R (R Z5556 u26 26) u90 90),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6242,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3762,Z7027,(R Z294 u86 86)⟩,⟨(R Z1260 u26 26),(R Z5002 u76 76),(R Z7850 u116 116),(R Z1260 u26 26)⟩,⟨Z2108,Z5723,Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6474,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4170,Z7177,(R u15 Z518 15)⟩,⟨Z1508,Z5139,Z1508,Z1508⟩,⟨Z2276,(R Z5846 u106 106),Z2276,Z2276⟩,⟨(R u127 Z3162 127),(R Z6664 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z720,(R Z4739 u76 76),Z7361,Z720⟩,⟨Z1783,(R Z5388 u86 86),Z1783,Z1783⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6082,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3295 127),(R Z6784 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z6920,(R u65 Z128 65)⟩,⟨Z1037,(R Z4887 u106 106),Z7693,Z1037⟩,⟨(R u118 Z1956 118),(R (R Z5579 u26 26) u90 90),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6280,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3832,Z7060,(R u79 Z331 79)⟩,⟨Z1369,(R Z5026 u76 76),Z1369,Z1369⟩,⟨Z2146,Z5756,Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6516,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z582,(R (R Z4374 u26 26) u90 90),Z7228,Z582⟩,⟨(R Z1550 u86 86),Z5169,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2318 u47 47),(R Z5962 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3210,(R Z6714 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u106 106),Z7439,(R u79 Z746 79)⟩,⟨Z1814,(R (R Z5429 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R Z6819 u68 68),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3460,(R (R Z6845 u68 68) u116 116),(R u1 Z11 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4815 u26 26) u90 90),(R Z7585 u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1837 40),(R (R Z5520 u26 26) u90 90),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2577 113),Z6168,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,Z6974,(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R (R Z4943 u76 76) u86 86),Z7744,(R Z1151 u24 24)⟩,⟨(R Z2024 u104 104),Z5624,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2865 40),(R Z6338 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,Z7122,(R u1 Z415 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5077 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2218,Z5787,Z2218,Z2218⟩,⟨Z3094,Z6568,Z3094,Z3094⟩⟩,⟨⟨Z676,Z4510,Z7266,Z676⟩,⟨(R u88 Z1646 88),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2354,(R Z6012 u68 68),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R Z6739 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R Z6873 u68 68),(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4851,Z7638,(R (R Z885 u20 20) u26 26)⟩,⟨Z1893,(R (R Z5542 u26 26) u90 90),Z1893,Z1893⟩,⟨(R Z2670 u20 20),Z6204,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z267,Z3719,Z7000,Z267⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R Z7809 u116 116),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2046 40),(R Z5688 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2952 113),(R Z6440 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z4018,Z7158,Z470⟩,⟨Z1490,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1490,Z1490⟩,⟨Z2245,(R Z5818 u106 106),Z2245,Z2245⟩,⟨(R Z3123 u116 116),Z6612,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z707,(R Z4621 u106 106),Z7321,Z707⟩,⟨Z1735,(R Z5373 u86 86),Z1735,Z1735⟩,⟨Z2384,Z6052,Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z6760 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3572,Z6901,(R Z87 u68 68)⟩,⟨(R u84 Z952 84),Z4871,Z7663,(R u84 Z952 84)⟩,⟨Z1924,(R (R Z5561 u26 26) u90 90),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6250,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3767,Z7033,(R Z298 u86 86)⟩,⟨(R Z1282 u90 90),(R Z5006 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2133 u106 106),Z5730,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,(R Z6482 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z530 15),(R Z4262 u86 86),Z7190,(R u15 Z530 15)⟩,⟨Z1515,Z5148,Z1515,Z1515⟩,⟨(R (R Z2292 u76 76) u106 106),Z5867,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),Z6676,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4743 u76 76),Z7412,(R u15 Z726 15)⟩,⟨Z1789,(R (R Z5397 u86 86) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2510 49),(R Z6090 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z6789 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3617,Z6927,Z146⟩,⟨Z1048,Z4897,Z7708,Z1048⟩,⟨(R u118 Z1960 118),Z5587,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,Z7071,(R u79 Z344 79)⟩,⟨Z1382,(R Z5030 u76 76),Z1382,Z1382⟩,⟨Z2150,(R Z5761 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3056 127),(R Z6524 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,(R (R Z4386 u26 26) u90 90),Z7234,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5184,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2328,(R Z5970 u68 68),Z2328,Z2328⟩,⟨(R u118 Z3214 118),(R Z6720 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4766,Z7449,(R u79 Z750 79)⟩,⟨(R u40 Z1819 40),(R Z5466 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2536 113),Z6128,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R Z6824 u68 68),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z6851 u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4819 u26 26) u90 90) u106 106),Z7596,(R u79 Z792 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5525 u26 26) u90 90) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2597 49),Z6176,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3670,(R Z6979 u116 116),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z4949 u76 76) u86 86),(R Z7756 u116 116),(R u88 Z1158 88)⟩,⟨Z2029,(R Z5636 u106 106),Z2029,Z2029⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6406,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7127,(R u65 Z434 65)⟩,⟨(R u84 Z1438 84),(R (R Z5081 u86 86) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2225,Z5793,Z2225,Z2225⟩,⟨Z3100,Z6580,Z3100,Z3100⟩⟩,⟨⟨Z685,(R Z4526 u106 106),Z7279,Z685⟩,⟨Z1655,(R Z5350 u86 86),Z1655,Z1655⟩,⟨Z2358,(R (R Z6018 u68 68) u116 116),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z6744 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,(R (R Z6878 u68 68) u116 116),(R u1 Z40 1)⟩,⟨(R Z889 u26 26),Z4858,Z7643,(R Z889 u26 26)⟩,⟨Z1899,(R (R Z5546 u26 26) u90 90),Z1899,Z1899⟩,⟨Z2700,Z6216,Z2700,Z2700⟩⟩,⟨⟨Z272,Z3735,Z7011,Z272⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z7834 u116 116),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5711,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2958 113),Z6454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4060 u76 76) u86 86),Z7163,(R Z484 u26 26)⟩,⟨Z1495,(R (R Z5113 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2252,Z5831,Z2252,Z2252⟩,⟨(R u63 Z3137 63),(R Z6620 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z712,(R Z4654 u106 106),Z7338,Z712⟩,⟨Z1751,(R Z5379 u86 86),Z1751,Z1751⟩,⟨(R (R Z2397 u106 106) u112 112),Z6062,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6768 u68 68),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z6908,(R u1 Z91 1)⟩,⟨(R u84 Z998 84),Z4877,Z7677,(R u84 Z998 84)⟩,⟨Z1929,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1929,Z1929⟩,⟨(R u118 Z2782 118),Z6260,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7043,(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5014 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2138,(R Z5735 u106 106),Z2138,Z2138⟩,⟨(R (R Z3015 u90 90) u106 106),Z6494,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4278 u86 86),Z7197,(R u79 Z555 79)⟩,⟨(R Z1522 u26 26),Z5154,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2300,Z5922,Z2300,Z2300⟩,⟨Z3189,Z6688,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z732 15),(R Z4748 u76 76),Z7429,(R u15 Z732 15)⟩,⟨Z1799,(R (R Z5402 u86 86) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2518 49),Z6100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,(R Z6808 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3632,Z6935,(R Z165 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z4905 u76 76) u86 86),Z7719,(R Z1072 u86 86)⟩,⟨(R u118 Z1970 118),Z5599,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u63 Z2824 63),Z6306,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3860,Z7107,Z354⟩,⟨Z1389,(R Z5035 u76 76),Z1389,Z1389⟩,⟨Z2154,Z5766,Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6536,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4410 u26 26) u90 90),Z7243,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2339,(R Z5982 u68 68),Z2339,Z2339⟩,⟨Z3219,(R Z6725 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z754 79),(R Z4787 u86 86),Z7460,(R u79 Z754 79)⟩,⟨(R u40 Z1824 40),(R Z5489 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2541,Z6136,Z2541,Z2541⟩,⟨Z3412,(R Z6829 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z6857 u68 68),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4825 u26 26) u90 90),Z7623,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5533 u26 26) u90 90),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6188,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,Z6988,(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R (R Z4959 u76 76) u106 106),Z7762,(R u88 Z1165 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5656 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2927 49),Z6416,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3943,(R Z7134 u116 116),(R u65 Z446 65)⟩,⟨Z1464,(R Z5086 u86 86),Z1464,Z1464⟩,⟨Z2235,(R Z5799 u106 106),Z2235,Z2235⟩,⟨Z3110,Z6588,Z3110,Z3110⟩⟩,⟨⟨Z690,Z4554,Z7286,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2362 48),Z6030,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3257 127),(R Z6751 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z6889,(R u1 Z44 1)⟩,⟨Z935,Z4862,Z7648,Z935⟩,⟨Z1911,(R (R Z5551 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u49 Z2718 49),(R Z6224 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z284,Z3756,Z7022,Z284⟩,⟨Z1254,(R Z4982 u76 76),(R Z7841 u116 116),Z1254⟩,⟨Z2095,Z5717,Z2095,Z2095⟩,⟨Z2977,Z6462,Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4142,Z7169,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1500,(R Z5131 u106 106),Z1500,Z1500⟩,⟨(R u48 Z2259 48),(R Z5840 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3151 127),Z6656,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z716,(R (R Z4735 u76 76) u86 86),Z7349,Z716⟩,⟨(R Z1762 u106 106),(R (R Z5383 u86 86) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6070,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6780 u68 68),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3594,Z6913,(R u1 Z103 1)⟩,⟨Z1023,Z4882,(R Z7682 u116 116),Z1023⟩,⟨(R u40 Z1937 40),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 Z2793 118),Z6272,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3799,Z7052,(R u15 Z317 15)⟩,⟨Z1355,(R Z5021 u76 76),Z1355,Z1355⟩,⟨Z2142,Z5751,Z2142,Z2142⟩,⟨(R u63 Z3023 63),Z6502,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z573,(R Z4302 u86 86),Z7216,Z573⟩,⟨Z1536,Z5162,Z1536,Z1536⟩,⟨Z2304,(R Z5956 u68 68),Z2304,Z2304⟩,⟨Z3200,Z6700,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4754 u26 26) u90 90),Z7434,(R u79 Z742 79)⟩,⟨Z1809,(R (R Z5421 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2526 113),Z6108,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z6814 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3641,Z6942,(R u1 Z199 1)⟩,⟨Z1082,(R Z4912 u76 76),(R Z7724 u116 116),Z1082⟩,⟨(R u40 Z1983 40),Z5608,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2840 127),Z6314,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3866,Z7112,(R u40 Z368 40)⟩,⟨Z1394,(R (R Z5040 u76 76) u106 106),Z1394,Z1394⟩,⟨Z2191,(R Z5771 u106 106),Z2191,Z2191⟩,⟨Z3075,Z6548,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z648 79),Z4423,Z7249,(R u79 Z648 79)⟩,⟨Z1606,(R (R (R Z5330 u26 26) u86 86) u90 90),Z1606,Z1606⟩,⟨Z2344,(R Z5990 u68 68),Z2344,Z2344⟩,⟨(R u118 Z3223 118),(R Z6730 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4791 u86 86),(R Z7480 u116 116),(R u15 Z759 15)⟩,⟨(R u40 Z1829 40),Z5494,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2549 49),Z6148,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z6834 u68 68),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R Z6842 u68 68),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),Z4803,Z7567,(R u15 Z764 15)⟩,⟨Z1834,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1834,Z1834⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6158 u116 116),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u1 Z211 1),Z3649,Z6971,(R u1 Z211 1)⟩,⟨Z1129,(R (R Z4939 u76 76) u86 86),Z7736,Z1129⟩,⟨Z2016,(R Z5618 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6330,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3878,Z7118,Z406⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5074 u26 26) u86 86) u90 90),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R Z2212 u47 47),Z5778,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,(R Z6558 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),Z4482,Z7261,(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 Z2350 48),(R Z6000 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3238 63),(R Z6736 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z6869 u68 68),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4837,Z7634,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R (R Z5539 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2655,Z6198,Z2655,Z2655⟩⟩,⟨⟨Z262,Z3706,Z6996,Z262⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z4969 u26 26) u76 76) u90 90),(R Z7795 u116 116),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2043 40),Z5664,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u113 Z2943 113),Z6434,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z4002,Z7148,Z455⟩,⟨Z1480,(R (R Z5105 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨Z3120,Z6606,Z3120,Z3120⟩⟩,⟨⟨Z703,Z4590,Z7296,Z703⟩,⟨Z1712,(R (R Z5366 u86 86) u106 106),Z1712,Z1712⟩,⟨Z2368,Z6040,Z2368,Z2368⟩,⟨(R u127 Z3262 127),(R Z6756 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,Z6897,(R u65 Z69 65)⟩,⟨(R u84 Z949 84),Z4868,Z7656,(R u84 Z949 84)⟩,⟨Z1920,(R (R Z5557 u26 26) u90 90),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6244,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z295,Z3763,(R Z7028 u116 116),Z295⟩,⟨Z1273,(R Z5003 u76 76),Z1273,Z1273⟩,⟨Z2125,Z5724,Z2125,Z2125⟩,⟨(R Z2990 u26 26),Z6476,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4178,Z7180,(R u15 Z519 15)⟩,⟨Z1509,(R Z5141 u106 106),Z1509,Z1509⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5850 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z6670,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z721,(R Z4740 u76 76),Z7372,Z721⟩,⟨Z1785,(R Z5389 u86 86),Z1785,Z1785⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6084,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3297 127),(R Z6785 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z6921,(R u65 Z129 65)⟩,⟨Z1038,(R Z4888 u106 106),(R Z7694 u116 116),Z1038⟩,⟨Z1957,(R (R Z5580 u26 26) u90 90),Z1957,Z1957⟩,⟨(R u118 (R Z2803 u86 86) 118),(R Z6282 u116 116),(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3842,Z7062,(R u79 Z334 79)⟩,⟨Z1370,(R Z5027 u76 76),Z1370,Z1370⟩,⟨Z2147,Z5758,Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6518,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z585,(R (R Z4378 u26 26) u90 90),Z7229,Z585⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5173 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2319 u47 47),(R Z5964 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u118 Z3211 118),(R Z6716 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4762,Z7440,(R u79 Z747 79)⟩,⟨Z1815,(R Z5457 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2531 113),Z6121,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z6820 u68 68),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R Z6847 u68 68),(R u1 Z12 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z4816 u26 26) u90 90),Z7587,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1838,(R (R Z5521 u26 26) u90 90),Z1838,Z1838⟩,⟨Z2594,Z6170,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z6976,(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R (R Z4944 u76 76) u86 86),(R Z7745 u116 116),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5625 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2876 40),(R Z6340 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,Z7123,(R u1 Z423 1)⟩,⟨(R u84 Z1425 84),(R Z5078 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2219,(R Z5789 u106 106),Z2219,Z2219⟩,⟨Z3095,Z6570,Z3095,Z3095⟩⟩,⟨⟨Z678,Z4514,Z7268,Z678⟩,⟨(R u88 Z1647 88),(R Z5340 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2355,(R Z6013 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R Z6740 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R Z6874 u68 68),(R u1 Z37 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4852 u106 106),Z7639,(R (R Z886 u20 20) u26 26)⟩,⟨Z1894,(R (R Z5543 u26 26) u90 90),Z1894,Z1894⟩,⟨(R Z2671 u20 20),Z6210,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z268,Z3722,(R Z7006 u116 116),Z268⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z4973 u26 26) u76 76) u90 90),Z7811,(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5708,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z4030,Z7159,Z472⟩,⟨Z1491,(R (R Z5109 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u48 Z2247 48),(R Z5820 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3124,Z6614,Z3124,Z3124⟩⟩,⟨⟨Z708,(R Z4622 u106 106),Z7322,Z708⟩,⟨Z1736,(R Z5374 u86 86),Z1736,Z1736⟩,⟨Z2394,Z6054,Z2394,Z2394⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6761 u68 68) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6905,Z88⟩,⟨Z963,Z4873,Z7666,Z963⟩,⟨(R u40 Z1925 40),(R (R Z5563 u26 26) u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2744 113),Z6252,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3769,(R Z7035 u116 116),(R Z299 u86 86)⟩,⟨(R Z1283 u90 90),(R Z5009 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2134 u106 106),Z5731,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6484 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4263 u86 86),Z7191,(R u15 Z531 15)⟩,⟨Z1516,Z5149,Z1516,Z1516⟩,⟨(R (R Z2293 u76 76) u112 112),Z5882,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3175,(R Z6678 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4744 u76 76) u106 106),Z7422,(R u15 Z727 15)⟩,⟨Z1796,(R (R Z5398 u86 86) u106 106),Z1796,Z1796⟩,⟨(R u49 Z2511 49),(R Z6092 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R Z6790 u68 68) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3618,Z6931,(R Z162 u20 20)⟩,⟨Z1069,Z4901,(R Z7709 u116 116),Z1069⟩,⟨(R u118 Z1967 118),Z5596,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u63 Z2815 63),Z6298,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3849,Z7081,(R u79 Z346 79)⟩,⟨Z1383,(R Z5031 u76 76),Z1383,Z1383⟩,⟨Z2151,Z5762,Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6530,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4390 u26 26) u90 90),(R Z7235 u116 116),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2329,(R Z5972 u68 68),Z2329,Z2329⟩,⟨Z3216,(R Z6721 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R Z7450 u116 116),(R u79 Z751 79)⟩,⟨Z1821,(R Z5474 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R Z6825 u68 68),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z6852 u68 68),(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4821 u26 26) u90 90),Z7604,(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5530 u26 26) u90 90),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2598 49),Z6182,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z6981,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z4950 u76 76) u86 86),Z7758,(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5650,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3903,Z7131,(R u65 Z437 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5082 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2229,Z5794,Z2229,Z2229⟩,⟨Z3101,Z6582,Z3101,Z3101⟩⟩,⟨⟨Z686,Z4534,Z7282,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5353 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2359 48),(R (R Z6020 u68 68) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3254 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R Z6880 u68 68),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4859,Z7644,(R (R Z915 u86 86) u90 90)⟩,⟨Z1900,(R (R Z5548 u26 26) u90 90),Z1900,Z1900⟩,⟨(R u49 Z2712 49),Z6218,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z275,Z3737,Z7012,Z275⟩,⟨Z1235,(R (R (R Z4978 u26 26) u76 76) u90 90),Z7836,Z1235⟩,⟨(R u40 Z2053 40),Z5714,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2961,Z6456,Z2961,Z2961⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7164 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1496,(R (R Z5114 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u48 Z2253 48),Z5835,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3138 63),Z6626,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z713,(R Z4662 u106 106),Z7343,Z713⟩,⟨Z1757,(R Z5380 u86 86),Z1757,Z1757⟩,⟨(R Z2398 u112 112),Z6064,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3271 63),(R Z6773 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z6909,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4878,Z7678,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1931,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1931,Z1931⟩,⟨(R u118 Z2787 118),Z6262,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7045,(R u15 Z309 15)⟩,⟨Z1341,(R Z5015 u76 76),Z1341,Z1341⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨(R (R Z3016 u90 90) u106 106),Z6496,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4286 u86 86) u106 106),Z7198,(R u79 Z556 79)⟩,⟨(R Z1525 u26 26),Z5156,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2301,Z5930,Z2301,Z2301⟩,⟨Z3190,(R Z6690 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u76 76),Z7430,(R u15 Z735 15)⟩,⟨Z1800,(R Z5406 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2520 49),Z6102,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3323,(R Z6809 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3633,Z6936,(R Z166 u20 20)⟩,⟨(R Z1074 u86 86),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z7720 u116 116),(R Z1074 u86 86)⟩,⟨(R Z1972 u104 104),Z5600,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),Z6308,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3861,Z7108,(R u40 Z360 40)⟩,⟨Z1390,(R (R Z5036 u76 76) u106 106),Z1390,Z1390⟩,⟨Z2155,Z5767,Z2155,Z2155⟩,⟨Z3068,Z6538,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4414 u26 26) u90 90),Z7244,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2340,(R Z5984 u68 68),Z2340,Z2340⟩,⟨(R u118 Z3220 118),(R Z6726 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4788 u86 86),Z7464,(R u79 Z755 79)⟩,⟨(R u40 Z1825 40),(R Z5491 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2543 49),Z6138,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3413,(R Z6830 u68 68),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z6858 u68 68),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4827,Z7626,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R (R Z5534 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z6190,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3699,(R Z6989 u116 116),Z244⟩,⟨Z1168,(R Z4964 u76 76),Z7765,Z1168⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5660,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2929 49),Z6418,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3955,Z7136,(R u65 Z447 65)⟩,⟨Z1465,(R Z5087 u86 86),Z1465,Z1465⟩,⟨Z2236,(R Z5800 u106 106),Z2236,Z2236⟩,⟨Z3113,(R Z6590 u116 116),Z3113,Z3113⟩⟩,⟨⟨Z691,(R Z4562 u106 106),(R Z7287 u116 116),Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2363 48),Z6032,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3258 127),(R Z6752 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,Z6890,(R u1 Z45 1)⟩,⟨(R Z939 u20 20),Z4863,(R Z7649 u116 116),(R Z939 u20 20)⟩,⟨Z1912,(R (R (R Z5552 u26 26) u90 90) u106 106),Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6230,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z286,Z3758,Z7023,Z286⟩,⟨(R Z1256 u26 26),(R Z4983 u76 76),(R Z7843 u116 116),(R Z1256 u26 26)⟩,⟨Z2096,(R Z5718 u106 106),Z2096,Z2096⟩,⟨Z2986,Z6464,Z2986,Z2986⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4146,(R Z7171 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨Z1502,Z5135,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R Z5841 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3152 127),Z6658,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z717,(R Z4736 u76 76),(R Z7350 u116 116),Z717⟩,⟨(R Z1763 u106 106),(R Z5384 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6781 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R Z6914 u116 116),(R u1 Z104 1)⟩,⟨Z1025,(R Z4883 u106 106),Z7684,Z1025⟩,⟨(R u40 Z1939 40),(R (R Z5575 u26 26) u90 90),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 Z2796 118),Z6274,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3800,Z7056,(R u15 Z318 15)⟩,⟨Z1356,(R (R Z5022 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2143,Z5753,Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z6510,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,(R Z4306 u86 86),(R Z7224 u116 116),Z579⟩,⟨Z1542,Z5164,Z1542,Z1542⟩,⟨Z2312,(R Z5957 u68 68),Z2312,Z2312⟩,⟨(R Z3201 u54 54),(R Z6706 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4756,Z7435,(R u79 Z743 79)⟩,⟨Z1810,(R (R Z5422 u26 26) u90 90),Z1810,Z1810⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R (R Z6815 u68 68) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R Z6943 u116 116),(R u1 Z200 1)⟩,⟨Z1084,(R Z4913 u76 76),Z7726,Z1084⟩,⟨(R u40 Z1984 40),Z5609,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2846 127),Z6316,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3868,Z7113,(R u40 Z371 40)⟩,⟨Z1400,(R Z5044 u76 76),Z1400,Z1400⟩,⟨Z2203,(R Z5772 u106 106),Z2203,Z2203⟩,⟨Z3082,Z6550,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4426,Z7251,(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5331 u26 26) u86 86) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2345,(R Z5992 u68 68),Z2345,Z2345⟩,⟨Z3226,(R Z6731 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4792 u86 86) u106 106),Z7482,(R u15 Z760 15)⟩,⟨(R u40 Z1830 40),(R (R Z5509 u26 26) u90 90),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2550 49),Z6150,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,(R Z6835 u68 68),Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39522 ok39522)
