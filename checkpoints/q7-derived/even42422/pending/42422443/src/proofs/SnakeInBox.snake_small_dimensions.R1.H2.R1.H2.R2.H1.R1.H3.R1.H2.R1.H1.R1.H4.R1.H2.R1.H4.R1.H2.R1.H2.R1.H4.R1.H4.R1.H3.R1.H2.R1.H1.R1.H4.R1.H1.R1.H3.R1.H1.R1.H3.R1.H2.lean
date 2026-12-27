import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s21657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213927120940) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 837761893963087912) (lf 1351717) (lf 1351717)) (node (lf 120410953375891) (lf 860280997248581652) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329235005) (lf 81368558632980) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624254603) (lf 1135030264486920288) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 981879282807242796) (lf 7315234853) (lf 7315234853)) (node (lf 139103053766813) (lf 97862910771250) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 91266713419814) (lf 3260685) (lf 3260685))) (node (node (lf 15944596496403) (lf 8264843990133075312664) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152768077972) (lf 117660227125306) (lf 134152768077972) (lf 134152768077972)) (node (lf 16711999657) (lf 1004423677276291154) (lf 16711999657) (lf 16711999657)) (node (lf 3178821) (lf 7248314428) (lf 3178821) (lf 3178821))) (node (node (lf 51129237020685) (lf 7895981168451274506268) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696652828) (lf 9150548944137946316878) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16309182643) (lf 9002677717688710758412) (lf 16309182643) (lf 16309182643)) (lf 3506553))) (node (node (node (lf 1204363) (lf 10939433006) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8265105207707556298792) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 1098983322371915796) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007711) (lf 1098959680724140052) (lf 1007711) (lf 1007711))) (node (node (lf 95118293049483) (lf 756683906530738192) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 12214255662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843297) (lf 1098983324787834936) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 93463857627178) (lf 3522845) (lf 3522845))) (node (node (lf 1677910035) (lf 7895981166252251250712) (lf 1677910035) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 16912449600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742763) (lf 801722100888010760) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 7248330820) (lf 3178833) (lf 3178833))) (node (node (lf 990879889489035404) (lf 8264979100320919928860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 9298167939321234718810) (lf 1663171) (lf 1663171)) (node (lf 8121147479) (lf 909804095509397516) (lf 8121147479) (lf 8121147479)) (lf 123156241842243))) (node (node (node (lf 11074117765) (lf 524323) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 100067101294636) (lf 31338833158153) (lf 31338833158153)) (node (lf 16711950489) (lf 122606553006116) (lf 16711950489) (lf 16711950489)) (node (lf 9445859000902036996286) (lf 90164651589668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956871) (lf 9664053264) (lf 9731956871) (lf 9731956871)) (node (lf 7583670289) (lf 14362001454) (lf 7583670289) (lf 7583670289)) (node (lf 1990885) (lf 12818366532) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 97861233049650) (lf 3244331) (lf 3244331))) (node (node (lf 13745439023113) (lf 10201071640) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 1117024657037197376) (lf 16711622839) (lf 16711622839)) (node (lf 7584211051) (lf 97860561813512) (lf 7584211051) (lf 7584211051)) (node (lf 3440987) (lf 1098989367538090058) (lf 3440987) (lf 3440987))) (node (node (lf 1826971) (lf 981870486714220572) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 6375899144) (lf 129207314800843) (lf 129207314800843)) (node (lf 1693423836756607032) (lf 9002749779680795328532) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 1116999920173121560))) (node (node (node (lf 9740061023700435124228) (lf 16913031292) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 927836086473326636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9224371956933029609626) (lf 1098983323579875366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1157563659344281824) (lf 1098968476817391652) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10738606220) (lf 1134986279256588304) (lf 10738606220) (lf 10738606220)) (node (lf 16308920467) (lf 1080963973643763766) (lf 16308920467) (lf 16308920467)) (node (lf 7852564549) (lf 134153237332036) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 990889780731052082) (lf 3359035) (lf 3359035))) (node (node (lf 3959644179) (lf 8855446045267516456984) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998013082) (lf 123159664394326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17181843694) (lf 120952453627912) (lf 17181843694) (lf 17181843694)) (lf 3195245)) (node (node (lf 6510092321) (lf 8855211866882985787432) (lf 6510092321) (lf 6510092321)) (node (lf 130856783569038) (lf 860278797688422412) (lf 130856783569038) (lf 130856783569038)) (node (lf 16980599019) (lf 801722101559345172) (lf 16980599019) (lf 16980599019)) (lf 107213658521640)))) (node (node (node (node (lf 155655) (lf 1008913530458210348) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 11274813480) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1089988771729391762) (lf 105013293056020) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 114852675792889672121417788) (lf 990873288056537108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624500363) (lf 8855121781696298680336) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 8265105209906579554348) (lf 59927477723173) (lf 59927477723173)) (node (lf 1135030266232520860) (lf 97863783407666) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195157) (lf 1098969576328790054) (lf 3195157) (lf 3195157))) (node (node (lf 10182981044251920580612) (lf 6715371531134182948888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 138550948364346) (lf 31339772796967) (lf 31339772796967)) (node (lf 2040037) (lf 1098993770618060882) (lf 2040037) (lf 2040037)) (node (lf 3293509) (lf 134148203790396) (lf 3293509) (lf 3293509))) (node (node (lf 85837127663781805736280076) (lf 9297933718055750565916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 9298167932724164952142) (lf 516151) (lf 516151)) (node (lf 68727597867109) (lf 765688907030675468) (lf 68727597867109) (lf 68727597867109)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 131952334995502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 837764092583591980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 65426781003847) (lf 1004400584444756004) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105591) (lf 1098959680724369428) (lf 2105591) (lf 2105591))) (node (node (lf 95118293049477) (lf 774698303832293392) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686701) (lf 12482723886) (lf 7583686701) (lf 7583686701)) (node (lf 17248821469) (lf 6375899196) (lf 17248821469) (lf 17248821469)) (node (lf 3490079) (lf 93465736773674) (lf 3490079) (lf 3490079))) (node (node (lf 5838659603) (lf 9297933715856727310360) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023607) (lf 1117005965339246656) (lf 66524816023607) (lf 66524816023607)) (node (lf 16846250187) (lf 945837291111350280) (lf 16846250187) (lf 16846250187)) (node (lf 3342673) (lf 1098989367538040900) (lf 3342673) (lf 3342673))) (node (node (lf 516123) (lf 1080949679992602652) (lf 516123) (lf 516123)) (node (lf 1459221259480481796) (lf 12818571332) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712130803) (lf 76973062258700) (lf 16712130803) (lf 16712130803)) (lf 107212047761424))) (node (node (node (lf 2617319431) (lf 131952334995520) (lf 2617319431) (lf 2617319431)) (node (lf 12416524453) (lf 9150404810258172526636) (lf 12416524453) (lf 12416524453)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 90167201726500) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187857) (lf 1134986279256440848) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 16643981358) (lf 7583834129) (lf 7583834129)) (node (lf 1990887) (lf 111063492804676) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 990889780730953778) (lf 3162419) (lf 3162419))) (node (node (lf 10330428896601853558792) (lf 1116976278525181976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116994424628641944) (lf 117661569302606) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7449927759) (lf 1098976173398310920) (lf 7449927759) (lf 7449927759)) (node (lf 3318163) (lf 1098989367538319434) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 8265123215508996046876) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 111057050353672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2040053) (lf 747678907372978196) (lf 2040053) (lf 2040053)) (lf 878296495806578716))) (node (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 1008900880973955116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725987057755) (lf 105014769516586) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 828753594928267302) (lf 3285391) (lf 3285391))) (node (node (lf 5570207763) (lf 131951059927056) (lf 5570207763) (lf 5570207763)) (node (lf 12416606373) (lf 131953610063926) (lf 12416606373) (lf 12416606373)) (node (lf 1876133) (lf 115455096930374) (lf 1876133) (lf 1876133)) (node (lf 3522875) (lf 990889781804892210) (lf 3522875) (lf 3522875))) (node (node (lf 12550643867) (lf 92369446043676) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 123159932829786) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852679251) (lf 134148203872264) (lf 7852679251) (lf 7852679251)) (lf 3342701)) (node (node (lf 10805780625) (lf 837761893560336424) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192721) (lf 76970377863180) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315707) (lf 7748434233061047418900) (lf 16846315707) (lf 16846315707)) (lf 1116999921246863400)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 1116985074618204200) (lf 11611185285) (lf 11611185285)) (node (lf 64327672045651) (lf 122605479182356) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754468946164) (lf 945837291111759892) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 80999653353768227677749252) (lf 6862891436130552741904) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 8855446056262632734764) (lf 95119165653132) (lf 95119165653132)) (node (lf 794719) (lf 122607895085112) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 801734199408476202) (lf 3326229) (lf 3326229))) (node (node (lf 10268876947) (lf 9150341748868272947224) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 9298167921729048674362) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16712081577) (lf 134153237332076) (lf 16712081577) (lf 16712081577)) (node (lf 3293511) (lf 990907372917112892) (lf 3293511) (lf 3293511))) (node (node (lf 88521223348365) (lf 1008892084880785436) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575929) (lf 1117015860944044116) (lf 4362575929) (lf 4362575929)) (node (lf 13724918087124272316500) (lf 801717704855011340) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 927848737836482614) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 963864884029014060) (lf 2751782949) (lf 2751782949)) (node (lf 1108007568553951382) (lf 105014366863396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 765702103854563364) (lf 2056439) (lf 2056439))) (node (node (lf 774704907479523466) (lf 94567664025616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362461201) (lf 524334) (lf 4362461201) (lf 4362461201)) (node (lf 843877) (lf 6375997500) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 97861098766386) (lf 3227941) (lf 3227941))) (node (node (lf 10268893319) (lf 1008889885857529880) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 981902372551442496) (lf 35737953443865) (lf 35737953443865)) (node (lf 68727060930605) (lf 90163980304392) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490133) (lf 990907372917112900) (lf 3490133) (lf 3490133))) (node (node (lf 1319067) (lf 117658213859356) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 81370235961352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781975) (lf 8117513225325939146764) (lf 16577781975) (lf 16577781975)) (lf 1080971122617221136))) (node (node (node (lf 11208351879) (lf 1597524) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 7600896322462261133356) (lf 58827831894059) (lf 58827831894059)) (node (lf 138003542139083) (lf 1099000915631702052) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034753) (lf 1098968476817063972) (lf 8658034753) (lf 8658034753))) (node (node (lf 44531361882121) (lf 102264245534736) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357227327522) (lf 1008926169741606958) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1925315) (lf 115461539381316) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 945853783786176562) (lf 3309875) (lf 3309875))) (node (node (lf 10805780629) (lf 123155503644696) (lf 10805780629) (lf 10805780629)) (node (lf 67624059232307) (lf 138552290541646) (lf 67624059232307) (lf 67624059232307)) (node (lf 16175194319) (lf 945857082320945160) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 9003002015344788996178) (lf 3490145) (lf 3490145))) (node (node (lf 2214830097) (lf 9298167905236374257692) (lf 2214830097) (lf 2214830097)) (node (lf 61028331806795) (lf 120952655151112) (lf 61028331806795) (lf 61028331806795)) (node (lf 2039993) (lf 6567806583544469602324) (lf 2039993) (lf 2039993)) (lf 1008913529384468508))) (node (node (node (lf 2885804043) (lf 138551552344148) (lf 2885804043) (lf 2885804043)) (node (lf 7315234859) (lf 11543412780) (lf 7315234859) (lf 7315234859)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 7748461264554416341030) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 8265105194513416765456) (lf 10134659219) (lf 10134659219)) (node (lf 16443138213) (lf 8265105215404137693238) (lf 16443138213) (lf 16443138213)) (node (lf 6912794663) (lf 134155384815686) (lf 6912794663) (lf 6912794663)) (node (lf 3326269) (lf 101162318004280) (lf 3326269) (lf 3326269))) (node (node (lf 12550627467) (lf 9297915703657241051164) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 136354475212896) (lf 35738221912093) (lf 35738221912093)) (node (lf 7718199347) (lf 134148204101640) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 303139) (lf 92364614254632) (lf 303139) (lf 303139)) (node (lf 1513271053890756624) (lf 945832893937762316) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2072701) (lf 828743699323617300) (lf 2072701) (lf 2072701)) (lf 878301994438541356)))) (node (node (node (node (lf 1597573) (lf 102265520603182) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 131952670539816) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158293) (lf 945837291984273428) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754468896988) (lf 7748542319452104507412) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 9887652997285959254020) (lf 9150287701274697891856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 9298239971626505338924) (lf 3154468903) (lf 3154468903)) (node (lf 1843423) (lf 1004418177973239864) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 990885382684377130) (lf 3490073) (lf 3490073))) (node (node (lf 10268876933) (lf 774702703086764056) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 14630469696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 76970377445384) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 111055641034820) (lf 3293515) (lf 3293515))) (node (node (lf 720662262378037388) (lf 100066027552796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 9298140915524447191126) (lf 565315) (lf 565315)) (node (lf 16980582645) (lf 990868890009960460) (lf 16980582645) (lf 16980582645)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 927848738104918074) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 1116987273641312300) (lf 2751782921) (lf 2751782921)) (node (lf 2040023) (lf 122606552924196) (lf 2040023) (lf 2040023)) (node (lf 2023663) (lf 7453313358275015016484) (lf 2023663) (lf 2023663))) (node (node (lf 5301723147) (lf 9150359758868735950864) (lf 5301723147) (lf 5301723147)) (node (lf 3020234769) (lf 131948912050222) (lf 3020234769) (lf 3020234769)) (node (lf 942187) (lf 7248273468) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 945853783786094642) (lf 3162407) (lf 3162407))) (node (node (lf 12282159239) (lf 9150404799263056248856) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617518104) (lf 1080983764853276736) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 13429788193594314407980) (lf 990883183660941320) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3490135) (lf 990907372917112902) (lf 3490135) (lf 3490135))) (node (node (lf 1826977) (lf 136349911810076) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 105014500835336) (lf 1663051) (lf 1663051)) (node (lf 1693423836756623476) (lf 738671707312914452) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 10939990040))) (node (node (node (lf 22541666164741) (lf 15033720928) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431499) (lf 8264979109117012951084) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410684874907) (lf 105014501015590) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 90167201890340) (lf 17249050865) (lf 17249050865))) (node (node (lf 87970662170764) (lf 9664200720) (lf 87970662170764) (lf 87970662170764)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 120952655151172) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 909824986633027634) (lf 3506487) (lf 3506487))) (node (node (lf 1269787) (lf 8265069170114444247064) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 16107044948) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1974385) (lf 7248248840) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 4362346521) (lf 774711499179786280) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644899552838074382) (lf 134148203995144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615707) (lf 765693305882492948) (lf 8389615707) (lf 8389615707)) (lf 107213658374184))) (node (node (node (lf 5033517067) (lf 1008926176385433690) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 138550008840236) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718556701) (lf 97860763222066) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293449) (lf 91266713354278) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 9298239956233342550032) (lf 14161240211) (lf 14161240211)) (node (lf 16443187349) (lf 1008908577555349562) (lf 16443187349) (lf 16443187349)) (node (lf 16040911015) (lf 134153237332048) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 111055641018428) (lf 3440961) (lf 3440961))) (node (node (lf 15944730714125) (lf 774704902110019612) (lf 15944730714125) (lf 15944730714125)) (node (lf 11658630518499585654812) (lf 963883575726997582) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16443662515) (lf 666609715228344332) (lf 16443662515) (lf 16443662515)) (lf 3375481)) (node (node (lf 1351843) (lf 819747495453573160) (lf 1351843) (lf 1351843)) (node (lf 102158438002440724053245970) (lf 1098983321835044876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926889558077) (lf 945837291111677972) (lf 70926889558077) (lf 70926889558077)) (lf 107213926957100))))) (node (node (node (node (node (lf 90117) (lf 1008900880973791267) (lf 90117) (lf 90117)) (node (lf 10773096719422698307588) (lf 102265856147496) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 133605092909203) (lf 860288693830090772) (lf 133605092909203) (lf 133605092909203)) (node (lf 68726792364093) (lf 909808493555908628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476787339) (lf 684626311284719632) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 1080958476085788716) (lf 4094009357) (lf 4094009357)) (node (lf 139103322218653) (lf 122607492431922) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293453) (lf 1098969576328691750) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 9297861658262689251352) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152365310100) (lf 123157785346106) (lf 134152365310100) (lf 134152365310100)) (node (lf 1892521) (lf 115461539594322) (lf 1892521) (lf 1892521)) (node (lf 3195205) (lf 134148203774012) (lf 3195205) (lf 3195205))) (node (node (lf 51131384569877) (lf 8264916049926136627228) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 9298122896727891165262) (lf 1564735) (lf 1564735)) (node (lf 9224480056519836713138) (lf 738667308729532428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 1597579) (lf 13086916654) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 8265123222106065813544) (lf 100616656707719) (lf 100616656707719)) (node (lf 12544308438262509879364) (lf 860278799299035172) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974943) (lf 8117513229723985657876) (lf 974943) (lf 974943))) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485289) (lf 100061195714606) (lf 3154485289) (lf 3154485289)) (node (lf 12987084341976450695248) (lf 1099000916973879352) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359007) (lf 945849385739649066) (lf 3359007) (lf 3359007))) (node (node (lf 1677910023) (lf 8043555118842196099096) (lf 1677910023) (lf 1677910023)) (node (lf 1515577) (lf 963883575726948416) (lf 1515577) (lf 1515577)) (node (lf 7181262891) (lf 828743699054886920) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 134148203790404) (lf 3211601) (lf 3211601))) (node (node (lf 270359) (lf 10469507100) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 76971183210508) (lf 8121147447) (lf 8121147447)) (lf 878294295977984016))) (node (node (node (lf 11074183301) (lf 1335360) (lf 11074183301) (lf 11074183301)) (node (lf 3825541129) (lf 819749695819005996) (lf 3825541129) (lf 3825541129)) (node (lf 2039961) (lf 945860936114782244) (lf 2039961) (lf 2039961)) (node (lf 2105473) (lf 909817289648865316) (lf 2105473) (lf 2105473))) (node (node (lf 13892722831) (lf 1008885487811018768) (lf 13892722831) (lf 13892722831)) (node (lf 4362412049) (lf 14630469678) (lf 4362412049) (lf 4362412049)) (node (lf 1876163) (lf 6375915588) (lf 1876163) (lf 1876163)) (node (lf 3260715) (lf 909824986230325298) (lf 3260715) (lf 3260715))) (node (node (lf 18143619751945) (lf 927825091357048856) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 1135039055815114816) (lf 101717107875993) (lf 101717107875993)) (node (lf 7584211047) (lf 97861098684424) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 8117513259410799607882) (lf 3490139) (lf 3490139))) (node (node (lf 1237135) (lf 1008892084881096732) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 14965833736) (lf 120410416439435) (lf 120410416439435)) (node (lf 2040055) (lf 6567788569145960087572) (lf 2040055) (lf 2040055)) (lf 1135014318682636312))) (node (node (node (lf 9740061028098481635332) (lf 963883583041880142) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944578930204834) (lf 94563637657644) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 765703200681836582) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 113259361976336) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 1116992771199598646) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852564517) (lf 134148203995204) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 1098976173398556722) (lf 3391803) (lf 3391803))) (node (node (lf 6107389979) (lf 6346436651858344083484) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990771) (lf 7248314376) (lf 1990771) (lf 1990771)) (lf 3244397)) (node (node (lf 10805813401) (lf 9150359772062875484200) (lf 10805813401) (lf 10805813401)) (node (lf 62128917192783) (lf 801717703714160652) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599003) (lf 801722102096216084) (lf 16980599003) (lf 16980599003)) (lf 13087604776)))) (node (node (node (node (lf 155659) (lf 1080958479508570156) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 927833887450071080) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1089990970752647314) (lf 81370236289044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067245789) (lf 81371108769812) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1155085) (lf 6198808649475800924176) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 8855401020266358947884) (lf 59926403915789) (lf 59926403915789)) (node (lf 138553297944732) (lf 105015708975160) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227925) (lf 9002956955159259398182) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046450943836164) (lf 756688304577249304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 1135009369000935482) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711983273) (lf 122610311331932) (lf 16711983273) (lf 16711983273)) (node (lf 3342661) (lf 111057922768956) (lf 3342661) (lf 3342661))) (node (node (lf 86322065875085) (lf 837755296490569756) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 981902372551442516) (lf 516143) (lf 516143)) (node (lf 68727597867093) (lf 801717703512834060) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))) (node (node (node (lf 872488965) (lf 131954482479150) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 94562295332908) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248672278) (lf 860288694903832612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 6789149506826970382372) (lf 2105583) (lf 2105583))) (node (node (lf 6346382602072256233604) (lf 6715389541134645952528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362461225) (lf 102260219002926) (lf 4362461225) (lf 4362461225)) (node (lf 15101304993) (lf 14965833788) (lf 15101304993) (lf 15101304993)) (node (lf 3522847) (lf 1098971775352045610) (lf 3522847) (lf 3522847))) (node (node (lf 5838659591) (lf 837753097467314200) (lf 5838659591) (lf 5838659591)) (node (lf 31339772715033) (lf 123151745450048) (lf 31339772715033) (lf 31339772715033)) (node (lf 16846250155) (lf 81371108376584) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 120952453726276) (lf 3162451) (lf 3162451))) (node (node (lf 778267) (lf 1134992876326354972) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 105012755791880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712130791) (lf 1098955282677530636) (lf 16712130791) (lf 16712130791)) (lf 107212047908880))) (node (node (node (lf 4764803079) (lf 131954482479168) (lf 4764803079) (lf 4764803079)) (node (lf 101166412513444) (lf 9297978762848117375020) (lf 101166412513444) (lf 101166412513444)) (node (lf 104576584825608357357895706) (lf 105014367191076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067521) (lf 945846087204765732) (lf 8658067521) (lf 8658067521))) (node (node (lf 9346855575561) (lf 819734301314039824) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124825265393434640) (lf 16912449582) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1892547) (lf 111057050353732) (lf 1892547) (lf 1892547)) (node (lf 3195187) (lf 97863783186482) (lf 3195187) (lf 3195187))) (node (node (lf 10330428900450345598984) (lf 1134990677303099416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 101159096745992) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 1098993765584617552) (lf 3375457) (lf 3375457))) (node (node (lf 1826959) (lf 9298140883638609985564) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 122609103093768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114361) (lf 7748380189865518874644) (lf 16712114361) (lf 16712114361)) (lf 13087506460))) (node (node (node (lf 1006739467) (lf 123156241842260) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 1080958476085624876) (lf 1417261) (lf 1417261)) (node (lf 53332555816989) (lf 93464864260138) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 828753595465138214) (lf 3293443) (lf 3293443))) (node (node (lf 3422740499) (lf 136349106503696) (lf 3422740499) (lf 3422740499)) (node (lf 12416606357) (lf 136351656640566) (lf 12416606357) (lf 12416606357)) (node (lf 1892455) (lf 122609640030278) (lf 1892455) (lf 1892455)) (node (lf 3178813) (lf 9003001997752602951730) (lf 3178813) (lf 3178813))) (node (node (lf 14698127515) (lf 756690504942682140) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 131956025983066) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852679219) (lf 990907372917112840) (lf 7852679219) (lf 7852679219)) (lf 3285391)) (node (node (lf 15100813465) (lf 92363272077352) (lf 15100813465) (lf 15100813465)) (node (lf 1513271053890756686) (lf 105012756250636) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846250203) (lf 8117369114535909539860) (lf 16846250203) (lf 16846250203)) (lf 94568939110444)))) (node (node (node (node (lf 1138821) (lf 1135001675037114412) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1134999473396121640) (lf 15369347237) (lf 15369347237)) (node (lf 51132995624981) (lf 105013293219860) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606975708) (lf 81371108786196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9887580933094851559428) (lf 702640711002193936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611226276) (lf 9150593961442522431532) (lf 11611226276) (lf 11611226276)) (node (lf 778331) (lf 122607895101496) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 9002812842170206535722) (lf 3375385) (lf 3375385))) (node (node (lf 10537312403) (lf 774702701878804504) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 13825065024) (lf 101717107957927) (lf 101717107957927)) (node (lf 1974441) (lf 134148204101727) (lf 1974441) (lf 1974441)) (node (lf 3342663) (lf 1098993765584617532) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682645) (lf 1080949679992455196) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575905) (lf 8265123247394833252438) (lf 4362575905) (lf 4362575905)) (node (lf 13724936101522781798484) (lf 801717706734059532) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 1008906383028650038) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 981879282806931500) (lf 31338833174565) (lf 31338833174565)) (node (lf 1843415) (lf 90166329376804) (lf 1843415) (lf 1843415)) (node (lf 2056431) (lf 9002812838871671652388) (lf 2056431) (lf 2056431))) (node (node (lf 774704907278172292) (lf 774698306382430224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834159) (lf 113254932676654) (lf 7583834159) (lf 7583834159)) (node (lf 876645) (lf 115461539381308) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 97861232984114) (lf 3260709) (lf 3260709))) (node (node (lf 12282175639) (lf 1080947480969199640) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 1008923970718318656) (lf 66524816023593) (lf 66524816023593)) (node (lf 13429788193594314408036) (lf 990882084149297160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 1098993765584617540) (lf 3359063) (lf 3359063))) (node (node (lf 1319063) (lf 119857237147676) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 105014366601224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781943) (lf 9002956940865608237068) (lf 16577781943) (lf 16577781943)) (lf 878294296514854936))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 837764094328520748) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 121510733373595) (lf 860280998456541222) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 90167201808420) (lf 8657969217) (lf 8657969217))) (node (node (lf 5435957261) (lf 837748701165731856) (lf 5435957261) (lf 5435957261)) (node (lf 11289920813158002606098) (lf 1080987063388209198) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990851) (lf 115455096930372) (lf 1990851) (lf 1990851)) (node (lf 3326259) (lf 990889780730970162) (lf 3326259) (lf 3326259))) (node (node (lf 12416393365) (lf 131951596797976) (lf 12416393365) (lf 12416393365)) (node (lf 67623924949035) (lf 14362001492) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040943823) (lf 101162317971464) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 1098993765584830546) (lf 3514795) (lf 3514795))) (node (node (lf 4362346525) (lf 774711497971826728) (lf 4362346525) (lf 4362346525)) (node (lf 61028331806791) (lf 122610311200776) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056315) (lf 765693304540315668) (lf 2056315) (lf 2056315)) (lf 1135014318951071772))) (node (node (node (lf 5033287691) (lf 981902379597906006) (lf 5033287691) (lf 5033287691)) (node (lf 33538124898341) (lf 123156845821996) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725987057749) (lf 105014769844266) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 828753598149492774) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 8265123208911926280208) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 8265123229802647207990) (lf 16443138197) (lf 16443138197)) (node (lf 1958119) (lf 1004423676739420234) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 1098979471933276216) (lf 3350935) (lf 3350935))) (node (node (lf 14698111115) (lf 774704900902060060) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577896691) (lf 6272559594774731063308) (lf 16577896691) (lf 16577896691)) (lf 3309941)) (node (node (lf 319523) (lf 1080956277062221864) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 990868890211549196) (lf 1728595) (lf 1728595)) (node (lf 68727732084845) (lf 81368424349716) (lf 68727732084845) (lf 68727732084845)) (lf 837764099630121004)))) (node (node (node (node (lf 1138823) (lf 10939269166) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 136350717116456) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327672045637) (lf 990873288258060308) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 945837291111841812) (lf 1056887) (lf 1056887))) (node (node (lf 9887652997286160605188) (lf 9297861653864642740240) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7449468971) (lf 9298276000423524368428) (lf 7449468971) (lf 7449468971)) (node (lf 1827035) (lf 990896933730746424) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 93465736609834) (lf 3391773) (lf 3391773))) (node (node (lf 10537312389) (lf 94568200896536) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 15033172032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7449976939) (lf 76973061799944) (lf 7449976939) (lf 7449976939)) (node (lf 3342667) (lf 5369282628) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489084564) (lf 8264961085922410414108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 16980549861) (lf 76973062193164) (lf 16980549861) (lf 16980549861)) (lf 3506559))) (node (node (node (lf 4630683653) (lf 963877535123947578) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 1135001672419229740) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761433) (lf 909832139095752740) (lf 1761433) (lf 1761433)) (node (lf 2023615) (lf 7748461263454904713252) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 9297933711458680799248) (lf 5301723143) (lf 5301723143)) (node (lf 7583670313) (lf 136347495432238) (lf 7583670313) (lf 7583670313)) (node (lf 106994141370981130044981282) (lf 12818677820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 990889780730888242) (lf 3211559) (lf 3211559))) (node (node (lf 14429642887) (lf 837753097870065688) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242289688) (lf 1080987063388209216) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 13429788191944845590572) (lf 93463052107784) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3539287) (lf 1098993765584617542) (lf 3539287) (lf 3539287))) (node (node (lf 1269911) (lf 138548935098396) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 105015708942344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13872528070710259515448) (lf 7748371182666264117268) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 8855274919476792344620) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956933029675210) (lf 105014501081126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050849) (lf 8117513238520078680100) (lf 17249050849) (lf 17249050849))) (node (node (lf 9731948684) (lf 1008885487811166224) (lf 9731948684) (lf 9731948684)) (node (lf 16308953267) (lf 12214337590) (lf 16308953267) (lf 16308953267)) (node (lf 7852630117) (lf 122610311200836) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 909824988512075826) (lf 3522871) (lf 3522871))) (node (node (lf 1946378259) (lf 1008889885857841176) (lf 1946378259) (lf 1946378259)) (node (lf 855786745484361882) (lf 16643981396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 62129856946257) (lf 134148203708424) (lf 62129856946257) (lf 62129856946257)) (lf 3309923)) (node (node (lf 6509830169) (lf 94569274638376) (lf 6509830169) (lf 6509830169)) (node (lf 130856783569098) (lf 860268902083624972) (lf 130856783569098) (lf 130856783569098)) (node (lf 8389615675) (lf 7748398204264028389396) (lf 8389615675) (lf 8389615675)) (lf 878301994170105896))) (node (node (node (lf 9597722763) (lf 1080983770423492698) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 927836086876094508) (lf 59926403964941) (lf 59926403964941)) (node (lf 12839492374438441861204) (lf 105015306321970) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3326217) (lf 91264163282982) (lf 3326217) (lf 3326217))) (node (node (lf 14161436819) (lf 702645107840745496) (lf 14161436819) (lf 14161436819)) (node (lf 16443023509) (lf 1080966172667019322) (lf 16443023509) (lf 16443023509)) (node (lf 16577781927) (lf 134155384815696) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 5369266236) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658900736126696767532) (lf 1008919572671791182) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577880275) (lf 7453151215494289850380) (lf 16577880275) (lf 16577880275)) (lf 3408249)) (node (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 102158438020455122562727954) (lf 860277698713649172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926889492541) (lf 990873288056471572) (lf 70926889492541) (lf 70926889492541)) (lf 11544059948))))) (node (node (node (node (node (lf 155653) (lf 1008900885470511148) (lf 155653) (lf 155653)) (node (lf 10773348923201055662114) (lf 8855274917277769089064) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1089990970954113218) (lf 1004403881905946644) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658419804) (lf 81369229721620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11476885643) (lf 684626312492679184) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 1116987273641623596) (lf 7315365933) (lf 7315365933)) (node (lf 138553499295962) (lf 122607492530226) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326221) (lf 91264834388006) (lf 3326221) (lf 3326221))) (node (node (lf 10182728842672787832836) (lf 6346436649659320827928) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134152767963284) (lf 131953878499386) (lf 134152767963284) (lf 134152767963284)) (node (lf 1974501) (lf 115455969452114) (lf 1974501) (lf 1974501)) (node (lf 3227973) (lf 120952453644348) (lf 3227973) (lf 3227973))) (node (node (lf 85837127537679366701088780) (lf 8855211860285916020764) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 8265123242996786741326) (lf 532543) (lf 532543)) (node (lf 2007157) (lf 738667311950757900) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 1335443) (lf 117660831105070) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 9298239969427482083368) (lf 127005875314855) (lf 127005875314855)) (node (lf 12544308438262509879316) (lf 860280998322323492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 115457138689183988937637950) (lf 9002956945263654748180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 95117487743109) (lf 8855193839290336739344) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362461229) (lf 1080963973643681838) (lf 4362461229) (lf 4362461229)) (node (lf 12987084341976450695200) (lf 4563918908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 990885382684442666) (lf 3408159) (lf 3408159))) (node (node (lf 3691192343) (lf 8855211858086892765208) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 1008919572671742016) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040943819) (lf 81367887151112) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 990902974870536260) (lf 3244369) (lf 3244369))) (node (node (lf 778273) (lf 85767544635420) (lf 778273) (lf 778273)) (node (lf 1459221260487139394) (lf 9298240000213807661152) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986798647) (lf 945832893065232396) (lf 7986798647) (lf 7986798647)) (lf 774708755769425936))) (node (node (node (lf 1105927) (lf 548928) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 8264961094718503436332) (lf 11342766245) (lf 11342766245)) (node (lf 136354475983000) (lf 1004418176631062564) (lf 136354475983000) (lf 136354475983000)) (node (lf 8658067577) (lf 90165322678308) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706443) (lf 1080943082922688528) (lf 13892706443) (lf 13892706443)) (node (lf 7583834153) (lf 15033172014) (lf 7583834153) (lf 7583834153)) (node (lf 1876131) (lf 14965850180) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 97861904138290) (lf 3359023) (lf 3359023))) (node (node (lf 31337759285257) (lf 1008889885857677336) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 1135043453861691456) (lf 12416524441) (lf 12416524441)) (node (lf 7584211023) (lf 945853783786012680) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 9002956974950468698186) (lf 3539291) (lf 3539291))) (node (node (lf 1564823) (lf 1134992876326518812) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 6375915528) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130745) (lf 6789149498030877360148) (lf 16712130745) (lf 16712130745)) (lf 878294296783290396))) (node (node (node (lf 9740061028098951421958) (lf 981897981551394894) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1053936882281627786) (lf 963864884029161516) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1810525) (lf 860288695306485802) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 801731997700866086) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 9664364560) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 1135007169977516086) (lf 133602945163411) (lf 133602945163411)) (node (lf 6778560549) (lf 134155384815684) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 945853785531105330) (lf 3440955) (lf 3440955))) (node (node (lf 10537361555) (lf 756690502392545308) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 136353804124246) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986913395) (lf 134148203773960) (lf 7986913395) (lf 7986913395)) (lf 3260781)) (node (node (lf 10805813393) (lf 9297933724652820332584) (lf 10805813393) (lf 10805813393)) (node (lf 53331750412305) (lf 860288693293219852) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980598971) (lf 801722102230433812) (lf 16980598971) (lf 16980598971)) (lf 963877533915988008)))) (node (node (node (node (lf 548875) (lf 1080971124496269356) (lf 548875) (lf 548875)) (node (lf 11611218085) (lf 92364614402088) (lf 11611218085) (lf 11611218085)) (node (lf 8929206034056095482002) (lf 105013293121556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719069) (lf 1098959680724041748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944059559947) (lf 6346382602065745772560) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 9150548925446248644652) (lf 59927477723149) (lf 59927477723149)) (node (lf 138553499295900) (lf 105015709040696) (lf 138553499295900) (lf 138553499295900)) (node (lf 3277077) (lf 801734196187250730) (lf 3277077) (lf 3277077))) (node (node (lf 10182981046451145187332) (lf 92369177608216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 8043744288718243676218) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876137) (lf 1098999268176199772) (lf 1876137) (lf 1876137)) (node (lf 3162439) (lf 7248412732) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 85766202310684) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1008923970718318676) (lf 1564859) (lf 1564859)) (node (lf 66528306045013) (lf 801717704049704972) (lf 66528306045013) (lf 66528306045013)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 138549404860462) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 11543101484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16577650899) (lf 1004403882979688484) (lf 16577650899) (lf 16577650899)) (node (lf 2105567) (lf 8117315080136474017828) (lf 2105567) (lf 2105567))) (node (node (lf 702640716170477700) (lf 6862963493724590800912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3154452497) (lf 1080966172666970158) (lf 3154452497) (lf 3154452497)) (node (lf 17248821409) (lf 111063492804668) (lf 17248821409) (lf 17248821409)) (node (lf 3178789) (lf 1098971775352274986) (lf 3178789) (lf 3178789))) (node (node (lf 5838921751) (lf 83567179055128) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 131948912214080) (lf 66524279136297) (lf 66524279136297)) (node (lf 15772246187) (lf 1098959680723648520) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 7248412740) (lf 3277139) (lf 3277139))) (node (node (lf 778263) (lf 113260167282716) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 76972189384712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880279) (lf 76973062357004) (lf 16577880279) (lf 16577880279)) (lf 9664225296))) (node (node (node (lf 4764852231) (lf 136352529055808) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 837764092986343468) (lf 1400875) (lf 1400875)) (node (lf 121510733439179) (lf 122606553235492) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 990882084149559332) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143082815497) (lf 8855256889685120040976) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466419) (lf 131948912214062) (lf 1466419) (lf 1466419)) (node (lf 1892515) (lf 6375997508) (lf 1892515) (lf 1892515)) (node (lf 3227955) (lf 1098976173398458418) (lf 3227955) (lf 3227955))) (node (node (lf 10330428900450345582600) (lf 113259898847256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 131955220676686) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194347) (lf 101159633616904) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 1098999263142838352) (lf 3408225) (lf 3408225))) (node (node (lf 8191210140627507527822) (lf 8855446047466539712540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 115461539381256) (lf 1695823) (lf 1695823)) (node (lf 2105593) (lf 747678909252026388) (lf 2105593) (lf 2105593)) (lf 107212853379100))) (node (node (node (lf 2885787659) (lf 123158389325908) (lf 2885787659) (lf 2885787659)) (node (lf 3020251173) (lf 1116987273641459756) (lf 3020251173) (lf 3020251173)) (node (lf 68725718605909) (lf 945860936517435434) (lf 68725718605909) (lf 68725718605909)) (node (lf 3318163) (lf 828753595599355942) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 138548129792016) (lf 3422773267) (lf 3422773267)) (node (lf 16443187379) (lf 1008906378532257846) (lf 16443187379) (lf 16443187379)) (node (lf 7449927751) (lf 120952655151174) (lf 7449927751) (lf 7449927751)) (node (lf 3244349) (lf 1098976173398786098) (lf 3244349) (lf 3244349))) (node (node (lf 12550627475) (lf 8264898035527627112476) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986896947) (lf 1098993765584617480) (lf 7986896947) (lf 7986896947)) (lf 3178869)) (node (node (lf 15100813457) (lf 11274666024) (lf 15100813457) (lf 15100813457)) (node (lf 1513262256791076880) (lf 76972189843468) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846250171) (lf 801722104780570644) (lf 16846250171) (lf 16846250171)) (lf 107213926809644)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 113260972589096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135158341) (lf 122605479264276) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754468946140) (lf 1098959680724058132) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 9887652990688889487364) (lf 85771570872336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611226252) (lf 9298167914032467279916) (lf 11611226252) (lf 11611226252)) (node (lf 778327) (lf 105015709139000) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 828755793951522858) (lf 3408153) (lf 3408153))) (node (node (lf 86321931657349) (lf 6715389545532692463640) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 688192) (lf 101717107859607) (lf 101717107859607)) (node (lf 2039977) (lf 666609712007053320) (lf 2039977) (lf 2039977)) (node (lf 3162443) (lf 1098999263142838332) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 1134992876326207516) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 8855419057754612645974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13724936103172250566740) (lf 9002812825677532119052) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1135014320695902262) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1008900880973807660) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711950551) (lf 122606552907812) (lf 16711950551) (lf 16711950551)) (node (lf 2056415) (lf 828752495416639524) (lf 2056415) (lf 2056415))) (node (node (lf 774704907479523460) (lf 8264916043329066860560) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583686673) (lf 5637668910) (lf 7583686673) (lf 7583686673)) (node (lf 876647) (lf 120959097602108) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 909824986230259762) (lf 3309861) (lf 3309861))) (node (node (lf 12282159251) (lf 819738699360550936) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 1080981565829988416) (lf 66524816023577) (lf 66524816023577)) (node (lf 110016824881924623630630956) (lf 90167201529864) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408215) (lf 1098999263142838340) (lf 3408215) (lf 3408215))) (node (node (lf 1319055) (lf 123155772080156) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 90166329114632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577650871) (lf 1098955282677858316) (lf 16577650871) (lf 16577650871)) (lf 774708756306296856))) (node (node (node (lf 91269532598407) (lf 14362894422) (lf 91269532598407) (lf 91269532598407)) (node (lf 90068884478223274941366282) (lf 7896044227642150830124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139035) (lf 860285396503117862) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657838145) (lf 909817291930681380) (lf 8657838145) (lf 8657838145))) (node (node (lf 5435957257) (lf 9150422809263519252496) (lf 5435957257) (lf 5435957257)) (node (lf 11289920815357025861650) (lf 1117024657037197358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1990819) (lf 122609640030276) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 97863783202866) (lf 3359031) (lf 3359031))) (node (node (lf 12416458905) (lf 136349643374616) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 14630469716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911055) (lf 4563894280) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 1098999263142969436) (lf 3539297) (lf 3539297))) (node (node (lf 6509830173) (lf 6715389554328785485864) (lf 6509830173) (lf 6509830173)) (node (lf 44535523106831) (lf 7248535560) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389615731) (lf 765693305077186580) (lf 8389615731) (lf 8389615731)) (lf 774711505823563816))) (node (node (node (lf 2885902347) (lf 1080981571400237142) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 131952938975276) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555767837) (lf 1098983323848310826) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227913) (lf 91264028999718) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 8855446040869469945872) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 12482773050) (lf 12416491669) (lf 12416491669)) (node (lf 2023655) (lf 122609640030288) (lf 2023655) (lf 2023655)) (node (lf 3375425) (lf 9002956965054864048184) (lf 3375425) (lf 3375425))) (node (node (lf 14698373275) (lf 6715389547731715719196) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846332147) (lf 6567707499954620760076) (lf 16846332147) (lf 16846332147)) (lf 3342709)) (node (node (lf 352291) (lf 1116985074618056744) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 1004423672578670604) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084797) (lf 909808493555843092) (lf 68727732084797) (lf 68727732084797)) (lf 878304193461829676)))) (node (node (node (node (lf 1204359) (lf 13086752814) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995510293) (lf 1004423673115541524) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056863) (lf 990873288056635412) (lf 1056863) (lf 1056863))) (node (node (lf 86321394720907) (lf 6346436645261274316816) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 837769590141796398) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827031) (lf 105015709368376) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 93463186538538) (lf 3440925) (lf 3440925))) (node (node (lf 702645114753925252) (lf 7600833261072361553944) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 16107044928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8255283307) (lf 1098955282677071880) (lf 8255283307) (lf 8255283307)) (node (lf 3490127) (lf 115454224416836) (lf 3490127) (lf 3490127))) (node (node (lf 990879889489084556) (lf 102265050841116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 8855446081551400173658) (lf 614467) (lf 614467)) (node (lf 1135043461982863588) (lf 1098955282677465100) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539327))) (node (node (node (lf 4630814725) (lf 1008908582051905594) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 6863008545114027376684) (lf 3825541157) (lf 3825541157)) (node (lf 2040033) (lf 1004413778584485924) (lf 2040033) (lf 2040033)) (node (lf 1958111) (lf 828752498637864996) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 819734300642885648) (lf 5301985295) (lf 5301985295)) (node (lf 4362444817) (lf 138546787123246) (lf 4362444817) (lf 4362444817)) (node (lf 1892581) (lf 7248535612) (lf 1892581) (lf 1892581)) (node (lf 3227943) (lf 97863783120946) (lf 3227943) (lf 3227943))) (node (node (lf 14429905047) (lf 102264782405656) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 1117015860944044096) (lf 12416639145) (lf 12416639145)) (node (lf 13429788193594314358828) (lf 93465736462344) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359067) (lf 1098999263142838342) (lf 3359067) (lf 3359067))) (node (node (lf 1269903) (lf 7896134290838605381660) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 122607894986760) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693419988264583224) (lf 8117306064141126238228) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 927848735823216664))) (node (node (node (lf 79790579942186610048679940) (lf 16107724912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498123) (lf 9297996777246626889772) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191345281055680184474) (lf 91265841004582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 9002956954059747770404) (lf 17249018081) (lf 17249018081))) (node (node (lf 87970662170764) (lf 1080943082922835984) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 927841584031465526) (lf 12550824083) (lf 12550824083)) (node (lf 7315693637) (lf 12818677828) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 9002920932959310135346) (lf 3277113) (lf 3277113))) (node (node (lf 3959660571) (lf 8043744270026546003992) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078634) (lf 16912449620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 70926084186193) (lf 111055641018376) (lf 70926084186193) (lf 70926084186193)) (lf 3342691)) (node (node (lf 4362346513) (lf 774711500521963560) (lf 4362346513) (lf 4362346513)) (node (lf 122059683872910) (lf 860277698176778252) (lf 122059683872910) (lf 122059683872910)) (node (lf 8255135803) (lf 765693307761541140) (lf 8255135803) (lf 8255135803)) (lf 878304193193394216))) (node (node (node (lf 10403029131) (lf 1135026965952036954) (lf 10403029131) (lf 10403029131)) (node (lf 4094009381) (lf 8265069181109560524844) (lf 4094009381) (lf 4094009381)) (node (lf 139103322218715) (lf 97862910705714) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178765) (lf 91264834371622) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 6862891440528599253016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 1135009369000771642) (lf 101167016476820) (lf 101167016476820)) (node (lf 1974503) (lf 990907379560972370) (lf 1974503) (lf 1974503)) (node (lf 3522881) (lf 115454224400444) (lf 3522881) (lf 3522881))) (node (node (lf 33537319477269) (lf 7600833263271384809500) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696767516) (lf 8043744299713359953998) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16577880243) (lf 7748299120674179547148) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 1400995) (lf 9150404808059149271080) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 1004392886789505044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329366109) (lf 81371108704276) (lf 68727329366109) (lf 68727329366109)) (lf 13087637548))))) (node (node (node (node (node (lf 90119) (lf 1008900880973979692) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 9297996775047603634216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981902380672499858) (lf 81368088805396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 114852675792889672658288700) (lf 945837291111743508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624369291) (lf 8264825971336519286800) (lf 13624369291) (lf 13624369291)) (node (lf 7315234829) (lf 1135001672419541036) (lf 7315234829) (lf 7315234829)) (node (lf 123160135155868) (lf 97863783145522) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178773) (lf 91266713436198) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046451145187346) (lf 756688303369289752) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1499191) (lf 136351925076026) (lf 1499191) (lf 1499191)) (node (lf 16175112361) (lf 1098993765584617535) (lf 16175112361) (lf 16175112361)) (node (lf 3260741) (lf 7248330812) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663781805736280084) (lf 9150359765465805717532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 9150593980134220103758) (lf 516155) (lf 516155)) (node (lf 66528306159701) (lf 747674508521160716) (lf 66528306159701) (lf 66528306159701)) (lf 3219847))) (node (node (node (lf 1597587) (lf 123156241842222) (lf 1597587) (lf 1597587)) (node (lf 1035927981128999074) (lf 819749693805674540) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1761367) (lf 860285396368900132) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 9003001981259928535060) (lf 2105595) (lf 2105595))) (node (node (lf 95118293082253) (lf 9297915697060171284496) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485265) (lf 102258876825646) (lf 3154485265) (lf 3154485265)) (node (lf 12987084341976450596896) (lf 12818350140) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440927) (lf 93465736675370) (lf 3440927) (lf 3440927))) (node (node (lf 5838675991) (lf 9150359763266782461976) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 1080977167783411776) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040943787) (lf 81368424022024) (lf 16040943787) (lf 16040943787)) (node (lf 3293521) (lf 111057922768964) (lf 3293521) (lf 3293521))) (node (node (lf 221207) (lf 1008892084880932892) (lf 221207) (lf 221207)) (node (lf 1459212463387459588) (lf 105012756471820) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986667575) (lf 990868890010025996) (lf 7986667575) (lf 7986667575)) (lf 878296495001272336))) (node (node (node (lf 1006706695) (lf 1597504) (lf 1006706695) (lf 1006706695)) (node (lf 12416524455) (lf 8855256905078282829868) (lf 12416524455) (lf 12416524455)) (node (lf 1794139) (lf 990896932388569124) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 990882084149493796) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706439) (lf 1116971880478523408) (lf 13892706439) (lf 13892706439)) (node (lf 7583637521) (lf 16107044910) (lf 7583637521) (lf 7583637521)) (node (lf 1925351) (lf 111055641018431) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 945853783786160178) (lf 3244337) (lf 3244337))) (node (node (lf 10330428900450345598996) (lf 1080947480969347096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 13825114190) (lf 16711622825) (lf 16711622825)) (node (lf 7584210991) (lf 97863783038984) (lf 7584210991) (lf 7584210991)) (node (lf 3277149) (lf 9003002010946742485066) (lf 3277149) (lf 3277149))) (node (node (lf 1826967) (lf 8043744272225569259548) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 14965850120) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17249018101) (lf 747678906567671828) (lf 17249018101) (lf 17249018101)) (lf 774708756574732316))) (node (node (node (lf 9740061028098951421956) (lf 1008919579315667022) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8633913990596238000266) (lf 981879282807078956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332555817045) (lf 105014769451050) (lf 53332555817045) (lf 53332555817045)) (node (lf 3227907) (lf 9002812839971183280166) (lf 3227907) (lf 3227907))) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007269) (lf 122609103093830) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 9002956961756329164850) (lf 3506491) (lf 3506491))) (node (node (lf 10537361547) (lf 756690503600504860) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 138552827412566) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255348851) (lf 1098989367538040840) (lf 8255348851) (lf 8255348851)) (lf 3309933)) (node (node (lf 15100813469) (lf 819747494782418984) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434513) (lf 105012756185100) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315739) (lf 7453286327881157722132) (lf 16846315739) (lf 16846315739)) (lf 1008913530189774888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276527599660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 1080956277062369320) (lf 11342749829) (lf 11342749829)) (node (lf 51132995625029) (lf 81370236354580) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975708) (lf 81369229738004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 24740957921293) (lf 702640709794234384) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1826911) (lf 101161445654584) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 801734196724121642) (lf 3293461) (lf 3293461))) (node (node (lf 86321931657363) (lf 8264898033328603856920) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9150593969139103825978) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040049) (lf 1099000919389798492) (lf 2040049) (lf 2040049)) (node (lf 3260743) (lf 134148203872316) (lf 3260743) (lf 3260743))) (node (node (lf 121506572230797) (lf 10469359644) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 1008926169741606996) (lf 1564855) (lf 1564855)) (node (lf 13724936103172250681444) (lf 801717704183922700) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 94563637510188) (lf 1384489) (lf 1384489)) (node (lf 14430134423) (lf 105014366797860) (lf 14430134423) (lf 14430134423)) (node (lf 2105535) (lf 765702100633337892) (lf 2105535) (lf 2105535))) (node (node (lf 774698310208405636) (lf 774698305040252944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583686697) (lf 1135009369000722478) (lf 7583686697) (lf 7583686697)) (node (lf 1153045214564941984) (lf 122609103093820) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 9002839868166017318962) (lf 3195173) (lf 3195173))) (node (node (lf 10268893331) (lf 10200924184) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 138546787287104) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126030764498567338) (lf 828752495148040200) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424597) (lf 134148203872324) (lf 3424597) (lf 3424597))) (node (node (lf 86441664369572614215221262) (lf 10469670940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 105013292728328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880247) (lf 1098955282677628940) (lf 16577880247) (lf 16577880247)) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 102266124582956) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003542139091) (lf 1098983323445657636) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034785) (lf 90167201792036) (lf 8658034785) (lf 8658034785))) (node (node (lf 1140957193) (lf 837748699823554576) (lf 1140957193) (lf 1140957193)) (node (lf 11289668611578869858322) (lf 1008923970718318638) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990891) (lf 14965932100) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 909824986230341682) (lf 3277107) (lf 3277107))) (node (node (lf 12416393367) (lf 117657945423896) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487963) (lf 136353267253326) (lf 33539064487963) (lf 33539064487963)) (node (lf 16175194343) (lf 909828284765110280) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 134148204101712) (lf 3440993) (lf 3440993))) (node (node (lf 2214830105) (lf 9150593952646429409308) (lf 2214830105) (lf 2214830105)) (node (lf 44535523139655) (lf 115455096930312) (lf 44535523139655) (lf 44535523139655)) (node (lf 17249018041) (lf 9002758786880050085908) (lf 17249018041) (lf 17249018041)) (lf 981891931620196380))) (node (node (node (lf 5033271307) (lf 131954482479188) (lf 5033271307) (lf 5033271307)) (node (lf 4094009387) (lf 1135001672419377196) (lf 4094009387) (lf 4094009387)) (node (lf 51133398294557) (lf 990896932791222314) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 7453313359374526644262) (lf 3326211) (lf 3326211))) (node (node (lf 5570453523) (lf 1080943082922999824) (lf 5570453523) (lf 5570453523)) (node (lf 12013838485) (lf 8043744286519220420662) (lf 12013838485) (lf 12013838485)) (node (lf 7986798663) (lf 122610311200838) (lf 7986798663) (lf 7986798663)) (node (lf 3277117) (lf 101159633649720) (lf 3277117) (lf 3277117))) (node (node (lf 14698111123) (lf 8855193845887406506012) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 131956428636256) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255332403) (lf 1098999263142838280) (lf 8255332403) (lf 8255332403)) (lf 3228021)) (node (node (lf 1335331) (lf 927833887449923624) (lf 1335331) (lf 1335331)) (node (lf 1513271052884099088) (lf 945860934504169484) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099)) (lf 819749701120606252)))) (node (node (node (node (lf 1335429) (lf 107214597963822) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 945860935041040404) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105000128732) (lf 909808493958610964) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 9887652997286160605194) (lf 8855139796094808195088) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611177100) (lf 9150666019036560490540) (lf 11611177100) (lf 11611177100)) (node (lf 778319) (lf 945860937456959544) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 93463052255274) (lf 3424537) (lf 3424537))) (node (node (lf 10537345173) (lf 6862963498122637312024) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 14362001472) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117024664420122792) (lf 801717702841434120) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3195211) (lf 134148204101692) (lf 3195211) (lf 3195211))) (node (node (lf 121506572181645) (lf 819740898383806492) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 16980549875) (lf 76970377838604) (lf 16980549875) (lf 16980549875)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 13087752250) (lf 4630618117) (lf 4630618117)) (node (lf 3825541159) (lf 1080958476085477420) (lf 3825541159) (lf 3825541159)) (node (lf 15101255833) (lf 105014366879780) (lf 15101255833) (lf 15101255833)) (node (lf 2056383) (lf 828752495953510436) (lf 2056383) (lf 2056383))) (node (node (lf 1171471) (lf 8855211853688846254096) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 123151745286190) (lf 4362444841) (lf 4362444841)) (node (lf 942183) (lf 122610311200828) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 97861904072754) (lf 3326245) (lf 3326245))) (node (node (lf 14429642899) (lf 100065759117336) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 1008926169741606976) (lf 66524279021593) (lf 66524279021593)) (node (lf 13429734148749317144620) (lf 828753594659684360) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424599) (lf 134148204101700) (lf 3424599) (lf 3424599))) (node (node (lf 1564833) (lf 131951865233436) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 122606552645640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929)) (lf 107212584779800))) (node (node (node (lf 13745036271623) (lf 14631329882) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 8043618180232095678508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003407855819) (lf 860288695038050342) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050873) (lf 990882084149657636) (lf 17249050873) (lf 17249050873))) (node (node (lf 87970662170764) (lf 9297996761853464100880) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550856883) (lf 1135039055815114798) (lf 12550856883) (lf 12550856883)) (node (lf 8929278100447367282850) (lf 120959097602116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 1098976173398474802) (lf 3424567) (lf 3424567))) (node (node (lf 828750302635278484) (lf 7896134288639582126104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 15033172052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1080995317913796814) (lf 120952453562376) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3162467)) (node (node (lf 2214797329) (lf 6862963506918730334248) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 134153237331976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615723) (lf 7453250299084138692628) (lf 8389615723) (lf 8389615723)) (lf 878296496611885096))) (node (node (node (lf 5033385995) (lf 1135024766928781398) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898317) (lf 136350985551916) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725987057693) (lf 860288695843356722) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260681) (lf 990883183661121574) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 16443187365) (lf 102260219052090) (lf 16443187365) (lf 16443187365)) (node (lf 1892519) (lf 122610311200848) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 4698177596) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 6862963500321660567580) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 138554572243056) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443662547) (lf 666609714691473420) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 417827) (lf 1134999473395974184) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 105012756578316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926889558125) (lf 81369229656084) (lf 70926889558125) (lf 70926889558125)) (lf 94568939257900)))) (node (node (node (node (lf 1597575) (lf 1597486) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080956277062533160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045589) (lf 105013293449236) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007735) (lf 81371108868116) (lf 1007735) (lf 1007735))) (node (node (lf 95117487743115) (lf 756683905322778640) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 100059853537326) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827023) (lf 101162318291000) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 909820588183814186) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 774702704428941336) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 16643981376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315742795) (lf 765693303332175880) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 120952453644356) (lf 3539279) (lf 3539279))) (node (node (lf 990878240020267148) (lf 837755298235498524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 9150593986731289870426) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 76970512121868) (lf 2023543) (lf 2023543)) (lf 1597475))) (node (node (node (lf 10000375941) (lf 1135014320964337722) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 819749694476828716) (lf 2751766537) (lf 2751766537)) (node (lf 1843353) (lf 105014366961700) (lf 1843353) (lf 1843353)) (node (lf 1958079) (lf 90164517371940) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 79169132544016) (lf 9731956875) (lf 9731956875)) (node (lf 7583834157) (lf 688174) (lf 7583834157) (lf 7583834157)) (node (lf 1925349) (lf 134153237332028) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 1098976173398392882) (lf 3162411) (lf 3162411))) (node (node (lf 1253401) (lf 9297996766251510611992) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1135030259721961536) (lf 12416639129) (lf 12416639129)) (node (lf 1957999) (lf 1098971775351734280) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 134148204101702) (lf 3391835) (lf 3391835))) (node (node (lf 1564827) (lf 8265069172313467502620) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 12818350088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1693423836756623416) (lf 738671709997269012) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 1008895936929988632))) (node (node (node (lf 9739988966106397196292) (lf 16644595832) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167022219) (lf 11543248940) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956933029675162) (lf 105014501408806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952545) (lf 9003001990056021557284) (lf 17248952545) (lf 17248952545))) (node (node (lf 10738606222) (lf 1116971880478670864) (lf 10738606222) (lf 10738606222)) (node (lf 16308986035) (lf 100061195796534) (lf 16308986035) (lf 16308986035)) (node (lf 7315693605) (lf 7248535620) (lf 7315693605) (lf 7315693605)) (node (lf 3309881) (lf 945853783786258482) (lf 3309881) (lf 3309881))) (node (node (lf 6107144219) (lf 8265123213309972791320) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078618) (lf 119861129461846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584194641) (lf 115454224400392) (lf 7584194641) (lf 7584194641)) (lf 3178861)) (node (node (lf 6509830161) (lf 8264916056523206393896) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 1004392886252634124) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 9002776801278559600660) (lf 16980599027) (lf 16980599027)) (lf 92369916002344))) (node (node (node (lf 11476770955) (lf 1117015863829921888) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 963864884029325356) (lf 3020201997) (lf 3020201997)) (node (lf 123709890977949) (lf 105015306387506) (lf 123709890977949) (lf 123709890977949)) (node (lf 3244301) (lf 945847186716393510) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 702645109048705048) (lf 1220629) (lf 1220629)) (node (lf 134152768077988) (lf 12482936890) (lf 134152768077988) (lf 134152768077988)) (node (lf 2040039) (lf 990907373118521426) (lf 2040039) (lf 2040039)) (node (lf 3547567) (lf 120952453627964) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 774704903452196892) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900734477227884572) (lf 8265105228598277226574) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16846315731) (lf 666609717912698892) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 1466531) (lf 9297978760649094119464) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 860278798225293332) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329366077) (lf 1098959680723976212) (lf 68727329366077) (lf 68727329366077)) (lf 94568939421740))))))
set_option maxRecDepth 524288 in
private def p21657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa40d746a78d5606ba351c6a7035d19be35181ae801f19bc007466b8cd6003a333c667001d198e331800e9f3707c426d8f9a86b30e1c1ac4355870e0d521abc38706ad112624984488857125421543d9892e0f621dfc39d077d0eee1ce83ba87f70e7c1fd501d89221292251c4910945400e0f09002a00309148004ff3871a3fca4fec1fd13f92c1e1c68b069fcf0e8c7f34fd38a463f4a7dac3a11f6910362c0840c9f5b0e847d64f8787323e1a7d7c3a11f5d3e961cd8fa49eb30e347ac4f6789023d9a130c1fd04c109960fe826484c707f4131445b8936116a1e5c3a107950f161d083c487bb127c1ee43db893e0f6a1f0c49f07c10c6e1c7831a863f0e3c18f4321871e0c82202c3a308090d8e1c6836286bb0e341ae435b871a0d6a115c1fb0455089e0fd8226845b07ec116426783fa099a203c3a3080d10c624e843086330e3c18c431d871e0c72173c1ff05cd09a60fe8268878f0e841e343c987420f22205c3a30815118e24d846288bf126c22f445d89361172230c49b08c13d8e1d08f62895f126425744fb874613ea7ecc1fd1fb13e2e1c78f8a862b07ec18a5007a00e037a80dc14720331d3c34bc77f0d2d1a9635281aea02f042c80acfcf0755404e36c87398ea61ce236bc77f0dad40460f480dea01f1644806c3ab20171c243b94dcf81ce25226e3cdc71b9d40263478772a00f014411443ab87320eaa802c4cb003e08a2801c4910caa129273fc2b9057623726e5c65508ea040c4848fb11ffd371e6e38dcb084239fa6e3c419082a371a800c1f909ee02c4008822a9fff074c1b3815d030d3ff620c8f309ff7193c24a8ff707ea1cf439f87950f1a1d2c39a84a5034610aa7fcc64f08ea24240ea8755030e1a8637f86a09fef058c2ee83f508913fd60f481569fe717941ae44a78922129a7f8c54f0a9a135a7f7c38f02660c627f6c1d508ea27e6248864f094a16e449ac74f0efb1dfc3be49098922075423a84a48f6f1edc49a890b0652242249ac335065e27e23dbc337065a0ccc49a47b38f6e1ecc19a87e08f6f0cdc19987b69fd713dc28b4f139c4e3cd420b8f5092930e6401d81091f9e0eaa488c94912213a0e0b380a1033137fe32c86109b9f373c74584171d052b8e6ff8f13082e3c0a426c659034213e426b47c18fd2213419887c093fb0e8429684d686bf0e341af494992920cc419389fc929328441958ae2927306e40e38156922324e4488832512913fa67f181e30376066a7f3c0f508153f9624e8499088913ee24d849d080913e627d84f90c810b4e0fb82d29fc7078c0ab4fe1856a2aea204c3a301ea1022583c5e506bd26e658f89b906ce2c1a0d0c65903413f7e1d184088cf31d2433c4f239e463ca41e78f2e9fbb07ec27b822686c30e341b04fdb871a17941b04fd98a5a022413343a787320e9a7ebc1f500da095a7eac03707593f4e0fa807904ad0eb626e83ac8e131d243844f7f81d200e420c8f831efe0422347c7490d1d3f461cc81811f0e3e9c7e7c70b0d231bcc3484fcd9ad635bc20a8d609f97192c1ca40f1814e0284078805100513f261cc84dd07513f1e06888e69f8b01b47ca45cf89b617fc29d45c58b8a173c32046c980f20952298c7850d910386539853116e5036e07081b501b5393e72784e309be3cda727ce4f09b639427e1cfc31e5a13847a74fc389b61374797440d81f61032187c389061d3f0601883a900be3efe3398702816313a40584fbd80620ea27ddc4e91f730a3c7dbc04101613ed604083c49f670fa41f188e28d8b1e543624fb18e9a1a6e3c6869a842b17842ef84d6816b14942ab40b183f20852009c0b1002602d2114c1fb04513ebe04083c69f5b02041e44fab8902185a7d4c6fb0ea31d4c3a841a18a9a19020cfc19f036206827c9c4bb1f2614ea7d3c42101ce042a7d2c4f1009e0ed27d1c1e901b13e861038f9f80c23e7635786738f0e19ca7cdc28904153e6639987950d253e5e2fe853a9f2b00ac06880949f271d7c3c287569f2305dc08541918156062c0c881cc9f1f0ea429d8f8d8e0a1d8e3bb87629f1317fc2c946bf9f121afa334c6690ee2164a7c5c5b5027a0c7238ac7151f131e143804f8789c200ec21083ac9f0b1064074810a9f07138c1054f8183aa06bc25286a30f2a1d2a7bfc6b30d1b1dac3464f7d8302026a7bdc1270b423de60a585bf1eef1a643a987809eeb15442b04f71871204942d183110b9b16fc36a87950ef1170e03f80aa8a7b170c2e686408a730e847b8431589ee091c18a8053045512ce29e84b30a713dce28f853a9ee314b404483c69eb317b41ae461989ae155c2ba864081e3062c0c880a1039a03c47ac46178c2e189c30c4f5983f602b4014818b03223d621efc49f07bd1c463a487108e1b1e1438a46658cca1c327b7c7850d7d3db6290851f1d3d1cb6334872c8d9f19a436747198a761c543c2875e8d771e1c35d466d8cda1c6235cc7850d713dae36686c18eee1b0209dc137027600a27b4c139026a00a2097c131025e00a27b3c5e302d6117a7b2c6e10f2a1e227b1c16702d60f227b0c1fb003e132c116420783e2081a7afc85707ea21523d8c62f0c4e05a41af47ab8f62212c3d582b510391ec67af882b05621ec27aecf5d108d3d7e15982c90f513d7640f82b310b93d6e0288f5980a60732463c2b30592231a7abc1e10729) (ReplayFast.packedGroup 6 0x308e24b80bd035d25c6263801b0459093e1278c2312e2316c27290a8a1570a4c05950a9807a429e105909b8d6a318638483a898bf11347d64c5997720bf262bc421075531560bb811c98a7054c1a44971849e308c4b8826b049e308c5f0909a97ff15dc2ce4bb9871a0e3c57ec0fb0b020b9a4b8c26d18a50cae3b18534849f0e341958afd17c2314c4b8824f17fe0bbc62a8c59069a09bc526497192e2429a127c0ff06562bf45f08c5312e2315c0e2838d036e2ee40ab8145127624b4127891897c30e3484f4afd98b20cac5f08afd12e2315c0e481b71772035c1c880cf115d2bf61468c5e940f29b41938a4892e30bdc17482f518b2318462a8bff12e22f8462d817f073210843a1868d0e0e3f5462f497184920104058832b8c6e0e34317820d04260cac7dc8c5318be31644b88c5705ee0ba4630861118aa17fc1a68a07155e0aac57e497186563164109820d1f72314c1c6839121520bc462a834d12e22802854cc590722317c31b862f18c218442ff8a1312e3090c5dc432b841a42a44b8832b18b126ae1948327021240242c8432b98ae2ffc5f081c9036e06fc1c7817f072206644b3898d132e0cac15688ff1f46224a4b8d0a917fe2f841068637036e06fc17b8c59033231840bf897112ce263415789a91bfe26ac62f4971841a318462c86370c5e317c30885ff132a0aac4b849ab8bfe26aa854cc5905ea315c106839117c207240db8bb901ae033c12188a0a14f31641c88c56a14b01b404c50a389ba1f0219dc391067542861a685211fad404e8099084a13f01fc130509d80960ed284dcc5f05162f8284cc56b0b21425e2bb8fe6a12b0e1c2ed8758a1271b5437a5091807a0e9481682068807100c21846098bb61822847c65f211b07b4257508b805e09042718f9d80c63e741044f818c923e02844c0bf018200a21aac15d0bb60d52843c5b3064142162d3812d0621420e23b8188a103049c2d0842aa0ff392411f8d58a0fb0b342c283029fa30dbc7e8507b9ed200a416c831ca0f30b741af5077859a0d6283ac07f01653e5e7cb901ca0e70cbc09285a3062103860708b6ea0e304f4218506f83b6052a836c5a10b7503e60b2819881ef03e407b81cca0d7004400d80b2a0d30e340b481cca0cf11fc257506582d20d82831c6270ac1416609690588def1b8c37b506184ca020c03f80dc9f8b17747e2505f82d22c1a110c04904411b9e3738186a0bb11cc0ed8f81a03a3e0430346db8db6189282dc3a30742117282cc5a7061d1c7e353871e8dcf1a7c3734fd182ba176c7e88188a0af1a940c350558f22181a829c03f015541461ab844b0de61b9a827c0950d0a1c2a08ac1e7022915f61c6857ca09b06f406f503f83aa040c81f8908a09705ac23f819ca09305d41af504782060612822c69f0df5410e81683aa9f7b196c7de502f82ba40ba0b3c16502ce00a2817c36f205d41062bb8408a07f40640a6503d8c5218c430a503b8a7640e63428768a06f16b4320457d8bd20d7c2be86408cdb0ef433686a8a06b00dc04c45ed8bda0d82819c5e308fa1852818c15d06ce0622817c5db06ad045632f84ae821f04540878028a05b1adc385502b83d23e8c814c1c302ad409e7b4831ea04b17bc23150238206051a810c0a5013e00a280fc48d08c1403e099831c9ff700fc0564ff78182037a352c69b0d493f4630487918d421e427e5c1630bba0d5a7e2c16308953f0627b82289f7b079c24184ae9f6305ac2304fa78206061a7cbcfb103111a5634d86948893057c2ec83f508913e3e39687069f0717642244f818ee21d327bfc1af0eb93df62a883e09ee313848074f578c9211dc80e4e7f8116036a426c1fb109903c601f80f0832300fc0c8491189223e023e0c3991f1d1ede2d08ffa8f670e647e044a58c9e12923cec0331ef91e6e2718f888f33136c7cb4797865e3dc23cac2b71cfd17862498ff6834317840d0478d8f661f023c5c7b712211e1e1c28fca8f0b07c47bf43ad87320eb23bfc3991f791dde01d8fd08d93148c364475384f63f123a4c0391f051d0e01d8fa6859f07dc167420383e2080a129c1f504a5095e0fa825684ab07d412a43af87360eba1dac39b07690c461c48310844307cc110421f83e6087a1dec39d07790a861c582a0841307c4104420583e20812105c1f104150b560fb82d485a307dc16846ff870a3d5a1cac38507290ea61cc83a8874b0e641d243f9873e0fe21d8c39b07610ece1cd83b2876f0e6c1db43f7873e0fda1fec39f07f9112e249844a87af125c1eb46a78dfe1a9a37ec6ff0df91ba637f86e88db71bfc36d41af8ea606ba398c7530e611a7e3a9869e8e3b1d4c38e46f38ea61d0a34cc7530d31003e379800e8de31bcc37846b78de61ada342c6f30d0919ee379867a8da71bcc369466b8e9219aa393c7490e4d1a0e3a486828e5f1dfc39747378efe1cda3b8c78d0f151cfe3c6873e8dc71e3437147598f2a1d62337c7950cdd1cf63ca873c8e671e5439946e18f2a1b8236ac7950da91dae3b587708e8f1dac3a346ef8ed61bba36ec76b0db91c963bb87248ddb1ddc37646c78eee1b1a33fc7770cfd1c8e3c387228eaf1e143ab46638f0a198a395c7850e5518963ce86248f271e5c312475d8f3618923adc7990c491d663c9862489771d6425d47578eae12ea355c75d09751aa63ad84ba835f)) (q (ReplayFast.packedGroup 6 0x1c243c28c21082a0eaa3c2c045046600f460482090d661bbc1c6838f0af20b9c00a802104fa1724604839109ce02b40bb83810be216720e2c06304021e140e28323060907161918201008a085c0e281b7071e17240ab90ea986f038c61b4adf871e0cbc19a8ade8f0b01740318091019200f45dc8cfd1f121e1421090428f0b0bb40648bb9008a34243c28bd69f13011464b8bbb0f0b105c3c2444b8896082267ecc03175e2ee460b82ed1842105406480450f0b012487440918462011202ec063177201145d48beb19a2303401c80910f0a01745e6844b8ad21064074839f008a07cc1c186ad0d6a1acc395868f0ed60fe41fd8f85021216442c985a1024e1764238815f039e19142df8f7b0f02012437981af0cc601cc225405d819200e402e80448f0b032401c804519c20bb4646805d8466082435a8679177e01240a2805c84e7148429d836f1fa5024601c8bb919a201141c6838f046209cc13582070d661dac3778cfd18d201fc1278ca719ba12fc26782e7002a343467082ed191a0e443c285f101211e163c283809a1b10642b48f8899fb09cc100824d052509ce022823117c231a413682991152274c51582c90a2628da031c20121ae133c175806317d63234653824f18d209cc1278c69194e33f4127829299fb01143bac299072228aa031c045007a018c3ba86b7179b08c41044063807a0bac1798bb9008a018c5f78bf917ca105419d46dd808a0e4414c8ab4867708cc821424f871a4312031c03f007a0bac07982f317722f3410480630d661b7412790e71a1a105420d8cb3067633f2686d0e7007a2f3410486b30dba00fc6848cbf081e343419dc197023a04fc19d50e7807a2f34821424f85d6435c2b182cd049e439c2c84bcd808a08cc11a8bba80c716dc01e838f05d60bcc1008bb9008a085c10486b50cf21c241d590e7179a0124031813f21d7092c3c54bcd979a10545eb50e785d62ee4166824f082a325a872c29913d542e614c8c68a1370a2c103508b80420b9a660d0b904093256353873b21012eae5d5803100562faa5d5cbbf006e2eaa62cc2a7057a2ae24b8c2b5059224b2127cca105e631da022c24f071e3f741228c95008a25c401e8031176525c61c78fdd048a25c4617839118b22ac415a85131639316646c8c55836e072406f497189ca0e3c7ee822f213502462e4859c808b01140488c95071e13dc116801d003600447ee822f048a0e346608c31177e338401784e705e631fc4b882030d6a1acc33c86ef219a04fc2e4811d02ee329c1c8837907020d342f88c690b3a304e2678268808b024464a838f09ee08b40228fdd045e09146098c31177e3034017814500c619cc357820312e309ac136897118d130de0748c5498270e3c7ee824709ee08b400e8045045e091461b84e5007a31645d782090d6a19e46094c59807a139410486b50e120eac20b82fd18ab0e341c78bb905ce15e46844c37871e3f74123822f048a30dc5d98bfb0062051486686770d1a09fc084841718b2310a13fc0e701d2309c5dc8c42812332541c784f7045a006c02280111fba08bc122809104fe138462a8c3717662fec0188145084243347dfcfbf07553156270803d04121ad433c908b18aa0514609c06101aa304a845c4e1007a082435a867900c631565d7842121cd1e160bb80ac84ff30c45df8c0d09c600bc0a282090d6a1a3c33c805d0192033c5f580af015a09ac0bb8785020a33440738bb918fd024664a838f09ee08b400d804500223f741178245211630c45df84e3005e082435a86790122018406480cf17d6065c056409189c62efc01782090d661bbc35a8679003a006c022801119ae024413f805d019202bc056826b02ee43ac653427f99ae09fc653827d21d509fe09f8c548123138c5df802f04121ad43418679003a01140088beb04fe033c02e813f217a315404850bd80da01bc63490bd1991422e2c2838f09ee08b400d804500223f741178247048a422c876841b082a439467e50ed89c2439c01883ab21d21c2c06486b70de243b410480cf17b943b605780ad04d605dc1038c2f188e43ae1c886010701439e27090cb1765422e270838f09ee08b400e801b008a00447ee822f048e091484590e7032e02cc056826b019243a48488bb2a1d300c487450e789c2439c5d98bdd0062033c874c3ab1f7e0182873c4e1219700f4821508b89c2161420a908b21ce00f410486b50cf2432c8728bcca1970bfc5dc90cb17dd439e62190e597720bfa845c4150b0a065c08e813f05fe2ee4621908b179932561c78fdd048e32341c78fdd048e2eec1228c2b007a08bc27b822d008a13948728207192a1ad2872c26b04da25c46324c958cf2018406a8c948d531c4435450e3865e0cd451f50e1806219ec86fc70b0751437610689eaa1b7148429b4971871a0e3c131897104c143664e982b113b1435e1c6838f01e60b9a86ac12720da434e7bb8146a1a3065c08e50cf889a10126e7c4211b9d43360258062a197033c03050c98cc619f40485043a0860822863c03d2137426c10450c580fe09a2861c4c709d63ebc1e683b2a183426c10350bf80da025285ec38d217714b40448268a1731ac43b18536a16f1a3c08550b58a460ef2859c2c921630ad455850af92aa42b65758327065e2c7a471c3cf11c542a646088e90566236262dc72d0e1d) (q (ReplayFast.packedGroup 6 0x1b1e363870a9807126424d84848797126c24f80890a5a0f2a05dc3e312a502e605c80bb0cc530063be85be881b127424d840c97f704245fcd0090b252fde18e831f05b6089611284d697df18d4316861497cf0a6410f4be5893a126c5dc4bdd827e3f925edc57709f52f360cc8486977303d420342cf8ad6039c1d587010e161c1c2988691059d10361d1840c9383271423489c0975f17bc0ba836092770dd41b7893a8f37147c26e879a8e931244239858b094a24d42dd428b85161d22555c5e308b526ae29683c89333034404d492b80de02520aac155029e073248bc48502d612321dec06f0a3e0ef23bacd0d02fe1dcc3478f848e33148413d8fd68d8f1a4408446bd8b3618422e5c5b520e1082e01e820a8adb01bc28f87190779096612c817106b50b2e10f82cb0d8e1af21c1c0210165081e1188206859f1dac16a874306de164a13fc39504fe16ea14fc5f30bee09d63ac82538ef216fa127c66f0de900e6031805d0072329c5f3803d09ca245c35a8709075632ec01e84e51812245c3588763082e10846598cbf0aee094c6338be1049e09ac28c84bf13320bf2129cc09084232fc20b8cb30aee32ec01e84e5122e1ac43b186ad1ede01140f982750a4214ec2f882fd0b96167425f8253195a0a64364429d98461d72129c417083a32cc62f8cb48073018c01c8beb007a139412990a6851301a4134425385122fda01cc06300ba26ac01c417d97c231a201ccc0d007231fc17e830302fa337426f8289122e1ab47b7825318d2093c25f84cf1255094e022834d0a422aaa0becc0d0be2337401c8ba909be0a2448b86ad0d661ac47b785310dde1d8c0be8c690eea093a0bec0e7008a0e0c1a6852104a6095c16a837b06fe0b3c29a829f053a01d42b6856f0ca605f41858f7e95ef148429d4adf80160b52555c29904a526ae01e84e5122e1ad4384898a933314ec2f8892a9317139401e83a89257172c2ce4917979a011213fc6fd0f05018e02e8c3117ba018c6178c2b184e09fc5fd82f9189e13842b58917125630945f0824f04d6312c28c85ff0b9e164c3b2c76b0ec924ae61582f9189e245c617834d008a0e345554917807e105420d8c43188e03d40a990d084ff30bc6158c2701fe0c0c48b81770b9609fc1358be115be309213fc27f0be226641a6892b09ce1672355c2d50da61aaa495c03b01ce158c2bb82d518861b4420b90b684ff09fc62547c186fe0b54375c5310dd509fe3e085190a4209fa3e0c4dd00761f0248bc03b185e30ac4d58417188615dc2e5891704d624ac612824f1896146425f84dd0b3a17c43e0492b808a0e341a6892b0532262a495c34d185601141c6810315ee24ac1a289e9174f08e45d94af78532011248bc045071a0e3c5f08c25069a2b7c51e89771452040c10c8917068a275a56fc279189526ae617838d13562f84612834d15be267c1b88af695bf0e3452949ab81ce30bc022838d04d626ac612834d15570a6455549ab849e312c28c84dd13552b6680685929333309412784bf099e16723bac5190a751b761c6838f0897266456d836715b109fe1278c2480c730fc6138045061218fc317838f189615842af8ae880bb2ee402e8063089630c45ee8c4304fe313c17982ed17f630ac6178c37082e1dd436e8c24935700ec1c683ab0e161c143488763021614ec1ba85228eeb00ec1c68be1049e09ac625851907220eac38587050d221d8c085853b0a470dbc57b427f80ba112c625805d1772112c621806317ba30c413f90d717f6148c6868c2e8a4700ec20a900c84ff2ee462184150ad2133c1278c2504fe26ac2c9876d0e560fec2238fad187601e4291877504de30ba4d5cbb918861054267824f184a01141c68299185e2ad41b48aaa8f0b0e345588369155109fe5dc827f17f60bac6158c2f099e093c6128c43082a1b723bacf6f049e3094022829904a9112e22582ef00c62ee417487750f0a32346018c9715be322a3c2c77508960bc4177806317721e145f58ca70676071463447858f0a2f6c604833b038a30023c2c62f0c6e18443c289ab17ce2b7e68687730e123e1a4d5c045067626ac63385ff046e0e441428a6f041a284a4d5c0e90ad2108401d8045046e09c414c8adf135643745154adf871e279c1068a268f0b2fbc659833b038a31b23bac2e905e22fe465f8ca10676071463a444b97ee0ba464e8cbb06760714639433b851e2f820e2c391008a08dc14c90dd06760112031c06309c2136c66e406380ba018c26e81c51a210cee1378774838b13741788c4a80c730c41788ce080bb017427284df19b901765dc804500c6017401e81c50f0a2fbc5ed841708962fe4176833b17c9112e02e8063038a1e145ed8bb917de105c0748ba7007a15a4048820908961ad4359868f0ed6042456f85908f0b1e140228c170b6e2ebc1188bb9183e432a5d7c03d071a0e3c210809104121ad4359868f0ed616442b182e701c63e445d74c1f882e17246844c17807a2ee40228c17082e108468484e70af20bb42ce8c970be208cc1048cb31a061ac414487630a761464290824f18d9305e04890ca975f005401080ac8f370eac7c685368f0b00f45dc8c170f0a300c1768c21082a15a460485d1175e08bc10486b30ed61e6c60f4baf807a01141c78349027e2ebc02482351f391e165dc8c17007a011411982090d6a) (ReplayFast.packedGroup 6 0x1a5c36b90950eb2051c18790730baa040401682d50092018433c86d0a2d305a48b3c2d706bd45960fd81ff063545862938c3e926b24d42de4c5998b2051a533c4950c6614fc23c916114ce458c52682d72091458e84a85db06de1e263c48606a2c3125422485d922bf1cfc3c946e789e6145a1aac35506de0574373515d8df61a7c7ff515b856625ca8acca2f0566298a64bc555192d455e0ae86a6a2ab0b7c1af51538c8a162c2dd506d866a29aa2e0c77d0b8216148365151807e04728a7c6330c561842503d0e3140d45360ff83a30b02135a8a5c80f1022135a400c8051012135a3ffc7ff1002135a82cc18f0165406e16d831c8b83169c09686330c721cdc36b85c08f4f0b6c807461b83b6040c80d890884a71ccc12945c1885641641f982cd0b0516f62e0861b0b791e963d387a509ad45262d085bea28f16143084abb95762af28a0d14105460a94506513d855628ba45cd13d13bd22d645c82b1147122be45788b4a28b0da42ed858b0c0d450e23a897aa26f11cc53c51118a0a4442509c08304c927964f29137054a0a8c5095137957a0adc4fb49e5947627941558a6e8f23118c0dd8430830f181c3c88186957744dc55d5141956a0adc4f8513f8022006c0f280b294230dcc19a878692172ac415b89ec920f241c15b82a31259241e48382a5121527d64fa82b705462aea4fac9f5054a28424f1c9e314da0aac51c513d946a0aac534513b93b60aac5164905920a0aac489513993be44d44ee51378b162ad2898d131226e22c415288c0a26f44c446c513583b61d242c5861f206144ce44182a5110944c689782bd054e2ac2896c33d22593ec62408fb0a25f297c1588a2ca1b328ec1588a6e915f29a41588a349153434c2dd489da1b2227445482b7054622fa454c8af055622a244ed0d9113a227c15288a0a1b3436415c82c3055a28aa86cd0d9057a0a9c4f5512d85ae3e2a895c13d064144a6096842a81370494326906f0d321e0404d46db8712169c36d9084a24f11dc1ba8fa8a24b0cf418251238652026a890c2d7160d447e092830ea23b118422d816f1fbd446e1b18a4ca23311f423043118dae0c4288bc4870c25445688a82a9057e24b288ac947054a24ca889c5a3065e16fa888c50d0d79443e06190109ef3168c0928f78a21b05d40b6840a8297052c7bb85ba946f28dc1588a6aa21704f418f50eb807a0822860c28104da3a6a4e9c2c113a5410e01e90c093a743e486f8a6a8b9b173484246bda1ba274a312c4910c4a410a0d1c43f06910536319862b0d7905260a681a30291419e0ae8ff898b3069c0c347958f2a43ac4f09067116d0b0662c82bf05820aa445f50ed963a0a945634795a1da1e5415f82c1114143be15f82a91561437686e90eea12719440ec9092a2130764600510783b644162d18748a2072cec1528ad298b3316446e82a5118943b68768795114944062d181251efd129e32781db094d424e8399093072943fe3bc87830daa1bf418881a3072930061ca8c010df143f60e180d69f53400c7d486fea1f7030c06f50f9a1f20ad415988aea1f328ac16488a8a1ef090c69850f58722297a879c683125543c652f82b31459026e2d185be812f026c0018096a1c300c487050ef963a0adc50c50ed857a0ae450750eba1d622bc162889ca1d70b1c16489d8a1c3438403050e982d20d7a873c5a304e94196873906512e60dd451d50e794760da451449d393a6278453582ab146d274e87382c50566274a873c9d9055e28aa86fc8b7056228da86ec2bf05520aec4f550d793b227941b489d6a1a301fc05750b794f2293c1b48a5ea1430d8483281710165426e0f28198a10700ec210856b1ee136162b580e705a9360e6c18285050636126c1cd83050e39221bbca1306ee259a838c0e71385419e1618a6aa0c71d643bc85baa0bb2a6452d836914d503c60fd80f09983137c660504b8c66418a60bc413182d1d2632287488eeb136c3ba499980562662821c1d5210540c6324905ca05713741d24cab83aa32aa145c035213507c60f8828a9ee713747b94c238716308a804c279214111262378448894b12442524fd78c9e1e5a12ac27b04a933f609c8cfc880716b4201435586de0d527eac1e720cd3e760f3904a9f230e647ea46c983ea1b2237fc6550dfd3d9e0618f7c8fbf126c7b340dd836206f406e47d58fbe0a9415587d48fbf1f7c15187f6802f005c00c8ff084ab01b429082549f1311341e44f7b89e613d4320430f8b460c3a08ac47f022934260b5845e9a0718e431985831fe133f6111831e997f079406081cc9967127c06181cc995b07640a34cab88d6407264bc55309ad099e03f82668c1f18ac319860e98e7078c81580a3013a04bc0ab4c6d83a640c2627c64f20d9270e2b582d2938327044e14c1f983e41b2623c7330ef1164620c8590982f060c3008c168a671c143b185329273126424e80ff12721112621c6b90ce130fe03f8264987709f465546a1832e126424d84868397072c0dc80de8c4b1a8431242cb85320b2a61bc0ef05a91c7e1e7804e82a7054c7f243d78e3e0f5a613cbe51a01309601b80990d0a437a105c4e50415308624d849f1f69307e3be875a809f013c27883b2982f15a45fc8f849813076c327901d126a16fa026c04d0cc52f3619b8f7a8cd319a438341c1893206e40e0849b1799)))) (q (q (ReplayFast.packedGroup 6 0x4940a386930daa19bc187815902ba0b345838a4c8d2b45f44464135913a0cf431c913911664444319862b039e040c150831b0b2e406c16d813d026a160c203847d0c250c6e2a7854d22221e947f882b10fd90a8631986390ff23fc42cb901b05b6047c09e8583028e29941f9831a849f246c8888639049e0c8c19a90e314561fdc3fc897914c629bc1c58ff10b16191480d813d14ca1684533424f8c6644440ad891b0a9a154429f86390d2a093c8be897912e625f43e487c7131225fc44683850ca2076405e84971fe207b4830878712ea04942d1880322a5093e34a911102b6246c1508977211e11941274977917622cc08189808543153c2a6815b222218e489c897703da423c232906105421e1c40942a18a9e153431c82a102061ffc3c3d18320350a860e7854f0a9a18cc31c82a10ffe1e1c80d82db22d90a8632281cf0c720a823c3ca632316294c8ae878692ef18e489c81cf222222ec459864502060a862c586fb21aa1fe453282a11fe11a56319815b123615342a8853f0d2a45f44bc897312fa26244bf888d070a19440ec82ab017a125c2c581ed12c6418419e8975024a168c2dd88038f021de40d786d5212a05641878977059a0d8a34ad11102b6246c50381ed211e119453a824f8a9e15442a686950206298c3ff8a8706ea05c412746958a9e15344018a6f1026292c0b8812514ba32b434a8ffe9007073c2a8880302e226048c5824e930319140e78980849f073c5318a2f14f6290c52983850f0e02f424b812502ba093a53aca07039e153c888863922720cf44f290070c8a27742c586fb0ff23fc416d83210206435409e8a6493bb44f44ee4a07839e227419e88bb0c8a22cc08189818b161bec3e08a3e9167298c51782b1116522ee86c88ba82e3153431982df02e1246e87886bd14d626148368a8302061bec54c891b148e0cf40ec86510c6618ac308858521aa2a2c7c582d705e6296c1b38df09237076432886330c56451c3e046fb820607641ba84790f0e1a7e37c86fb0d2e1a7c62c47f38fe61fd47f848038a9e15343ff858b0a9e15344098c1f0c8a1f0609285a31151056e48d90f102b6162654b851313c515be2cb861082b7056c539431b9f3242020adc15b0b12175c8888a5f100615bc2cb87fb063515be19a838502ee193c0ed84910be218cc315853f0c2611947d4901d0e9e1d2c34b86d7148204942d18147061e1d642b780e706a21f02375c6eb06fd200e88886392272453c2cb831a8deb04d420345d7a1e229d22c4c15b2222162450385d7100615441c2864f03b61244319862b1302165c37a861308ca4074243874f0eaa1b5c52a8a7d12ee25d44b9897d024a0c3c05e834f0d4d29f61b38a3d22e6294a52ac2df209126062a7854d0ffe307c092861b0f921f1c7f848038c9e43c48bb89848baf193c8bf89788b1343c488886392272162440185d6900f3edc06d48038c9e076c319862b0c724614401859705b6184c2c1846507e64074243874f07fe1cdc8408a7f14aa372c4c048038a9e15343ff8ff10f92372c3fa46f5866a3ea48a18a708d8b153c2a687ff1fe224243e445d7866a18e432790f10d7a261419e8a831b96186c52d811f22f1162632786330c7229ac3fc89791fe2165c16d858307e6298c2c4890906461d3c7c58737210229922c4c9790c6618ac531861b024e29941ff911686371ff47f8415ba1e2444429f863920ba2a445348805101222e454a85510ca20cd40ec8ff114fa125c0ad918714b20da41ca86f5212a168c2d08a4515120cf4150c13d2035056e24b856314d2076419a8651070a2a5451a8803100e14fc4c18375072a1be437d86f50dae1df436282a1148a04942d19093061e308c84a8759043a056c2eb86ab0b1216ea150c0bd0c6614fc31c833d05b6406c18d811f0376085c61182a102ba09341b18a58a2731fac8b2833d0fa9446e28989e4a0bb43c4888905d2236281c8ba91870a2644e28c3c16922f545d632781db22ea45be8c387490b4628fc8938974a23743c482e864f03b6124488886330a7e18e488d916923120c8c19a91650ff229bc5318a4d1fe211cc16d84a51f161d2c8b78a64a31343c482e854d0c66446c8b4854f222244e419e918d2312463c409518983b646248c5ca6306d2294a89cc1db13ca44e486b9189227944e689c9135227b44f4531511ba1e241742a8864f03b6124488886330a7e18e48c58323066a459451587f914c629844bc838b1fe202f448482db20361d2c18d811f03761b1410b866f05420574126911aa31743c482e81db222246148c58a6f131229746e58a86a31b46348c7c2db1f1611128c6c7ff226a204a8c5d1872313162c23989350949461e531912712fd46162a6863305ae05c68bd835d02e2099282ec1db0c6629ac54c8a83066a449c89a8749130a41742d19169148d460e0e180dea2eb45d44c44c1f8fe21fbc7f848158716176c2d08c1e9027204c40a84d6a30322d4536517f94c645cc51f517d92f20ac44b9517b8a9a18cc1af836103fe0b7c13280231fe1061e23c8186a2f30b5c18e5177950645cc523517594962a1c8b9c1250c3545c60f4863f0c6618f431584f9045a01440988fa3039a055c045815901fe06128b7c5a1212945b60dd8362a2d7076c3a45073820622a22eac1db0922168c09283890c9a11dc80e874f0e96) (q (ReplayFast.packedGroup 6 0x4422101c02f1f3e080a096c05302591e96319829320f21bfa3c3c1e103aa076c47f474999fa41ea37fc52704d104e6060813900a91bf64a982b3125d1be62cb8dfe85cb07fc26b82e520411af60d991828cab25140e789a689f32c7458d83e316250d0e2ab82bf8a4e0a4a154c47116d1056e26e90e0825b18fc319863d0c5604b205ac525078d01ee03e807b0399005e00b815b054a02d448542a180fa41620adc0b5002e2824151890a816b005c28982c102b610fc05a412d89f208b205ac017016a0a9415f815b03d2144c31c9103105220ac0968017057e0a942898ad5105620a40ad8aa506520a844c98acd06e211d47d440b5816a0aa2088c12f022200a2154c513002e43bc55c40b582b607a428980170c720aa4424884b016a04b61a18133063a055c07980df01b600fc84440b5802e0aa4289815b15c2443c0ad8513002e0aa45a091030c9e10ec27985570a4e133c05a82a9164e02f4424884b054226a41c58633166a04b432a8b39223a11944888baf0d7919be2d091628bab22fc55e8a9f0baa2ad2307c117068a3fa20d3c18b0165056e00b815b222a056c00b8513120d056e307815b034e19ba37ac1b120991af60ae8afa8cdf005c1528b1c8c1f005c0ad82a50546144c5044483865e13520adc15b034e2b1a0adcac90c1e1af40ad866f131e120c562466f9562056c2a68551002e4444319898f157e19bc1b29187155119be19a8fa908ce2b0c3378fb08907120c847415b802e2ac40ad8651066a0dc4562908f08ca1a7c0818abe82b7194419a801702b62afa307c0170c1e144c4fa46d9836643f2307d11b002e1b6455881d9066a284437c877d002e191435e91110c722b140f685bd2246162c5519141104620843078ff08db31b6400b91110dea0cd41b99135157d1bd6319881b103a2aec55a898d1fe21bd40b88aa68deb176c1b690308db3005c88d86d90a26450236ccab10d270cd437d42a7a2660a9c15e892c823f047c34946c59eca182235ec017113a1a6628982c08cdf3ebc06d465588d6057c48845d583be44122c4cad315ae2b348838aa4834f43bc00b415b83b611d40ad81031212186c141874d034e1a6c0c2456fa1a616fa26ac645039e040c2c587c086371de48a9430f839e408a107c2711c5d056e30d81a702b505c616f90e88137175404d415b82063fe209ac30f0db21b543a886990ef212940a3841f0b75005e2eb850f026a10fc00b4135826a056c5498a8513c64604888854d0a9e452c408880f002e05c4150898682e329b432a81e103d22044407863908ea24243a6869b0cde0d14107415b802e04d4888831b100a20244578a6911720d140b8815b130505c631c854d0a9e20043378a45065219440e9817114b20d9c1ca86ff0df10c6e00b81350b12297c2b7832306520e4418d81170d8a1fc43f78c730b810c6e0f0864f0c720c6c26984d50cde25d42e0878708ea24240f4874d0d36083e8b8824b041e40440e19089022304440ab431ba22218e418d8c1f03d204cc89c900f02ae3fc416b80ff0f92419c3fa456f802e04d42c48a5f03c218cc31586bd022e1b1437a84d309aa44ec1a28c730b82168c3a4856f11751bd600b8117026a153c2a6911106361bf41a28fe303864042362c11703c604cc19f81568d7b444452f81e10c9e18cc31586bd22de1bd42b786c48f0f289c15589d48d8b153c2a691110dfa0d14362875583f607e412546c5983e193c362873b8e9e1bfe3be91228dfb1bf426b87d50fd51bf63f682ab0fad1bd62a7854d1026262423a8fa906ce05c452e46bda22218e40999139067e19bc18e86c51fe20b5c3aa87c90fe61bf41b386fe8cdf0cfc3d345c1944e0ac445545898a26277209ac01721e2202c4068a9715222a0c35e8a37116e04d44c282a1868a056e08b8c72826b07a4535864f0c72242423a874f0e9a1df434d8345026a448c52341358266403c0ab82d701fe3ffc52d4017802e43c449289190a26241200bc01721e2162208fc15f0cdd005e00b833514bd005e0ad80172222175c09a91870a26175c2a6908f0906079c83085510c6614fc4f289dd0c8a162c21985bd0f061bf408f81d9072a435c1559064823f298424b811e849f0a645164135a25e22c208fc6451456299440a8a4c802f4444319863912361544127801706460cd4871916514561fe44bc8a611fe20e2c05e81cf092e165c16d901b1f16160c08f81bb14ca0fcc5839081149a455c39d4017849e056c48d9111026a0a844bd81ed0a9a4184847847d08ca15440e785c102061f1c1c286510d3e0d9c00b8171147a28a45288a57024a02f424b815f0cde1a4c65640178c66005c3f990a101ba45ea2e0c1cf0a9e15442a68a63145e29ec3ff8a4315020e1432880bd092e04940af86a30b8210cc53f42a182b6246c127813503da444431c9139054225e44b987c905563fc43078962854315342a7815b0f0e18e489c908f08fa11940f69111039e040c15086510d3e0d9c8c28a290fe60aac30789d68543153c31986390ff20a847f8833d0b2e0b6c8038583064204f437a478782b607b488886390ffe2774307c33d0f0d04d648d8551222222cc34a8103026a1f1c328831b0b2e183c232869f06ce05c445682b114511a7e0e7869f07290c6e2a7854d22221e9418d82b10fd51f1e0e78a2b14c228fc1c580bd092e) (ReplayFast.packedGroup 6 0x142410a4067896640e404b406580ce000403248a1914227cc45282b1141d228645082c90566227a450c9eb056a2282480c13302ad23ee236858b1e2520360da81bd014e426c406811b211123de27e8505042904360458294820f0434002810691eb25944b782b312cd202604490bb20f200a23fbc7f7101123be26d8d0c8eeb00cc3ba47b788ce1eda1c1c19707051bfe32786fe8df3178c88c45df8bbe1be246ec32f223d0a2e26f828a919f178c7d844038b6a442a09bc13708050f5e24b83d68d5707dc355427384f209ca3d2c7a511ba233c58f48dd864a0ccc57548cf865a2b6a466c2c5056627b245ec8cd119e22f458f48cf86660cdc4a048bd8662255243ac87512d121ee58e8b0506ce26da43aca0306ce2822437c87510f60fd4437488994be22244bd48b385562b1a426c6330c7210c40dd845e8fe7139486347ed883236923f4c9e912ca0d9c4f547e18fc222f46e047e1882a10846dd459589c200ec210900d0b290f8e1f18a188fbb0aac1628acc8ec31c8c3b084b28fb70d9c581414d829a036a3e2c84d141d1a7e081869e8f4b286c504832913f51e6e27486e687c7285c1f18a148f1b01e485a463da05a082a2abc41b081e35b2179c1fd03f20a4a0a6c63911de23743198dff013e1bd446786bd0aae053437c863d063e16642a8854d1f5e029c135854f0ab20bcc0fc8fbb05f60afc7ed8ff507461e343d287c51a46354c6a68d510f36353a3e2c2391ce637147358e6f0fda39c23d2c7e90f8a1f843ee87db03a622ca179c6bd0fe6027c37a88cf014a09ac06482930f4a07f43f8802905e645347fa878d11ea34dc6978d531a9a08c426e904291eb23d41018e371c7a38e46db87ed1c7523d6024804b1cd923be46e850f002d23760a68557229e166437348db93e228341598a1e840708fc10148cf85ee0bb43f88292919b243450d83351411232e199832d147d23260748417129120a6182882905fd231e20a8f70918b00c47b848c38ad215ac6a248bf917e349c69484151a5922fe45f8421082e35b245fcd650832357a45ec4171cb922c611a88b0870700fc4004015802a0e0a45dc5690b2522e67258db90832394245bc2a513dd2136502836712dd18f631f86330c7a18e4802884c91670d9c2c448b1809222be0178f9f041122b602580491d0d22ae01d84211ee105c62c08170912f148413d806d20760252449c4dd1c9d202e02580491d09155e28a85568cab202c32a4891814e194a447c46b16a9223608181cf0f0f0cbc3e046558f0e1952444c36706e2293a1b5c36b15e9220e07b84069097388c20a8e0890931394821482b86520cd449b482981e60472411c1cf208d207619e916517ed089619e9165027a442c80d822490171e1c0ec81d312011fde3fb836906ea26823fbcb1106ce27423fac16f203d021636288e0810718fc31e852704d2021404181cc8f57162c2398f808f4f11e47d347598b423dfa362c75911260dbc467453f8d8a40ba04dc017041a005c04d8296825b04b429f46ff8ca21bfa3acc36906ea224218dc759063513ce03f829289ab10c4222412d825a0b2441542bf8c661be40a68ff082e303ec205412d89aa2b8204dc017041a026c0b8824b03f6155c28987ab0a1a13cc31c812d0f4e0afa096c22d025a004400d80ad0c33045c7f145d5822e0c120b8c017041a13cc2ab850d0a2605c42ea90b11639175616482b1158d165e6369045101505c646c88150f56005c2cb8171103a204446082b3112e1a4c47741718c6605c22c4c5a306521fda15fc2bf09ad05c615f81708a7f232c41488cc89ab0ad454f409b8a26026a1a1c1b1095d026e12480170526155c00b809b0f56143412484f30c66149c0b8409b8a1a09242ab822f068a0cf440887ab064613cc00b853f0b2e026c2198343002e0a4c0fe86330c56154c64b84d505da0a4c03f90c50fe229540d8848b095d13562a986330c720a4c0fe90c5192e295416f858317720c0a04dc8151026026c26a82c90562162226ac4d50ba9165e31f86330c7a18ac31c82930c2207f42cb8c970a4e186204dc8150fea208c46e88931196026c470482b85622a92414c2b31179208e40e82b3224e225a0b8c1710525208656382b11639207646482b311f105c60fe90c502e2135a3fac8bf118a223c45e88c90fea168c1ba87f69027204c41082c91039204e40988f490432cec1588ad2902320444108b4105622b52410c8c71fc1204640888f6902b20544b888850566220a40ec2b5156d20564a38889056224ca409c8c30566236a408c8c711bd135615a84d4901f15ac61b480d822606623c8c6330c721e4237fc645167d194e1068296872b194c1ca4085810a1bfa405c651072920264d38af906de2cfa401c803137620161b4899c9007449c1b38b08900303d408e47d785662b222abc5130c561f5c122801701b6027c37a850d0c7e18f43198f7b0aae0a4a3ffc0c307b9155e0fd85270dfe1fc42ab82d705be3d8464b47d7802e083400b862b0c7e18f43198f7b0a261f5c1a147f989ca4382129c253210113565a189a915c2135459647f78ca230023fac2b303b2074c47d47f3818201523ebc0db0dea1af406183dd00aa0e843eb80168fe318cc1af86fe8f3700ec3cd47ed80621e6e20b879a8faf027c14987a503fa40823eac04b0f9300bc7d047c78ca2))) (q (ReplayFast.packedGroup 6 0x6940d6861d0922257c1e18af3065e03540a543c38b0a172c0b88f8b06460cf40a5805b14450d0e21983c301c2114c1ed83c1074216c40e4848f000215cc1a144538392070c24786410862115c1ed43c38c7203840e18431000215dc1d184330aa615541a1c001092205be42c845281c300042c286230c42069430e8491068605bc219843b08720f747be83e107420f041e1885912a22dc4070857708a7139c26b40e190b218e41d085cb109a10c4573846508a606cc09d832f0f8216ec07f81030ef626d43b887df16e6181407080a9033111ee0d98198880311e482a87a687ff040c45443438aaa0f820b7c493092210cc21c8f7d07c22b445ce82af0136288a098c16f0051000624b8493092200041a18131170a2b441ed8551173a0acc59b43fd87b60f7431c8161838610c2098c00102c204c41ed83dd0c6606f4231413182c200041ed816107460d0c098849107d60ffc42c8c9687d712542488b6083df178c231416187d60d0c0b08497092a12445bf81ef1712162c21c8b8687ef05d481241ef868600041f58491092e233c4df849516fe10ec24a8491092e2dfc4ac810308722e1c38b81ee87d70d0c000813107d6125c249849116f621ac5c7886d07b61e441ff8c9687d70d0c24a849117190d0e21e843302c2124c24a843f06862e5c1f5895d0b162e647de89c7020607bc19a8b30868710cc0008161092a0fdc32d834287ef2d945b3858b16a50d0e23e83430df10eee2f385eb09ad00061fb843300010d563eb8b74800304c41d083f7092200040b083fd06aa11ec24b84911696124c5b4885907ee00041d0813102c20ffc5ab8c9708360f845f980c31f8e2f421aac49709222d2c2498b6910b212c420083ff16ae0eec1aa841b007e306a258c49108f72d5c20a841b19fd0ff60b0800119b2124465486010c2e2dca1fbc49509222d840008161092a10f421f8b1703e22d944a7833506aa07ba1d7c4950922125c21e8b7e86ab108420f8cd883df188c0d281ad0c3a15ba004c0c307c100060f7813102c211ec00480010a2600247b3849509220d5456788f1055a28821aac44d08a21194254847d08fe0d52004c497092a12445bf843d08fa2de45c0858b1705000623d844d092e12540008cd3179e33a4018804b076219943808fc91a0900060b0847b078204c422881ef0742124c24784950ad20ebc00087130e1e19ec39683f707fa1054002800901de2ea45e08c8101aa017c030813f096213fc7bd84a9088912c611781ff1782135c28b84b10ba2317411d8c8e89630b6c11343af998613645e24001892e12541d783b10962000402584c51781136601884e1098911ee0f78441892612545af43558742125c24784951692214c5a98b6713620f042c58b650b5211044a7810306aa325c1f081c90c810d560d284950b060b3416f8355160107be0f7847a84a30cbc7c58af283df10cc39483c302c204c43a381ef089a0d8c2108415183213645f883a1092221644a4825109223f1c5e744d9832e00fc24680ad018605341f0436389222d5a0f7c43302c213640f7844d0ec21d1c1d083c3087204c40b08497092612546698cc30ad210645e08c0f00960ec4389870f0cf61cb41fe80ef190207fc4a48431038604ec1f0803f0dce2fb4117896484a31b6421841ef8ec21d1c0988161087610e426c845308a211341d0861d092a12442e58f7d038610c42d685b113fa135c0f781ff10fe1e843df882710660d8c2c685870f2e31ac661883d043a3e9412886a88ec311342198760929313d42d684d68ec310e424881610c3a2e4421d895b0b962bb43cb849519a6330c1fb8c5b1f491d1e23d83c10e5313640b04717866a2c9226cc49709222d2c23e8435168e2d442c58b4e88f710cc249849116d10fae249849517150eee64b83db07c20204063802882a31c8c38b413187d605440b084970922337c23d81310e4225ba098c4bf0e1a1cac1dd8ccb0102317c7d783c919a6114c098447b82a22fb40a88cdf02c2125c24880d307da1ca435b84e9186600d47cd8ca887d705440b08cdf09d230cc66c85fd092e12442af82810ec20faa0f8c49516a505460b084c1097e13a423d87010e16054438686b709b22f545da83bb007a259c5e48bcf089a317c7f38bad03e22ec226cc7030e46125c248895488f713643bf8bd5176a00f47e441518e0e1d1c0a88bd517a2106c23d41518e02199424b849502a2106c4a48cec82a3136406a815092df157c1f5447b8926124423d44c5882a0eac7c783f7892612542b483f682a3125c24883ed120a0e92098c569175213142618493092a0ff407180e9181e00fc0cb8029015a047409881511965259e2498495082a15a44b383ac88f717f423d49679f1e0fda4b2c0d1128d0eee24b84930a3e0eea4b1c0610cf61ca24aac0d507d905860b08ce291530cd4454494980960ec20b0cbd90062035424b849107da1c8c3818fc91a2501d67b7807504ae058433143bf8a3e0efa103c4e5040d251e0158060926f17fc26d853483af075c02d8bcc926702244d5492d8cbe154448dc4af036a0f82488cf5b045915ee2bf857b0c8124362088e4a9217105472d4907883610846de422b89ee08aa482c7250e0915ce2ba85730c8103f61af80fd0bde17a420245ab8206051c7cc842a8b5316ac2d484d6914b0834182450989fe) (q (ReplayFast.packedGroup 6 0xa20f9c7bb0f7200a20eec2b315d106b60d68a0915620abc58e41ad919a22cc50c417d82fa29e41b48a4e82fb0dcc1b28b0882cf131c25f8516821b132c261851680cf059c0cc4035808a0e341c7803518d206b4086805d18fe2efc11c8067194e0d3454e89e906120924646406780ce00d4149410d806a04340334035994e081401a817d17d6019c66e8045071e0a5c0f98c7f043608744f382f503b90876033817d0ca5086e1c681b7037e066410687e8840b00d40be8beb19ba011431b862f036e06fc11882371862323417a8ca7181a066417b817f19c218442ff8994806b01141c780350556086456d403582fa2fac01a80cf177d03be019817f013100d60be8beb071a42ec664806704d633740778c31051600d487986b481df33740be8beb194e07cc0778c7e83e70e341c78afd05e20bbc6688ce10eea3032077c0ef00ce329c1c690bb1992337428f839d04d601140f986370c5e0e3c10282fb19c218442b585ff1f26083410e89fe840b329c1c690bb199233740be8beb217a147c1ce806704d601140f981b7037e0e3c60681990066039c0bf892b0cfa1a143318769043614dc159899681df337426d8ce105e231fc1c690bb199233740be8beb217a0e74033826b008a07cc5df8bab009224ac33e870d0cc60efc07780e7088e334484b8c0c82fb33741c690bb1992147c033808b051e329c618803902fa0114118806704d6337426f82050d621d8c1c68cc10a760acc3018cd7032e268c0f8c36f15e905f60228067051e30c41188ca704d6337426f82050d621d8c1c690bb1992147c3c2853a80cf3374033828704e205f45f5406780ce3234022823713b6098c1a1851103e1098e0338c8d04c609fc02281c9071e289c184832718fe244c02e808b1f450d0e0338c8d04c609fc0e4838f035a0acc5f08a471f460c9c492427fa1f209fc28890de84c701141c6838f145628fc0d6830904c6098463f84cf211509fe1c788b5065217020f8c38f1482297c1948a7680cf0e3466e81f117c22fac13f834300ce329a1a1ccdd03e22f845f58287039206dc1a180d721f10d0e66e81f117c22fac143804504fe0e3c51f821913b20e341318519198209246184067850e0acc1588a4f06ce0da4033427f99ba07c45f08beb050e28b20f8ccdd18d206b41388ca7071a28a451586370c5e0da41a68a3b18fe0bb430841dd861232320d6d0b9008906960ec81dd110d066e4d78b5d08ee2d5a069ccf703362fd40698cdb006e0694385868503e20a0c65b41a599b6066c5fa8037035a0e9a0cdcd0b19ee066c6248cdb17a603540d284e909ba09fc2af815b0e0a08bc3b18fb703363124135828f21b631c213fccdb09ba06b41d2425183ea01b433141ad833631240d68d0f05f62f6c60e84171a01066e66d84e5007a066c85341f1812a42fc0378c71079633ca0d6c421082a309c60e41aba09e1dfa0d2c04b19dd066e13e8cb682e703a420c856907f505be0b78def082a37a20b7c421082e3b9a0b0c16b03ce11fc0cd414b88da178208fc73f0e69038608f8146804b07547cb4001892e0004012849301c212542198b7c800305840b780e1004a00040a58fbd1faa05ac229862708c2167425f8faf1f39052e0b0816f01c2009400085850c46125c0d281ad0c3a052c32d84af03d626b44a68b4716260ffc5a7414b81c2009400085850c42125c0d581a50c3a12540a5416f81c2009421a83ae82c3038401280010b0a188424b81ab034a187424a847f08fa052e219843f170626f45bc895706862c8a098c17302610386012849709222d2a012c001004a171c0a581610c5612441f080c301c2167432c881281c300943158491029603841ed83c10002216c0b084bd02dd052e0708025095212b432d865d0c4e0004219849516ca2d4c247845702d63424820819a81c303840a581f10866154a070c02503e2052c2498491092a2e4c191862b0c5210ec070895f02e209420a5c1f1004a18ac00085850c46124c0d281ad0c3a1254248827f172610ec1f0895f0186052c06a88f284ff07c424a80250cbe124c2198b950abe196c2db80010b0a09fc1768c9e83e300940f88493092a12445c9865d172d07c621980250002124c24885c7173d0586012862b0c5200042c285790aee05840f8865d0cb6038413fc6290c46124c0d2861d092a2e645988b9706c609fc24a849316620c8c27f8329201e2bba1b1c493092a0dd41b489c70f622c320f8c49102c2124c01286290c5600042bb849501c22e4a0b0c0250c4e18ac000857702c2117c0de83e082c31254248816116c212a40124161804a00042bb862b0c5203860b083e0804b0384012836281c310cc0f8802581c210e42588fbd08ae03841e184390002161426c8633098a12bc0d881eb0aaa416c22f85771fbe00942738c968aab188c24981a5035a187424a84ff20e625722a9c43f09ff124c24a8b31066a257226cc43912361316258843901c2124c24a847d16bd123e24a843f091d12c621c80e1092612542588fd516bd12c60708457087210fc1e180e1092a123e58b8b670d26253a22bc4951361114e2ba85771a1110e6248849501c22d821f5c1750bde0d7a1e1c0e107d6038424a843d16c90d0e1ba840081c30d0c07084330926124421c8b9e81c3124424980e1068610cc06188f3087600042c286230926) (ReplayFast.packedGroup 6 0x106c20a8f3883cf0e8c1f4416b857a07ac26984c30b3a0e841d183d1088605ac0f384af0c560f6c42783cf07d33cec2078f3c82d7216c1e88861088605ac0f584d30986167442f83a1074611cc79e8f51079e0a742d487ff07fa21bc1f487ae853b0a741fa886487a30ccc1e8429d90d2219c38b8863053a10ec3de43d183d6000426984c30b3a217c1d083a310c2121442b86450b16176422483f510aa172c1fe8437105e213c37c83890b460cbc1e890628893000442f83a107463cec68383cf109e16a41fe843f10ba215437c85ef0e72420215ec0bd07420e8c15e885f0802134c261859d07420e8c7918f3310ae0fd442783fd10a909a605e83a10746197441b41eb89a6130c2ce885f074207ac2008f2883d702f41d083a3057a134c261859d07460e842218f4504d2215c1fa81ea84d3134c261859d0742110c1d18f45081e1214134429d8b460a72221c85f0803162c4304333817a0e841d182bd87ee20da134c3a107463c947a184151e8d07be1948204829710fc08e411f829a158205ec85f04d219141d181ef017a110c42888570b16047c2e588550b42052c3a0877d0b71047e428826903de02f442f844310ae20bc2d1811f10aa10dc23686450df20cbc8a9877b0ee2451410240bd817a1f2a0f7c85f04d2214442d81ef04090a76197916a83df176c0f08554823f1e9c08f814a82b3125c14e40bd82ee134c26180bd0b3a217c013801907460af40f7848b04d2176c1b7885710a2056447d8449023a10dc42a4269817a21820f7c2690bb608140f7869f017a21c415e885f053610fc3e142bd90c211e4428426983de0e841d182bd04d2167c318863908c6116c0de846507be158405e885f10c22144427885d0c8a162c24b862322c50af61d083a30c4e12a422d426983de02f41c3885f07420e8c15e905b08c6119431983330f0a1a7c4308851109e19142c584970c0e1dc440f854b04d21e4c2e587a28667057405e885f004e007c011801910c221443d7864506de162c0e88401087e07ca15ec1ef036212bc37a81bf093611543208205013616b2134c0bd10be218442888550c8a162c24a866e83df02f43d085d30d3e056642f885b10c221440ea87aa817b217c05e85c708ca1ba40ac81ef0de60af20f7c08b040a074c1b383330b2d056637480bd0b8e11940f7815907461f7c30e834b10be008c26880190e76022c05982050ca20d9c01287e7041a09a4855473b857a02f4379c0dd03dd1ba605e83a30fbe1f2a15ec023017a00641d187df015a1ebc10282bd05861ff432987e28d3f0d9c10245e18b42457c2f041eb8866215205ec8570e76196c7de80bd095e08140f5869e8537194414d469f90be1944013801f0046006442887cb03e611bc1b3829b866a1a7a05ec73b1f7a215c42f84650f6e214442e87cb0b52213c40f854b017a08140b185dd09260e1c013801f004600641d1865103a60d9c14d88550b9610dc417910103e50a6e32881630bba124c1c385a10bc21d1437986e90eba0a6c1ab45ef8c9a0e8c311875d0b42168c2f788548f6f15647ae473b90ae216c10287a910be0e8c42887b710aa172c39d882e8f53119c428473b8c9e1cec80147a787ea44a23d1c5a3105d1e861d083a308c6245c22d47919c421054702478987420e8c70c8e1b079e38423c2c3a101851d863278caa8e8f4064252473d8666449a2eac345041a1752396c495092621ca394c65f0ac11c5e1d188310b96218a38ac3f7107d179e32783a30b76313c2d185e68e270e8c40b85cb10491c3e19a8204853b152c14e470da0060812061c0c307bd1be6013801f004600640f946e789ca43aa358c3411fd51a9e1a682d51ed63f4a352c3cf09621c541de407382d20d6a026c073009919761fb848a8c7b13743bf46238a8e207a310c6310c21179e41a85cb10ed0816013801f0046006410241ef87420e8c0f745a9874216a2238c4710bce1f4a30ec47d0b8d181635290468bdf172c41745eb8c9e128a2f3c88108d621f20ebc64d03ad171e1d083a3155511c62e3847108ee21e22e3c7d108d21f3a2e0c5c108f211dc43645c18f9a11cc3e8447f85ae0bfa221c47f02d50436221810c8b5b16b416182ab0f5116b63d182b10fb116a62a883da82d705ac82d44498bb21124322858b0e7a1e222bbc5a1066a420462385ba8a23144450b45759dde37c462b8ef28adf239c1618b1a87f73e3c1fd455586d21eaa29fc36f0a7d154e48283ee88bf117c55882ad11b1102e2bd840a89e713cc451451192d2449c50e44ff824a0cbc83744f394120ac44f644df89ca424226cc8f905862d0a265c2c5058623a2230c8d908c22822262c577081512f641088e8896300dc1d444ad879a14e2244c44d0911123e3ee8ab5055e2cb2230c2c71639117e16182ab1181115e01d83a888a713cc14b4283850603ba228c34d15be095a15dc7f313160aec31e443989ca432a21ac03b083a405a1ffc0c30aa20f7a083d015020d0f2e13e8d82878716d489543c18a5211441e443bf9e2a108477f43af8bde459a0c4c15d06de06221b1c2c5058e238212ac29904a90d0e19d803885b7133c20542d1893a40da110c04b047213c40308c4304410a2e1c481250d4d02ee4a880bb12990a1e5d3804484ff16bc16d832084c717a48aa421d8ad60d34168421b82e2172a102c8471086))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc0e58152838300f4191893882a715c45ef40ff89ba313201ec03d01fe11a406985d102a607020e5c0d10f6500f62c480ff007a310466784e50ba2054c60a8bdd119233d45ed840d19f615dc642403d807a30845e58589187a339c02580d5040609f4657403d8b1200f45e18c35198a012c06a8c3b040500f62c481cb176e2f1c272803d079e0ea43f9870b0e061adc391820b05760ae41f741cb8b12072c06a849f0b52238c61c45a9847e1fca2d3c3070691165e260851682af31145f28bfc81ff165c5de8589185a324407f81571946108411f84388b2f16246168bbd005e126424e8597088a04fc6488c930b4e08fc86645a78ce61abc11f86e68b2f30145f28c99005e16dc2e48ca3192215a446345898b12165c17d81568b2f0bdc2c4c62d0c6a18442348c0301a515de2708dce8ae311a435080d28aab060421a41078076041a1d3c03b02163f3c1d345098ba2314a269c5690ad6134c62245078ad60eb226bc5930972173a269c40d185106e67c3803b0d8d055e0e381b90b92055c7f2446988d211945f744698932126c2348b6916e611b45ab446988d211cc2338b6c88d32d742348b5488d711ac23b8b6c89a3134423a888e89a326cc23389ae899b15a42b58cd5081a320a265c1d90b110bce28382f30ac1130e32c856088fb11f48464471927623f41b488fe88c3401c89f822888bb196415f856088b715ac26d85ff0a42164c3b68f6f0a6211421fcc0e9082e0fe222ac4e5007a105456c43ad89c2106c2fe866907590ebe0ff81fb0fde3fbc3da417582ea0eba132c0890a5a0992063c0c7005111260f181bb03320274051812e827702a4050813a88870a0442444378d520eca215c4cd09ee015401444258bc61842194c9cf034e266a0f9cb9b0b122bc20d3c65103e60ca42d190fe80fb01f40d3440187ea15da00cc01910110eee00c83ba8263006409840678032019a1fec01910190fde00c850887d3006481343d1803223da1d1c0191039089600c8224857f006415f43a180321d22088c01902210b9600c82e4872f0064681437380324222087c019021d0cce00c902085e700647f840f1803203c210ac01904290b3600c8f68825f0064097413b803204ea014c01900510b2e00c84d6857b1e742fe86810d0a1dac3b4859309721e62152c4dd0f650a76073856b0d550a1e26e86a4840f00f4103426980fe1fc2048c091050d06960f081a480030004666420f866a1f1a102c4950db507ce32891228297052c0f982a5108507ce0fc81fd05261fea0f7c4a7065e04ac3a741eb8cb640ca0f3c6490c4907460008cb08297052c17987eb03fa43040fc81fd02d7083c724414b85e61fac40d836506e620640a5882c8293016c0a4414b83fe07f47f941358032036c80880c1204104ae2d181250d2e1b5c3be814711ba16ec07f907c82530d7c1ad852b187d047602584f104720b2a086c8c31a9215c46b640e188de11e423a8ba0817b118c22e85e30919023e23084cb1141023627083aa804f169c3d340199eba143c00c401f841a092a00cc85f003e1c3c00c87cb10a2009c086905f059a007c046885f011e009c08685e522d220ba047c1db0c9e168c0928134804f02f441b4019817a20dc013801f027e00640bb811d011a076c42f864f02d60e841d183f710a2121c08184751c46382422284150b961e1c417408d82d6216a011c49301c1007e0b580bd10be009c00f8023072e00641d083a3106e21443cf885b03d607cc1fb87a9087621540a585a103a21ebc0ef84a50e9e1cdc39781e708561f2c24380ad025204ac7988db1006e023c04686670cc619fc3808f11075203bc270842483a3007c00c8027004607cc21d885502d6216c0f587a903a2079c3a7870c83cf02f441b8169021a217c2d081eb10a21cdc3d39121105d074600f8019004e008c0f980c910be10ec42a85a1029605ac42d81eb0f52193c1d183a1017a20dc1fb87cb090e1d8479c8f311ad61d3c02587b30efa13842dc416b886605aa070c10301c105ae0868fbd029605ac427843f0f962144013801f004600640f9811d02061e220b5c10d03d63ef43e5815f0296215430e872d10be009c00f802300320e843ff83dd103e1ebc05b838b03a210fc0f981271929052e0a58850821b043442d843302d5043642f864f021a21440f784730bd61d3c3be82690942079c1028323053a16e2102c2050746079c2e5830710be043442881ef08e617ac3a7877d04d212848a98c4f053a1c4c155833d0fc90a761d185cb017a217c2cf85a110760b5c807844483cf217c086885103de11cc2f5874f0efa079c41741ef84d2217c086885107460e8405e883f07ee21f423385eb0e9e1df42f384d3098616740f788350b9621dc1fa8f4a84d3217c200885083d702f41d083a3106e0fdc42b41e78b4607bc8a9416b90a2217c2008851021a134c261859d07463d2c0a5c3331ebd0436428816b04d2217c200816b057a134c261859d0296079c1d1810d1ea1079e05e83a1074611c42e08714821b0af40b581eb09a6130c2ce81e7079e052c05e885f004e00641d083a3081e3c4c08e810d10720fdc14e410d874216a41ed809b0219052e26984c30b3a009c00c83a307a20fa4207814b1e250fa6013801907463d4420e814b1c490f4601380190746106c20a84210296388a0f3c3a303ce) (ReplayFast.packedGroup 6 0x153c2a68639064209fc0ff85050595027604e80a30051009e8258729093613f428286bd01b6005c1c786f5040608bc287802f045209fc19082e30296427c16c82cb0a5e020401480a3004d04de1608d39046234ca013ca7714e6297c53c873d12f5005e28780170e52143c013802f123228fc5368a691fae08e41f140278a1e009c32c80170ac1009e0178325004e143c117802f046a0aac4f2897312261a4c5174027826e08bc32f8fd5005e143c1c283250866009c7b3831b055627945178a331462162c2004137845e143c1a4822f0a0a201c0a581e5088a036c06f80a306e604dc2ce814b028a0c12192c331064a24521b8c3711f51009e51c8a85151a292454782192026009a11ac23515090e16328864b15350c6e1c289211226249c48e89291246247c24a85a10ca2152c2ec831a8477108420c8efc846b29b449389870df62a6a119c045046a08ec1198bb287bf232c5368325149108d60228bbb046a30aa0d3ca69146a277c5228a930432069a1b8d13714e1051608d814486cb0d941b8899c87a313445b48b5708de26d21e5c51114110f0e6ad8d551a4a420c6a0437788ce272a1b6c5531f9105461e783ef02a21e321b0c2791b110ce62da813d063e0ba41e142e385ae0c82088c1e902223fd2168c471120505f6135817d15ea0db4590411f8cb2047a0c8d0af032220ac4a04191832242b20dcc42103710b0611f82391c590aee2748fb6854f0dcc80842a38c9a16fa104c4e109ca224c730411989ee0822088c119022101f601f807c850b06dc0e480d6850310742108e5e84fb1074205427188161084789426f85a216c4165426d83b62212012c15d0049099602090d084c3105c2108db284bf03dc7ef41cb9af2360420a8d7c832311541978ada831716cc2d782ca82db14a40ab416b897e099a0b4c14b042a043a04acbf9021500be04a802f09d209ac403889c828b044c1b9412f81ba426a04ac513012904a60a5865907a2184208bc41d074d043e2cc86570c2101960ca818f02a5014e47588e50b1623b2017c02f04d6043c04a851300ca09bc1428e311cb2099472a83ff00a60f3c7294065821e0254289826b005e392472282711c5e09941ff806500a5025687790ec80cb051472140538546045a017c28104fa014c1358095045e091c28982c1019201941328f0b1ab23c3473c802f0092018433886650e3e3c1a04ac28104fa09ac44e90dd00ca099478583ff1e1a41fc094811680cb0a04136827d1d35014e097805300ca043c7248d3104d6099472180c9093e39142af8e411c7e00c404a4145879e3902097c10f00a6127c1408d5901923c1c780804b0ff104a61e78f06822f22dc505410f8d320dda032c06500a605aa055d04b06c10196860805384fa09bc1428e3104d60a1413e83cb1896458461f852b022e09ac1e5807f04c230fc29584c722c2112413e8285093a09941c882bb015603241258d3500a6004401f822d1b7e0c1c0a283390dbe19e40324053850a09f472a83cb072209ac08780c10446014c1ef8e530252072c059412983d239641e78b2915ba0cbc4a1410f829600a4116816d05c604a2055c26b079601fc1308c3f098e0a1413e8c4b0892052c1258d35032202ac15381451b7e414c01f818b0252014412f82088157134c055812f02d23f8c028810e89a7004401f89010459064613583cb00fe098461f84c7050a09f462581b1036606d409481911b7e051415381e30b86004416b822c85770a1413e8c4b0575045e224827d050a12741bb82bb022d12761218d3486ef09ac44e411788920e4408b90dd09860dda224c49d04fa0a1471e4117822e11240a581e501b6028c04e82cd0632037c16c8372899b03cc014444983ca13dc803411782961e2c08b84491fc5127e24e823d21ed127671a82811de107ce0f98b3284bf0b8c12f8028893718a431c8560856f168c19642a3856e0a8c5594499a17e094433e446987222b92221c23f08851156193833515d5080e101906a865b086419685cc887306d4814405180a601440a943f98ad20fe2206c4210e863f3c046440b88161034712841b1c0d103620784111c19102e4258e2687c7193c8898f7709fd0e8619e83a0807b00f420542bb807a14f20aac03d02a90ae601e888280f700f403d4241807a15ea105c03d0ae5082601e8910840700f465f41cd807a3dea0e5c03d20d103de01e80f6838f00f42be4191807a06420d0c03d034103c601e80f0838300f42e24157807a19020a9c03d039902561e7804b12c60fba002c00b000a025207fc4b90b25034e2788756807b03fc01e823d01a62f0c3f980fe81a7054c01e80ff048200bc0e086e70d6a19e40698157027e433467841578932127c7f285150a1e0f8c67d40d3807a03fc12086e70d661dac21c84e50936126423480d3090a17c424f81570842071c09f8fe50b6e1454287858f07c6158c27d8cf4838f1b9c35a8679005e43346758be51821070624d849908d2034c24285f102a600f407f8241005e127467284cd09c6082435a86b30cf21dac2c785b7088a04fc8668cc482af15a422a41538936126423480d3090e00f419181c7093a172430c844481ff162407f81530b6e30d42e48c5109a622aa0a9c0ff0b6e16245db81570b92314461a84d3082a231207fc589176e30e402581c117fa3f9409f8c351882)) (q (ReplayFast.packedGroup 6 0x522206cf2b0fe6395a10bc25b111103c610b804501e10f7e10b824a86d718a41b543a387be3f320c5c18b07450aa61548b72810b021436288d706ce226a021c661088a010c21840c7818e0f82098c13104c1102e32d908c880321ec1b382b315510f261e48b1a87ff26dc15ac2b3131d08f611e89f7144a0ad445343ef9ad208e474443299026204440a81ef02590b5e4838dc083df076c0f742ab842e0114194421984320d9c16b87c505562ab216bc2c505ad0f2656282b316dd06d60de81b5033109665d7825907910fa61598aca87cb01bc09940c7818a031a1f1d087069106360c9818d02a50c86166832087770f8c1dd83e487cf391c26f8efe87cb243472843e39cbe242c72643df8aae357c2088d6487bb2ebc0b8835d06b615fc88643bf877e37ea1e5c9d108da2722021c6310c72010a1ddc41b081e39721b5c6310c7218ec021436596361f6c4da431b867e14da130c3bb08c5072e0e582610fda36aa12dc36506d6268a0e3c1c704b60c6a1d7c4531ff50e4e01d80311a490e1610a8610816b196405a85608637071c18d40a38a26028a1bbc0d5113d0dc62898363802e028a19fcf8d075109ee6cb8e9704f63c020bec17d216d0cc626e85331f9101ee03d80ac865b26bc58a836715fd097612e80ac84b7096c1654329822603c212ec08104ba14ba09bc4dd026e0eaa168c47105a2252c1b3893e864b065c009431d839a0b2a18dc5ed05950c66018805e80a301447e040e181c211cc1bb431396122c841b389ba84cb0c4c1328523165d0c4e132837506ce2c2a178c7e111710bbe37b8fca85cb06ec23d411d87ea047216fc3cd009d066e01d90168273066c205841f027105b60b683c88383149429481c102cd08ce119848c82db14940b642a785be0a9a15ec41f05790b8e226840685bf3ecc47483e51699020e1ee83db036a070c04142d794020acc4f4422587d624ca10cc22504320b1447a42c18902067a15bcc1305cd0abe24788da854f239c5a583e716dd09fe49983eb2175089611289a884fb13242cb4271967627344b086fb174909964cf89c506d22692131cabf16b20acc58a423d86c61362112c8f50556264a10cc8f5055e2632026c39b0099019e0a58066823b073c08e420780761032101c5b50449068e0d1820283a717a40e941fb851e09920eac1d51ead06ae32d847c830f00bc1034023839e008a0acc1cf20e504ce01881aa823f0e2c0ac407583ea01d208ec1270b5503f6017811c816b052c15f40ab963e2c842c58b148147117c279402595fa096c8a64017823e00940f68ff7087e10f484780170a2613f42828f67200e037c06d86f50d7a02fc053848b0e52412c051854d016a118c07e914d07062ffc18040a3804a005c394849b0a9a0b9419040258a1e009405181330156144c24d832109ee07ea012c0a3002e036c052809f029602ac24d85130dea412c0ff845d06460d7c053808b028a412c1af8655004a08f41318b3f167a191457c8b3f167a269c59585db02ba040c2c5818680fb2c8423b89a2804b01f411580250dfe19245a241ff863a459416640ab8a1e02aa09ac7650a6902ae05180ab03fe005c16c81348273104c13e8f328157005c0ff80db014604e416b80a70a26117405582ef051e0bc445e8145005e15647788df11de6352c74a802d09b6436c3b387090ae902ae28981ff01b6005c05380a30272117410c82d7117a051405540259f52268c0128af484df096c1494139802e036c0ff80a306260b6409c8332843322f41e541f3a2ca0fa209bcf8d0a69028e289811f014502ae71a823f1a95028e051850f0f49028e051850f002e036c05381368147005c06d80a3051e3f7405380fd0dea07cc055814481473f7407e80a28407011411c8bba83e7352c11c8e6883a70b7c1ae41a3846e01120a7c14b06e5051610187f6826f1e941e540fd823e144c07e85d1034503f6289801701b6051428485d1069204dc174814b029e029c21d86f5026a03f43fb8b1b0432074c0f98b7315ce285c5628b710b42192c1964137802e029c19181e921f6005c1498539029613f4825813503f612343fa83d1026d08664cd896d13220864194423d847a2512131cb73136a1bec5ab423d921e0aac49842358c2e08ce2128486828b144c0a24231a176098c4fe422b80fa3ea20d3c1db1281051608f814509420c8c00b802f0ab2032406d84fd0dea029c0fd848d00fa04dc14780ab034e080e4018af513460dbc59041a79e0a355c73b811d1d3104de09b83ca83373c4c1388ffd081501f6250807c828b143c1a440f781ee00f203ec19b08e611d44dd4017802e00bc28989da808709bc0ab4017845e005c0f48145008608cc10184f7034e2404115807d01b908ae0f48026840705141178017008608cc287813f005e028c1ef8307075e07a406d901108721af47fb807b007e133418c40a3814634bc11c8e2a83f707a480341a783f6005c117822b002200741534145828a0cfc00b4145802e10fc191850f005e047c21d81a714da1bfc0a241a7845e069c11789e507260aac51a8a39144e441451741a786e2069a0a2ca3f145629b415b8a6480870aec05886d90085028e118823f047a34da021c0431fe9009e0288228802f009c11780db0986153c2308017004e1af405184c2804f009c06d86bd0a9e005c11784610147) (q (ReplayFast.packedGroup 6 0xe1c34e87410eb6208c7e285450a82150c035866c8327112c08789b90c9a049409f819113460d9430d832c821f051c189810f028e0c4c0a583f682fb42c446c4171841a449419e82ff01e602fc8a88652823316dc4a088bd023105a605d89a3002e0ad443d4147828e20144d1414786ea07c209dc02f047e1f2207cc4e90d62400206bc04b128d006e6a48ecd003638cc11f802f09ca3b8c76b80d50fa902661d480990e09006e07c813b1a92006c6ca80d71d5e033c12188a2827704ec13580c91a923bb400d8d9501ae3abc76684dd0266001c121815a81f3083406b8eaf005e43d475f401b81f2091406b8eaf00363524121802f002e3bb477186f50abe2784053828f06b61f1475f40f981f2006c09dc0171dda035c7578ebf005e0e44535855f1dc503e673380d71d5e08341478e931d7e0e4409d401b81ae3abc07c820d051e3a4c75f83910036399c09dc23721c9006e07c80d7060208341558ffb00363f0207cc0d706023afc009832503f6185c039817c81af3b3417a8def1d7e035c6ca817f1dda0a3426e8def184a002c037806d074e155476e8e9302de3bac078c44d1265035e7718eed04923eec7498521005e352417a8def005a157c76680a989ba0c6a04cc06d0d8219fc3b1871901320dbc57b40a1a0120d3436186ef06fd020e1d4877f050100f601d80371b0100860b680210079015606a88e880530ae40f18444803f015400f86170052065c04180671f56052c7de820d0baa0c0c0b8813a8107052c32b85010a160e1200fc01f0053194c02a401f8052015406b814b09ce140c28a80f9042a007c05480a1207a03c41908249052609fc82f86150c86029c05a8fbd01060ca208cc935094d020e04182a681af035c08c413b888a04ec21841198052092c02a40f180aa0834014805505da092a014c4e702960154281801f207a0284054824501e215e4165826f005200741d0822c805300a411182e681e3015412282470a06007c81e80a1015207fc116801d01e20bf207cc0550c1e007e02a8195032e063c3068465014e022c273814b0a06085428a8585016a3ef406b8293007203e429381570b3e007c1a28811102606944fc401f85fa046418b801e8233046412540f9832e022c06b8039052601540c7850309ce052c16581470af209a206bc20d00a9019e314862080ab015405380b5011d015602a84e9052d015614b80d705ca06d405a805503c63f8c74180f90ba2145c108842a80ab035c17282c1016a3ef4108805502e2053c28b84f509a9015605a80551fd613dc0b44055833e0b940da80b500aa019c0db8193060206741f18516833b174418041938c1a182c2cc81cd0a2d035e05a80d7011d053e0a583f7021d035e17d86170326052c1fe80d6828f1834305820b063905166b182391d0104e6852903915ed04c66a38d410bfe3522001c5690016000c20a83fb075503de22780f6812b15ac073809482371a5400b83ba822716842ec83f521021cd439b873f0eb606a47c140fb83b61d1c0a340f58a42095a070caa1064e24ba060c0c1163607644a840c183c2069a05ec6030a7502ee4c788950562268a04ec64f03dd00561a3801501b5010e0f2819d0226046c0a7401588121af437a8247002a0bd4175803f045e0c8c05f80a7052609fc04e850d100202f41e88487081a185c05f8655052609340a58017088a1ffc0218431017613e4137859f028a083c11582ee813b0bac17a829304fe029c0a5803f002e03240f680df01820dcc07a809d098e12fc267813105c208242198263091609b204ec0a70dea0e5486283eb160e122a012c355163d00562e880db0812092414980a7002a140c286814b048e0cf41818025013a185c37a823104c2121a04ec2930a0614341818025014e09ac0a5822f002e0324330820905e21bd404d8231091a071c13080e105a100560f681391fee052c1238249045e005404e8209060603ec13240158272091c124801505b90b860a5865b07090b76104822f060609942c0841284cb032417883a28273052c0f68ff70666029c281850d04920cf418182dd05c203ec16581390dea0a4c296852b08c604442454139814e102c09c8265081d0e5637a80a5029607b484680df218a189c83c837285df2cf45d18b0f173e0bbc1ca4413819210cc1d18fdf05e1103e05f801704c610942098647081e2c82212c0bf002e098c209840f015625044d18adb111a2c7a209c0bf002e254c58e8b77136e1a4c5ba441183da43ea207c2b315922a84265892e83bb077455042f19b8e22fc02482f1115e22fa1ddc02f077625e21d1c0170745097e217825e8813005c1f3c02f0bad0f2e0bf8da8874700bc1d1418d883638720a7c14f031907a62f281118cb6184205fc017035a404405f86bd03d23fdc1a287550221086e10d8f8a8777456c4c243a3a2b22a0a136c26d07760e8c45888af009639ea104c2091c9d0dae1b5843083a73d640e9436189b614ec7c68f8686330c640188fbe857b138433441d383a60b2a0efc4db057906960d281de85af0d846d442a988b20f12140c0371a2909b63f982810776102416b41df83be09b2008c011003a031a070c2a901c10b4613283e6810b0b4402d8084855311ac154432f84f2116a095c32f025507f61cd8436803307f400c40e1938203841e543378a82150c3ab4149866e) (ReplayFast.packedGroup 6 0x157c1b88b76811f0634702401d803a1134044808100820bdc17a8031000617fc047820d014602ba047c081089a317c7da84bf07823edc053808f090a018c11e408f9bfe023a044cfb5010201040568411090d0076174808901020f041ae801d05ee0bd401880030bfe00bc0658521065e0d340668e1b0abe2c246ff8b04819b00c426d8791101e157c19586cc819700c42ff8dd51bb610545ae8a711bfe083415740c78bfe2d7200ec2f705ea00c400185ff005e0ba40448dd11bc60204020803109b607e457b875f0ece199438480cb02de106c6f58c5f089a131c2928fb51bca002406383cd015e0074027820d0452370a065cde30062136c1d240bb89b604d42c94089851e14b411282668007000c17a802f04923eec6e985211be60e4c6fb806d8abe02a2005c39b01a5000e17a8df305ea35dc0018dd300da349417b8031005e136c067813280070bd46bb8d251be6002c17b82f500620ba46f0802f09b6033c00183e51be9000e067856b00560eb46fd824d09b60ee4296808901763e246fc80030265002e17a8d771a4a00ac17b803105d237842b58c07181600bc26d83ad01061c0438585310d0a0b5400580eb000a03b481a80cb019a415a079cd5504f234ea070cd2b1a8e35c41038d6281bb039c2b58bfa81b3039c2b586a680cb065412f80648177177405d400389c2000a062c24901f1026632f8f74810f021c1544051848e0142048cf5904b1018e2a8865f07b60f8449681c9018a09040b6842d219d010e0538042806300c47148e2106e234b402ac55f00a900c670a8e210192036c7148e0d09ba34b402590e1045e00c409d8dc0806334b47148e0d0576157c26e826b00620c6c2908ddf051e110c6e0403d807a026201fd0a9216612f2009c08b06e2004c0318c55007e31541928090807f0834047401381e6174407980e102960374045805d01b218dc31f81c90c5e06dc1c7863b007e0d2407d85830a06143425780df0596065c12e801281f7038406e862f036e0e0c25740f38402022c02e80d905fd038621f80dd8122065c06c862f0465024601a8091011603743f9806281bb0dc406e808f041a274a06ec0dd0676022c02e80d9008a18dc1c6862f05ea184c0708ca11916319463b860105320d3455740e1867601141c780f30612038414c8c7518ce180423440f398f6071463140e1817e0e3c0708a9e81bb0cec63782f51936071465a409181220bd40d140d985f6036404582f90b920dc401a806309ca023c022838f019202fc458878b1775036617c83df008902ee0b19050808704bc06e86d90085028e62a801480d70f2c70540499ea601ac152804902b501ae0258f3a80933d4c0248e8b00d600c426e83a90e061c8c05182431de9028e09f84f709d20c542e885170ab23d2c1f884a1088a126c2184049809208e40ad406b845e09140ad80491d1501662b48590804705a402c83670046250405f80a302d201641b3887b0046250405f817c80b32bd4011893d017e234405d8023127a02fc4688af50a2603ea011c16900460d9c079402381b2016419e806b004621ea079c0f300b2051c189814b15ea2344164887b0cb2177c17940f381b2016419e8169002e21ec200802280b3036409f8059021e0d2202cc87500b205a41b382c311a2005c162887a80b3051c18980f3029a03640358341137204fc08e8365001213e408c858500b1047606c832302d2051c18981eb065a2c642198b170b420472079c06b10f603641a089b9024621d4191816911b2016c0eb8b1708660d9481f832c81b3043c4dc812302d2073c0a3831301b216142cd832d0206223436e844b01e604841b3833521aa2c0410185b503421002090c21701b205a408789b90b0a051c189832d0246223422580f3041a040c0e78af500d6057443d8ab10a8e04840a4836508ea04f20a4c1eb043504f6484874d0d360614045829682432bd40b4832d1372048c09f814706262c5c0908b1903d61112090c38708de0482091c64d00d621ea079c10f027e22f443a8169028e0c4c19681031372166c2c281cf02960e3c07983670ca20b1486a887b1602196415f85b51f1604f40ab81a105b2178c262836a81e7043c09f88bd02d2051c189832d0206166c2c289b9039e01ac43d864d21aa2c5c7f5840281b3043c0918017042e051c189806701e604fc43d887501b20b1401140f3841a22940a482ff01e60a4c22982b68247085c09188a5041a0ebc329412380d6023a06cc1470626019c10b8149024608441098feb063e07cc0d981c3013e0362091c123060905260a5820d114a33f417f829701e60cca091c2ff052e03cc8a841218bba124c2f040fb858621d205dc2c910f501660608365028e0c4c11a86570c2e11944dc84a50e9a1a6c32c887b0c860cb402c833d10ea0b1457a89a31282057416388231cfe236202cc1470626185c23289b9094a1d3434d874b0dc21d3c3be869700b221ec10b82c510ea05c420080ba80b326e40a383130c2e1194196821704b6211457a89a31282057408188230116052446c817110ea22f4604914901f640fc30f8b170246048402c8f8b093241da0a4c2170292194c43a406b828e02d418940238896049408789b90b4604fc0c889a315ea0e1c4208845028e0c4c326819303d62c64196888d0b1a161c18780230d2e11bc2ee849302ba)))) (q (q (ReplayFast.packedGroup 6 0x16600782f706960d3400d8d3e80570bd417b88bf001e000c26d85ff003a17fc26d82f705d204340078003065e164c3b687730a621c246c28f870696346469d801b85ee006a00ec03302fe025200dc02b011d003e00182e905ee092400780591a8204c400d8d430076108400e8031057612e413590a280b3021402c82e91d820bdc00d800f1d6213a41248003012602bc7478521005e02f449b855f1d8902f63af86b900f239942e88fea812700bc2ff802d09b636340bf8775019e04e40778ec703be3a3c76180f11d91021602c82e905ee006c758800f002e04a42ff8ec501aa23b203cc04b09e208e45f3405980060ba417b801b001e0c8c02c807918f231f4210802d09b60eac38086651d66012c1d8909d0a9212dc27788ab053e00c203cc00305d20bdc00d8421005a003c26d83ab0e021cac02c83f90e0a1d8c383876b0cca09242ff8595006216dc25c84b7213a3b4407c8d8f057609ac09b8f73017a15647678ed302ce317a02cc495084e0ba417b801b00061084016800f09b60eac383876b04920c8c03c80590bfe23bc0c1817f0b2a168404282e905ee006c00184210062158c00784db07561c143b182491dc2364476f82bb219e09ac7b98ed8810b17fc018856709b60eac38287630e0e1dac04980c70aba156c135827505762f8a02cc079092a0ba417b801b00061084016800f09b60eac383876b0e0219941918c791d66012c0428eb91176016421485f70be609d42768eb707a60eca042c2e905ee006c0018421005a003c26d83ab0e161a1404280ed1b163aec75b82870ea63ad40788e8c810b0ba4001802d001e09240694079884e000c016800f05d20bdc00d832300f20ba417b801b0006108400784db020e04fc0cd80e3005a0eac38586911f0a09242e8808481a70aec057826b1d1a14840368eb6810b3ae44d78fdf080e111408a827c80f3136c210819b01ca041c1d5870b0d223e1437885ff0b2a00c42d090810972159c39a87330dc61de415185bf026e194413c835906f9003e12482e905ee006c00182f506463af46a38c87191200b42e88ecb1daa138421083ab00961c043328079076a109c007804101f6021203cc421096e13bc27688ab006219142fa8274801f0ba4191800305ee006c75e8d47005a3b2c76a804b049202c413581211dd2108427083ab0e1619ec38086651ede0e642e884e905ea02140bb80fb015e3a440fa8079001e038c07481011dca0c6486682ad05c6034a03cc06900f202b476d80172186145a042c421005a13841d5870b0d223af47c2819b020e3b94071813f080e3f7c22283eb03d609f40b08017010a25aa090c42109c20eac38586f10e0219943008183182e16540188107070212dc2b2865104a60ed2069c6c91db5007621085ff01a6007468b411d80823ed40408411015901c61038577039e14c46c2815d20e2039c0fb803b073204741ab80d7008f011c0388662823b1b943be9112823305743048fd10a7e1e3c1288047035d043e3758d8481df0a3428f806f0b9e40e407740ff84f20d3403c80f4812703fc19840578d221a14082800f00ae024a07dcebd02fe364a07cc28d018d03b60c0818301da365c6ce8d9b0a0e362a076c033005a00ec68c40eb839605fc11d8ae2807b137401e40d785161e0c88940d39a2e0a346a340cd89b6138478040cb9b4605fc77d40c78bfe136c26b408d82ca116416d8f62803b007425c83608107036479340379ab635541038d4080630af4046402b851e05aa003c01702522354469858b11ad000e17a80031c160bd400182f7006213842e884e904920ba40fc80070056156400b84fd1a5637b46fe8e131c3e35fc3bf804b015e1c0438181d31bba14c439180d5069a08743d980fd07e23f5c46a402b8ba213a41248feb005634ac70f8d7f1b9a02bc6ee823905320dda015c5d1049213a47f580c91a563734456823921c1001e01884e10116020c385867b0ba234ac7098e1f01a2035c0038feb04723732003c5d1000b005c094805280070bdc17a803109b600bc00185ff000a001c01b802b067e12ca015c55f0ab20bdc17a8031000a000c2ff80cd000e00dc065802f09b6092427490a30752148438087070cca1dac2c785b71fd637646e48e0f05be14e200ec4db0b26402c7c8400785ea0ba400e8d7505ee00c4001802f01d6031c6b94005800a0bd400e8d78800b0bd469380cd05ee00c400185ff005e0ba4700804b1bc6136c70280d30b1e0344015855f09661d7c3b387690a6219e43418727000e018400283f104723f5c4e140eb81d6032a003c0d1005619ec342805f000e3e52069c0d30edd03ae174827e819b0bdc17a803105d215ac6f184b9005e0bdc17a803109b6000c2ff82e9003a15ac6ba853b0ece00dc63040cb85ea007417b8031000617fc01784db019603346bd8e1709621c14069c7630abe12ca066c0cb05ea0bdc01880030bfe007401784db1ee61d9c384808281970bd417b8031000617fc00e802f09b635e47018e050ada0f3c700401d803a0bdc17a8031000617fc01784db05d202bc0658de71bc63dcc3b387090efe3482065c5ff09b6031c6eb8dd51ee61d9c384877f1a3d031e2ff84db0a422bdc3af80a39ede14c405140af84923eea051c56b08a1023e14781fb17c200547dc401d85ee0bd401880030bfe007430b80c7011e) (q (ReplayFast.packedGroup 6 0xc0028db502fe0074016800f01ce07dc79f804b1e9e034424c83a7012e3ab420b867d1ea6198c078806f1e9100c602082f70056344400282e9006205dc03f803306b606c40dd81bd01be01ea019c177004500c617b802b1e6e0014001800f01ce0e9c018801b00660d34756403180560bdc0188f370006105c7a98d1100860f72019c99d05ee00ac7a78041003a035412480b1014e2342018c2f700560014001800f01ce3d540c181171e6d002600b81670f3600241e3402b85d2092427485d10056005c05f85171fd61af41f1402b8056092445182f7001e000c073801d005a00ac12485d1006202d411c855909d2001417481f906461eb447588ed11ca16f430187810ef21d4438e87310daa00cc01b8f3508460fcc1cb856109522364801856e806f00bc0fb8fc900da0db438084b50972147c28d80b90cca14c41ec909d210a0b4a019c3230ba200ac47585bd0f021d4400282f7000600740168249006202d447686030bf623940228559005e3cbc7448f4d094602a420b88e70a3e012425580991e82021c028403189d23fac451805507dd00ae00e82f701aa033c6d780c903f6007406a82f71d56092402080b10192007406a80050006003c07382f71e5e3f0c67c802b1e8202040568177003e066c20e84171e9a3d2c2268c5f078a121403181c0805718f435f80fe800b00bc17b80051e2e3c0c26e8003003a00b400780e706463c24025802b0e021c0c38286650a621c8c3b18f0f00da157c06a83f10966438425a84b90a3614743248239213a0814169402b9f923c0a002c003001e0074002802b00623bdc01b8033005a039c174827f00960e6c045827b1d2e094433e89991df500de001800f003a00140158031006600b407381f71df20e7403780570e360ef477b83cf1df500ce001800f003a0014066802b006215ac01680e703ee00cc01b81030b261db43b985310d0636141a58ef71df60e6c02587530cc63a5c03790bb1df100de17a82f70006001404580cd003a00b4019800f01ba03ac015803103023bfc07381f71dee0e6c0258efb01a2017c44b86711d2e198c078806f1df100ce001800f003a001401580310116032c002801d01a2000c007802b006200cc2f881811dfe05dc01680e703ee12342508ef70736012c02f86710cea198c128872500de3a5c1f684ad1df100ce0018103019a003c019876d21321c8400e8005005600c40a085f30bee17c40c08eff02f205ec0bb8ef71df603446528ca9091a128421983ed16a60f541e987588067000c08180330ba22d6a019c003001e14c483885a3003a033401580310be617dc6528ca90ad607dc191879704ea3bdc28d800a8063108401e402b800a007400780031e021ddc7808421073232e465e80cd0ad600b40738f870372066c3808143028222ac01885310c8a04646c24005800a3c046cd8cbd003a003c00180af1d3610841cc856b005a039c0fb82070aee3e1c455803102861c043228531008e41c46c2815d01ad001601580050066003c00185771df500ce0e8801d001e000c08180331df500162af801d01aa000c007801d0056074402c8103006613a4124802b02ee007417b8005006d0166001800f003a00ac0bb824905ee016402d832302ee136c2b5802d01ce07dc2bb8ca51b2e00dc77b8041057614841cd804b02a209ac02f8ef901fa19c433b8675010239d429880750eae1a343b180ad09ee41c46c285a509da042429a8017017e401c1a981e70be212ac138405b805a366403f82bb1d3209ac290806d1dfd016626d802d08ca107c2fe861701ba28745bb805b002e23b201ec1d1006500de6cb807f1d2d00ce2b5802d00623e1c45585f70be601c4380402b89d209240158033003a0bdc002c5d11df603542af8ef701fa39d40028fea8067003c10380028057003c001820700060074016800f01ce00ac08586870a6236141a58d9700363a5a015c00305ee0bd420f8419077e00d46cb8e971dfa023c03f828f097e13045098064803b003c00182f7003a35c46ac802b1a7a0d346c286d10e123e1c6b1402b803a356400182e905ee0bd4070817702fe01fc68d401d85ee00746ad800f0ad6000c17482f50646355401b83c31f0e15dc01d8701039e17dc2988f7920e100760078003005600cc2b584db0bfe00ec01e8d1902fe0a3400e80a1083e34ec6b080f101de357201ec0030066003c2b585ff007600ac01e8177030601646b0403b80761084018405980fe34ec07980d91aba1134044403d806617fc015800f0006081c01a803d008634ec079834d021d010e02082e905ee023c147801b00fe12fc150835f032a1ec4509863301ed00f600780031ac2107c19780af1a7500ce0158003001e039c17482f705ea00cc02c80411aca00ec26e803d02ee060c6b7804300fe34fc290845721461c0438285f11ede1d8c1398d67089a0474244407f80820a3c83a404384d609e4059807f1a7d00f66b284dd01ce066c20e8d6f08ae1c0429882d50ac600bc22b870b0de200f41bf83eb0be210142198484807b2f5c22b8a4f133a1c2c10680430de2280c46882c306f100ce68e817f051a359401e8d3f09ba10d46128d6f00de03c46b3402b8006003c07382e905ee0bd408688bf0056021468e803302fe042c34687071f223592042c2f70006003c073805905aa1b4c385902b1ac9) (ReplayFast.packedGroup 6 0x1a6c329808b03122bd40958adb067a006c273847e80370834421808b014a027c0c482cd15ea09bc0c5401786e20f9c0018891007d004e1b88007079200fc002802507ce000c0048335224e003e44883fe801b2d8c1598ac0800f0dc401f8005004a0f9c06d80a7000e00241ff869304c5002e5b582b3158500261b8803f017e1bf2003c37107ce00fc06d80a703da43ec00280250c8a17c405f8ab1163a250458989a30a8e125c2198b1704c602ac2d084790906044c8b18adb163205d457a40058a2a000e1b181ac8003000400180070116004c1a14003800a319c14a838d0116004c02e80390006029c0114005881244c2000c00b0012001400081c51939002e0028cba801300241268045007200bc0458291049d00260098007850a0dc401f4005849a001c00982950009001e1268035036e06fc0038293007200bc0458199023601141c6829904aa28ac5148f6f06ce1ab40c38c2e800f00040228299005e068c516820d13d900161429130800700046318c65008a0e3c184837102590006015801d0006003c002800d000e0dbc6c286cb0d76002400084e904920bd4035800b1f76005c2e88ea71fd63c8403c8e80800f00240008f21003a012c002802b001a17e42fa80090002000c016800f003604fc0a181411e5a03542e880071d020514110830d09e2018433886650d7214c4027821f1b0a0d3c08f4007801a13a4124802b000a000c00e802d001e039c17b8feb002e412c00f86d10d1e042c2c5889911be0d241b49169000d007e27b82490056003c0019071060e089a00dc02b000a000c00e802d001e039c08286870d1214c43398d8500be0d34000801d019e035475480af1b590036006800900020084017824900560014007800305d20bd40bb806b1f760aec00d8ea71b0a03643668f270dda024410c837a801b0024000802109d20924015800500060074007800d015e36a406780db047a053c00f8feb028a222a00fc01f0f2900860048001049200ac002801d001e000c17b82f5002e002c00680af1b52033c094850f00a50036753834d021e09ac13b82bb05ad002e0bb806b00823eec15d80ad1d4e09ac0408082801300ac0028003003a00b4007842109c20b3a000c00f005615ac00280030bfe00ec0078005000600ac000876d0a6236141a7907107121dcc3478665049213a400485590016007401680e703ee00342e885171fd613ac010855f1b46032c4058f1b1cfa03bc08283b307360c2c0a180b907ad00867dd855f1d410036000876d0006003c002802b049213a400485590016007426d802d006615ac0fb8337073e0082000c003001e0014015824909d200242ac800b003a136c2ff802d006615ac07381f7064623bc2c9858f084216dc326851702ce3fac27580210002009c006851b0ab6151440581fd1e35009e26d83510a3a0a72006c02109b615ac0fb802713861b3c25d851f001a012c0fb802713861b44388866b0766427403483cd0b420f1c6638274804f0e24873402187360e74006c0271d39002e2ff84db0ad609e41a685211b0a028c366876d0d82163c07a85b7001a145c275829c801300ac002800f001209e429080a300610026001800f005600142ff856b0076000c007801d0056136c00285ff005a00cc2b580e706460024005817f051a1dd4077810f070e0d44013804b004204fc08286870d161a3c33285310dda1d8c3b99071070214d42c78651096a146c2d18275092a125c1db40279e3e3c640788f1c8043000c015800f0ba2092401085310b4e41c2010c01d00960e6c001802b000a17fc007810f0696174426d8249005a039c0fb875f0a6a14641a4830713861b44144866a80170bd417b8003001e0014015801d09b617fc0578035005a00cc07383231b4e2fb45f48d9f0042012c0bb80950396009c6d0851f005204140a1814100161d7c017853480170e6c2b580e703ee14c4331804d0eae002c83880770d4613bc188402989b615ac0fb86870d1614c4005876320e2361c29a830704d64002010c00505d20bdc010802909150086010848700530fac0114021822217940114009806a000c007801d005a0014015803305ee3a940048d890eea03bc7518e9f089a009c243848b0952453c0338020804f11342e8824905ee0bd417281b5011a05540a98349095600a42428339003e04a406240098006003c00e802d000a00ac0198ea50bfe09242b580e703ee0bdc15d826b006e1744004801f031e06540538ea1006a035445388f9047213f40138e6280133a74025839b0bfe13a40168ea101aa0024030805f0472040c7318feb002e04a444d4009857609ac02086710cea198c3b18069126e02b40048f6c806f136c2c980bb0eda14647b6872b1f5a02047c4844702e63a8a019c5ff09b6107c0c1809480370014007834b069a006c75340318ebe24da015c0330006001417b802b006236d40bf80371d5a09dc14a811a806f007417b802b1e7e012c0018005006236d40bf802d001e039c0fb82e9006e09ac067827f1e6e0e646da8f4900de432201bc02b05ee00cc0018005006236d40bf802f023500ce001800505ee00ac0188db5003a00b400780e703ee0ba479b839900663cfc0258037007a3d2403786670cfe0a0a01ec2251fb100de6da8ead00e60d3413b8a4e806709ac01582f700620bd40cf8f370732))) (q (ReplayFast.packedGroup 3 0x196c0ab85e30015001e008800706e20fa45bb401382ee00141b8802500220024001829b225a008a008c371007e02fc4a08007164200447de89a3039e07b4558838b081606ac06d80df04c610cc2328b190882022c05b8b1702be049c302401186e20f9c01f8003041a0a5c05283c9092202fc0028025163a1934558854707162504421809b0526004c0c88adb013a168c27c82750dea030c00885d30031004e0038b2106e20f9c01f8003041a0a5c04f80a51122268c4218005004a0e842cf80670b0a3fb4131400786e200fc05f8005004a0f9c00185f10c8a001c1e480c10026250400b89a300fa07543a7874d041a) (q (ReplayFast.packedGroup 2 0x342d0812704c6083444883ff052e05640528585002a20a2003c37104c6001c0088009000a0dc401283350ca200fc1f380030016004c092889109960ffc011861b111a0f242c281e8801700441b8803f07ce000c005800e802700441b881dc80170004003801106e2000c002809b0b6a004c23a846f0792) (ReplayFast.packedGroup 0 0x2000c002837107ce009401f80bf002219440048335000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21657 : (runProg 6 (evenMask 217) (s21657,get4 s21657 0) p21657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h87 h88 h90 h94 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4288 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R Z5247 u96 96),Z864,Z864⟩,⟨Z2122,Z6110,Z2122,Z2122⟩,⟨Z3196,(R (R Z7128 u98 98) u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z227 65),Z4720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1089 24),(R Z5398 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2384,(R Z6411 u98 98),Z2384,Z2384⟩,⟨Z3376,(R (R Z7360 u98 98) u118 118),Z3376,Z3376⟩⟩,⟨⟨Z460,Z4917,Z460,Z460⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5674 u38 38) u102 102),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u116 Z2682 116),Z6660,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3632,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z689,Z5082,Z689,Z689⟩,⟨(R Z1526 u26 26),Z5826,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2958 113),Z6900,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4342 u87 87) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,Z5299,Z941,Z941⟩,⟨Z2156,Z6166,Z2156,Z2156⟩,⟨(R u63 Z3239 63),(R Z7157 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z281,(R Z4773 u96 96),Z281,Z281⟩,⟨Z1155,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1155,Z1155⟩,⟨Z2454,Z6490,Z2454,Z2454⟩,⟨Z3458,(R (R Z7446 u98 98) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z513 15),Z4946,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1393,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1393,Z1393⟩,⟨(R u49 Z2707 49),(R Z6735 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R (R (R Z7739 u98 98) u99 99) u118 118),Z3689,Z3689⟩⟩,⟨⟨(R Z723 u94 94),Z5134,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3024 63),(R Z6993 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3959⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z984,(R (R Z5343 u38 38) u102 102),Z984,Z984⟩,⟨(R u108 Z2287 108),(R Z6208 u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3263 127),(R (R Z7239 u94 94) u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4804 u38 38) u87 87) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1198 24),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u113 Z2527 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,(R (R Z7588 u98 98) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z567,(R (R (R Z5003 u38 38) u96 96) u102 102),Z567,Z567⟩,⟨(R u90 Z1424 90),(R Z5750 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2808 63),(R (R Z6807 u68 68) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3737,(R Z7802 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z750 79),(R Z5173 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,(R (R Z5991 u68 68) u98 98),Z1911,Z1911⟩,⟨(R (R Z3097 u44 44) u52 52),Z7052,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩,Z4116⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4620 u38 38) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1070 u87 87),(R Z5365 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2345,Z6290,Z2345,Z2345⟩,⟨(R Z3316 u96 96),(R Z7292 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4858 u96 96),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R Z5605 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2549 49),(R Z6566 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z7614 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z630 15),Z5051,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1497 u94 94),(R (R Z5803 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z6844 u68 68) u98 98),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3811⟩,⟨⟨(R u15 Z768 15),Z5205,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2028 u99 99) u104 104),Z6038,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u127 Z3152 127),(R Z7096 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4212 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4300,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2133 u106 106),(R Z6126 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3201,(R Z7133 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z239 65),Z4748,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,Z5404,Z1094,Z1094⟩,⟨(R Z2398 u102 102),(R Z6443 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3413,(R Z7382 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z483 u26 26),Z4924,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1343,(R (R Z5679 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6670,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3639,(R (R Z7704 u94 94) u99 99),Z3639,Z3639⟩⟩,⟨⟨Z695,Z5087,Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5834,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2976,(R Z6936 u98 98),Z2976,Z2976⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4358 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u87 87),(R Z5315 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2203,Z6184,Z2203,Z2203⟩,⟨(R u127 Z3249 127),(R Z7172 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z290,(R Z4784 u87 87),Z290,Z290⟩,⟨(R u24 Z1186 24),(R (R (R Z5445 u38 38) u87 87) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2492 108),(R (R Z6495 u94 94) u98 98),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3465,(R (R Z7472 u104 104) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z525 15),Z4951,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1401,(R Z5730 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2743 113),(R Z6742 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3696,(R Z7747 u98 98),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z733 15),(R Z5145 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5915 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z6999 u98 98) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3992 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4542 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1011 116),Z5350,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨(R u63 Z3267 63),(R (R Z7246 u94 94) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z353,(R Z4812 u87 87),Z353,Z353⟩,⟨(R u24 Z1202 24),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u113 Z2531 113),(R Z6538 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,(R Z7593 u98 98),Z3553,Z3553⟩⟩,⟨⟨(R Z589 u44 44),(R Z5010 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1445 u96 96),(R (R Z5790 u38 38) u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u63 Z2823 63),(R Z6817 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3756,(R Z7817 u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z754 79),Z5183,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R Z5999 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7061 u104 104),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩,Z4128⟩⟩,⟨⟨⟨Z194,Z4648,Z194,Z194⟩,⟨(R Z1075 u87 87),(R Z5369 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2351,(R Z6310 u98 98),Z2351,Z2351⟩,⟨Z3324,(R Z7332 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4873 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1316 90),(R (R Z5622 u38 38) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6579 u99 99),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3596,(R Z7628 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5064 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5807 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2920 49),(R (R Z6868 u68 68) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3817⟩,⟨⟨(R u79 Z789 79),(R Z5210 u87 87),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2050,(R Z6061 u98 98),Z2050,Z2050⟩,⟨(R u127 Z3163 127),Z7101,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z907 90),(R Z5266 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2142,(R Z6136 u99 99),Z2142,Z2142⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7139 u99 99),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z268,Z4756,Z268,Z268⟩,⟨(R (R Z1123 u88 88) u94 94),Z5412,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6456 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7421 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u90 Z488 90),Z4935,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1366,Z5704,Z1366,Z1366⟩,⟨(R u116 Z2691 116),(R Z6710 u118 118),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3649,(R Z7719 u94 94),Z3649,Z3649⟩⟩,⟨⟨Z708,(R Z5098 u87 87),Z708,Z708⟩,⟨(R u24 Z1617 24),(R Z5848 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2989 u26 26),(R Z6964 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4440,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z971 24),(R Z5321 u87 87),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2241 u99 99),(R Z6194 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3253 127),(R Z7200 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4790 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 Z1190 24),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u49 Z2509 49),(R (R Z6507 u94 94) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3491,(R (R Z7578 u94 94) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z543 79),(R Z4962 u87 87),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,(R Z5738 u96 96),Z1411,Z1411⟩,⟨Z2768,(R (R Z6753 u68 68) u94 94),Z2768,Z2768⟩,⟨Z3713,(R Z7755 u98 98),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5159 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z5959 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3061 127),Z7023,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z5355,Z1038,Z1038⟩,⟨Z2329,Z6232,Z2329,Z2329⟩,⟨(R u63 Z3271 63),(R Z7256 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z366,(R (R Z4840 u38 38) u102 102),Z366,Z366⟩,⟨(R Z1257 u26 26),(R Z5499 u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2535 113),(R Z6546 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3560,(R Z7599 u99 99),Z3560,Z3560⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5025 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1454,(R (R Z5795 u38 38) u102 102),Z1454,Z1454⟩,⟨(R u127 Z2840 127),(R Z6823 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩,⟨⟨(R u15 Z760 15),Z5189,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1980,(R Z6015 u68 68),Z1980,Z1980⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7069,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4672 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1080 24),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨Z3351,Z7337,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z434 65),Z4890,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1323 90),Z5639,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2610 49),(R Z6600 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3604,(R (R Z7641 u94 94) u118 118),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z658 79),Z5072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R (R Z5812 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2932 49),(R (R Z6883 u68 68) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5215 u87 87) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6079,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3177,(R Z7107 u94 94),Z3177,Z3177⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4322 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R (R Z5282 u38 38) u102 102),Z922,Z922⟩,⟨Z2146,Z6147,Z2146,Z2146⟩,⟨(R (R Z3229 u94 94) u118 118),Z7146,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z272 u38 38),Z4766,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1130 24),Z5416,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6472,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R Z7440 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u90 Z499 90),(R Z4941 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1388,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1388,Z1388⟩,⟨Z2700,(R (R Z6721 u68 68) u98 98),Z2700,Z2700⟩,⟨Z3668,(R (R Z7733 u98 98) u99 99),Z3668,Z3668⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5118 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5856,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u90 Z3004 90),(R Z6988 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z976 24),(R Z5325 u87 87),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6200 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3257 127),Z7230,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4797,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),(R (R Z5461 u87 87) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u49 Z2518 49),(R (R Z6525 u94 94) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,(R Z7582 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z555 79),Z4989,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1415 u26 26),(R Z5744 u96 96),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2777 u38 38),(R Z6775 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3722,(R Z7783 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5163 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5966 u68 68),Z1871,Z1871⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7043 u98 98),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩,(R (R Z4086 u38 38) u102 102)⟩⟩,⟨⟨⟨Z155,(R (R Z4606 u38 38) u102 102),Z155,Z155⟩,⟨Z1057,Z5359,Z1057,Z1057⟩,⟨Z2339,(R Z6250 u94 94),Z2339,Z2339⟩,⟨(R u127 Z3292 127),(R (R Z7276 u104 104) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4850 u38 38) u96 96) u102 102),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1264 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2541,(R Z6555 u98 98),Z2541,Z2541⟩,⟨Z3578,(R Z7605 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z618,Z5032,Z618,Z618⟩,⟨Z1473,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1473,Z1473⟩,⟨Z2859,(R (R (R Z6837 u68 68) u94 94) u118 118),Z2859,Z2859⟩,Z3771⟩,⟨⟨(R u15 Z764 15),(R Z5197 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2003,(R Z6027 u68 68),Z2003,Z2003⟩,⟨(R u63 Z3127 63),(R Z7075 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4196 u87 87)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4696,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R Z5389 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2367,(R Z6405 u94 94),Z2367,Z2367⟩,⟨Z3357,(R (R Z7351 u94 94) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z450 65),Z4902,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1330 90),(R Z5659 u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2633 113),(R Z6650 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R (R Z7689 u94 94) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z676,(R Z5077 u96 96),Z676,Z676⟩,⟨(R Z1521 u26 26),(R Z5817 u106 106),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2947 113),(R Z6891 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5236 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2107,Z6098,Z2107,Z2107⟩,⟨Z3190,(R Z7122 u94 94),Z3190,Z3190⟩,(R Z4272 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4297,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),(R (R Z5249 u38 38) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2125,Z6122,Z2125,Z2125⟩,⟨Z3197,(R Z7129 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z232 65),(R Z4736 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R Z5400 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2390,(R Z6412 u98 98),Z2390,Z2390⟩,⟨Z3378,(R Z7361 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z472,Z4920,Z472,Z472⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5676 u38 38) u102 102),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6666 u118 118),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3633,(R (R Z7696 u94 94) u98 98),Z3633,Z3633⟩⟩,⟨⟨Z690,Z5084,Z690,Z690⟩,⟨Z1553,Z5827,Z1553,Z1553⟩,⟨Z2961,(R Z6906 u94 94),Z2961,Z2961⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4344 u87 87) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,Z5303,Z951,Z951⟩,⟨(R Z2157 u44 44),Z6170,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3242 63),Z7159,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z284,(R (R Z4775 u38 38) u102 102),Z284,Z284⟩,⟨(R u24 Z1183 24),(R (R Z5436 u87 87) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2475 u44 44),Z6492,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3460,(R Z7447 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z517 15),Z4947,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1394,(R Z5726 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2719 49),(R Z6736 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,(R (R Z7740 u98 98) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5869,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3025 63),(R (R Z6994 u98 98) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z987 24),(R Z5345 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6210,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3264,(R Z7240 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z335 79),(R Z4809 u87 87),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u113 Z2528 113),(R (R Z6535 u98 98) u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3522,(R Z7589 u98 98),Z3522,Z3522⟩⟩,⟨⟨Z576,(R Z5004 u96 96),Z576,Z576⟩,⟨Z1428,(R Z5751 u96 96),Z1428,Z1428⟩,⟨(R u63 Z2811 63),(R (R Z6808 u68 68) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,Z7804,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z751 79),(R Z5174 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,(R (R Z5992 u68 68) u98 98),Z1912,Z1912⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7055,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,Z4120⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4628,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1071 u87 87),(R (R Z5366 u96 96) u106 106),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3317,(R Z7297 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z406,(R (R Z4868 u38 38) u102 102),Z406,Z406⟩,⟨Z1273,(R Z5606 u96 96),Z1273,Z1273⟩,⟨(R u49 Z2550 49),(R Z6567 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3591,(R Z7617 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z634 15),Z5057,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5804 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2912,(R (R (R Z6846 u68 68) u98 98) u118 118),Z2912,Z2912⟩,Z3813⟩,⟨⟨(R u79 Z785 79),Z5206,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2038,Z6049,Z2038,Z2038⟩,⟨(R u127 Z3153 127),(R Z7097 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4220 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4302,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z5260 u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2134 u106 106),(R Z6127 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3209,(R (R Z7135 u98 98) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z247,Z4751,Z247,Z247⟩,⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6450 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3415,Z7387,Z3415,Z3415⟩⟩,⟨⟨(R Z484 u26 26),(R Z4926 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,(R Z5692 u106 106),Z1355,Z1355⟩,⟨(R u116 Z2688 116),(R Z6696 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3641,(R (R Z7710 u94 94) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z702,(R Z5090 u87 87),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2977,(R Z6960 u94 94),Z2977,Z2977⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4360 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,(R (R Z5316 u87 87) u96 96),Z967,Z967⟩,⟨(R Z2212 u44 44),Z6186,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),Z7176,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z294,Z4786,Z294,Z294⟩,⟨(R u24 Z1187 24),(R (R Z5447 u87 87) u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2493 108),(R (R Z6496 u94 94) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3467,(R Z7473 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z530 15),(R Z4954 u87 87),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1402,(R (R Z5734 u96 96) u106 106),Z1402,Z1402⟩,⟨(R u113 Z2744 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,(R (R Z7750 u98 98) u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z734 15),(R Z5147 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1736 u36 36),(R Z5954 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z3049 127),(R Z7000 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4544 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1017 u68 68) u88 88),Z5351,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2319,(R Z6226 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3268 63),(R Z7251 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z354,(R Z4827 u96 96),Z354,Z354⟩,⟨(R u24 Z1205 24),(R (R (R Z5480 u38 38) u87 87) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u113 Z2532 113),(R Z6539 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3555,(R (R Z7595 u98 98) u118 118),Z3555,Z3555⟩⟩,⟨⟨(R Z590 u44 44),(R Z5011 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5792 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R (R Z6818 u68 68) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7822 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z755 79),Z5186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R Z6000 u68 68),Z1923,Z1923⟩,⟨(R u108 Z3113 108),Z7062,(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R (R Z4156 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4658 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,(R Z5370 u96 96),Z1076,Z1076⟩,⟨Z2352,(R Z6311 u98 98),Z2352,Z2352⟩,⟨Z3325,(R Z7333 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4874 u38 38) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1317 90),(R (R Z5623 u38 38) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2594,(R Z6580 u99 99),Z2594,Z2594⟩,⟨Z3598,Z7629,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z648 79),(R Z5066 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R (R Z5808 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u49 Z2921 49),(R Z6870 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩,⟨⟨(R u79 Z791 79),(R (R Z5211 u87 87) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6062 u98 98),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3164 127),Z7103,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4254 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z908 90),(R Z5267 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2143,(R Z6142 u104 104),Z2143,Z2143⟩,⟨(R Z3226 u94 94),(R (R Z7143 u99 99) u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4757 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5413,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6460 u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,Z7422,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z491 90),(R Z4937 u87 87),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1369,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6711 u118 118),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3651,(R Z7722 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z710,(R Z5099 u87 87),Z710,Z710⟩,⟨(R u24 Z1620 24),Z5853,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2990 u26 26),(R Z6969 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,(R Z5322 u87 87),Z972,Z972⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6195 u98 98),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3254 127),Z7226,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4792 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1191 24),(R (R Z5456 u87 87) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u49 Z2510 49),(R Z6510 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3493,(R (R Z7579 u94 94) u99 99),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z544 79),(R Z4963 u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,(R Z5739 u96 96),Z1412,Z1412⟩,⟨(R Z2774 u38 38),(R Z6760 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3716,(R Z7758 u98 98),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5160 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z5962 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3062 127),Z7026,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4598 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1045,(R Z5356 u106 106),Z1045,Z1045⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,⟨(R u63 Z3273 63),(R (R Z7263 u99 99) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4842 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1259 u26 26),(R Z5503 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2537 113),(R Z6547 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3561,(R Z7601 u99 99),Z3561,Z3561⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5026 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1465,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1465,Z1465⟩,⟨(R u127 Z2846 127),(R (R Z6827 u68 68) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7842 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z761 15),(R Z5193 u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1983,(R Z6016 u68 68),Z1983,Z1983⟩,⟨Z3124,(R Z7071 u94 94),Z3124,Z3124⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4676,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1081,(R (R Z5386 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2360,(R Z6342 u118 118),Z2360,Z2360⟩,⟨Z3352,(R Z7341 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z440 65),Z4894,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z5643,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6616,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3613,(R Z7642 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z659 79),(R Z5073 u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,(R (R Z5813 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2940 113),Z6886,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5219 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,Z6087,Z2083,Z2083⟩,⟨Z3182,(R (R Z7118 u94 94) u98 98),Z3182,Z3182⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4326 u87 87) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R (R Z5283 u38 38) u102 102),Z934,Z934⟩,⟨Z2153,Z6155,Z2153,Z2153⟩,⟨(R u63 Z3233 63),(R Z7152 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z273 u38 38),Z4767,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1133 24),Z5417,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6478,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,(R (R Z7442 u94 94) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4943 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1389,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2701 49),(R (R Z6729 u68 68) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3670,(R (R (R Z7734 u98 98) u99 99) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z720 u94 94),Z5123,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5858,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u90 Z3009 90),(R (R Z6990 u94 94) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z978,(R Z5326 u87 87),Z978,Z978⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6202,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3259 127),Z7232,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4798,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1195 24),(R (R Z5462 u87 87) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2524 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,(R Z7584 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z556 79),(R Z4991 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1420 u26 26),(R Z5747 u96 96),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2778 u38 38),(R (R Z6783 u68 68) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3724,(R Z7786 u99 99),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5164 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R Z5982 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z3094 u44 44),Z7047,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4088 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,(R (R Z4608 u38 38) u102 102),Z158,Z158⟩,⟨Z1058,Z5360,Z1058,Z1058⟩,⟨Z2342,(R Z6254 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3293 127),Z7279,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4855 u96 96),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2546 49),(R Z6556 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R Z7610 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z619 15),(R Z5038 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),(R (R (R Z5800 u38 38) u102 102) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2862,(R (R Z6838 u68 68) u94 94),Z2862,Z2862⟩,Z3773⟩,⟨⟨(R u15 Z765 15),(R (R Z5199 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6030,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u63 Z3128 63),Z7076,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4700,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,(R Z5390 u106 106),Z1086,Z1086⟩,⟨(R Z2369 u38 38),(R Z6406 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3359,(R (R Z7353 u98 98) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z452 65),(R Z4906 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1334 90),(R Z5660 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2635 113),(R Z6652 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R (R (R Z7690 u94 94) u98 98) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z682,(R (R Z5079 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1522 u26 26),(R Z5819 u106 106),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2952 113),Z6893,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5238 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2108,Z6102,Z2108,Z2108⟩,⟨Z3192,(R Z7124 u94 94),Z3192,Z3192⟩,(R (R Z4278 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4298,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z886 u26 26),Z5255,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z2130 u106 106),Z6124,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3198,(R (R Z7130 u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z237 65),(R Z4740 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),(R Z5401 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6424 u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3380,(R (R Z7363 u99 99) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z480 u26 26),Z4921,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R u90 Z1340 90) u94 94),(R (R Z5677 u38 38) u102 102),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6667 u118 118),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3635,(R (R Z7701 u94 94) u99 99),Z3635,Z3635⟩⟩,⟨⟨Z693,Z5085,Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5828,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2965,(R Z6915 u118 118),Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4348 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5311,Z952,Z952⟩,⟨(R Z2159 u44 44),Z6174,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3247 63),Z7162,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z285,Z4781,Z285,Z285⟩,⟨(R u24 Z1184 24),(R Z5440 u87 87),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2477 u44 44),(R (R Z6493 u94 94) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3462,(R Z7449 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z518 15),Z4949,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1399,(R Z5728 u96 96),Z1399,Z1399⟩,⟨(R u113 Z2738 113),(R (R Z6737 u68 68) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R Z7744 u98 98),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5141 u96 96) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5870,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z3036 63),(R Z6995 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3986⟩⟩,⟨⟨⟨Z88,(R (R (R Z4519 u38 38) u96 96) u102 102),Z88,Z88⟩,⟨(R u116 Z1000 116),Z5348,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6212,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3265 63),(R (R Z7241 u94 94) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4810 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1200 24),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u113 Z2529 113),(R (R Z6536 u98 98) u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R (R Z7590 u98 98) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z579,(R Z5008 u96 96),Z579,Z579⟩,⟨(R u90 Z1434 90),(R Z5752 u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u63 Z2814 63),(R Z6812 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,Z7807,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z752 79),(R Z5177 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R (R Z5995 u68 68) u99 99),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z3106 116),Z7056,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4124⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4632,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1072 u87 87),(R Z5367 u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2348,Z6302,Z2348,Z2348⟩,⟨Z3318,(R Z7322 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R Z5607 u96 96),Z1277,Z1277⟩,⟨(R u49 Z2551 49),(R Z6568 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3593,(R Z7621 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z645 79),(R Z5058 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R (R Z5805 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2914 49),(R (R Z6847 u68 68) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3814⟩,⟨⟨(R u79 Z786 79),Z5207,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2039,Z6054,Z2039,Z2039⟩,⟨(R u127 Z3154 127),(R Z7098 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4304,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z901 90),(R (R Z5261 u96 96) u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2135,(R Z6130 u98 98),Z2135,Z2135⟩,⟨Z3215,(R Z7136 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z249,Z4752,Z249,Z249⟩,⟨Z1096,Z5406,Z1096,Z1096⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6454 u98 98),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3417,(R Z7412 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4928 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,Z5693,Z1356,Z1356⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6698,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3642,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z704,(R (R Z5091 u87 87) u96 96),Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2979,(R Z6961 u98 98),Z2979,Z2979⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4366 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5318 u38 38) u87 87) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 Z2218 108),Z6188,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3251 127),Z7184,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4787,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1188 24),(R Z5451 u87 87),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2499 108),(R Z6502 u94 94),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3488,(R Z7488 u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4955 u87 87) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R (R Z5735 u96 96) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2745 113),(R Z6747 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5157 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),(R Z5955 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z3056 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4015 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4548 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R Z5352 u96 96),Z1023,Z1023⟩,⟨Z2326,(R Z6228 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3269 63),(R Z7253 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z364,Z4835,Z364,Z364⟩,⟨Z1235,(R (R Z5491 u87 87) u106 106),Z1235,Z1235⟩,⟨(R u113 Z2533 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3557,(R Z7596 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5021 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,(R (R Z5793 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u127 Z2834 127),(R (R Z6819 u68 68) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R Z7829 u104 104),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z757 79),Z5187,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R Z6006 u68 68),Z1977,Z1977⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7066 u118 118),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4660 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R Z5371 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2354,Z6326,Z2354,Z2354⟩,⟨Z3326,(R Z7334 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4875 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1318 90),(R Z5634 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2606 49),(R Z6587 u99 99),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3601,(R Z7632 u118 118),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z656 79),Z5069,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R (R Z5810 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2927 49),(R Z6873 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3842⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5213 u38 38) u87 87) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6063 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3165 127),(R Z7105 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4256 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R (R Z5277 u38 38) u102 102),Z913,Z913⟩,⟨Z2144,(R Z6144 u104 104),Z2144,Z2144⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7144 u99 99),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4759 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5414,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6466 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7423 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z496,Z4939,Z496,Z496⟩,⟨Z1375,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z1375,Z1375⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6713 u68 68),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3661,(R Z7729 u94 94),Z3661,Z3661⟩⟩,⟨⟨Z712,(R Z5101 u87 87),Z712,Z712⟩,⟨Z1629,Z5854,Z1629,Z1629⟩,⟨(R Z2991 u26 26),Z6970,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5323 u87 87),Z973,Z973⟩,⟨(R u108 Z2274 108),(R Z6196 u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3255 127),(R Z7227 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4795,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u24 Z1192 24),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u49 Z2514 49),(R Z6518 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,(R Z7580 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z550 79),(R Z4980 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R Z5740 u96 96),Z1413,Z1413⟩,⟨Z2775,(R (R Z6762 u68 68) u118 118),Z2775,Z2775⟩,⟨Z3718,(R Z7765 u98 98),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5161 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R Z5963 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3063 127),(R Z7036 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4058⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4600 u38 38) u102 102),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1046,Z5357,Z1046,Z1046⟩,⟨Z2331,Z6242,Z2331,Z2331⟩,⟨(R u63 Z3274 63),(R Z7270 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4847,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1260 u26 26),(R Z5506 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2538 113),(R Z6548 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R (R Z7603 u99 99) u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z5027 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1470,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1470,Z1470⟩,⟨(R u127 Z2849 127),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,(R Z7851 u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z762 15),Z5195,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1984,(R (R Z6023 u68 68) u118 118),Z1984,Z1984⟩,⟨(R u63 Z3125 63),(R Z7072 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4684,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,(R (R Z5387 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2361,Z6346,Z2361,Z2361⟩,⟨Z3353,(R (R Z7343 u94 94) u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z441 65),Z4898,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1328 90),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6632 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3614,Z7677,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z660 79),Z5075,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R (R Z5814 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2943 113),Z6888,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5220 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,Z6088,Z2084,Z2084⟩,⟨Z3184,(R Z7120 u94 94),Z3184,Z3184⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4328 u87 87) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5284 u38 38) u102 102),Z935,Z935⟩,⟨Z2154,Z6156,Z2154,Z2154⟩,⟨(R u63 Z3235 63),(R Z7154 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z275,Z4768,Z275,Z275⟩,⟨Z1141,(R Z5431 u87 87),Z1141,Z1141⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,(R (R Z7444 u98 98) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R Z507 u106 106),Z4944,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1390,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1390,Z1390⟩,⟨(R u49 Z2705 49),(R Z6730 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3686,(R (R Z7735 u98 98) u99 99),Z3686,Z3686⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5129 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5863,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3012 u106 106),(R Z6991 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z981 24),Z5340,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6204,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3260 127),(R Z7236 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4800 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1196 24),(R (R Z5463 u87 87) u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u113 Z2525 113),(R (R Z6527 u94 94) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3501,(R (R Z7586 u94 94) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4993 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1422 90),(R Z5748 u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2779 u38 38),(R (R Z6791 u68 68) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3733,(R Z7793 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z748 79),Z5166,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R Z5984 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3095 u44 44) u52 52),Z7049,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,Z4092⟩⟩,⟨⟨⟨Z162,(R (R Z4612 u38 38) u102 102),Z162,Z162⟩,⟨Z1059,Z5362,Z1059,Z1059⟩,⟨Z2343,(R Z6255 u98 98),Z2343,Z2343⟩,⟨(R u127 Z3296 127),Z7282,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4856 u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z5600 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2547 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3585,Z7611,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z621 15),Z5042,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u94 94),(R (R (R Z5801 u38 38) u102 102) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2873,(R (R Z6840 u68 68) u98 98),Z2873,Z2873⟩,Z3774⟩,⟨⟨(R u15 Z766 15),(R Z5201 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6034,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u63 Z3140 63),(R Z7080 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4708,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1087 24),Z5393,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2377,(R Z6407 u94 94),Z2377,Z2377⟩,⟨Z3372,(R (R Z7355 u98 98) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z455,Z4909,Z455,Z455⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5662 u96 96),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6658,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3619,(R (R Z7691 u94 94) u98 98),Z3619,Z3619⟩⟩,⟨⟨Z683,Z5080,Z683,Z683⟩,⟨(R Z1523 u26 26),Z5823,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2953 113),Z6895,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5245,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,Z6104,Z2109,Z2109⟩,⟨Z3194,(R (R Z7126 u94 94) u118 118),Z3194,Z3194⟩,(R (R Z4280 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4299,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,Z5257,Z887,Z887⟩,⟨(R Z2131 u106 106),(R Z6125 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3200,(R Z7131 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z238 65),Z4747,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1092 24),(R Z5402 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6441 u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3412,(R (R Z7368 u99 99) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z482 u26 26),(R Z4922 u87 87),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1341,(R (R Z5678 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u116 Z2686 116),Z6669,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3637,(R (R (R Z7703 u94 94) u99 99) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z694,Z5086,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5833,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2968,(R Z6922 u98 98),Z2968,Z2968⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4354 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u87 87),(R Z5314 u87 87),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u127 Z3248 127),Z7169,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z287,Z4783,Z287,Z287⟩,⟨(R u24 Z1185 24),(R (R Z5443 u87 87) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R Z2479 u44 44),(R (R Z6494 u94 94) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3463,(R (R Z7451 u98 98) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z519 15),Z4950,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,(R Z5729 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2739 113),(R (R Z6738 u68 68) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3694,(R (R Z7746 u98 98) u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z731 15),(R Z5144 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5879,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R Z6997 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1005 116),Z5349,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2295,Z6218,Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7244 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4811 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1201 24),(R (R (R Z5478 u38 38) u87 87) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u113 Z2530 113),(R Z6537 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,(R Z7591 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R Z588 u44 44),(R Z5009 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1435 90),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 Z2815 63),(R (R Z6816 u68 68) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3746,Z7814,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z753 79),Z5178,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),(R (R Z5996 u68 68) u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u108 Z3109 108),(R Z7058 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4126⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4636,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1074,(R Z5368 u96 96),Z1074,Z1074⟩,⟨Z2349,(R Z6306 u94 94),Z2349,Z2349⟩,⟨Z3321,Z7331,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4872 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5621 u38 38) u102 102),Z1287,Z1287⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6572 u99 99),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3595,Z7622,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z646 79),(R Z5062 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5806 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2917 49),(R Z6862 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3816⟩,⟨⟨(R u79 Z788 79),(R Z5209 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2040,(R Z6058 u94 94),Z2040,Z2040⟩,⟨(R u127 Z3162 127),Z7099,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z904 90),(R Z5265 u96 96),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2141,(R Z6131 u98 98),Z2141,Z2141⟩,⟨(R Z3224 u118 118),(R (R Z7138 u99 99) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z261,(R Z4753 u87 87),Z261,Z261⟩,⟨Z1108,Z5410,Z1108,Z1108⟩,⟨Z2401,(R Z6455 u98 98),Z2401,Z2401⟩,⟨Z3418,(R Z7413 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z486,Z4933,Z486,Z486⟩,⟨Z1364,Z5703,Z1364,Z1364⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6700,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3647,(R (R Z7717 u94 94) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z706,(R (R (R Z5093 u38 38) u87 87) u102 102),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2987 u26 26),(R Z6962 u99 99),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4436 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,(R (R Z5320 u87 87) u106 106),Z970,Z970⟩,⟨(R u108 Z2219 108),(R Z6190 u94 94),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3252 127),(R Z7191 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4788 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 Z1189 24),(R Z5453 u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2504 u104 104),(R Z6504 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3489,Z7577,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4957 u38 38) u87 87) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,(R (R Z5737 u96 96) u106 106),Z1404,Z1404⟩,⟨(R Z2750 u118 118),(R Z6752 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3710,(R (R Z7753 u98 98) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z5958 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z3057 127),(R Z7021 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4592 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R (R Z5354 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2327,Z6230,Z2327,Z2327⟩,⟨(R u63 Z3270 63),(R (R Z7255 u98 98) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4838 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1256 u26 26),(R Z5495 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3559,(R Z7597 u99 99),Z3559,Z3559⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5023 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1453,(R (R Z5794 u38 38) u102 102),Z1453,Z1453⟩,⟨(R u127 Z2837 127),(R Z6821 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R Z7832 u104 104) u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z759 15),Z5188,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1978,(R Z6007 u68 68),Z1978,Z1978⟩,⟨(R u116 Z3115 116),Z7067,(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4664 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R Z5372 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2355,Z6334,Z2355,Z2355⟩,⟨Z3327,Z7335,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z426 1),(R Z4886 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1322 90),Z5638,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2608 49),(R Z6588 u99 99),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3602,(R (R Z7633 u94 94) u98 98),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z657 79),Z5070,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5811 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2930 49),(R Z6880 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3845⟩,⟨⟨Z811,(R Z5214 u87 87),Z811,Z811⟩,⟨(R (R Z2053 u36 36) u38 38),Z6078,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4320 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5281 u38 38) u102 102),Z917,Z917⟩,⟨Z2145,Z6146,Z2145,Z2145⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7145 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z271 u38 38),Z4765,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5415,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6470,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R (R Z7434 u94 94) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z497 90),Z4940,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1382,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1382,Z1382⟩,⟨(R u116 Z2695 116),(R Z6718 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3663,(R (R Z7732 u94 94) u118 118),Z3663,Z3663⟩⟩,⟨⟨Z715,(R Z5116 u96 96),Z715,Z715⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R u90 Z2998 90),(R (R Z6982 u94 94) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4480 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z975 24),(R Z5324 u87 87),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 Z2275 108),(R Z6198 u99 99),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3256 127),(R Z7228 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z300,Z4796,Z300,Z300⟩,⟨(R u24 Z1193 24),(R (R Z5460 u87 87) u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u49 Z2515 49),(R Z6520 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,(R (R Z7581 u94 94) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4982 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5743 u96 96),Z1414,Z1414⟩,⟨(R Z2776 u38 38),(R Z6767 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3719,(R (R Z7768 u98 98) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5162 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R Z5964 u68 68),Z1791,Z1791⟩,⟨Z3071,Z7041,Z3071,Z3071⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨Z146,(R (R Z4604 u38 38) u102 102),Z146,Z146⟩,⟨Z1048,Z5358,Z1048,Z1048⟩,⟨Z2338,Z6246,Z2338,Z2338⟩,⟨(R u127 Z3291 127),(R Z7274 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4848,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1262 90),(R Z5507 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2540 113),(R Z6554 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,(R Z7604 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R Z612 u68 68),Z5030,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1471,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1471,Z1471⟩,⟨(R Z2855 u87 87),(R (R Z6835 u68 68) u94 94),(R Z2855 u87 87),(R Z2855 u87 87)⟩,Z3765⟩,⟨⟨(R u15 Z763 15),Z5196,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,(R Z6026 u68 68),Z2001,Z2001⟩,⟨(R u63 Z3126 63),Z7074,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4692,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1084,(R (R Z5388 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2364,Z6402,Z2364,Z2364⟩,⟨Z3355,(R Z7349 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1329 90),(R (R Z5656 u96 96) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6640 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3615,Z3615⟩⟩,⟨⟨Z671,Z5076,Z671,Z671⟩,⟨Z1520,(R (R Z5815 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2946 113),(R Z6890 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5221 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z6094 u118 118),Z2104,Z2104⟩,⟨Z3188,(R (R Z7121 u94 94) u104 104),Z3188,Z3188⟩,(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4336 u38 38) u87 87) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5295 u106 106),Z940,Z940⟩,⟨Z2155,(R Z6162 u118 118),Z2155,Z2155⟩,⟨(R u63 Z3237 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z276,(R Z4769 u87 87),Z276,Z276⟩,⟨Z1142,(R (R Z5432 u87 87) u96 96),Z1142,Z1142⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6487 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z7445 u98 98),Z3456,Z3456⟩⟩,⟨⟨Z512,(R Z4945 u106 106),Z512,Z512⟩,⟨Z1392,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2706 49),(R Z6733 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,(R (R Z7737 u98 98) u99 99),Z3688,Z3688⟩⟩,⟨⟨(R Z722 u94 94),(R Z5131 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5864,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3018,(R (R Z6992 u98 98) u99 99),Z3018,Z3018⟩,(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z982 24),(R Z5341 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6206 u104 104),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3261 127),(R (R Z7238 u94 94) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4802 u87 87) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1197 24),(R (R (R (R Z5474 u38 38) u87 87) u102 102) u106 106),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u113 Z2526 113),(R Z6530 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,(R Z7587 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z565,Z5001,Z565,Z565⟩,⟨(R u90 Z1423 90),(R Z5749 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2806,(R Z6792 u68 68),Z2806,Z2806⟩,⟨Z3735,(R (R Z7796 u99 99) u118 118),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z749 79),Z5168,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),(R (R Z5990 u68 68) u98 98),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7051 u118 118),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,Z4106⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4616 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1069,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1069,Z1069⟩,⟨Z2344,(R Z6286 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3298 127),Z7289,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4857 u96 96),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z5601 u96 96) u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2548 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3586,(R Z7612 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z622 15),Z5047,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),(R (R Z5802 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u24 Z2875 24),(R (R Z6842 u68 68) u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3810⟩,⟨⟨(R u15 Z767 15),Z5204,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),Z6036,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),Z7081,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4714,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1088 24),(R Z5397 u106 106),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2378,(R Z6410 u98 98),Z2378,Z2378⟩,⟨Z3375,(R Z7356 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4910 u96 96),Z459,Z459⟩,⟨(R (R u90 Z1336 90) u94 94),(R (R (R Z5673 u38 38) u102 102) u106 106),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6659,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3620,(R (R Z7693 u94 94) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z688,(R Z5081 u106 106),Z688,Z688⟩,⟨(R Z1525 u26 26),Z5824,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2955 113),(R Z6899 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5246,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z6106,Z2121,Z2121⟩,⟨Z3195,(R Z7127 u94 94),Z3195,Z3195⟩,(R Z4286 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21657 ok21657)
