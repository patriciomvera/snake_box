import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s28201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 8707709980683172020280) (lf 57349)) (node (lf 30239724199943) (lf 100059182333976) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512069) (lf 123158724673580) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 1062968266563772504) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 89620667170844) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031319406406267060242) (lf 123159664312344) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 101553901283135817486237712) (lf 123157785083962) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389615675) (lf 9003074032256896827400) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7896125283639350624284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698504347) (lf 1135017065582624840) (lf 14698504347) (lf 14698504347)) (node (lf 17248952545) (lf 6789167521225479897124) (lf 17248952545) (lf 17248952545))) (node (node (lf 12684861589) (lf 138553498820732) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810925) (lf 981894675969933352) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 972852292678778888) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002839861568947552294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3506559) (lf 107764756643900) (lf 1335435)) (node (lf 31338833158153) (lf 112155286667288) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455051) (lf 1080983764853276716) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255332403) (lf 738665111048454152) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758505099) (lf 102265520603176) (lf 13758505099) (lf 13758505099)) (node (lf 64325524299827) (lf 123155771621404) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973368853) (lf 1135009369001230394) (lf 5973368853) (lf 5973368853)) (node (lf 14020102025499227619436) (lf 6789167512429386874900) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 113262784528448) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 1080987066341130268) (lf 31339638497305) (lf 31339638497305)) (node (lf 138553499271324) (lf 9298239989218691383372) (lf 138553499271324) (lf 138553499271324)) (node (lf 3440913) (lf 7305739405685070168100) (lf 3440913) (lf 3440913))) (node (node (lf 1319067) (lf 9297861653864642740240) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 123159932780584) (lf 516151) (lf 516151)) (node (lf 131956832239816) (lf 105014366961700) (lf 131956832239816) (lf 131956832239816)) (node (lf 3244363) (lf 1062940778772955174) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 89620666875928) (lf 1062958376864809030) (lf 13221666949)) (node (lf 1053937981793255562) (lf 927841584031383576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906480331) (lf 9297996781644673400884) (lf 15906480331) (lf 15906480331)) (node (lf 8121131109) (lf 6936777487219280986120) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301985295) (lf 119857706909740) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 85769960390684) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 113257751363648) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 7453331363877431509012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210760) (lf 109964249989192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 131948911886376) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 8855419057754612645974) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 945863684893851684) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 8043681215233716191248) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 837768490630152236) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 972875382422962226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391829) (lf 909834888277475370) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 119859854393368) (lf 1062958370958999622) (lf 1122313)) (node (lf 11745419407) (lf 981894675969933336) (lf 11745419407) (lf 11745419407)) (node (lf 999912930287337614) (lf 1135006070466347060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 7748479262460251439112) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 1135002774548742190) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426767385) (lf 918844283200045128) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056439) (lf 972858889278717972) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 113262784872526) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 100063611633704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 138553498501240) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 9003074047650059616292) (lf 3359023) (lf 3359023))) (node (node (lf 1351717) (lf 9298140877041540218896) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 918836583665713196) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416036) (lf 118760409915480) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178861) (lf 8707709977384637136946) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 945863686236028984) (lf 155659)) (node (lf 88859811084653856798556166) (lf 113254932480024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 123158993141804) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242064) (lf 6051198663690790535176) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885804043) (lf 963877533110681628) (lf 2885804043) (lf 2885804043)) (node (lf 133603213615283) (lf 123159932780568) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 1008916280176607290) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 6789140490831622602772) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946361877) (lf 918841538850160698) (lf 1946361877) (lf 1946361877)) (node (lf 1515577) (lf 9298077833243826683932) (lf 1515577) (lf 1515577)) (node (lf 15101288653) (lf 9298086866831360507980) (lf 15101288653) (lf 15101288653)) (node (lf 3219847) (lf 7453250307880231714852) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 138549404860536) (lf 270363) (lf 270363)) (node (lf 95509714830349899919687724) (lf 963882476215304232) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2023655) (lf 107762072412180) (lf 2023655) (lf 2023655)) (node (lf 3473729) (lf 7969840207837843128358) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 102265520676922) (lf 1098986073835339836) (lf 7158066364012550996100)) (node (lf 1400875) (lf 15032746008) (lf 1400875) (lf 1400875)) (node (lf 129207314768011) (lf 15033368620) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662547) (lf 6272640657369000624136) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758603409) (lf 138549404860456) (lf 13758603409) (lf 13758603409)) (node (lf 33538930286629) (lf 783712100156801052) (lf 33538930286629) (lf 33538930286629)) (node (lf 1531287650886631444) (lf 109959216431168) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 14020088513050675347516) (lf 9002776801278559600660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642887) (lf 15033720896) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 1134992876326813724) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 963883578008715342) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 8707691955289546227748) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 79172890591248) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 131956428636200) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 107764958674982) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 9002812842170206535722) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 100066497314840) (lf 1062960575888064586) (lf 4764803079)) (node (lf 59926403964965) (lf 1135009369000722456) (lf 59926403964965) (lf 59926403964965)) (node (lf 1941709) (lf 900818889574252596) (lf 1941709) (lf 1941709)) (node (lf 139104664576181) (lf 6936804508817045258248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 13087211564) (lf 13892722831) (lf 13892722831)) (node (lf 103916265447589) (lf 810733702887145500) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 1080981565829988416) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007735) (lf 9002857866071852417044) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 963882483530252364) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 123156979630120) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 123159664590934) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 7969885242734605287460) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 1008918476381323280) (lf 15100813469) (lf 15100813469)) (node (lf 918844288368394372) (lf 927840484519739436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930637) (lf 972882535221231672) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 1098986072627380266) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 138549404860440) (lf 1062960569982255178) (lf 40133852274697)) (node (lf 131403384971407) (lf 963882476215304216) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523156041) (lf 1135007169977516086) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 909834885995773960) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 123158390014004) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 963856087936139292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034163414) (lf 9298086864632337252424) (lf 15034163414) (lf 15034163414)) (node (lf 2023663) (lf 9003074038853966594068) (lf 2023663) (lf 2023663))) (node (node (lf 1279039888305635348) (lf 123159664943190) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 68723839311931) (lf 102262634922024) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 13154902111) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 765703201487142950) (lf 3162419) (lf 3162419))) (node (node (lf 88255274414894044227608610) (lf 85764859985944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118211393151111) (lf 1135009369000722476) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399366860) (lf 134153573490804) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3285391) (lf 107764085555250) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 7969885253729721565240) (lf 1204357)) (node (lf 819750800901554310) (lf 131948911853592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972888033719779464) (lf 113257751363628) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974511) (lf 9002677715489687502856) (lf 1974511) (lf 1974511))) (node (node (lf 1269899) (lf 123158389817372) (lf 1269899) (lf 1269899)) (node (lf 8929061900174174208146) (lf 15033368600) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 9298086856935755857978) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250203) (lf 7969732111551181389844) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 123157785894970) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558553) (lf 927827293198991388) (lf 35737953558553) (lf 35737953558553)) (node (lf 14698520733) (lf 9298122895628379537484) (lf 14698520733) (lf 14698520733)) (node (lf 3293443) (lf 9002776810074652622884) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 963849490866044944) (lf 221207) (lf 221207)) (node (lf 139100906021021) (lf 1135019264605519912) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 1062930883168428052) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 107763280248870) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 734172510832263184) (lf 7969903270327254335548) (lf 2483200005)) (node (lf 58827831894059) (lf 98960341893144) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058123378647646346) (lf 138546787581996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315731) (lf 8707610875103090622472) (lf 16846315731) (lf 16846315731))) (node (node (lf 112159850840196) (lf 102265520603180) (lf 112159850840196) (lf 112159850840196)) (node (lf 64325255864357) (lf 85766202294300) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 981896874993221696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180221) (lf 9002812830075578630164) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31337759285257) (lf 13087211584) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416630964) (lf 102258474057768) (lf 12416630964) (lf 12416630964)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 7453331372673524531236) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 810727102059282448) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 1135039055815114792) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 107763548807210) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 8707691958588081111082) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 10939269144) (lf 129755526299728) (lf 11208302727)) (node (lf 1433647) (lf 117653516058648) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 927840487338524724) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908754100) (lf 828737103596027912) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706439) (lf 95668450885678) (lf 13892706439) (lf 13892706439)) (node (lf 103915996881045) (lf 819740902141902876) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 131956428636224) (lf 8120901719) (lf 8120901719)) (node (lf 974943) (lf 945863683820109844) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 123158994116684) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393243) (lf 123157382332456) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 1135024762164019286) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 945846087204864036) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 9298086833846011674640) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 98964099989548) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 972882535489667132) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440987) (lf 8707773023381373927466) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 85764860043292) (lf 1098993765584617552) (lf 79791760533807327459983364)) (node (lf 1966254) (lf 112158239719448) (lf 1966254) (lf 1966254)) (node (lf 44535523123217) (lf 1008919578443104310) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872528070710259515480) (lf 1062957273326649352) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 5570453523) (lf 107214598045750) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 85769960554524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 9298122893429356281928) (lf 1794139) (lf 1794139)) (node (lf 8658067577) (lf 6936723459416915230756) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279055281669775380) (lf 123159933378650) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723570860061) (lf 117653516058664) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 860280996443275272) (lf 1941733) (lf 1941733)) (node (lf 3359031) (lf 8707664934791293583398) (lf 3359031) (lf 3359031))) (node (node (lf 125356406513826) (lf 927827290380009496) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 117653516058668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 972888583004946506) (lf 7449731119) (lf 7449731119)) (node (lf 3457393) (lf 9002920932959310135346) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 8707836081472738623544) (lf 1204359)) (node (lf 8486322024707295297670) (lf 98959536521240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1080981565829988396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990771) (lf 6936714436824497684488) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 85766202261532) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 1080987068354396218) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 6936723450620822208532) (lf 2072701) (lf 2072701))) (node (node (lf 98966516703364) (lf 1135014320964337722) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136281) (lf 8855401011470265925660) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980385949) (lf 9298140910026889052236) (lf 16980385949) (lf 16980385949)) (node (lf 3227913) (lf 8707664933691781955620) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 702640711002193936) (lf 188431) (lf 188431)) (node (lf 138551150149788) (lf 1135020364117164072) (lf 138551150149788) (lf 138551150149788)) (node (lf 16175128777) (lf 860290893927120932) (lf 16175128777) (lf 16175128777)) (node (lf 3293511) (lf 1098986072358944806) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 123156242235408) (lf 8707836083671761879100) (lf 1220741)) (node (lf 102816082649227) (lf 98964099989528) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495254455284244554) (lf 1008916279371300910) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 2007157) (lf 7305676339897124077576) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 112161125400620) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 963856087935975452) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415303) (lf 1135019264605519936) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249050813) (lf 8707691946493453205524) (lf 17249050813) (lf 17249050813))) (node (node (lf 48932092846089) (lf 981894680869027912) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515700) (lf 113254932512808) (lf 1515700) (lf 1515700)) (node (lf 17248821465) (lf 1080977168320561230) (lf 17248821465) (lf 17248821465)) (node (lf 3440925) (lf 9002857874867945439268) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 9297996761853464100880) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 95661806960684) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 972870984376451114) (lf 16040943787) (lf 16040943787)) (node (lf 3195219) (lf 846770193803214890) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208417415) (lf 113262784528408) (lf 1098993770953605202) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 8053587992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 1008926175378751540) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 882808890184925192) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971784712) (lf 981880387217866798) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9002839869819446395028) (lf 7896044218846057807900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 1135039055815114816) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105591) (lf 9002902902068126203924) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 100059853537320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1080983765390327898) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 7969939285930133831716) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 9298122862643030704144) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 123157516566572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016824868412175078228012) (lf 13153992767) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3514795) (lf 6936804531906789441586) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209028) (lf 878297595318222876) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92484965266054652776169490) (lf 123159127375896) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843418129) (lf 900822184887844922) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872528070710259286072) (lf 972852292208951304) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14161191059) (lf 981884785264377910) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 8043681221830785957916) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698569931) (lf 9298140907827865796680) (lf 14698569931) (lf 14698569931)) (node (lf 8658034753) (lf 7969741127546529169444) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 131956429054064) (lf 10805813397) (lf 10805813397)) (node (lf 35738221912093) (lf 8053588008) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 107761267105800) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 7305739406784581795878) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 85769960259608) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8053588012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 972892981051457618) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 9002983983354093436978) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 9002857885863061717048) (lf 90117)) (node (lf 56628540203047) (lf 4295295000) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 109959216431148) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 1098997069152944216) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576454) (lf 107212853215260) (lf 109960827576454) (lf 109960827576454)) (node (lf 102816619602099) (lf 1080981565829988376) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396716465226540220432) (lf 1080966172667019322) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255135803) (lf 6125057704176870785044) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 102265520652346) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1008918477186629660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119067) (lf 8043708269816829296716) (lf 16846119067) (lf 16846119067)) (node (lf 141304157569248) (lf 6936741473815424745508) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1286293) (lf 138553499082876) (lf 1286293) (lf 1286293)) (node (lf 68723570810909) (lf 123158724673576) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449927719) (lf 1062954524547579912) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 882808892198191142) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3539327) (lf 945863686504464444) (lf 1597579)) (node (lf 1333096278779019300) (lf 113254932512792) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 129207314784459) (lf 119854821228588) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 7748371176069194350600) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758603403) (lf 10939269160) (lf 13758603403) (lf 13758603403)) (node (lf 29140480991253) (lf 1080949679992406044) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852417045) (lf 927851479636181056) (lf 7852417045) (lf 7852417045)) (node (lf 114852675792889672658419772) (lf 6936741465019331723284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 117660831105088) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 123155772276764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1135030266031079580) (lf 1135019264605880396) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3457297) (lf 7453313358275015016484) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 79167790317584) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 1080983764853276712) (lf 516143) (lf 516143)) (node (lf 15436906696) (lf 972882533879054372) (lf 15436906696) (lf 15436906696)) (node (lf 3293515) (lf 8707836071577133973542) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 107212852920344) (lf 1098987173883838534) (lf 13221798021)) (node (lf 1053944578863022218) (lf 123157516566552) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906480325) (lf 98964100087860) (lf 15906480325) (lf 15906480325)) (node (lf 8121131061) (lf 882803392626704392) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731956875) (lf 15033720876) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 1134992876326191132) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 1135020364117164096) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 846758099175309332) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107194376) (lf 1135017068199903304) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 8053424168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 981902374564741206) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 972885282658123812) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 1008916277358034960) (lf 4362346521) (lf 4362346521)) (node (lf 125907840344261) (lf 98960341893164) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 1062947375842844722) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 107763548684330) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666164743) (lf 15033720856) (lf 1098987168514834502) (lf 22541666164743)) (node (lf 16040452263) (lf 123158724673560) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998050958) (lf 900819985864589366) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 7969840191345168711688) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 1135014320159031342) (lf 1187977) (lf 1187977)) (node (lf 65424767508531) (lf 900805692213428252) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622509769) (lf 7896134315027861192776) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056431) (lf 1062930883168305172) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 1135020366734786638) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 102258876825640) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 105015306608690) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 6789167522324991524902) (lf 3408175) (lf 3408175))) (node (node (lf 29140078370853) (lf 123154966970384) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 123157785034796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080994218402152652) (lf 122610043617368) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3195245) (lf 9002857882564526833714) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 972885284000301112) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 117653515862040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 112158239719468) (lf 14564270277) (lf 14564270277)) (node (lf 1657395039200723024) (lf 6936642379230459625480) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 2885902347) (lf 981874339434151964) (lf 2885902347) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 119854821228568) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 9298059835337991585850) (lf 6107619411) (lf 6107619411)) (node (lf 16980598971) (lf 6936714443421567451156) (lf 16980598971) (lf 16980598971))) (node (node (lf 3556974613) (lf 927848738104918074) (lf 3556974613) (lf 3556974613)) (node (lf 31339772813353) (lf 7896134290838605381660) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386011) (lf 8043744298613848326220) (lf 16980386011) (lf 16980386011)) (node (lf 3252619) (lf 765702101975515172) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 138551552344184) (lf 270359) (lf 270359)) (node (lf 95509714816837451367415836) (lf 123158993141800) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892551) (lf 945837291984273428) (lf 1892551) (lf 1892551)) (node (lf 3506497) (lf 8707709970787567370278) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 10939293760) (lf 7969885255928744820796) (lf 1089541)) (node (lf 32438747504683) (lf 131948911886360) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456770) (lf 138553498501164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662515) (lf 882796795556839432) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758603397) (lf 95668450738220) (lf 13758603397) (lf 13758603397)) (node (lf 33538930286613) (lf 810733698323677212) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1135017065582231616) (lf 1761367) (lf 1761367)) (node (lf 14020102025498824900668) (lf 6789203541226405904404) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 14429905047) (lf 15033983040) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 95660598984744) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 9002839860469435924516) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 810727101253910544) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 15033368616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 107763280371750) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 6936804527508742930474) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 1098989372907094090) (lf 4765048839)) (node (lf 59927477723179) (lf 109955995140120) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 9298059832039456702516) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 882806691161636872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222795) (lf 138549404860460) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 9297969746852769595420) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 117655797940288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007727) (lf 891820488291565588) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 981896879892283468) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 837768490630152232) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 1135030265761988694) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 8707755005684329529380) (lf 3227941) (lf 3227941))) (node (node (lf 15100813457) (lf 8043708236831480463376) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 963869282075574316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 1004421476508172344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490135) (lf 7969885246033140170794) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40134926016521) (lf 138551552344088) (lf 9002956974950468698186) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 981896874993221656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 7600959378354602573878) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577650871) (lf 107761266982920) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 1135006070465912884) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 981870486714056732) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376776) (lf 8043744296414825070664) (lf 14564376776) (lf 14564376776)) (node (lf 1958111) (lf 6272640672762163413028) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962132) (lf 123159665205334) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064504349) (lf 109955995140136) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 115461539487826) (lf 7852630117) (lf 7852630117)) (node (lf 3277107) (lf 7969759143044550311974) (lf 3277107) (lf 3277107))) (node (node (lf 88255274378863047984037892) (lf 837755296490422296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093634) (lf 109955995140140) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 134153572876383) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 1062957276145221682) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 7969903268128231079992) (lf 1335429)) (node (lf 1035927981531652258) (lf 8053391384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1135020364117164076) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 6272631650169745866760) (lf 1974509) (lf 1974509))) (node (node (lf 1400971) (lf 1080953531236483100) (lf 1400971) (lf 1400971)) (node (lf 8929061901273685835922) (lf 138553498501144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 8043744288718243676218) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250171) (lf 8707601874500905631764) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 123158390063162) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 9298086840443081441308) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980336797) (lf 1008926176989364300) (lf 16980336797) (lf 16980336797)) (node (lf 3318163) (lf 6789203550022498926628) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 123154966183952) (lf 221199) (lf 221199)) (node (lf 139100905971869) (lf 963883575726948392) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577781959) (lf 1098983322371915796) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 945863685028069414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 878287698908119056) (lf 8707773033276978577468) (lf 1122437)) (node (lf 90068884532267570048622626) (lf 918833285130780696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 6862999539014284247086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 6789167505832317108232) (lf 16846315699) (lf 16846315699))) (node (node (lf 112160656195722) (lf 102259078152236) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325255864341) (lf 900805692213264412) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 123158993141824) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598973) (lf 6936804515414115024916) (lf 16980598973) (lf 16980598973))) (node (node (lf 48929945329673) (lf 138549404860480) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416630964) (lf 4295327784) (lf 12416630964) (lf 12416630964)) (node (lf 1827035) (lf 1080987069696573518) (lf 1827035) (lf 1827035)) (node (lf 3277083) (lf 846766895268331556) (lf 3277083) (lf 3277083))) (node (node (lf 1564823) (lf 810727105817378832) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 138546787581992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091)) (node (lf 3293521) (lf 882808892466626602) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355786375) (lf 13086752792) (lf 134153572876368) (lf 13355786375)) (node (lf 25841409253391) (lf 119852807749656) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 8043744285419708792884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706416615604) (lf 7969822176946659196936) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892968591) (lf 107214061174830) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460757) (lf 837755296893321244) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401625) (lf 15033368640) (lf 5973401625) (lf 5973401625)) (node (lf 909407) (lf 972885281584381972) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 112161125761100) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 1080962874132037672) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 1080987070501879898) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 972867685371740196) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 8043744265628499492880) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 1135006070465789996) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 108864805265478) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490139) (lf 972870983906623530) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 89620667007004) (lf 1062968266563715152) (lf 79791760605864921497911300)) (node (lf 16107552912) (lf 1135019264605519896) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 927841586850152502) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515448) (lf 1098986070345678856) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 918841538581725238) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1134992876326354972) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696389844703002698) (lf 1008926176720928840) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8658067569) (lf 882796797435887652) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361557) (lf 123159933640794) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977645) (lf 119852807749672) (lf 35738221977645) (lf 35738221977645)) (node (lf 2007269) (lf 860288693024784392) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 9002812839971183280166) (lf 3424567) (lf 3424567))) (node (node (lf 125355399856260) (lf 963856087935844376) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 119852807749676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 972888576562495562) (lf 16175194347) (lf 16175194347)) (node (lf 3482023) (lf 972875381953134642) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 9002983986652628320312) (lf 1335431)) (node (lf 31338833174565) (lf 102258474057752) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 117655797940268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 882795696045195272) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 918820090991149084) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 123157785542714) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 882796796362145812) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237015) (lf 109964249595968) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 963856090218020892) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980222109) (lf 1080987069562355788) (lf 16980222109) (lf 16980222109)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 7526974222785304559632) (lf 778263) (lf 778263)) (node (lf 1564735) (lf 123159664312360) (lf 1564735) (lf 1564735)) (node (lf 16175112393) (lf 107763145891876) (lf 16175112393) (lf 16175112393)) (node (lf 3342663) (lf 891803991053746214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 123158389719056) (lf 108864805142598) (lf 1351813)) (node (lf 129205167055019) (lf 1135006070465789976) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 1008926174976098350) (lf 13758980293) (lf 13758980293)) (node (lf 8121131123) (lf 7453250292487068925960) (lf 8121131123) (lf 8121131123))) (node (node (lf 3154255887) (lf 112163272884268) (lf 3154255887) (lf 3154255887)) (node (lf 64324987297813) (lf 981870486713892892) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 963883575726948416) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549869) (lf 9002839851673342902292) (lf 16980549869) (lf 16980549869))) (node (node (lf 84628054144109948558278664) (lf 123158725419080) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1531963) (lf 117653515894824) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 9298239990318203011150) (lf 15101272225) (lf 15101272225)) (node (lf 3473693) (lf 891820489365307428) (lf 3473693) (lf 3473693))) (node (node (lf 2214830105) (lf 123154966511632) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 900815587817930796) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 107764958773298) (lf 16846250187) (lf 16846250187)) (node (lf 3227987) (lf 7969840210036866383914) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 117658683621400) (lf 1062968272469459032) (lf 13355901063)) (node (lf 11745452199) (lf 138546787123224) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717199) (lf 981883682867068980) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147495) (lf 7305757404690416893960) (lf 8121147495) (lf 8121147495))) (node (node (lf 1225023081257508878) (lf 123156980588590) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 9002857884217955877012) (lf 1008908581581832220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 138546787582016) (lf 8120901705) (lf 8120901705)) (node (lf 2105583) (lf 7748542319452104507412) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 123159128072270) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 900819985864507432) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 9298239996915272777818) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 9002956954059747770404) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 1008926172962832400) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 1080963973643681836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091627) (lf 13154115664) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 7969822200036403380274) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79174032212100) (lf 819744752848519196) (lf 79174032212100) (lf 79174032212100)) (node (lf 92487031319406406334308386) (lf 113257751363608) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843385361) (lf 918836583665762362) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872528070710125068344) (lf 1062924286098538504) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12013723795) (lf 123157517459510) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 1008916278163341340) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846119123) (lf 1080987069293920328) (lf 16846119123) (lf 16846119123)) (node (lf 8657969217) (lf 8707610890496253411364) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684894365) (lf 131956429316208) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311917) (lf 138546787123240) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 891787499385962504) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 828753596270444582) (lf 3473723) (lf 3473723))) (node (node (lf 30239724216359) (lf 1134992876326060056) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 138546787123244) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 972892974609006674) (lf 16040943823) (lf 16040943823)) (node (lf 3375481) (lf 9003074055346641010738) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 909834889216999480) (lf 548869)) (node (lf 56628540137479) (lf 109955994943512) (lf 56628540137479) (lf 56628540137479)) (node (lf 14564270279) (lf 1135017065582231596) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 1098997064119607384) (lf 1974385) (lf 1974385))) (node (node (lf 109960827576452) (lf 927831143905607708) (lf 109960827576452) (lf 109960827576452)) (node (lf 100617462112403) (lf 117655797940248) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716465226540187664) (lf 102262634971194) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980599027) (lf 6272631656766815633428) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 107214866481210) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8855355975473992138780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1008919579919499340) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162371) (lf 882798996459175972) (lf 3162371) (lf 3162371))) (node (node (lf 12684861589) (lf 131954482544752) (lf 12684861589) (lf 12684861589)) (node (lf 68723570745373) (lf 109959216431144) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 1098953083654496264) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 7305757421183091310630) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 89620667195420) (lf 972885284268736572) (lf 1335443)) (node (lf 1333096278779019272) (lf 117653515894808) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129207314800843) (lf 1135026961187029036) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 7969732104954111623176) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279621) (lf 112161125400616) (lf 10537279621) (lf 10537279621)) (node (lf 64324987412517) (lf 85769960357916) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852466197) (lf 981894675969933376) (lf 7852466197) (lf 7852466197)) (node (lf 14020102025499227619388) (lf 882798995385434132) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642899) (lf 119857706909760) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 1135030261869674524) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553096503452) (lf 8043744299713359953998) (lf 138553096503452) (lf 138553096503452)) (node (lf 3490065) (lf 828752496758816804) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 918813493921382416) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 119854821228584) (lf 1564859) (lf 1564859)) (node (lf 16108011720) (lf 1062954526426628132) (lf 16108011720) (lf 16108011720)) (node (lf 3342667) (lf 9003074048749571244070) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 10939105304) (lf 111063828398154) (lf 1105927)) (node (lf 8633913991695749628042) (lf 100063611633688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679557) (lf 1135006070465888308) (lf 1679557) (lf 1679557)) (node (lf 8389566517) (lf 8707664918298619166728) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956871) (lf 15033983020) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460787) (lf 810733699129049116) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061571270) (lf 981902372551442496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056887) (lf 7969840197942238478356) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 138546786959400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 9298140915524447191126) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 1062957275205697572) (lf 3522847) (lf 3522847))) (node (node (lf 4362346513) (lf 7600977371862391160848) (lf 4362346513) (lf 4362346513)) (node (lf 112713432342661) (lf 900818886352863276) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930667) (lf 1098983324385181746) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359063) (lf 972885283060777002) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852209157) (lf 15033983000) (lf 9002956972751445442630) (lf 40133852209157)) (node (lf 96218744414351) (lf 109959216431128) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 123157516648502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 8707709954294892953608) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 837768497676632116) (lf 1319057) (lf 1319057)) (node (lf 30239992635415) (lf 918820090991345692) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 1008919579651063880) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056415) (lf 1098959680724140052) (lf 2056415) (lf 2056415))) (node (node (lf 33537319477269) (lf 1135020368882270286) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026797) (lf 900822184887795752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 105015709261880) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 6936741474914936373286) (lf 3457327) (lf 3457327))) (node (node (lf 24741763391493) (lf 1135030261064368144) (lf 24741763391493) (lf 24741763391493)) (node (lf 118210990497927) (lf 1080966172666970156) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399416012) (lf 129755526979692) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3244397) (lf 891820490304831538) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1062957276547874872) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 119852807553048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1135019264605519916) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 882786899952041992) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 981891931620196380) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 1135026961187029016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438020456222074355730) (lf 918836586618650682) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315739) (lf 882795696850501652) (lf 16846315739) (lf 16846315739))) (node (node (lf 3557007381) (lf 963872585778118714) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136309) (lf 8043708243428550230044) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101288605) (lf 1008923977966075980) (lf 15101288605) (lf 15101288605)) (node (lf 3260675) (lf 7969759141945038684196) (lf 3260675) (lf 3260675))) (node (node (lf 270351) (lf 79167790186512) (lf 270351) (lf 270351)) (node (lf 103916399665309) (lf 1080976068271767592) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892519) (lf 972882532805312532) (lf 1892519) (lf 1892519)) (node (lf 3522881) (lf 891820489499525158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 119857706909763) (lf 8707755018878469062716) (lf 1409359877)) (node (lf 25841543503883) (lf 8053424152) (lf 25841543503883) (lf 25841543503883)) (node (lf 8043708269824413548682) (lf 131949449314348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880275) (lf 747672310303211528) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571773572) (lf 98966985670700) (lf 85771571773572) (lf 85771571773572)) (node (lf 64325524332597) (lf 819740897712635932) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 927853678659469376) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599029) (lf 6936777493816350752788) (lf 16980599029) (lf 16980599029))) (node (node (lf 963870385950048390) (lf 131952334995520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279021593) (lf 98959536521256) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 1008926177123582030) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 882808892063973412) (lf 3408153) (lf 3408153))) (node (node (lf 1564827) (lf 900799095143497744) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 138553498501160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1098969576328912934) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 882806693443338282) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 115461874925648) (lf 9597689991)) (node (lf 59927477723173) (lf 112155286831128) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523139655) (lf 918833288083767348) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554908754148) (lf 7305739390291907379208) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 810743601377476654) (lf 13892706443) (lf 13892706443)) (node (lf 134702859493557) (lf 7527091322972686172188) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1135024762163740736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007711) (lf 909834886801080340) (lf 1007711) (lf 1007711))) (node (node (lf 85232590957988797898440714) (lf 981896882039767116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 98960341893160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 1080981566367072342) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7969903257133114802212) (lf 3260709) (lf 3260709))) (node (node (lf 123156108116112) (lf 1008919575892967440) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026930679425286276) (lf 123157382332460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722466349) (lf 107764958855228) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 8707755008982864412714) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 89620666974236) (lf 8707836091368343273546) (lf 40134926082057)) (node (lf 16174669969) (lf 123158993141784) (lf 16174669969) (lf 16174669969)) (node (lf 44535523155985) (lf 1008918478931460150) (lf 44535523155985) (lf 44535523155985)) (node (lf 1112522164304265398) (lf 945863683014803464) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422740499) (lf 837769597188259894) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 123155771818012) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 1008923977697640520) (lf 123159866687688) (lf 123159866687688)) (node (lf 1958079) (lf 6567788577942053109796) (lf 1958079) (lf 1958079))) (node (node (lf 1279055281669775386) (lf 117660831383638) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 33539064438813) (lf 112155286831144) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 118760074371160) (lf 7315693605) (lf 7315693605)) (node (lf 3309875) (lf 8707628905994274553894) (lf 3309875) (lf 3309875))) (node (node (lf 88255274414891845003001860) (lf 85766202163224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7896134315035445444742) (lf 112155286831148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 972886377539240006) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 1098986073164251186) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 972878680488017976) (lf 1597573)) (node (lf 1035923583015338118) (lf 138546786926616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 981902372551442476) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952557) (lf 6567779555349635563528) (lf 17248952557) (lf 17248952557))) (node (node (lf 1663115) (lf 1080971123422527516) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 131949449314328) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 1008923976758116410) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 9002749779680795328532) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703378) (lf 102265521111098) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339772715033) (lf 8043744272225569259548) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980385997) (lf 8855419052257054507084) (lf 16980385997) (lf 16980385997)) (node (lf 3178761) (lf 6936777502612443775012) (lf 3178761) (lf 3178761))) (node (node (lf 516123) (lf 702640709660016656) (lf 516123) (lf 516123)) (node (lf 103916332548252) (lf 123159127375912) (lf 103916332548252) (lf 103916332548252)) (node (lf 16577781927) (lf 1098959680724262932) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 972885282792341542) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 89619861864464) (lf 972880879511273532) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 123157382332440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 810743598491795502) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 6936741458422261956616) (lf 16309182643) (lf 16309182643))) (node (node (lf 112160656146564) (lf 10939269164) (lf 112160656146564) (lf 112160656146564)) (node (lf 33538661720085) (lf 918820090991181852) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415315) (lf 1080976068271767616) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249050869) (lf 882806691966943252) (lf 17249050869) (lf 17249050869))) (node (node (lf 48932092846101) (lf 138551552344128) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416630964) (lf 109955994976296) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 123159127720014) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 7969840206738331500580) (lf 3375389) (lf 3375389))) (node (node (lf 1564815) (lf 837748699823554576) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 819750793317302316) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 909832139498405930) (lf 15906726059) (lf 15906726059)) (node (lf 3342673) (lf 7305757423382114566186) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208351879) (lf 112161125400600) (lf 972892981387001938) (lf 11208351879)) (node (lf 61026049810471) (lf 15032909848) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 1008923976355463220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908639412) (lf 8707691939896383438856) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7600842263877932630150) (lf 918829992434565166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 7379535384781250838556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882121) (lf 138553498501184) (lf 66526426882121) (lf 66526426882121)) (node (lf 115457138689183988937637950) (lf 1062957274131955732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 112163273244748) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 98964099989544) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 123159933026394) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 1062939679261327396) (lf 3375401) (lf 3375401))) (node (node (lf 352291) (lf 1008923973939544080) (lf 352291) (lf 352291)) (node (lf 98530627489893313900199942) (lf 837769590141796396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824881924623630630956) (lf 111063829307466) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539291) (lf 1062942977796210730) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869319544422404) (lf 85766403620892) (lf 1098997064119550032) (lf 79791760605869319544422404)) (node (lf 1966224) (lf 963883575726948376) (lf 1966224) (lf 1966224)) (node (lf 62127843418185) (lf 1008926175512969270) (lf 62127843418185) (lf 62127843418185)) (node (lf 113643749955258445950812216) (lf 8707754990291166740488) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 927848737836482614) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 7527172387765978988572) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696389844703002650) (lf 8855419050058031251528) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067521) (lf 7305658340891777351716) (lf 8658067521) (lf 8658067521))) (node (node (lf 12684861595) (lf 119859854639194) (lf 12684861595) (lf 12684861595)) (node (lf 35738221977629) (lf 15032909864) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876165) (lf 860290892048072712) (lf 1876165) (lf 1876165)) (node (lf 3277113) (lf 6936804525309719674918) (lf 3277113) (lf 3277113))) (node (node (lf 1026919682161262724) (lf 123155771523096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 15032909868) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 1098976173398556722) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 891820490975920188) (lf 1597575)) (node (lf 22542605918217) (lf 4295327768) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1135024762163740716) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 7305649318299359805448) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 10939105320) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 927827290380107804) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 1135030263882940474) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889492541) (lf 8707610881700160389140) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3691192343) (lf 112163272884288) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 9298122869240100470812) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499271372) (lf 123158993502284) (lf 138553499271372) (lf 138553499271372)) (node (lf 3326217) (lf 6936804524210208047140) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 7895909104260166680592) (lf 778255) (lf 778255)) (node (lf 532543) (lf 117655797940264) (lf 532543) (lf 532543)) (node (lf 131956832239816) (lf 107764958658596) (lf 131956832239816) (lf 131956832239816)) (node (lf 3162443) (lf 8707755006783841157158) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1613957) (lf 107212048367632) (lf 945864786552963142) (lf 1613957)) (node (lf 837765199679471754) (lf 100059853537304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980293) (lf 6863008549512073887796) (lf 13758980293) (lf 13758980293)) (node (lf 8389599349) (lf 765686708812726280) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301739535) (lf 113260637044780) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447603) (lf 123155771654172) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 981897974504865856) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549821) (lf 882808890990231572) (lf 16980549821) (lf 16980549821))) (node (node (lf 84628054252200188107210772) (lf 123158725681224) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487979) (lf 119852807585832) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821409) (lf 1135020364117508174) (lf 17248821409) (lf 17248821409)) (node (lf 3490077) (lf 909834887874822180) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 1134986279256588304) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 123156979630124) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 107764085678130) (lf 16846250155) (lf 16846250155)) (node (lf 3277139) (lf 8707709972986590625834) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 117660831105048) (lf 1098997069488488536) (lf 13356032135)) (node (lf 11745452175) (lf 918844280247222296) (lf 11745452175) (lf 11745452175)) (node (lf 131405532684431) (lf 123157382889524) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 7453331357280361742344) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728584) (lf 123158389964846) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9002857885867424645268) (lf 8855274910680699322396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973286937) (lf 8043699260418551283784) (lf 5973286937) (lf 5973286937)) (node (lf 2105567) (lf 9002920916466635718676) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 123159128334414) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 123157516566568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 131956428701808) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 8707836070477622345764) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 8855419019271705673744) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 102258876825644) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091621) (lf 115461875818578) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 9002839868166017318962) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900799099506311300) (lf 878301993364799516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 1135020364117164056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716465226540220488) (lf 927843783054721082) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2056315) (lf 8707809033486695284744) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 123158390030390) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569883) (lf 123158725066824) (lf 14698569883) (lf 14698569883)) (node (lf 17249050865) (lf 9002758795676143108132) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319069) (lf 15033720952) (lf 1319069) (lf 1319069)) (node (lf 68723839311901) (lf 918844280247222312) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 105012487913480) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 7969822193439333613606) (lf 3506491) (lf 3506491))) (node (node (lf 25841275035655) (lf 2953117720) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933703852041) (lf 918844280247222316) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 1062964968028889170) (lf 16040943791) (lf 16040943791)) (node (lf 3408249) (lf 882808893406150712) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 107764488208440) (lf 90119)) (node (lf 88858040197222780681601030) (lf 112155286634520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 981896874993221676) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657395039200723052) (lf 1099008059235991647) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 1135024762163740696) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716465226405969936) (lf 1135009369000771642) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16980599019) (lf 6567779561946705330196) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004497941) (lf 918836589504331834) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 918820093944234012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 927853681478058060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 7305676355290286866468) (lf 3187075) (lf 3187075))) (node (node (lf 1548445) (lf 1135039060579942512) (lf 1548445) (lf 1548445)) (node (lf 95507501207548606221221916) (lf 927853678659469352) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1958119) (lf 107764958527508) (lf 1958119) (lf 1958119)) (node (lf 3440961) (lf 7453331373773036159014) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 100066497421366) (lf 1062957276816310332) (lf 1597587)) (node (lf 1333096278779002888) (lf 119852807585816) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 120410416439435) (lf 131956428636204) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 8707601867903835865096) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758505093) (lf 15033720872) (lf 13758505093) (lf 13758505093)) (node (lf 64324987412501) (lf 1134992876326158364) (lf 64324987412501) (lf 64324987412501)) (node (lf 186922882973716) (lf 123158724673600) (lf 186922882973716) (lf 186922882973716)) (node (lf 14020102025499227553852) (lf 8707628896098669903892) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 119859854393408) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 9298239962830412316700) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553499156636) (lf 1008923978100293710) (lf 138553499156636) (lf 138553499156636)) (node (lf 3522833) (lf 7969822192339821985828) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 123154966315024) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1135026961187029032) (lf 1564855) (lf 1564855)) (node (lf 16107995336) (lf 1098968476817285156) (lf 16107995336) (lf 16107995336)) (node (lf 3490125) (lf 882803394908405802) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617319431) (lf 13086588952) (lf 945866985576218698) (lf 2617319431)) (node (lf 33538124898341) (lf 102258876825624) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480325) (lf 1008916279773954100) (lf 15906480325) (lf 15906480325)) (node (lf 112434676557187077582389300) (lf 9002812823478508863496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745239183) (lf 10939727916) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573461) (lf 8855247889082935050268) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 123159664312384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056863) (lf 8707709960891962720276) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 927853686511222860) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 900815587817930792) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 1080987070233444438) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 1098986072224727076) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 8043699229632225706000) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878649893058) (lf 918833285130780716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930661) (lf 107764958822456) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408215) (lf 1062957275608350762) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541666230281) (lf 13087211544) (lf 8707836089169320017990) (lf 22541666230281)) (node (lf 131403384971431) (lf 927853678659469336) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 100063611715638) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 891820487486259208) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 123157383241780) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 927827290380304412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 927851482454802504) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056383) (lf 8707836061681529323540) (lf 2056383) (lf 2056383))) (node (node (lf 10478020867438799962132) (lf 981902379597906006) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738222026781) (lf 1080966172666970152) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 105015977697340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522863) (lf 882798996593393702) (lf 3522863) (lf 3522863))) (node (node (lf 55528357437477) (lf 85764591550488) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 102262634922028) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135037413930598604) (lf 129755526299743) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3309933) (lf 909834888814346290) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1098986073566904376) (lf 1138821)) (node (lf 100617059360903) (lf 15032713240) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 123159127375916) (lf 14564270217) (lf 14564270217)) (node (lf 16175194349) (lf 8707529810309797806088) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171595) (lf 123156242333724) (lf 1171595) (lf 1171595)) (node (lf 8929043885775664726162) (lf 131956428636184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 9298077849736501100602) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315707) (lf 7748371182666264117268) (lf 16846315707) (lf 16846315707))) (node (node (lf 83417800140907063963435012) (lf 981886984287633466) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558569) (lf 1008919576698273820) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980336845) (lf 963882478497087564) (lf 16980336845) (lf 16980336845)) (node (lf 3285391) (lf 8707628904894762926116) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 918813493921251344) (lf 778273) (lf 778273)) (node (lf 139100906021045) (lf 112158239719464) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911047) (lf 972858889748545556) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 909834888009039910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 15033720899) (lf 7748542341442337062972) (lf 2483101701)) (node (lf 58827026571307) (lf 138546786959384) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 1135039055815114796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880243) (lf 7969741112153366380552) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095555354756) (lf 100066497314860) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 31339638464533) (lf 837755296490553372) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 963882476215304256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599021) (lf 882803393432010772) (lf 16980599021) (lf 16980599021))) (node (node (lf 31337759301641) (lf 131954482479168) (lf 31337759301641) (lf 31337759301641)) (node (lf 94300641405253634983526424) (lf 100059182366760) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 778319) (lf 981897976518230094) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 7305757420083579682852) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 123154966347792) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 131949449314344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 107764958707754) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 7969822195638356869162) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 107214866432024) (lf 118760409858128) (lf 10134560903)) (node (lf 1351112876580225060) (lf 113254932676632) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 61028331806795) (lf 9298077846437966217268) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135041812513980596) (lf 7453313342881852227592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 837765199141748782) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1135026961187029056) (lf 1777753) (lf 1777753)) (node (lf 974959) (lf 107762072289300) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 123158993854540) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 900818886352863272) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 9298239994716249522262) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 8707773020082839044132) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 927820696129224720) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 1080962874132037676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792429613) (lf 107764756766780) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391835) (lf 7969903260431649685546) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 107212853018652) (lf 1062964968028782672) (lf 79790579942186610048679940)) (node (lf 1425552) (lf 1080976068271767576) (lf 1425552) (lf 1425552)) (node (lf 62127843434569) (lf 8043708257722201391158) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528305946681) (lf 972885280779075592) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422773267) (lf 100066497396790) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 1080949679992602652) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163400) (lf 963880279473832008) (lf 15034163400) (lf 15034163400)) (node (lf 9445859000902036996286) (lf 6789149506826970382372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1279055281468424212) (lf 1135024766928781398) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 68723570860077) (lf 113254932676648) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564517) (lf 860277697908342792) (lf 7852564517) (lf 7852564517)) (node (lf 3326259) (lf 9002776811174164250662) (lf 3326259) (lf 3326259))) (node (node (lf 88255274414894044026257412) (lf 918820090991050776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 113254932676652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 1098987168514957382) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 9002902918560800620594) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1098979471933440056) (lf 1138823)) (node (lf 1035927981061849222) (lf 95660598984728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918146) (lf 123159664312364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105585) (lf 6789140484234552836104) (lf 2105585) (lf 2105585))) (node (node (lf 11476787339) (lf 107212853674012) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 85764860084252) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 9298122885732774887482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 6272640663966070390804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 1135009371618508858) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136297) (lf 1008923974744850460) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101173917) (lf 981896877006602316) (lf 15101173917) (lf 15101173917)) (node (lf 3211529) (lf 882803394505752612) (lf 3211529) (lf 3211529))) (node (node (lf 778267) (lf 6862891436130552741904) (lf 778267) (lf 778267)) (node (lf 138551150198940) (lf 113257751363624) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 860288694903832612) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 1062957275339915302) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 107212047908880) (lf 1062952873400860732) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 1080962874132037656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162635) (lf 9297969756748374245422) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224480056519836713138) (lf 882798994580127752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112160656195716) (lf 13086752812) (lf 112160656195716) (lf 112160656195716)) (node (lf 64325524299813) (lf 927827290380140572) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748119) (lf 112158239719488) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 7969822183543728963604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31338296188937) (lf 927851487487967304) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515702) (lf 112155286667304) (lf 1515702) (lf 1515702)) (node (lf 1827023) (lf 1135030265225117774) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 8707709969688055742500) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 1008908580776525840) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 837765192095219756) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 972882534281707562) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 7453331375972059414570) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 112163272884248) (lf 1062964973934575698) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 131948912050200) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 963869284357554228) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 918841538044854318) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 7527109337371195686940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 131949449314368) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105595) (lf 1098986071150985236) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1135019269370642508) (lf 12550627475) (lf 12550627475)) (node (lf 138001260044443) (lf 837769590141796392) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1135030266030424154) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 1098968476817162276) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 963849493148254224) (lf 417827) (lf 417827)) (node (lf 98531217785703672605851654) (lf 100059853537324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016382146554406048989228) (lf 111063828521034) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3318163) (lf 8707836073776157229098) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014209030) (lf 783715955829489692) (lf 1099008059235991632) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 981897974504865816) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 123157517107254) (lf 44535388905489) (lf 44535388905489)) (node (lf 13872496543863466033208) (lf 8707773004689676255240) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013707411) (lf 963877534855512118) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 7600959364060951412764) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844702937114) (lf 981894677983346760) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658034801) (lf 747687703466000420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286299) (lf 1135026965952036954) (lf 1286299) (lf 1286299)) (node (lf 68723839311925) (lf 131948912050216) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876133) (lf 107764958429192) (lf 1876133) (lf 1876133)) (node (lf 3359035) (lf 882806693174902822) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682161262724) (lf 1080949679992307736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 131948912050220) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194319) (lf 129755190755408) (lf 16175194319) (lf 16175194319)) (node (lf 3277173) (lf 9002956961756329164850) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 909834889485434940) (lf 1204363)) (node (lf 31338833174537) (lf 109955994976280) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 123159932780588) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896947) (lf 7453223270889304653832) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279627) (lf 95668450738216) (lf 10537279627) (lf 10537279627)) (node (lf 33538661834773) (lf 963856087935942684) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852466259) (lf 9298239979323086733370) (lf 7852466259) (lf 7852466259)) (node (lf 68727329366077) (lf 9002758786880050085908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 113260637044800) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 981870488727535644) (lf 66524816023605) (lf 66524816023605)) (node (lf 123159933714588) (lf 1135030265090900044) (lf 123159933714588) (lf 123159933714588)) (node (lf 3375377) (lf 882806693040685092) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 1008892088101863440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1135024762163740712) (lf 516155) (lf 516155)) (node (lf 16108011748) (lf 107763146154020) (lf 16108011748) (lf 16108011748)) (node (lf 3195211) (lf 8707773021182350671910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 1134996725959720976) (lf 972886384317235270) (lf 11074183301)) (node (lf 1053944579064422562) (lf 900819985864507416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679563) (lf 9297978767246163886132) (lf 1679563) (lf 1679563)) (node (lf 68727597867061) (lf 8707628889501600137224) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239499) (lf 117658683621420) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740181) (lf 1080949679992438812) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 123159127375936) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980484285) (lf 7305757411287486660628) (lf 16980484285) (lf 16980484285))) (node (node (lf 84628054252196339615170568) (lf 109962102505544) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67624059232299) (lf 15032746024) (lf 67624059232299) (lf 67624059232299)) (node (lf 1153045214564909216) (lf 1008926177660452950) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522845) (lf 107763146031140) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 7527172381168909221904) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 95665565057068) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 972882534818578482) (lf 15772246187) (lf 15772246187)) (node (lf 3342675) (lf 891820489767960618) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 119857706909720) (lf 1099008064604766316) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 927851479636181016) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 1080962874669400116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 846751502105542664) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 1080959579020197934) (lf 1187983) (lf 1187983)) (node (lf 1499191) (lf 837755300651417628) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 1008918480139419720) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 945837291111841812) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 113260637388878) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1080963973643681832) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1135039062526099568) (lf 1925315) (lf 1925315)) (node (lf 3375405) (lf 9002983975657512042532) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 981863891657768976) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 900822184887795756) (lf 127007486189767) (lf 127007486189767)) (node (lf 9298240007368016167116) (lf 115461875032146) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342691) (lf 882808893003497522) (lf 3342691) (lf 3342691)))) (node (node (node (lf 900799099506311300) (lf 837759151358033948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 981902372551442456) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12396576851988690042896) (lf 963872580610555962) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389615707) (lf 8707836055084459556872) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7600977378459460927516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846119115) (lf 1135030264822464584) (lf 16846119115) (lf 16846119115)) (node (lf 17249050849) (lf 6567806592340562624548) (lf 17249050849) (lf 17249050849))) (node (node (lf 12684894365) (lf 15033983096) (lf 12684894365) (lf 12684894365)) (node (lf 33538661785629) (lf 927851479636181032) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 972882532000006152) (lf 15369543845) (lf 15369543845)) (node (lf 3277117) (lf 8707691956389057855526) (lf 3277117) (lf 3277117))) (node (node (lf 56628003282983) (lf 98959536488472) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125765) (lf 927851479636181036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 1062968272133914712) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 7969840217733447778360) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p28201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e1dd83c688670efc219442d877e10b2230c53708c1117e29b845e88cb14dc2324301874e0c02182c3a706090c1e1d38306892b0f0424a4361874a0d821adc3a506b50d661d28358842f076c10b421383b6084a10cc1db0431090e0ee82428517077c145428f83be0a3a24ec3c10939125e1e084968423076c10843f1877a0fc2266c5350999132e29a84ca899314d426442ff874e0bfa181c3a706050a4e0ef8292851b077c146429183be0a42122c1dd04890fce1de83f287df0ef41f743eb877a0faa1f6c3bd07d910be1df842e88630efc218449b8782126a262c5350989131e29a84c68cab17dc32a45078a66141a7ecc3bf1fb11a161de8684a237077488d404383b2010a858c535216142ee1d390baa147076c851514d80821e8a8a5c05521dd45260c281148e5f200439751478b1a085a10ac597042945167ca8f98a0ab15cc2cf85570c9d1d5e40087568f971f643e5477390021dca7c9c37b17a13b4e7c98f988f2715ec3c94c638bb617742b3468580ba165c1f940cf83be1a2c34282928197033c065802896b72d6c24f84a51da12d6e82a84a31da528fe6318a3f140a0c445ad4a3f864e28fa631ca4b18c60c545b54499878212627cacf95094a3a6a7c9cf9309463a6a8a1c1bf06ce051c0b5473f8f1e1cfa8a0c14b0d06122c27a513f8d160d6a7acc23b06b50f367a0840b1eb100de01b83cca27b16342d1513b89be13445404b598bea17cc2b34a3d829e00a23ffc8010ffd280651e8b5914060c4c5004b5986560c645ac4a3d865a0c5c1948a3c8aff16342cf41f38afe07ca5b0ced720ba128482c44998c6a1262522cb61148944b68968af115be0d9456051398a6a199c1f184ca8933040c24c5137877e16fc2b3512da25a2fe41b38be698cf00e470949e395222eac03389e2879f00f41e7435d874a0d723aec7810eb92d86633832706222d82633cb79062a319a522ca4514260c3c52c513581f2126a899c5350a6213a2898c293005208e40ad835ea25f16542c886ee84fb075c13e512d86da0de4642512b9836122c61151298d160d7286bc6fd21ad449e1e08498947f28fc1878a4a8e371f5c38d4081806a0202892c3bd080a162c1f75123a086412c2269052a243076c2c68212a23f02ec12c435f874a0d7a88ec3a50d160d7a88dc5bf013a090a29fc7010a7d44662708cec89af136426b8cfc9d4338cc75081331f5d445e37986a483ef0754046823683eb07640fb40438afe010c0fa47298fae1ca288ac6170c221bba0fbc03b03ed07ce02181f2a22715542ab8696a22315342a78696a10b165c842510f821a05aa231c5310192118a886c7f30fe2182a885c5ef074602ec12b51098dea0eba865c56b005e432a883c56b0d3e1762882c7590e8d440e2bb85711e89440604682348ed3201c3b450ffa1fe172c2e68d1ea1ff30242e48c2aa1fb43f4110821f1de543f67bb821d1e3d43ee87d856f0ada417a87dcf450ad63d1a173c3a105cd43e61de805701a60fca10ac1db00ba098c10a50f785d6421287ac095085943ce0aa8151085943c63c1876190321d8239bc80f0e6d02de34386850acd02ce059800f016d43be0ed8214a1db0254217508583b64212215c5bb085e10ac010868d0acd43ae10e8f54a1d315cc2cf50e78326036a872c14909ed0f2629b80d30791438e04a8430a1c315dc86fc03b03e543761d081fb0bde09640cc82e8a1b700e484a8028a1b30e9434990d78be61bba86ac533074a1a5437750d38b0a012c1ec50d183d61d2603987178e92202438b50cf8aea402a866c0e300f5432e0e890c9856e09340f750c78d161bba862d0bf0e951f963e288190e551c2e38587e50bad430e01980e3016143060e882b7048e07ba0bcc0ad02e605e40db50bf8ff21f9285ec0e3015903860bd80e1015942ee335812b060542e600b800f00fd42de0c18112a16b158c2a783cf888a0f3a859c56f057607ba858c66b02561322857c11f0cba42b60a090ab8cf242a639887d91005429e207808283e30e8408e865f05d219e43b888190ff504662bb81f0822b046400881149c27024c056408583b207747094083810a003404150a58a6214fa851c58d05e2016410b50a1a12a044284fc3bb08160f3284ec09304b6090284dc111003e425407280aca12b03d407981b68793180c231400587760f22001c0050006425284cc53708c51e663eb87988fd71b54305881710321faa3cec8070f391e461dd83ce8e0f1c1c3c847a387761e8a3acc8070eb1425e16583388f7b1c243cf470f8e1e1ef23c9c443079d1dae387876a8e131c243c950958b561062849c3bb079942462b985751e8d1e8e2be83ce822f03dc08b47138e261e8a847ce8d1e3e0b2c79641f383b207ca3a9c8070ea542360ec857703e5422e0ec857703ed1c8e3f987228bd3049409480288bcb17a42a685e4a113049c09180288873174421c508580ba085a32ac533083a118a1d8c39d0761194632a854f0ca13f660a8815508610cce175833283d707440f5429ba10a3f6414d8f3905323f8a842d085055a0a5c1548f1aa10f1b7c36b815306b90a6e14d82b11e293f667ec9085a10a0a8415b8f12a10b3cac14e8fdc9fb33c747ec82a52005420e2378d04939b11dc23489cca10311d42358ce4a0ff015402c81b6a0fb00f483c507b8072045a83cc43d079d) (q (ReplayFast.packedGroup 6 0x1a92621c03901592d560a484f48eb7002c3ad4a3d8a6e11940db83e114791f660298080887310e43ec8b5518851f6621c87d91887457c6304bd1819217dc1ee84648fb3317421c87d9189a310c37a8bd10ba2143462d867f1dc531268ca83b2986b00f43c94b559f26310a564c03521ae00a23ecd16b08711e9e86b807a8873310c56491a51592310c5aa87a7186a317c62e850b18b6052428a8c4d0dfa06fc21c8c57236205b462486c30e6a11a43e68c510fb217dc2098462986b1e9c5aa8c43159210e48578c4d08ea317462491a5186942d63978787076542be8db87a6a0ef164c1f84b55a3721e9a51cc1b521311e9e6308ac9188606fc8bd878b0e7a0df40b88109147117967328f8b043a3cda21cc7a722be10e43d380a9189a310c5e88b5518c20dec2f24ee3a2de46724d9c15f06b91e9e3d38ac908722d544d98bd118ba1bfc621837918ae46648104c358dfe315a4d9d1b70f4f2b2463087a7189a31845aa8bd1070a17962e885e5206d1e9e5649177159231745e88385188645ec37a878b0f0a1e0439e87e922f110e6857915f18c2310c4d981c517a20dec37a9189017a31448c68c350792317420983b10f161e9c8578517087231322f2c6130bc90016771907709464144837803d216a00142718494a15f42bc63091b9816646de28a8c5ca36b15cc32951b3821205a2857cac9215e310a8d8c3b102da439e39e878aa15f26cc0de917b0f161cf4392837d21cd05462e490ae829f053c0a88028a35f04740a051ad836e0bdc135511d82a644728d5c6630ddd18be31786eea35317c412b51a78e261d02857c0bb0bde42ba8bdc37d22f546961bc8bd0a2171ba413542298452442a8d1c1470d020d128d0c5b5047d467e37a919d87621a9c8cdc7e90f09466601e8004a32f1a0c20a84f6a32b454c0a05193a1120c128c8c6950a0d463e084813ca31b02ec8c4518b807202ba8c4c3b1230f458406d51858d4e1cfe39f8814a307052c3418344a303163402890eea1cf439c0b6517f8b1a43ba8bec11f028145ee37a83b0a2f3142462d81490cfe13d40b584a30d4945de0dd8a38a2eb455409d517380d603728b8c67f09ed45be0e18a388bb343142ec516d8d96181a8b5c51718b945a620e83c8a2cf04240b551658df60ec262bcc571471458e2f58256a2c31c943c54b55a2022d548afc51918b945762b985a2a2b7025405a47f58f1a1fd28aac7370e592d565648a3903762d541b18c4322aa45663c5873d22af06ec0848170a2ab0c9c1d54c578376072c85284cf09c6142c62b8c5b0212047c0a4848b02d61ce439a87c90f9a12bc36484f4a2a71cc43c55151a1ae01fa8a3c1490cfe450624584f4a26317c412c511f8b16168a393c0dd0e4e182a884c67f09e944060c3839889e71054279508b8392429201fc03f2115439608f813ca1af013402781b6a18315c42cf50b3833e1f72857c0db0c121c9e39387f4a13b17dc232509b806602b483cc01700f53d662b8857e96c30f742654a45817a0372500c1030c6a0a42411c1df2261208601c909a82f300e40bc481f83b6451a40ec4d9215d206e5ad8b6083e30c640f848198a564502407c3a91eb1203634390d690130efc83c48078746447a400ca0114891fe61ce91088fe716bc88047d98a5643923ebc03121651f4e2b790c081c300cc070442b877e10aa3c7c1dd213909e60eb827887670e741d942578746095a119c1d5046508de0ea8236846b075411a441b876e106a1ecc3b507b10ba61d082e88417074c105420983a60822103c1d3040d08360e9820c84b30e8c12c4419876e10620f6c1d103d907a60e881e883df07440f7428183ae0a0213fc1d704fd09ee0eb827a875f0e741d743ad873a0eb21d5c39d07550f561da83d487af0ed41eb43db876a0f6a246c3b9091913de29584f689e714ac27947338f1e1cca3c6c78f0f191d9e3c787668e4f1e3c393419f8fb2067a39ec7d90e791e9e3ec87a68f571f643d547818fb21f4a392c7d90e491cc63ec87308ea31e043a8471d8f021c723b7c7810edd002e3eb800a8f671f5c3d947f18fe61fc23b2c7f30ec91f0e40087c28f9320043e447e9901e20323e7c80f0f9d1f0640787c08ef3203c3bc474590321d12388c8190e211f3640c87cc8f8b20643e247a990321ea23bbc8190eed1dc640c8770829b1fa40a647f78fd21fda3bfc7e90efd1dd63f487748f631fe43d847a18ff21e823d7c8090f5d152640385488e0b201c38247b7900e1eda36ac81f0da9205e41186d48fbf206c36a47dd90421b523edc81d0da91d1640b86d48a931f6c2a447438fbe15223a0c7dd0a91067e3a1819e8e671d140cf47118e82067a0a6c7330299002e388800a8e1b1c3400547058e0a002a864c1d10ad643228a7c0410f210d0e1cf8342868b0e7c1a244f58a5613d2257c52d095d12c629684b088ab14bc22a44538a5e114a841c4752105105e1db84168f270eec3c9513f874a44fa01bc3bb006d14fe298853e879f0eec1e7513783ba44da894c3a5225144d61e09134a20715d488150f78b2e43da0fbc5af03ed43ce1df90f2a1eb0efc87a50e3877e438a08cc1d9023143b61df90eca1a70ed486950b5807a42d284fc575213d42462bb909084d70ea413544678a6e119a11ec1dd047909060ee8240847f077411f507d877e41f21e5c3bb0795) (ReplayFast.packedGroup 6 0x1ba4371863716b10fb602d83eca07f39bc1fc903e939b015c0db49c9939a27242388d04a51332fc2388ca688ab03042f88454a50f071c06281b69fcb410c1528fe4a50b14dc06481b6a507070c09e485d83b60ef42cb80b690b7216c42e85669a9314b46a452819522134c6a4527f8bf6159a93ec5cb0de6182293dc0bd08e617b422952798c56193293bc093048549d61898311152149ce30e827ca4e30abc596526f820249b63e287faa4d70b3419c4533a3f614ca934c1811885499e1fa909280ff00cc071807ea4cb1d4c38a5263857e03dc8e852618126090292bc18124ad497e02891db806643322bdc57b007a476a8a9c31d027a454c1d7525d81e2188c924525b803e003c08946e5889a1b9292cc2cb0229495e1658398a4ab1d4c10547938ce21ffc3ed46e5809616141eb4533807a1e4c29946dd865a2072299c6e50dba14c429984450a3a147c929c1870d81110e221857b229d494612880d704dd493e04e85bf0865493600b80aca35303048d45179818217c48bc510da21a0eca925c6fb075944368868788a4030aec0f651fd865646c61d991a58f0e1ffc33c516f8d2a057c1af512986fa0dc452350c7871e44a2859c6fd218d375602582089b0f16343944d718b160fba5dbc6670acd2d2e2df84309167096c877475b8a3a0554293474382aa141a394c2eb042d1afe37086d90c3f192c36042e58cd646920fbc1f703dd0b1e163916e84ab007c05a4245874a1afa0fbc7690e8d03be0778d7703ed08060df86f9236107de0c391fd24020e940cfc2d9072905960df91b081df03bc6e6414d9b52074c1d283a9040608043a187050b52021c12240ef9b3a35dc0778d771b760a746d483a5074e0ea48eb8b4b1b5d043e170832e81df361c0188dbb053a35a416a82db1ae205346f2856d049a30f43a3874f0e9a1d2c3ac87690e5242fc5b1877f061203a46d4839b067a16b40b2827f04f208cc11b869d0d36187c17281fb04aa094c04587dd021e067c0dd80ee829b03a40188da903a60e941d383a9234236bc123833d029a22cc5ea8bb71baa0804046875b03ed35c66c386991ae21aec6f24d7180620a746b4856d049a30f43a3874d0e961d643b4877f217e05945b1d1d71b5d1106099807482cb03a46d4839b067a16b4119823704fe0e241c582790baa0954129808b0c3e188437d816505ca42ca1c3c00904fd05362bc84410b66179a077c33d0efe0e1c0e186f507661e2c3c1819f0e8a03bc045867f0299043e14a83a516c6043a61ec3a903da07bc6b8826e98671e344024b4b867a30cc61e81fb1695481621f9204a49309fc3b78742a48f1be4922c675248720143c683b2a4831be41d9523f97aa48f65db81fb16612fa61be8be8a47700e491cc0f9022548de2a692358aba1932919c50f246315cc3264d779aee43846ce522d886a02d290ac6130bc548263a982089aef35dc2b4856f0ada37a46f2862b2429474e008801f0161377600b80b09b07004400f80ae96c70df45b14d71a3ae36a410e83a901c609c46b886130492360a6bbd22b23de37746c392090946035c13b922d006236a48e98de90582371c10d81ed0e9e1c6c91780e31aed48be023813100dd48b614a82bb23a548ae07b90b6a453153c2ab85a2a44f153c2ae85e6a16f00e485b50c5a18a175a3dec7bd083148960069092a447060405a52218f321d0290fc5790c9a15742ef521d874a0e9c07b8292a437047c0809219a15204f290bc579242b1aec326521389f21252907c04900e9193e2ae864ea3a70e941d38de923a636ea905d20f1a1936a69058da8a42316bc20c520f9a3a136453647178e2e07aa906c9cd19ca11b44e1520b874e0ea48904403880600da904c3a904dd481e2ba914ea40b13e4871520380a60fc2900c3a7066d1afe35f8187072d47fe20585a4a3fb061c1d286bd072d47ee2be83cea3f30dc45ee51f78ae6102c8fac03d212547ce314864c9b5336a48f8c575079d47be1d283a723db040c31a8292a3d716cc2ef51e98aea479e20583c6a3cb15d48f1c03d0f2147861d491df8c2609c284fc041213d477685f85d4a3b7111c1e551d981c609ba8ebc3a5075247228d0c3a5075246828eac1810729474e315828ca3a3060c83d51cf80920f628e6c4b3080a472e2c583f0a393024c11e51c7881a15d401b511989b24462317c6330c5d471634086a6a38706f40b651c1839614fa8dfd0ab0279030e06180c5005145868b083b2a37b051c3408342a37719a418351b9839642928dbc66102420ba28d1c3850456468a88cc11f0cba12ba87fc2770c720b6a86dc5cb13d131461b88c509d73024c0ee90da9abf39540998eb889af135c87f8c2689af43fc6af85d11a35135626b8a9114c6135454044d789ae44646a451af985230042708a28a34b04ac26641018cba19d207ec10101fa06da8cec6f50cfe46728cac3a502a606da8c6c069235d462630180d308c9317e0908c5ea3070d941159182a30b0d141d887790f0945e68788256a23b0e4488e517782a644a28b7c62b0ca5443e3c183b28b4f052488745a58b4a152c2d3516b806602b28afc047041545560348140a15f16f41214f938cfe1a9a62bcc5702d53b8e09182fe851703dc1454c618256132a62fc66105cd31768aa816698b71cfc0b64c578e7a1df2628c1470d0246140b64c4d8e7e))) (q (q (ReplayFast.packedGroup 6 0x284053908898bf0de41b38a1a95a32b4462f8b1a964b070c0df89f48e7f1cfc1b4837d15b51cfe64e836716491a9e34081470e7e1a9a977d2ef052531de93a8c76994332841b4837d15bd32865948367194126f64cb89bca31b30cc33b49b589c246324ccc04b0415265e4cb899906e226d24cbc36906fa265a9b3c74526cd16c62d885dea7531b243f486a08953042c32284a8a74f05ec0e652e58206126a181c28306060d7238bd2e5214901d638b8074a5134a244dd537989be4de29d2c013004202ba9d1c4eb23814dce4019372a63f1b8c374931e90974d84189884aa5df1bb437580fb25dd4e8637d83aea73f1be41d74cd595da32041b88cd4a73b0da456a539b8b1e0fca9ccc0c908c11f0632187c0a72f11ac58752cf8df24b3a9cac0c500bd434601790d0a5a31be4968539380b24dfa81fd03f209d4e462b99340a71f0314093805e99073364577837119050e0e51889ed0706296a362d32d0d8925064b0894108d225529c6c91b124211a448e4cd194aa06ec5764cb399a232fc2358cb2a71715c49a052a786ee4a9a9bfc6ed0dc61bac36d937ea713024404781b6a70f00f4056538580ae0fba9c1c5b904814e0604d81b6a6ff44bc10c537d82e602d2181c1a906054dee006801701694de626e8cfca65704ac9958306a6ef00e405a801f02254dd60d58360a6d30c649b453738c7219da9b1c6e30dd2123c9b1537186564db29b7c32b26dd46968d2872aa6df137c9ac47c189161f029b6c37925c30424970536b8cba047c8df506988d6105483453698de24da2998c4df2661313e2e585cd189d4da60dd84df021218f49ab53678ff64cf29b2c1bb231d4ab61c6828925594d8e1448636a593047432f92c8a6c3214c18c88f08b4f0dd42d3535f8f561e2a3fcc1bf0ff14d762349044a34b052438847f98df20df48d287f8a6b714bc8cb868326894b860dd92e1075d4d6608481c306fa1fe4970c7870f161cbc39e92e0a6af047432f9218a6ab0c7421c49b3851226ca9a9c3030602049c877525d86b649741ae5351a6a20c1a33dc67b18510ee60eb83b8a6a306a41b0534f80e61c6c3b6534d82a60e34141835ca697076c0ef8300a69316e493052e1a5c204f29a3c6e30db60e4c36047c189be446425487c10f8d451e29691470cfe4d163e787dea687161c2cf4c57a37a0dc40a38c56a683161c2ce527f8bfe49fa99fcabf06fa30ba99ec6f10c7a19d299dc015004602d299cc6ed0dd64cde84a8112a66b0e0c5585333a666300c26e8a2ca667137c26d8a1ea663042c3219218a65f00e4089532d87820ef4262532b83be0f0431a8566908f21144238566918b230c4628566a65305dc05a52af86264aba993d0b1066d4c969858a19021a27a2362c5e9099519ee26f8a288cef19ec3628676a6470da434093218c7a1a9206ac0d5036d4c0e26593030989340604b8240989734043218c4aa63f141c0d484cc8e7f1cfc0b5531d8c8a10e2604cc01181e11a4604531ba6360cac18f8a18a63728741928bc2a6330df455e53178de218f43555315870a042498a5071891641c290cd2190ce94c562e8816f0e7e1aaa989c4e30a7d4c4614190baa61f04ac1834121824212ba563c10902162b1a986c1090c7a486a985c10902162aaa62ec11f18b94c266308336a60f122c257530589c63182981c12509354be6270811f25f14c0614190c6a5ff0a0c86392fd83520c1a97dc11d05cd31760838c5ca5f30f4c97bc65d09614bd608e813c98bb06ec62e813c9f271fe48cd8f92a5e70d4c0db52f18cbe0c6433c52ef81fe06da854c141215219d2976c12b060919c63ff8670a41348243a352eb803201f2974c4db0c7a19ea973c02f1c6d47768ee874a9bab16146ea52e58346132a971c4e103e14b169628c28a59703fc9654c5b837e0df43fc461f8f9e1e120c5c14918b63e4a0b8c34705b105be0b7818902e1050e37186db0c3d04fe0a1818b027d4b860c8816aa5bf0d1c1cb52dd865a295a96dc059042d4b0e04892c2a5b3172c65c52cd9e863cfc1fe8e1a9abb4b346ae52d782be0d8296ac05d21dd4b0602c92c0a5a7172c2e68b90a157197c855918ca5a3070c967d1a5075d4b3626f8a8e8977016c25d83f0a5970d2414852c98e5e1dcc3ff82e7027a0a9c33a524d801a4932963c34724ed4b1626c8c16a58705d4056411180720442960c2f1042d4afe048817501694af60168e1a85d31fec40287710f1a0ba40c583aea5770d341214bc797a617245e352b987a612c295bc0f7051d4ad60c380b28223060408892b3803e02b2958c0fd09394abe32f86789ae310240298d70a55b054c1ae52ab887e43b2954c7ff0fdd4a9e31f831f20054a9604980b0a5472d045c685d117614a861289260a53f1874074827ea53b2dec1c28a98a50303a4939525d81360902394c54f0a960bac394801905250ee61dc925ca437136490d522f843e48ba8c6c1c1231944ee89d9280a1670e9485951978296465a8dec371237945ee0df917a901f1a4c40747f383aa1fca3ebc1d10fad4a6e064909ca5334a6494d891706ce226294dc36906fa21fa94cc90312660dc44405297807a10f48ad529589f210c2949c421019a1182630c66b18c14a462c385890ddd4a3e31582c10ca5043e10d8299021d22ce2c688b285cf197c173528d99e6276c2388d2ca517) (ReplayFast.packedGroup 6 0x37d491680410a5e14ac29685ab082e1e7c3849267238e509c849542588025092933cdeb0aea499aa15c4470165499e0209266a40f37ac21d9206a8530cac90c542788023614a12cdef00920f52916d425245a37d2a12cdeb086e110c703522d812a060c6f580412459508e0c1915a8c47060c63345d58c4609f22b5c69f0ad61752906d20d19bd42ae27090aa8dbb070403386dca5e313849784b4b813a2d2aa0fc05d284541fe00980210161086683f82189d5f507c15d82a51d5d508e2cb83eea843199c26550af869e42baa0fce8d054e3c5aa04c5552811312e625931d8c7a4c72316c6310c5a1bbaa0ec6630dde18c4266541b859204624dfca5d137e019c5be54198c4e189437741bd837a0e140b654178d160d82a0ac67f0d41504e0e2837b076145ce0e2847122e544c60e283650761372e6a583691929372606091308fcb372c6e481b6895f0424269813d0fca12baa08c3b303321e1c3978a3ca81f16d493b40dd838a0372393c5ed08e61c9aa06c65d09b219e2a05c3dd16c2501e0d88464a80b071403380dda2c2037297bc11f0cba1be41d987870e5e1f243ff92832232128c33a5155823e136497b4a3d83824552305c6cf0c1514de010843080f328f406485f721324a6c05480a5280e423429b85f7280a466403c54078b26501ca04c54d0b4528f6064929b077a17dc84c8537038e0f741ef859b080202a404f80a521be01e4a0294070aba158433690891479501e28990e2a80b1bf440686ef0d12438a03cc18301dd01de1be8164800301e40008076a80700f42ba9092a8034a442ce535f8c8610e43228bb2a30b076c135510ba2160c1a8b2c1c507611d8e9af83b0868b155c2ce42578a9615542f0405787d60fc402b9098832716642cd80b6831b0d9411586fb0bde0d1412b818d032646121a2c7630ec21de43c18345031245929ffc5710aaa167a2c7c3bd0b1d4ff65738c7d06e2330a66ac369164d1cfe39f8cd4a5f733fc653837d15f548be016922ea477060c91d435f8d160d7a976c31925f526ce34a89b2a55b1a3c95652d58cd64bb2924c59725a945de1c8917683af075c92451ad875246b20a8c47902a14fee37186db0b0e18349c586c0a7ef06fc8c6538b8c96168a306c60d27154b169628a288b1f163c2b352efa5de4fec9fb8cb6a7f70ca41968a4ca7f3174c3d787e2a00b10dc80253f7864e29c29fac97d10c613644b4515b887e456a9f9c46b12b54ef65f693bd15694cae99590b0a7e30f74630508389b234d2699d1350a2648e268dd0831a36420c2348d328287103c0a153ef81c6050a9f0d3e117054fb61948a90a7bb042420a8edb89163b6a3fac7f526c13e267c48e63043a3cd2502cb6b170a0cac5025347a68e4d829d9c283227d43ae59989fd06562d0a7bfcf7f1e5243ac7134f7f9efe43ac10d8e309eff395410e8f7ea1d7088410f8efa97bf3e848758e7a95b72b6c5ef47f58fea4eca9e0cb7515420de459f53b5a68e45929cdcbaf16ee0cac50853478fea4ed2908c08d24214cde7378e73212312947064f81844208747c046eba1220cda0a1c1430dda1b8c37586e922294bbe5038b8f06562db277ac04700923bd2972c2dd21230bac16d45918b2243ba7bbc59104c643ba0a1d3430aea43840a143cda01e128c80441438c9615c4138860301ca4f7406f8143071e0d8c9a3854f0ad24f041fa80d70dd20f34208909127364bbc08282cb25da20047258295211e4f6c7bb50918dda1bac00b801900b64dec0db850f02c10f362b880e501be192c9a386ed0dd60f3401c9336879b15c407293dd01be4f0432581430a9e035c374909125ca39b4267856907ea4fb41e68e8ca7db0a549f5d3db1da53d8e7bf82491ec542462a7864b02860e3c97784e89cdb383473984a31cd90f3684884a307994f6e10e93daa5df1ba49f182d925da4bba12ac01104a94fa67a08e8d09463d1a76fc48b02123b7a9ecc21d27b14b96285849527c64b929f3d379219d4f967298f27043a3df29e0c6e90b4a1b8c37686eb222942061b393c09ef7420466f4e519276253c23a89789c5b39447bd8e2d1c413dee10f82211ded39467bd8f25043a39429f1c337057a4c3a716c21b1c594f8650784e117554f7e2b885e2a7bb098c13853db808e1d229ecc04727ad099e1339382a7af15b43a44e919d2204c47934749805e1d240f653d59e8a4f4e7e38247204d4f461239038a79f416c82f849f20ad4f3602480471f394b9689a92e5278d18d631a92e4a79700c470653c98ada07b29e3c2d50d7a0b625efcbdf15d94f167d682491e3d3e6e02480471f3533861b3891299a3297426f8ce095ab2b545718beb06da31e2592cb2519a14f0e37186db0d82050c324927e99033f0c82882491e7d2f7e640836d17e92b5656a837906ce2f7a56acab306ca2b529e0c14702c9486e084921a86bf0e3c1af53bf83860cac9b053bd86ce0de45f0518d8df246341d953bb86da31ea9dcc0fd092d4ede32e92cea75b4eb455f836515b949d60098021016942068408cfa98ef070c4314a43a4ea31dc1958a42a6f34de453184db15214d8637d83b29097212c1959360a76b1bec30452a9837646ca303d2a90c0d4eae3f8860695b74eac56d836515794ece37d8606a76304cc75953af8df6181c3fa9164a75b0de41b38be4a7570de41b38be2993b)) (q (ReplayFast.packedGroup 6 0x2e4249fcd170c7a346249bc05309c60f1c04087090a5e14ac6eb84371bce183449b8525030636242518ddf0966117c698493789c60f1c6b485290a1a179c9bb86911b121bbc25184b51bbd1a3638484e30a5e31ac295863b1896020429c850d215a28e4297870918d6020449b893f00a61a348568a5f08be1a441f3856698d7339c31e8ce894bf020429490ad08be12e4377493787820ef449b8943a63e117a346c52f0a52123c331868d0c6e1bbc14390ad18d6339c52f8ce926d22bda49fc9430c7a24fa85bc68d0d22159a856c0530a521b8c37685f72801429e2fb90989bdf1e5c196832b16d536f62968cc70da2063c36391fc9b6314b43cb832d06562dc267cc32b0f2f1b440c7819b0d8e46fa387c06d0e1d1396064846483e314ac679852f1a5a354c23d89db019216849a0879681031c24295852d03e202042728d3f0a2a351460fc63d1a851396297852d0a121074693408183e21c2404084e5183e1014671929b09d2133c296850b0a1a2edc67c863d173e2a1c033870f865a1c3a67cc197031e066c2968b1b150a2e74084816900ce45d2671c52f0a5a349c2858c539a5218f46954c1f89ca014c8f384ff03e214a46b4859f252214e427444e5810207c4384852f0a5614b46858d251a8618f43218d4518a613946a0847913a6050e0648143080a1192272c1f101021014296852b0a5e34948c4929b04dd02060f8852f0a5614b4272882f0102342c6928ceb08ea11dc6a0929b13a520be297852d1a1a349c676847508ee351c94d89d48103140427c84e503e2014c384852f0a5214b429d83c7105e338c6b48dd31bbe0fe42518d791b12435c040482f83e2139427c8053078e1c24285850d105e14ec60f845b1bbe128c6c480392671307e296846501922edc23b8cf10c7a33ba5dbc9d90c7a275a417c52d1013344431e8d0e89cb07c440484e50a0207c402985290a760f1c41784590b1612ec6b481b6905f162c1f54809a812438a3cbc58b08c91c3e368818f03361b1c85646418dd2115c266463b99f218f467b41f183e22edc21f90e28c3717dc9a043d5840612142f48113099a03dc2c586370acd07c6384852f03e21424287841d046334dc31e8d3483e313fc27c8bb7077e014c384852923ce35a46ef84a31b1207c427185390a1a500492d842f0bee1bbc24282038026009408941f1840607c4384805309f2479c6ef84a31b122edc1df84270462394401c83bf090a17a4266858b0b3908c61ee83f500a61c24297852b0a5a377c6e9840f0c3635e402483d50f2e1c3c24680f11b7a077c24284cd03624d0c2324203976e43b20f8cbb7099e014c38484ef21da0fd428084ff09f20efc363852d07ba0b948c4909d036213343318667226e159c00981cf03be25f4417886311b623ec40483610c8218ec0f88db11ba6244410190d3046248825dbcc1f084a2edc6f5c4cf0e1214bc0cb818f033634d431e8d370a262c3c53c810923661ce4397813d065632fa682c52f1a0a142c633cd090c7a341a60fc5b30e1237ac60f805323ce379a60fc7091bd6155460f8c669bd714bc295841f1a5a1454698cd2f0c7a34c260fc60500a6307c271859c983f14ac68985cd183d319e2d985bb0a5e14ac5db8d531a5a107c28e851f0dfa494a5dbc4e328111ee63d88794883714bc295808d0b5e106a3dbc52f0a5614b469f83dd1a591e7e37f91b88ebb17dc23144858cc62eda029c57500a511fe3d7879e88fb006408940eb8a56144428b8cf280a71534384852f00a611f421a85711bce10dc6eb92051bbe03ac3df87b90ea21ebc6f785771b3e429c24285cd0fae362401c915a88fb15c438480530a9a14bc6f387b70e8e1eb43f0847f08fa035c30285771b3e432c21f8dd71b2a16ac3d2876f216e373c0c3875d049236c493b8c6706760d1c6c48dbd1d5e4a7a3aecd950f4a1d743eb8d8918ce36c46f587f2a197035c3db87e1214e375c2d592b51b9e42de1269106a14f035c2a692051bbe37bc05947b78a9a1e743db8d951bae48140758dde9c0f003c03d4e05812a02c26fac183188537ae128827280a715342b88de700a610dc6eb92051bbe37ac6f7c1831b5937ae2a692051bbe456c01c8dac81d7186c295852d091a039c07590b71b11014e0298dd307ee0fe46f08d790fb3038c853405380a6377c3ec8dad894636223ecc0531bbe15c46f385771b3e0fd42a685690fb235e40178dad00ba36ac10e8deb0e8e432c0f581ed1b9e09241528db1258e36f26f5c0390f3a3654a118dd69b5b00bc30d85530aa215a401c8dad0e8e432c6e781811bd600a40498db1049241ec14a81ee9bd7186c295852d01ce03dc2468dbd0f7e1eec152876f0f4207bc13f8d9504920cec6eb911b1b6136b62a985510a5614b43ce87b71b2a12346eb80e7012a00a2029c3f51b5a37841fe8d7900a637ac0408d889bd70fd46d684a51bc136b62a7854b09660fc400c91268e1337ac384843523c9369e047809521313656297852b0b56105a6c2c0730e3a1ed2384cdeb0aea1c246ca8e071b0a00b46fa852f240e1e6c3ca871d0f6211f430285a50afe102c2008dad21be38146f78da70266087490752079c0e36146f58df50a5e14b4a128deb0aea37d4296913d0b4636b42c590d31bdd381e8e38dea9beb37ac1fa94028e131c247038c351bd51c266f58575240e) (ReplayFast.packedGroup 6 0x2643848065006a07c409d808101f242940d38053068a14bc2958d0308ee272a1a2c5290bee18b427342738a5633dc57c8a6109be04246f7408184e633d40408cdc84e709cc4ee8475138d09ce23b847b1a2904ee29491b903961b6c36f86ff01fa24fc29284970936118c232855d09823f640db4099806a07c403280530a5202648dc91c103961b7c07e8345093503e638086ff027618ea04cc03500ca09cc85281a70a2a07c402987090a5614a431d893f013211ec24985f701f1124e1e0862d08ca426424a849b07ce107c012856684e700d428a81f100a61c2429486db0dbe14f4380893f01fa119424b83e70b3907c603287090a56069485287010dfe18ec49f80c90277026423d80f99ab218f46ad409993be18f44f0408188f2270201ac06500a61c24297852b0a5a34fc696803519e602041f483e7097e02640f881b5019203344ed847b1aa603e4008849b0a5604ea07cc52b12e214b469f83c10a5200a4249810301f2159c4068d570a42061c3228c59211a0b6a0f8c0990a5600d4679806500a61c240f88d1308ea354c13984e7a26a0f1c6f084a51b1109ce295813b19e507c6297852b1a5a026484c852d1a7e02041f3803519e625c41e0806500a61c2420f85670b4204ee6aa852b0a5218f426d8d571ada1bf431640998a5600d429784e71a590206295803519e614bc69683c100a6020430d8464810314ac4b8852f1a5a14b469f806500a606c406494210996276c374866308ee117c2b3841f1a2500d6295852f1a5a1edc8c48c3b00ca14b469f8c6118ea014c38480351a2602046a9847913b64e6406484650dd216dc26584312726003c3c88ba103f636aa040c7b70a5e14ac696852d1a7e17dc84e845f036202642188d5516c216ec2d9863d0c861b646ab8c590d820e4c28f40358a5614bc69687b7231230ec2968d3f18c231d44b883c1252602040d885e9025211941e2937f082200d45d081fb1f290206a108b610dd2198c22f841f0acd0196297852b0a5a020409d80651a7e34b41e481f10966117c9cc85f704e507c6040813b0a5e14ac0328d2d079207c484c80c904dd250e6d68dde83e314ac09d8065010214b469f852f1a5a1e943db85f700a607c23d2c45f08c21ba40aec1b10999019604087a500ca0574202845f08c21b8c0d5850682bb1e94040894308be02043d2894327320f0409d80530bee05742878637091e49fc4bc883908f2253a31bc52d0c6e351a4a1c40500c918de296939913aa143c23c8d0c82bb1e9409d80530e1214b40ae82d19a9618f46a4415d8782123c93f897d0c7a2602032c7a502760204029852d00ca05741e089430c6e352c4c082d08c6f1e94040813b00ca05744a185f70782014c31b850f105e3944168463781021e9409d806502ba250c2fb852d096633b46a384750c6d250e296909908be032425989d51a9633b423b86378a1e34320aec0650f4a04ec040805302ba250c1de86372132297c0d5898111cf1a2428346378f4a139e029861a82bb14b46a58ced0d12143c2838d0d035611d484c85f71a8d019609d84e70102254c353870900a604ec3d28645099e250c1de815d2132297c06480131276239c4888839212611dc431894f00ca1444447415d81021e944a9894309720ef4353813b00a6063c371874302ba24ec57d8c8924fe18dc51c8a6282bb014c09d87a50e1202044a986a712860ef425c86e30e8626dc34c85270a0e0fa432284cf08f6267c0ae801311ce2444447909300ca218a0aec15902ba0ef40538028936f17dc371818f12f23264590927f15162a3a4cfc6e3031e20e44cf89b724fe264c545c637147304245c8495380a6020409d87a50782139c259848f08be4e642fb927f127620e423d89789297117c9cc85f713aa11ec6a347a5827637aa032c10900c91a9e0af919080cb065c0c7819b0d8e0dc4353816b00ca45d23aec52f161e29e4084932f1b111836295870f17410b46247927e80cb01940368dd71b12373c21b8d9505a21e946cf8751279104ee09d84cf0e1214ac296860d1a8629fc31e8d450a322c54084879706563312306c13b0e1214b428585090c1a2022357c52f0a5a314a306c60d0276014c3848ce30a16479c04080531bae101421b845f1bce17dc2d8460d82760204384852d0a721834284850b10121d74384863d0d5d1d76297852d1a5233bc856847708c6275a357c7090a5e14b46788d2b08ee42b42318bb68c1b14ac2968d4319d6183468585150c7a3512306c52d0a5614bc692847508ee35043ae89d282d31c042ce413b8d5e1c24267808109c6183428a852b0a12145c31d893f08c6252c2958197031e066c5458b1f13be0424034813b0e5a1cdc0b446af80a6138c357494b8e1214ac31e8a8d0e1e2e9a49fc52f0a5634c2357c61126811a3630d90988c1b138c04080530e120f1c34685190dfe1834357850b0a5e14ac294894d1a06252c22f909909720f9c0da80b70ddd1abe297852b268217dc6828d028c1b02046eb86af0c1a24de21b8de68d5f020402985291ad2375c21b8de70d5e4a44377940124ea4cec3318c628d1b14e43468081099e014c384852f0a56063c49b893f0a1a28e46838a7112a625545838d2302124c7452f86e90dc649fc9b1848f0c6e32345c8c27718ad297e22f909909660f9c0d590b70a0d28e631e8a730e1e)))) (q (q (q (ReplayFast.packedGroup 6 0xf9c8ae803480cb00dc01a86390da214ac363862900ca48a203ec0350bee4e42032c4cf09c60f745448d55231242741728c3b1aa631d418c86750ff61d843b890dd174100de01a852b0a5a00dc03e86e90bf6180c03286190c5618a409d84c907ba115c0d190a519e62a2426e8df31bf63704078848d0f761e8420d92611b710196374932d0bf600d498183dd07d201942be90930026163a032c03500ca03e62b9927e80fb00d423283dd07ce4572032c52b002624e44b88493237201f201bc03700a600d484c841d08ca0f741e383e70a5235a4a0c865327161932029c5730069010601a85790afa0f2a01bc5f70bfe43a401ac70900a6019401a8037008208c485281a501f20b4484c846107ba186a07cc03700ca08c401a850b211646e402087090a5e07c463083d50452330c69e8b1301f229f2114c52f032e063c363863d19822c4453d8c7306fa0c441af41f184521c240298065006a00dc118850903e242940d381a30342142c8dc80410a5e14a41de842907aa11dc635913908c642dc283848f097e1082231c95f0c7a258a214c50b0a1214bc633442196b21bba114c03700ca08c401a850b0a1246e4384852f04510fbe20083c684530f546338479084107c627c81f1229e08a2118c035006e142411886ff0e021c242978c6708420fbc2e485cd18250fbe2978709006e1bfc118870108420fbc6618d3d17321b4c0c783290fe90fbe2978709006e1bfc11880350a12319c38084210a1a0fba210cd3b0c7a34e21f7c6d30a5e063c31e85c919822c441be93ae87ab274431e89ce846301940208231075f1b6c36c940a8463014c032803500821b6499680eb02d200da075c5570ab60f9c24b4041806e00d403280530e1214bc29680eb00821b6c38086ff1a5235446a685091a1e11e42e489d708c613e48f58dfd093e3802020c037006a1c2428586af006e019485281a5006a142c284908b00a61c24118804103e242642fd85f70bbe0ebc1e5c9371bad0ebe0cb818f0a5a32bc5808a6906fa45ec873916680830f1c020840108c108c601b80350a1603ac2968d5081d700dc01a806500a61c24297852d046218f407590a50a16069469582d1213103ae384863d046200dc01a806500a614bc29687010dfe34ac2848d1101d6118c168c04103e108c601b803500ca1c2429686db2372142428588090d5e17dc075c63d176e11e46a7403781d614b401b823107ba2a046a480eb006e08c41ee84df1b7908c6075870900ca00d411881f1006e14b422f84610dd217dc0d88b610c6e0b42118c053079d010620e8791008213e4114c229094a128c6fd42299b1e127c6c540eb80a60f3c01a80650e1203ac0f8cde1093e13e46ef40eb8a5e1c24118852d0a5e349c01a81f1092203aa0f8c52f0e12014c0328035045200dc208858b12b6257485b850702b207c2114c70900a6019401a8037081a14bc4ae895b0a5a349c2948d71075e08a426384c5128606a40d181b3024a1214283842915910ebe2978689046108a6296852f1a4e1c2401a8037081a12440f8c231006a03ae289875c806f0194029852f01d633940f88421006e08a41fb83fd1af508a66f683f91b0107c62c5852f01d6019402983ef001a34d42978ce52126136c6f040eb806a019402987090da6063c36383af07820f2c24781f1127649fc24b84bf07ce42dc2b384250792426461c81b50192270c1ea8cfb08f2337c075850f194e4bec9d791650b861e0c2e0876104510f56294880d07a9125e93f845f08ca10940d894210acd07c61d780350796123c1e0806500a607c421083c721261074009927f08bd10866f083f71ba507c60f883cb806a01942968ced0796107424b84210b16480c24944218a5a33b401a83cb083a108424bc52d12951086029858b244a0fc21e5c52d079633b21d7c0350a5a0ebc6768421083a0f2e417858b00ca014c1f89203001a0f2c249cde107fa35e2210c03500a6108428381ab0d19108601a852d075e25a44b580530dc642dc2c5845e87ab33f431e8cfe875f01940f8813a810306ac22c8506806b02042958065006a14b469f852f1a5a04ec3db81f187ce014c2d1413b898e13140d886e908c9026618c90aa810314ac2968081013204ec6a24099810200d403280530e1202641de893f07ba0f9c0f8859d0a7e17dc0d181c921321324292841f084210ec37084851286004c1ea435fa386439c1d743458a6e159a139cd1708ee277a040c065006a014c38485190dfe46e485285150346020485880990992199c13983dd0b4509ce297852b197a2c3453b8c6f1a5e0424188819d89be1e5a040c1a5034200d403287090a5e14ac0cb818f0d8e14b46928cc5162a274c6858a7f08ee11e46758d41236642742fb873721321e145a58081022a0d7c60a9131192502062008b5a806b0194295852d006a02040ce8d450a321bfc24b91b90022007c28a80ae833b14b429580810277307c384408180ca00d4040870901320f7449f852b0a5e02043848065006a02641ee8cbd0912065c0c7819d0d8e146437f8b0d2372272c53b810923661ce439d87370f861c8c3c284a701b204e41d940998a5e14ac04c81a3034a072426586e908ca32f46978a77161a03e608484df19f1026685286d90db61bfc2659407127d020629580990e12019401a81f1027603e484582730a56) (ReplayFast.packedGroup 6 0x331c9568dcb027501f622f8081213101de0ae802b006a1ad4314854f0aba1b6c0cb86c70a5a1c04284850d0bbe01f423280c9046205a46648077163105a601a86390d9a063c363852d02d22c04657837d0762466c88b4169806a17240b4423193b2353c23c8d1080fb142401580350d6a1c040ae850d006a18e4366852b032e063c363852d00fa15742a785df046209cc26f8de084e714b4543836b14d108c62a783ee82d3379c7008dfd229a12846c8415d805600d4314854f0aae1b6c36b86d902b20f740409099083a05740b4803501f24de46f0415d8a7200ea0acc15d08c900ee1ee84ee805708c40ac803b005614ac29682730a160b421f3c52b0a5a0b46662832b14fd09ce1188159005614ac29682730a163312139c6d100761b1c01a86390056056411882730cea20143c6818f076509ce295852d09be142c53f42318a5a08c401581590a5635142868b1d007600d431c86d1031e066c3638a8709be042490c832b199908c601a803b00a6193431286290c4e186493c8651052a056401586390da21b3429586c70a5a08c4284850d05a209cc1f385f70b622c642e484790d4237f46e1899d102203c48dc87ff091a133c4f986750f7e0c643b785d487cf143436885290d8e14b437790d5074e069c56c8ae9159e42949918313099e0d7e40887ff26790b4601a80530c9a189431486270c3249e432882950a5614a429682d10dde36a46b58d6301e212343df876f04fa09fc17083711aca0b346b342d182b208c4284803b005614b42fb835f23720b441f384df021236c21f3ca8308f226421afc02b06be13aa1eac3130ff10d7e1af8159046214242fb80530b6200d401d864d0ca200ac31c86cd032e063c363852d07aa4dbc1e3836306e226cc63f43d588160daa1afc1590462142401d802b0a5a0b42118c03b02b200ac295852d046210d428b835f04e508c602991e3005600d4029864d0c4a189c29482310bee35a437742318a5614b468580351a82487c118436b8a5a08c4541435f998a4dbc53f42d1995e34449b78a6884e714ac2968b150a122c020acc02b02b200d4139921705a2112429342d18aba15e4295852d1a7e14442f34273806a15cc01a8159005614b46a5852b1a7e18e43668197031e1b1c326862904e6343420e85110d4e2c5c64a8371078e2a02139c03502b2193431486270a5614b40158d3f086a149c3a1907d0a5a00ac0ac8d4b1ad20d7c2fb8d47046317246f341598a5614b40158d3f006a14a434485130a1e09cc0ac909908be06d406480812832360c89341598a5a14ac69f850f1a1a01042898b17006a1aec118868912d225ac93f93c30c523154283810d02b247441684273806a15cc295852d005634fc01a82310a02143c2898b170d1209cc168914d058e0d7464a83d518aa0dac6e743d58a5614b469f84250d1225a44b580350c920f542b342738a5614b40158d3f0a2609cc58b43d58a5235a494842d1806a47ec6c4427382122a02118c6bd006907c60af869506b904ee35288150f1a0ec201dc02b1a9200ac01d803480fb350c5428ccb1636142c01b8d50807714ac2968d430a121434687850b0a5a2c6c54286390d8e354498a8c1a806f0df41e3402b806a14ac294802b034a06d40648037007601f485284e319ee277c139847b0a2a35642fb82d080fb14ac6aa403b806e14ac01d807d09be2a2203ec52b005600dc01d807d19e60f7406489db006a18e4368852b031e066c3638a8903e231d418c813a83e318e4172863521760c2409dd0a900ce2e8203ec0370076136c295860d151100ee01581a5006a4294271803b00fa15f407c843b0a2a47cc3d2407d807600ac0d290a5099e138c01b80c900fa04ec0418d7882770fe46e9407d806a18e4368852b031e066c3638a61138208c48548067170100ee01581a5214a06d401a852908ba12e4a0c86ef0d5a48c201bc02b036a00d42948037283200ec285923080cb0ecc6198672807700dc015803b00ca01f422f8425077e199c0da8529006a506406480530c9a159c28993a480fb1b8425f808080cb03240da81b10a521bbc03e83bd07ce0f7401a80650ae642da03ec4cd0a0a117a032c94f127611dc41c403b806e00ac28781b506bd00de374802b0362117426680350c5248cc374802b0362117426680350c520f04265845b0bee032401b84e3272100de2fd85ff006a00dc2fb804124fe25e423c8838806f253c1ea402b806a18e436886cd031e1b1c01b84cf03e2019403e802b02760f74230909d077e1074212894f14da347401d862907ab15cc2b3403b85ca31b418c93570cea04243fe8b030fd2144c68f84d70d4100ae1ea807d00ca00dc277803507ba118484e84650056154c2b289790ca611e49f78838805700ac27c86408057109c1df83dd23120fd401a852d02564e4c2f4851300561aec35e93c3022a102c6f38dd31b9e36ac6c490d3006600ec3cd8d791b3e1d4410e82b527910f5621a807d006a04ec1ee8461213a487c1ea857d20f90f5621a84d71bcd0f2e2a985650c990f1e626916680fb0194285803700ca00d428484e301f201f46b4835f806a14a4168d419246103e62be83c680cb019484c84610bee0f749c8803480cb019401b80350a560efc09d84e307ba25c407c846484630cac65242298a3248c20f8c5ff07ce119209dc07d08ca)) (q (ReplayFast.packedGroup 6 0x268c036898c8b6301ac03489fc8b432cd44d68067143d1676335930e89f30f547a344e587ba1392122c2450d09110e2dd84ff0861027604e85bf04810b46316849a853b13e424d428b854a0adc15d8eac836706cc15182b51fc506ce764829d1d61053614a935e8087010c6e8818703660e9402183951ba1010e07691fb008636340d983a5074e0ea470182b905a2368c018856f051630f43a3875123c237fc34f84a3188223ac61f8c371bf247bc6df80e90c3a0cf40a6428b86c603b437386df186a1b02021c1b301da0a2c0218da2851703b48fd828a829b05346db428b9c060e940d983a7051636fc14e836301da1b9c36f84431bfe1b0434f83b7849a2f4a0d9c3b71c0606cc6df91ef1bf203b42ce921d0a9e08122cec4a31b190ede8fd80ec836706cc2ce42d183e603b2102c445229d06d63d182da836716c40d98dd1036a36a41d283a707520cf491f41b5849a091c2d98dfe836736a40d981b5034e06b42ea8da3040a0b2c3f282e104360b446ff85a1049216c2168c5d51b4608141698e030ade0a540768da9030215eca1583f501ae038c9ed8d7e840b03b46c685d51b4600c414a85fb05a20b3470187d70ade1d1c2ef91d71b6e03b401e8da90b5a061c222915b016a37c404383b704090b466d18da9036606d40d381ad074e1f9417082d08bf7475c6db85d51b4603b412485de8bab06cc0da81a7035a0e9c16485d48bbf30d46ff45d590021f922d9d1a11b6d16c68eb8db68b430e9c59742058ed2074c30e80e90a921c1410292728b3b43846d1458f8a6a46aa2bec62f052514de13090ee8a53130c1f9450586920a4a273c6f70f0e1e243ff87f10c1619e21d0c3a1023a1cca260ca8f14da11ac53c44a783520d7224bc6f5092705240b244918cca0c1418382870671123e10f867884af095c860448da756204a04bc23d012e4e02231c4fb092911761e68eb488b707ec97144578c6a0b9221dc5570a9e167a214c85710aa00a2213c48b2231108609f81c32169107633584ea883703c42ea440383864bda1f4c5610aa6179a1f3c3e7181a0da45f043e786f60d9464743d583c23abc7f682a31dad0f1e19492dc87372a541938cd686d70dac68784d314e10dae26884df14d10d062aa854d0b3d0b1e2ac85510b3d09f62ad85530b3d09ce2af85510bbd094e0ee9184848b42c4842423198c2492496a41e9850a0bfa0cec5750b1610042d140ed833a03b413990e1074a35dc07791d71b7636bc19e8230833b43846ce819d1b9a475c6d78249048a3792076c29504e643846ce8d691b520e6c1d383a91aee36ec1638bb517ae03bc8eb81051b5e0cf41a082531b9a0b2c16981811b8e37a4556821b0ade18740df81e902ce1d1c39a87690e2203b413e42d184362cba163cd771b7643846d482e11b8e0b1c6e682cb01dd0b1e139833d16c509ce87080ef04e636a41d283a9247a36a41d2819d1b9a35dc0c08dbb072a0b841658dc684e7438407783a7074a2f540ce8dcd21c236746d482730596371c10d8b5684e70e9c1d28bd5033a08c68ea8dcc833b43846ce824d048e37948d08dae8337416c76a84a120ad065e0e181c51325063e00b8e0682d3038c13a415d881644f20acc5b5027715c430985e080fb10f401e80ae80ef48240f540658ff619ca020c1c90a7d00ee8b686a2806f469409e403587521804377402b8a5e019401a803b0a5a1b1c0c781970a5e1b3431c802b00fa14342858077099e00dc57b89f116221c3c54e4037807601f4286850b027600d429786d10056133c0209279006e29f453d8a4f0ff20f5418490bb148100de01a803b0a161b1c0cd818f032e14bc36686d10c7200ac28680410c9a19440ac8037078e0d8c4d993fc82b334f4661832b02b104ee01a852d0d8e063c0cb852f0d9a00ac09d407789c601da03ec07d0a5e0196015852b197a29dc0328d2e80fb00d42b9815c808300ec01580350c721b342978197031e1b1c284807d0a9a00ac955804082bb00ec286850b005600d4366852f032e063c363852d02ba05a409dccbb161634ac31c813a82d300d431286290c4e157401584c903524aac283415d8076142c3268034827700dc53a407d995a342401b8a6680ef32ec6958a75006e2c2a029c077214900ee01580350a5e014c03e803b02ba101453c852f161e14bc69a852d1a4e18e4368818f03361b1c084815909be0c2409d8d8f18e20b1c85d415d8076014c88f41598212137c90c403b805614bc03e8b0f006a18e4368818f03361b1c0ac84cf1a6a29e4084803a82b300ac297807d0a5a349c6308c7114f204ec2978a79161e04240ce8d3482770c545ca407d8a5e00ac2958d2d0a22144c02980350c9a1574313862921da1d0a01dd429197d00ae029802b007600d403bc6b50c99019619580350c721b440c786c700c900ee03b803b00f90206352919b273d01f6296852b1a86331453f83e709be00d431c86d1031e1b1c922403b805600ec38080350c52153c2ab86db0db205641ee859c807701dc01a86290a9e00ac36d86d90a5614b469f815907ba33cc01d84c903622a2484c807d09ba36042018de080fb018483e8492807701dc295802b0db21b6c01a86290a5a34fc01d815880ef00ac01a86b50dae1b6c314807d083a1b340c786c70a5a057403b85271a9618e40404077805614e403b40818ca2) (ReplayFast.packedGroup 6 0x1e3446e88c5226220ba090c005086a052c19d87f90a36054437c885702c902ee4bd80bb12e61c241cf8005077a0f0429586830e76214c3ee8781024223f4172896b091609ca090c52b0e12214c002873b0e8a1cac0c4812110ca0c6408e936484e72d54090c4350ff1036e245812081771b344a8897b04e625742338709073e00144b9852b0d061cec46e885310761b5405d84790e46036c0e088648d9b2544366895d04e71c2413989730ee30e7c002873b26b509ce2f6897a800b00144bf40af889a09ca002c005015e255428b88970f76258401383bb002a0efc4338113021209cc767844d1d9909ce1dd83bd1d9502be05789750a1a1fc2057c005015e470421a87bb12c20eec1df83c1082a41148238941091609ca057c0050f76258441e846d086a008c1dd8015077e411420a87a312e9001601180150ee200144c58519015e00144c5850b12ea1dc44aa898507760ef41df939912c211ac20a904484e7138c4b640058ee225544c283bb077a0efc34c85c904e600149cc896108d64142002c5630aa21a6432683c10ee209cc1dd8955130a17249e78023002a20f405784790a1a060c0024771886a14543fa898b11920e1428a898b0a1225d443084350fea261446485cb031606ec43342e7907620dc29588550ee21c4443e82e7029609dc8bb891290fb224442a883b029220dc38846d1877a0f0432e86d086430c8419684388e770ef41e0865d0cbe1cea430c6f30de22612427c52d0a56259a41bc0bd0176213a3c4c3bf07821e223f8c43526751b9e1de83c111ea0b944ac46d18cbe1b42214c3bd0782197432f86e68313062421487f090130df424b41898ac615441dd83c11012060c41b85190c9a0622404c4cf077a0f0426381a3265a1b6401183bb002a429440490bd0821215e67088909013202449e4855873a0e8c14588dc90a717b42f7884f92ba119c46e442989a210a241bc97f09be2192417c26d1075202643284e112fd1fc62b185510abe15643f8896c8ff3224428d89508feb225c28b89548fe3137c42d442989a6219a00ec027003a008c00a88430a2e10a23f6c1bf029205aa0d7c1af0ddd1f960a983588fbf1a9c29247bf805e15b486281ea894f0a0c18082ff0dc2129a3dbc1c323191e8e28680ae8ef316144cc473387760f045ad905c8da71b8436046d192020b944b7415182a224aa366c3bd077e4e620a8c6d102a224d40138015077a0efc1e085150dfe142c48e89270d9a246c8dc84e3273214644298113124624849ee88828d9b054449a850b124e1b4428a891d077a0efc1fa9399124210543d14427877e0f044734189899e206a0a8c92b0d9a220c28b81890d9a220c28689270d322474213892f0b921b4c49786f30516234c1de83bf2732054441b46d384e624bc48e83bf20d22482213c6cd11062474286892703921a642b18551077e0f043dd8921082a1e8c989892312621934245863d20d5062636688830a1a249c0e481890da6247439987bb124210548b887a30fa24c4c3e488531246109c49847338d9a220c369891d0a1a249c34c83bd077e0f0449782730b9241a449087a52732248c41b848b08f241ba369c853038202a441b46cd8d9a0a2c46983a30f7e24c436986f10fda24ac39987b70fbe1de48d188b68f6f14ac28489268e671f9436683c1077e24143538927029224c437886d30516234c1d187ed0a56205c3db87330fe2451c49147f1877a0f0417288f1023a214a366c3bf07821a0436647ed8516234c1de83bf0bd617c422f89208f6f0a2c46983bd077e02ec06087b7106d1efe0b1933a8f770ef41df82a08f6f4e64490428b8f6e0a2c49a87ed0f7e1eec4978467124215442af83bd077e22dc1cb85e10b9640b4819844d206d1fb63df87b7051624d43dd892f0de6220c1df83c10d4e249c45b85cb03161f960dd88528f7f0a2c3db893511060e1445b47bb84da1b423dbc28b1106119c49086d1004e00541df83c11256145437f891d0a16249c20a87a32372138c42981131246042476d47a387760efc9c6904485171b4413686d1116e0a2c49a892f08ce24842a8855f0bc20efc1e087a30d4e249c054891d0b960efc83447a3916e24d449786f30bda24141b780a9123a11ac93e87ed0fd21c3a145c6d1077e144c49388b708ce2484136892f051602a448e85cd20d10a2e2a8855f0152178a0d9c28b03651c9e37b80bd0e4d1e5e17982168f132184353884e8ebb0ef41e0811d023e1cee47e82e512d51c3e2e591c48e1325fc37b897a8dcf21f417288888dbf11b44ae46d3877a0f0432f865d11e20b9449146d18da2008c00a80b08da324ac28b8023002a02b2233c60308cd1b36482867f0d4e249a233c3bd077e034c23342a18bee117a0b8c17105b90a7e14f82b703650a7e14f8e9505423a1a14fc29f05723c6a363cc4709c228d2357c50909351a8614183388d1b0da48e244f99d5e13e206ad38901a90c961928b4c8d0b19ac995464f85ee4bca322cac713ee043451b46439906190c56e837d193d190e1b38cd48c833d1431dc4371e7918362a6864e824b049429a80fd0c1a429231bc1032161186e314849a8c1b1b64264460ba04a3af425290288c03402424f900e8bf711b45ca45df8c3a09fa1c3c33d070e08da2ead08504d516ce06490a68b63433c2cf448d891a1a822d0c5a10b62))) (q (q (ReplayFast.packedGroup 6 0x9247d740378cc2036a011d1a7082d0076388873502cd00560fc84a6800b054401b8121107620dc05781c1002a008c4a8850f12e60074489868b0eba001439d885503121be4195933111d2009c448934d11fa0b9c88740278a56009a090c0370046254405780050312158c2a8855f0ab202a444881510df24dc446240af90ca00de0908014804f042401b401585160b1c44d80af004e0eec00a886b0226042476742c78516260c011851712ad0a2e14580050c7a02bc2b185510c9a212c19b901685170b1c1de83c105ca0a2a163c3bd07820b94002863d015e158c2a8864d003a0efc489896b0d4e41c44b9428b815e008c00e8005004e00541df83c1051618f448c895712de21ac353851712ee044c76f889a851702bc2b185510c9a1a0a057c023003a0efc1e080af051602bc0118005058e18f421342c7815e158c2a8864d00460eec1de83bf0782448c82c82c709160e7c4a387a512910e7e2b185510c9a0eec1e09059015e0efc1de9123058e122c28b895d077a0efc1e087a512d50b1e011894d0a2e25ca057c023003a0efc1e080af0fbe2422057c5630aa219340028027077600541e080af20b218f444d811310d6042476840af803a0efc1e080af073e1482057c3bb0ac6154432680af077e0ef4891801d000a009c00a8509058e1144245888d022610a43c444518776158c01385510abe156400a88890226216c214c1091dad0b1e1de83bf078212ac3d286e712ca221c9b48858815f0b1c00e8005004e00541de83bf078218f425189190d4e25dc245896f0f4a259408980ae858f158c2a8864d0046001401383bb002a0efc1e09047209618f425189571d9a119c089428b8a221a9c4844023803a00142b1855107760ef41df83c1058e1eec011864d05161a9c48c890b0c7a448a145c2c70516158c2a880230c9a10a438087bb086a0014292908b08a20eec1df83c1208e412c31e896512ee11a42458723128911460118435058e0a2c2b185510c9a1eec002855f077610dc338863d0bce417a214c023086a00741df83c112261a9c28e4023858e0a2c3dd8435003a0efc1e0842912261a9c28f911d0dbe008c2af826d04810a2e14583bb077e4112145c01d000a158c2a883bb077e0f0414584510d4e142c32689190c7a414a228c2c70f7600142b1855108a21934338863d0d070eec829467192ee10544b24451851610a628c87f0851700741e083bf05160e7e353891286bf197c189867485170b1c3dd8973082a2572139c35f262d02ee0a4837902c9007600280bb04e600742b185510c9a0a2c31e83bb077a0efc1e0865d0cbe23dc89187a50dcd0a2e0a886f103124c8c40887ff10964cf200ec4290ce20ef41e082e504e60014378868105160e7c00e850d111214b422887450bd60ef41df845f0d9a221c44a85f110f209b441988430dba21ba00ec3bd07820b9400e84350ac6154405d864d0a4e13a40c481830e6510a63388005051610a4286873a8ce309cc002863d003a10d42b18551017619341dd8525030e40a41b4815088a31bc43a1401d800a09cc3788189077a0f0422886830a1a1b444a6863d003a0b944a4865d103219c43e8401d8da209cc228828b000a0624479865f0de2007418c933d0ffa1fa438446d188a2145c341c0bb06760eec13980050c7a05441b485630aa219343fa445188a20a2c448445192a2144413980050c7a1a0c34085630aa202ec326839f077a1cec4b988fd0a56052c36891710daa25ec3dd895d0f9a114422790628f9b1bc4340839f0e8a1d0e4058709a646054236ac73b0de2062442987db0ffe4cf418c88648da318f437886810ac615442af85590f9a202c352836f11891a0e1de83c105ca213c00282730de21a042b18551017619341cf83bf0c7a25ac39d89731032122c3c0906b20ca1f74228885312ba1eec4bd442788ce255a139c0bb077a0f0413982e512de001421389771032122c3e887c9223221aa213c0bb0516226c286898284e702ec145889b130614344bb8005073e1a0c480842712ca1b544ab841503921b440c483bb077e465c3e887c901b625bc139898726264d744a24273873e1bdc13946d581760a2c44d84678a2e260a213c52b0da206241de83bf0782119c3dd88e3130e109c37b87dd0f96036c3d2896e8d070efc1e0867d0d061d0c4bb428b81761fe41458982884f17c42f789650f76261a145c0050176109c3fc87090daa0a2a384c6830a1225da145c005073e02ec21387f90da20ef41df83c10516259423387bb0a12238c4c387a5109e25dc2f787d512dd0e863c088188517001405d84270ff21b440a3850912ee0e84471870905150e862978147073e0ef41e085f10182205c3ee8781103225bc172890110d606ec1d047f986e200140b185630aa202ec326833b077618f43fac39720511c8e271896e884f02ec3918681084e255a391c0bb000a109c4ab86f106e218f4352880b102a1ddc3c6917b0516235c8d188ba884f058c3f840bb800a02ec21381450fea1c8c0a847f58176144c28588908dbf1b7c41d47d5a68a20623d1c1c326c11dc637c832b25c11c8e37c870986ce059236ac6f902a11b361de83bf0bd617b422f888684e717b49ad40bb8176048601180150a32145405a40bb92e6048405d895102a2001437c85630aa2157c2ac87bb12ba465c3b887d50be2) (ReplayFast.packedGroup 6 0x4ee0c3807b8172006c009818d036a09f40b5822b0276051c2f1807a8277052c09d8519114d06d60ef81dd027644fc0a58519122106360b5814b027614640ef81dd227e0634488416b829605ac09d418d86ca24a20b5c5191185052e0a5813b0a2a49d20a5c8c30296077c0ee813b227e02e411589108297230c0ef81dd027644fc0a589030cc21a940ee81df027644fc0a388a08297223c1b686a5114e051e0ee86cc8277125c338816b017209440a3813b0296174423489068297125c09d81470bce077c0ec801302960fa479b8fe103063b1c15188e5036a409a0a5c4970276051c28b89108277051c2f3816b017215840ee822b029604ec7de414b81720944137816b0bce02e411586710ba2038c05485590bc622920a3c4970bce19c40b580b90042004c0a3887f045602b407185590bc621b20a3c4970bce19c40b580b90296240c115814723461df43bd87770e7a1d9440581bd08a620d4496818d0d05052e0a584970ce205ac05c917b0f061ddc8d192750a1224420c6c01322b616ca0a5c16b0ce2179c24b867501722204445887f0cfe08ac8c1814b031a1df43bd877711261e043b2878309ee46a41a284130b66221233ac4970ce219d4492890f0dea420233ac4970bce19c40b580b90cfe052433a89030456468c3be877b0eee1cf43c08765101606f427b8453106a104c49685b30d0746a448f46758292179c33886f502c9125e2f3867103be07740b383590d06054c33a86ab11f2125c43d46ab83be07741ac815302d602e433a86710dea05141ad867d0bce07640ed81650daa21b40fd86aa8dab467c0e188408d4b008400980ac8ceb077434188ef0bce05ac0ec81db0d4a19d405c81fb11451a960ef81dd06b2054c22492748bcf19c40b581df03ba0dec1c285e70fca2202338c16b03be0774499867106ca0de448b87e5113119c6338883f02d602e40ee88a90d4a07ec47f8683122e08ac366c5e301c638d2352c16b03b215840ed81dd1de23d94124813b1f1519c692880b8868b1bd48b2917b106105ae1a286710d9a058c94c88cb116a22c446186f522f606fc34081470f161e14284873d0f021fa4352816b1182128c27a46cd868a21cc28b88c2882b31dc49443458d9a0d1420980b904a21b4413888b9118216cc20a88bc8da302e4128826e8d9b22d433888cb11621bd484088c30a1a21ca1a2c8c30d9a19c445a88cb10e622c41b481df03b602e444e86d103f622bc2ce88bf000a159401285530ac2156c28b850d09360d14460848b205d1b4600285650aa615840ed855b1f0e145c28683448d9b232c33881632532077c0ec88b511621bd48bd86810f161e0c3c2873d0eee1fa48de91430d4a0414153863905b622b2338c8cb03be07741ac815310e619c41be88b48ce3077c0ee835902a6059c33888b48d573d941248ef08d07077c0ed81dd06b60d6437092fc8ceb3d9477882491f1501ee03d81d903ba38d470c82490c2639922f1c1d903b607747b2821d1e05158e2b285530ac2156c4234559817207741b7822b1c6914ae10f8ef888a31674274442983be076c2ce93f484a7035c13a40b9817214ac45340b98852094c136852b1072076c0ee842904a617e413581ab0a56077c4618929017211444c09417122225f437c9130817310a412981db0bf2077413580b90a5624a40e2878b0e4a218c03380d888cf505c1ca44518dea504a129c55908ce114412944678a56253c29589790a5610a423393f284a715642b0842904ea031c12986e30db6154c2f1852b0ab643a436080e309ae07640ed8bde8ab309d429585530ac2156433a85e112f210a42958563118614ac2e589808ac71aac34180a90ac51aae0b386a981520e5a341c1d903b63cdc7c5821d01c6399233ac50f0ab310a429580a90ac624a429589790a561bec4b88493111d14ae214852b0ab209f2338c873092e23022b1c3630ac6198445a888106da240a330c66110e60d9c458466186ca0de443f45fd8b3a13aa2f3c8b512660dbc481456383be07741ac835b03561b8c129455f8026154c84945598042004c1368517015914ae29584288aa3154c2ad85a28a5741fc136827c8a3f0c9ca02446781a6180c12944298852119c228c18724e910a6233846908a210a40b3839688d302a4137442991c2236446884290a3e125c43b446788ce154c2b0921511b623442348877037e119c2e184290a2a23848ce850911b111a6233846907d2147e28b88da88d3146446d446784de11a421481d908ce3cdc455856101523ccc46a85cd0ba210dc46f88e11e6201e49554469a4ea21dc234845111c111a621488d10dea125c46c81672102233a233c26f03b610a4455846904923e2c07184671cc911a6137842903ba076c7b280e31c6a119e10e889e885322ac468836506f60dcc46788e108522332229c6f30e1d059e0af816688a3145446d442983be07741c7913e884f17f413543f78df203721e9c6ab0d861aa21e0c3d30f521f1422986cf25710efe00280a5029d04f632f811d0e5e1dcc3ff813d25da19d408290fe877b082c2a2827a87770d741ac85bd24c10e7ea06926d22a90b9e12d8270858f28dc2e58a3a8517060c04a918a831340fc0c48e6707ee39aa0c4c3fb07fa40ea0b3c1df03ba1a541b0415189de3182090c6fb2219036e7908f23089a3c92057cf272032)) (q (ReplayFast.packedGroup 6 0x42523aac53110411bbe29886ee836f14c40db47438de24c82031c1bf06ea018a39dc5310c5a4ac239ac3f9089a01246c284808e67194c863864c8e2300cc07187112199151e2a385450832001c1eb45338066038c83c80b08a6344cc29885331bc51c8e208858b0b3d1c4600b8df48e1f15fc183470d8b16104229ac5570ca514c6298853522751c263b4841a8dcf184c12b431786320c5c90746df8b160fca36ac613218112b625690d28d4b1a9457e45e78386179a366cbad0c7e2eaa355c00d1bb91a969ce8ae28d1b44a44f5836913d91a1601987a68d07283c26f8baa8ceb1a14338d24918c11986693908314f118c6149828f057a45ba30fc43f256917a615d8eaa8bcf047c8a945cf8b924d1a2b3c0e91139158e02d89cc828f4d3414181d9028d156e179866c8aa73ce41538f1489cb03440144485841e442a132c361036e09948a544838dea17441bd8f9288830524884861f18b510a692483c9283d105621e90ed0a9a41f21e9d22107ad0ee62ad858d0b16017c01442e9800a05820a5c6f902960c4c32f82e8862b02449be430fa5561a9a016c02d0881001600290b681d70014075430b800a12120a7c005029d093e0029192832700140c9422f800a3272111c00524fd07fe002928a8187001406141fd800a3ae20f3c00516b107960028822816f001405b41d9800a42220e7c0050bd100a6002802882d700142b3416786fa316c09dd19b07a503a605c825104de05ac00585650aa615842ad80e9062a211a074c00b004a073c0b3816b00f60d8c05c85530ab622d409d80e910e64fbc0df83ab0f0e1e0c3b98761236e372445f88bd09ca168a0b3c07b071a0e3c0b388731196230440488b4839f05ac005807b06c622b418588b502760e544398167037e2304031c3ab00c61e2a0b5c00b03b6077c457859d117e158c463800b065a136409d8873116a06ec97b40e980f604ec1cb40858db246e2031c73d02d5009600581db03be02e40fd88af0b3a22fc128855b108a00949a988c70cae136403d800b118e0d8c1a288b4804b002c0ed81df017207ec457859d117e211403d836304a20c24138826f116a231c11181c3276d004e0e7876c8017002c19c80b904a201ec010801304e204ec3098395073202d404285150c620c3c47d400b80f60d8c05c825103be07642a980210ab607740098295001609c413786050276035c03182cb059a07940fd80b5004a093c21a8f0b1dfe3a14788875f01d21d8493985a323521db41fa81cf8f661202012c0b9045607940fe81fb03fe01ec03182cd05960c24128827104de04ec005836303be00840ed8013016a073c0f3859d044608bc20a802502ce240c48693b7122900960108013016a159401281d9093a13a47af844516b508be03d83630a2a21a444c89330ee22622111c4cf238210a20f3c07b11da0e3c47f41cf8042004c05a80b904a209bc071822d00f60b341658683052a1a641cb816703ce088c0ef81d9039e3c647b08e9301d249cc3b58e27005a1c32111c0b9045608bc03d82cb052a15940ef802503b2173c2f382231d0e0ee42418e8e8bcf01ec16682950aca077c01281d91e360ee47ad84838cea1272111c1df03b2075c2228f1683af03a430e81d683cf209441588091059079603d8063059a0b2c18480b904a209bc06b827102761814005829503be076401081db03ba004c1118eeb1dda3bdc7418efd0eaa08ac074861d0ec209fc6e480b50eda10d43d9848280c7002c34180b903b2076c0ee80631dde3bac11586610c620c3c193884880c702e409d868300f607ec031838f02ce0214318887b11fe202447c4085817209440ef81db0ab607742f34063817207ec128813b00161a0c03d836303be00842ad8013072e018c9a9865703ca02d428a8429010a08ac4268903068a2452042c1d903ba3c0410f808483cb02e412891d880c702e40ec81dd0c6223b4424822b064e3c02005c0b904a209bc0f38683052a02e403d81df0042076c0ee801301c61a3416582cd027602d400581e51c8a3a047188e3f1c1e018c30e81ff03f608bc11580e90b3a209c0eb41e583ba09242228e3680c702e42b281df004a076c0ee8e451d0238c471f8e0f0c3a07fc117822b01d2075c1dc88291cfa059c24e400b80f60b3416581e5052a02e40ef8553039e076c2ad821d0d4a08ac11682490ce23e947b88e9d00c604cc30e80e91f4609fc3b685a30016101420583b51f191a962a981db0ab6077474b8f6f094a3dac2d1840b1ecd1a360ec81db03ba3dfc124868d043a08847b1468d83b60774719821b1c511a0e05c825123bd19d60ed81df035d19c603d8363109a2104428838f02ce06fc434919d10bd198605c825103be076c2ad81dd05fe4d4c0d486e106c22454196884c8bcf0bfc9a981a90dc20d82187c0b903b2076c0ee81fb061e179a318c0b903b2076c0ee88ef10a207ec18a85e79ec63bba0d7c59d066d06b60d681ae88a70dbc22945e38dea1a3214fc363053d169e4e4920c8b2702f48b945298b2614a2231c63108c5141607f850480fb025403e43ef8aea0fba0f4c12303d115661c793b289ef024c85744978056376a065c00504a202e4065430d861a4b22234cd1b1ef50fa60dd9166868b0cac96841bd8dea4c8a0dac6f125d1063618c89b482d706fc2d3414b8df24aba0a3c6e1060d) (ReplayFast.packedGroup 6 0x3c141258f2d0b5a3bcc07188bd01ae4a6c79d858500020c7c79e843701190c7ea0490ed012a10cc054850f04170e641cb82bd111d000677980471e3e43f451f8b8516d60b7c195820b24ca0002189ceeb04963bc2046c08d089a1ef437241d18e3a09b43da8551063e232c0e881f90b1a44f4890917f1b5215a42b98045002e016402a8611107a0c4c17987a7118a4f4a189c0d7201a417c11082b10e9108b67d8824720010746465831f0e3a1ed406b80df01ca07442c585a30ad215cc0768fc71f2e417c12393db0576409c14a875f1da9074606b90e10f6a1c7418f88cb005e0744461826d281248a494d93cd062641047e38f97076a08745a3807316fe08b41158715089a1c145b287532092039c3bc809508660b7c318888e86274f3401780611efe2e140398b6b0e2a1d4c8208f97201a0c4c3bc48cb863e23260718e7090f3038c71f431f8e3a09b43da855101ae092412680e310f20c7c0fc858d227a44848bf8da90ae6049c022801700aa184441e8fb31f9223247d682f3118a1e9a464c22105624f5a462c1f91b521eec462431f849209343da871d01c621e406b831f0b16168c2b980df01ca03b47b38fb31f924f6414a82bb1d4a1d7e01c81810ebd0c7e124824d0f6a1c7413680e310f2035c94d8f6727b208745c28b6b168e2dfc37c831f22f20eb243cc71d1c6d08fe1f5887906720cdc15e823e918f09247e148c586a222c635883968f6b500c870871d01c609b4458858b2492168c3da88c3118a440c7e38893048e21e481348c58b1609b492490e1117a0ff446292cd1e0a092c43c8f2c918b162c1369249049209347d988791f89230e38e90e1190121e625d8337083a21e23dad0e10e3a038c458826d249232043da88c504da492487088bd07fa231c12488c31f89231e46192cc918b224c461c80111834b5427548bf9c7a092471048b1990222c445e83f91e7609247df48bd9c6e092470d48b19ce20fe482047b5a78a403238ed40904da49821b7c36d11622b4c1b78af280e30e9c0b586650c5e4d4a001cf3d1e76113424087ad0f6a1e7438e800300e122ee7ab849f1ea122e633584e8847b166c2cc81dd0c2e184445982f3002e1d9411e4675874e19ac33a888b8b7a1bba444d3ed14a90d3e04b83a7069e0d344454357874e04ac33581b706ae1bba11fc59d283e318204bc3a7047e025c2de8888916f27fc501831f142522d6095866b05060c1a336c5890cd922c61b2837b15c122be34689fa87cf0f9c63d836f19710db61bc838506da321a456c6fd0d8122ae3e8862f05b50e061b9837f07022bca454d25b24d1228e73683f920863b2c251903c8137026c95d489f8cca0c1a083c107087122762e0816a909b1d941cb4837906e095a3ddc1c702ea02943dd884c906f20dc860489b8b1a202442648998dee19e218ac0390629225e1418396905320a437746378c6e42ea3b2c3a50dde1a3e3b2868e912b17041854893a0b639c41fe905091231b84448486390c6025a1a7c5bd069d22462e08664911f1a5496b45798af218342f0488d8faa02d2445c1b711130bd437748878ac60fca1a7c34f047d130e316912688b3130c22c81b6910b158c1f8488390120842436c6e106960c1a358c6b310d917762ee86b11103199437742658506099243fc055042d21f67958f13054e3a2243dc0a5109921e61828307057a0ce243bc76b042d21ce17986ee8d1f1a3c0b546678b1e199c0b5485985a2206a429cc6510b2334a09ac8531c1e04d473f486f81fa449a436c6b90ddd05fe0bf853b8a760732435c34d02ea0e5a332c6690cca05aa434c5bb0ddd219e26f933c90cb1bbc1b0862f0cd9218e1a681b690c31ac435b86ee90bf18cc34b485ba04239641fc901c90b30c6452a4857870a296a261c05b0985215603d86fd03261b023cbc5950f2d214e09c81311dcd214672493b11ffd10be04a842f016a15548798218909f0244994421983f236a40db81d90431213610b814f03b206da421c84d10862b8a426c37b06f22bf2425c17d02ee06da016c71d00590c3e04985bf22360c3c21946eb8dd60ce2422c8450cc1212694e837906f62a9a3dcc7b90901211e80182bb1d652116798844d1e5d210e1c28caa90831e249bd42b385663ce241fc7d5016120f607280df036d20ee0c884f49057001441548398faa00a241ac835135d1b1e3638438906f1ac43d4412d81f604b241acc0108e2303a419c56f00624802418c56d0ade3ba2417c1cf098d20b60508028905716ec2194829800a1cea413c2a3055e3f6a412c15b1047055c0144821934e11c45ca44c3898641da40cd007026a3b3a40ac7bb26f5154e0d985531d15203618586c49017032c135480980b201540db47fd86a606da3fcc2a725011fd626f918e8fe30cb433b45318a6204ce3f8813902663a223f8ce17026a3822298ce911c49099629882648ac714c42b146858a621a1206ac53101a90b4629882d08c9f14c432740978a62025a2bec5310af900d629880348fbf14c49dc47dd8a6250723eac531271118b6298862c8fa314c4a0c42198a6208623e6c53122a11eee29892868f5314c494847a78a6244523d2c531216518be298862e8f1314c48ca41fd8a6207f207ec53101f91df629891ac82f314c40bc477b8a6220323b5c531225d1d9629890d88ebf14c4850475d8a62))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4206819d06fe10cc20591c121c23d4c7858da10c22185c1258f330a920b140b585610b7610f404a87a7257e0d4a2b0d1c10b3616640b585c10dc2064c34985608a9336843e8862d11750dfe0128001007a166c1bf8455886a1e421bfc24d04920004012840b2382067494d840d007a166c2cc83f50c0a035c1bf843308aa174c16285488ba710547b28fb50aa23eda2a4c0010b36009483e8001004a1034205819d238209241bf85990b3600f4219845507ea181406b85d30a9236a46da85511b65174e7e78fcb0aa23daa2a4c6170c220004012840b2382067401e859b0b3215243d38765032615861cb809f01521b14905454980020094206840b033a47042cc859b007a10cc308822a88ab3f4c7b4821d0d050dfe1268249000200940ce840d007a09b42cd859907ea181406b837f086638e4714855120fa38ea219c6170c2209b40ee91d7012649848e4855d0eca019441e939510450dfe30b861121c222fc72f8d7d03ba024c93091c90aba0d343b28353907a01960e7837e804b0004870871d00ca0d4c6ce843300c2009421a84371e0a3cf41258f2d030e49d42a4840523823d0c2b084548b5f12947a34549812a061c93a84430f4e185c30885992536104421682d301e220f4243850b097a13a2012d0e106a60004012840523823d0c2a4856187ba44ea2a4c06521c20d4c6ce8001004a10147a18f0504963cb48e082c5047e1156169827a87b32dd45508b9517562d2437c81bf0ec61152169c095087e140421642c58016229a11fc5b3000210148e086170c22166c2cc822b0f4e1d940c98021072e02940548175107a073c905422b8dc21704185913a841b20f40eac1d9066d009687080010e3a01941a983f525363c147798f3b011a3cf404a802506a6438438e80651e0a3bcc00083f51e76023479e809504963cb42c2843300c2104477a929b01ae181430b86111b3a166c2cc882b0f4e03c41ec8487072a1a640ea90fb058a0b4c1668f171d1a43f478f82e1047e48ba0eac29504963cb47798585076a16b40ea85d30fc21c1c3a9854921a61864255866d0c620b7c87e821f041a49ac15e908f04563d1c0eb8f168a83051441e448787b20e5a078c09501e1113e78485511e0d10ce1a990e101c6386a13dc0950b36166441585ae804b15840ef80b9004a10cc115888f114103c613d883d097a03c21ecc095014a02a40ba90ed107a157425e837f83b219b2010c0e5002e008404f87d5072e14a40c987a686a7019438e800107ea035c124824d06a610dc7b38fb31f82061c071915b1c6e00e49ec8ea5052a0aec1cc86bd1f910d4e12480650e3a00041fa860501ae3d9c07192e71c6e0874023827f80e61c643d8848684f706a40ab815f272a00a405390f481e320f41b082fb10c9019638e826d21c202741ec863b07b21c748eb826d2392027407185b3067649842de855d0b5200041fa90e10c0a035c30687b9080a47043d38569069a0d4c0a98f2d1e2e01942a084870f5a1da4078837306fe2bb2078c27b04fe0b7c078866d097e3d02032cef3013a3cf41fa87b3043e0194227870506f60e1457340658cae366c01583f5090e1ebc3f185d30d3a1a7c34d837b070a1d140328af08f670fd442486990ba61f9c3d984868f7309b404e90e10c0a035c79d8ef30aa23cf2306d0e11c351546372844d0f710f6638e809304da472404e80e300020fd406b824d07b210d421b8e691f1e407c0c393d9068e02d47f3803905463b321ecc24d0e3a475c13691c9013a038c2d992610b7a00041fa80d707b215443d38569069a055c1a98f8327b23f7c14a82a323a23af22a8c02f049a15b413692610b7a15742d491c923ae0fd430280d70822185c3d3855127b20874023829500e61c5438c87070ea642fc31885d3203a1a641a3860d1fc9154607280df005e02749a490e101ae1ef47c78f830e6a154487e47bd81ca037c930855d269247248eb81dd1f0a0d3441e84bd0cda0d3c11792ef1ef10f66126871d23ae09b48e4809d01c616cc93085bd00020f643d38569069a39622b4c0e50ad10f66126826d24c216f42ae809d2692475c1fa860501ae104471580df0c2e03943d3875f0f6a012c1ec47b58f5a12042268e6887b3161404e87070ea61b941ec86311cba12ac10d866d069e393a3afc0e501be49842ae93492392475c0ee8e5b069a20f425e866d069e08bc9778e4c8cc31134330471da1c21c744638f3e8e3b438479f800104da472404e92610b66038c2de855d23ae0fd406b824d1cd600bc07287a71f22087438e9021069a15a238ecf9b00e61c543838753207618c62c283d90ef212ac16f866c8b5f03943d38569907a158c2944551869e0cda100c02f1eda3f347e8821d0e69074643c8e311cea023473b4001a80643840e88f450e3a09b4000858d22fe015402c801724924a6c87081d11b3a230c3da855128123c1479d883d0496051479687bb25563cf42268ca319ce080457b431f865a0c9c6544001a1c207440008f44811b16bc046423fa4aa1c52000d0e103a23674461871d0f6a502430280d701c618440728f05117a16b41258f2d0002162c2d18569063e08fc2258da70b6618c438284350862140427f84590f4d1c169fc84808c631a640c3843f041610c211fc58b21c208fc796431f9e3e43f4502400183a21ed438e88c321c2) (ReplayFast.packedGroup 6 0x960ba8349072d004e41283968017152c2ab864c80074f8c19c4001804a067400190e11e8a00940098001004a10148e0819d00060114076800a808b0f74022400b8002009420291c1058a00040018025033a1024136800b013a104c20291c107a209ec7388fc727a6091c0ba8f97043a0f62005c025033a03b40018001004a10240ce8e711f2e087420291c1114e002c0018001004a067430b8611080a47042cd859920b63f1c1239027030e08ac3b288b0801716cc012819d0016185c308843504da000420280030b3616640ee91c90eca15a418a815326f60fcc25f819a801700940ce80ed0002009420291c1058a00040018025033a16cc005815527a610140324155814e02840008003004a067430b861104da10148e0859b0b3207748e487650ad2055c01483e5008b44ec82d400b8002000c012819d0b66101402293d30016019611f905a8017002c452402181ca166495f88870c2e18442cd8599257e15a441e87650042073a022c6170c2209b40008025080a470420480030b36166487081dd23921d942b4815326f60fcc5c58675066e3dfa012c00300020fd4870860501ae4a6c07180df04da03940128f551b4a389c7a58049008a44848bf800d101201941698f4e80cb0a5c22682df1b4a12043d687070ed21e741eb85472422150c78784192392193c004833b05023c62022c00321c200940008045086a166c8f18f44808b000c87080251df63d2c6d28f55253600042cd859907ea181406b85511e9e0254032803d081610f48e0842b21da10b416287a70aba0112032c00321c200947a24045816a01940aa883c804b03941368045086a00940fc917f1b520034427880883a34f447eb4025808a10d4000859b23c60092022c0e504da037c071929b000600041fa860501ae011401e840b23820744890834d18c20804017913b20e6419c836844d0e6a120411087ad20321e7411e92111fad080673d8e751cee198473f41d1808a4a6c20a80010b32166c0718045007a10cc00183f50c0a035c0e882e904020d4c10e827e86a73e747cf8313889a120423f921084ff035c302800107ea000c07185990b36011401e843303a20ba49e6802f04fd0ba6001800107ea038c2cc859b008a00f421981d1279a00bc20591c10c2e184487080d720c22f7c7d08fd51bee41cc0398247058a1c5481b85610e0e18b4256906e83a3074473d404581ca185c308826d01be038c94d80030002166c2cc83f501ae00940ed81f9224245fc6d482df001a011400b82e9085e20ac3d382f305f219ac33284230e7639c4017900d1fd6415c1108299269e106a174c0e5004a07e46d4826d22fe202402c8019002e44840ed86170c22037c07180030002166c2cc80d71ce20ba444887a70eca23140c9800502c202a41f3902685d300bc302823d20a24104824900d04421cd2012c003004a4f3401780d700020fd47cb90410b0a087403987150ea6457c16f8801066e4032012c8c900070094001801384da4922001c02503f236a40ed800125360ba4001826d224245fc00680170032016402a80130816184430b80e5107a0d3414b8312869b076c21e842e862731848e0929b0b3616648708891035a1d940c9800502c202a40ba83e71e6a21147994013804a09b48bf8059001a07e46d4883d00260a5e21a884e80270094001826d22fe000417480e500aa003494d81db002610fc217401384da45fc02c81f91b5220f430b861100aa006400b85992242076c2cd90e1112206b43b28193000a23140b080a907ce3cb2001c025000611141894003804a024c133800106a60ba40fc8da90b360fd4870860501ae038c06f826d0c2e03943c788b30626104489091c9013a0d5c2ae80450032202405482df047a193c1a6815f0e763cfc7968013000613a4997851505aa2124326832108b9004e70e8e1f1c2e3854711844d052e004c20d42e9a53600940fc8da903b6092412682e9086a0d4c136917f001a016402a881501ca10bc95f8fb9086e3eda1a9c4350627037c13680e51166472402c884085d30934124802503f236a40ed80010b361664189826d224245fc00b801900b20d4c20591c118c2184430b883d06fe4a5c44881ad0eca0ba21bfc0a902ea482c7dd4353804a0c4c136917f00aa016400b8045224200042cc9181049a092494d81f91b52076c2cd83f521c2035c3088617107a0d4c41587a705e60be445e8fad1f4e088414c93d686a7076c44881ad118a3eca189c02501260c4c01e80df04da039445991c900b21e2422280b486270c4c136809c86270c4c012809304ce09342b681f91b52076c000859b0b320fd430280e30822037c136861701ca1e3c45991212392193c1ab855d001a011400c805910120b7c11e87650f1202d41a6815f093a0d4c06b84e9265e145432681b30e9208847fe435381ae1d7c7248e411cc21ed414c87088627009400085991166003413680e501be4724049824d03b608641a69020804b00042cd8025007a1154012819d253610541a9800107ea16642cd8025007a10340ce837f0866102c8e090e10c0a035c22783130c1a0b142a4460d9df23d240468f4c8627092c18985d39e6202347974549800216642cd8025007a10340ce84330c22102c8e085610aba1524050880d2275152601e859b0f21113e2278eea86a700042cc859b004a)) (q (ReplayFast.packedGroup 6 0x372487883ac80e336a46ba821d1b310086000807103722cb4599802113fa070c18e83ab0f0e1e0c3b0829716861be410c830d043e052a14bc00104da0fb4595421f8df20c740e183ab0f0e1ffca0642198002133c8e08b3e8373038c3088071004200042b3826d069206e410c821f082602a40a28399072a14543d28b250cae19ac2178bcd08662fc450e8c5d1561087e0008567045e046410f849105fe4b2c41e4219837201c41368001015212041cc41b980020d2401080710232038c10f86170c2209b410c84230b1a0ba40dc81cb038e0e641ca87a50d1619ac2178296884700041a492d5085e4f948f48402843300041a480e300e20464010826d224208648cc840b238211fa1f8c4670731087e6d48455043e086c6b7407180420004038831b93fa00045a18b330df209b4595832b075a1e1c3c187ff0ec2503459d831b166a4bc459792d507db07e49248dc925362ce218dc00107da2cfa0a5cb3b25aa2cba038c0210002159c136807107e207cc8e385750b4644f42c491990692115418d814b045e0c1218dc6170f5215d40f986112382145484f82c506360b620a5d1af02950fc6000834907e10fe61fc8f3a87e3038c21180710042121c22c91c10a2a0fc42754459800246bc2778459219e44f2243c26d2242038c010848688b300048e091af21c24f92211c02104da00040718219074e108c2c684ac8847000401080e3093908661a49121084615dc20140718c2e18443098295004200042b3826d0c0a166c2cc821903e6471c20591c108b210d433d83491e4e406472993e5005e15b489081ef00e21d2c2d4870a88b3086420591c1238e07cc2cc8021000209b41a4845508b208c421784ad27c911661a4840b238e07cc890847e8433008407184590a8e166400085670c2209b430b859b00e20e9c3098349090e49248bf8411001a005c06282190a2a22e43bd42198002159c117826d00e20e9c1f884e90396145c10c8863072e0d448ad85c08a8f000422c83a701c61664010826d093a12b607282e8893b0d24243d0e10805120628a867b029511fe33d93e488b309b489080e30b360084000842288ab36a46b9821d1b2d108e1a490df080743f472543eda382072c98983ec87e34c4435443ed80022d0c59984cf13fa053e195814e86930d245fc832714590d26194832d1439053e5998b4313fa100c59d4013829e004a11fd1dd03dd07de110821b1c5d052e5fa8bbd167e2f6461481fb0295025e6d4876a80430ce41a481f700420c24000856727de0cdc1d380970a2a08fc33587a7032613ba11fc4cf0dfa13b40c983ec812f00849f780010ace0cdc11f83a7071e0d240fb80970cd61ac204bc4eb0dfa0cdc1d384cf061200042b3826d0b36064c20286ef25360fb40e5850b012e43d444843ed964a0a5a1f5cbf91582018c61143c387da0f0a1a4c1f723822c9401086fd061200041368339066e4fbc15e83a7085610bc35982978dde195c2198bf483ef00841c983388043008413681f7052e0e641cb83a5069247043808509066e13ac33593e324920b94308917f00320b421a4c29706910f0e92491bb07d50d2600082c988462fd214bc0a903ef0d2419b83a70672038c010826d03ee0b240e5870109d619ac9f182e90bea0a5a164c02101c60d2427781f7866e0b7c19c82bd05920b2c14a926b04da00048e0842b09aa07dc13685b32536027410590e326f615541f8434986720af416482cb052a49ac19b80e300420d241e1866b27c609b40e383a70b1a0ba21a4c26d238210ac26a91c105be00041a481f798123d4c83a8e791dc23fcc2b79281005e07da1a4c1c7074e00042b3826d019216cc94d9249069205d422c837e889f28740368b3287874e8c27640218042102c1e14423985628a4614936f15790f0e8e080010042108c33d830917ea0f0c2b386110c2e16640548397164a1d9432b8433a59e30a2215c6710b39108e19b83a7004200042b386110c2e166c2cc819d08460e5c3b282f501ca00f44464423866e0e9c21580010ace09b40e382e9271e0efc06f842305ea20f2217c001099e4704962442ba38e0082078ca1d02122ac2010c3390c26038c2cd859900421014078434f800a1e9a078c6170c2200042b3826d066e0e9c07280df069e03c400b8127272a0bcc3dd884c81e3037c1d3929b0c2e1844000856704da45fc21186e1112203c4243402184da038c20892490b32166c30b8611059a0af416580010ace0cdc1d3859d0856003406283e101ca00841a780a9041610b63ef881a8857000419b83a704da49242b383f3019216cc07284230cca109439d881a8847039400085670eca0dfc1cb431f863e292c1948a648837066c19b441383f236a4072883d045e220a204d0ef002e20aa1f3c51709d10f661c08ac506f62b2a1b2c36506f22b5a1bfc09f014a0c1a1a9c28306b10d3616d834b8932206a183c3a703b200a40db80ff060d0b5619b829305a90d2600692bf0ac50c6e1a586a886272ecc50a8b7b173e0cac20142e9a1de003495f8808858b1f443264297872e4354292427b864209ec18d832314b109ee13d84388503054435782e484ff145c277427b865a0ca4518423f874e185430785db0bb90006309800084570e940db42019f563c74124900083370c14350830682ab05442764065886e0c4a022c75d265d) (ReplayFast.packedGroup 6 0xd9c64541b583ce22720a9c0fd05a1053e98d8a2d26aa2fe20a5c1e70ddd031633386ee80cb2f4c0328bc28183031499a8bfa806f00e491140278b3605aa010c4371cd100560a58a1c8003009c0008015166600844fe8037168a1bf40608a9706ce0dd45988b2d0ab24c049f781a103560d5c5a1842f029d030600a8001006e2d1428c8b3e806f009c0008015166609b4010836306ee0df41b48b2d152e2cc40a982830775009e00a8001165e09b459583a3166600844fe81c3062204740da91c1099e071c5a2850b0a322cf454b836706ea009c0848b31165a030494193ef16721cac3d2929b0f8a12e401b8b3a838f47042678001002a2ccc18881c30042159c1be86f506d22a5c1d98b310a1a1e1c1d28153167a1f2401b8b3b014a027c0e7883c836b00540008b3e82a306fc1d9413f8fa246d2076cac106fa30c2038c36717d101961be8aaa802b00841b180010ace184c00a91c1099e019450e80710a1614645f98ab106922fe40a4810901da2fac227813f0e5a1cdc95440ed899e064c0a89373115901c6136800100ca2ee450e80152382185c308802117f60d245fc86f100e22ac40dd837117ba03b45f59229089e116c40e8bd717e219ac09590d503361494924917f00320a02076c1bb0de2138c9868bf080e300045fc91c1099e159c28b91e90c7a19dc4018151245208a4076807082a3138c1d58bf080cb00548e084cf0c22184c01083630002159c032850b0a320d240e3940909d606d40e1815100da07ec37c918d0766108431c87870f1622b439787810cfa05040c88109094613d455d41fb86c644b41f584390f4a1afc185415186c6300c56a8151231906d61b1821f02a206d20e3c0010ace00841b186132382133c28c850b073a09b40c9840509c622b494d8639036a070c8c681c6836b27a49fb8a2c80cb00548e084cf00420d8c0008349052e01940da80f1029601b40e18421076604143c3872f0eae1ffc0a08227044a046c0f081f907da4c2c18d86770cf218e432b841b05b906d600a80010692019491482972382133c01085170a1a466411481fb03860ecc3c3878b0e5e1ffc3c081b5180a30c4612806d0cee19e421081410d92128c41d41b583860ecc3c387ff0e5e0da4106806d0282046c0da83a502a620f20dac1b517cd083620e8c0283f7159c5178307145a0e9431e8071841a403a032c001052e4704267802104da1014271929b00ca052c16983ed0386490ca064065852e145c286823d03860ecc3c3878b0ffe1e04204918d281a18f460e401580022fd4309802106c600040fd801506920194038842315b6054631c80798d1622b2032c01500f207ec000826d14522ef46008c29043201b437c845b17b2146c0a883ef181235c47354015804200041748001069207ec01083630002159c13682971452070c1d987870eae1ffc5de8c0100ca30ac614806d25e20ddc1b4822517b22f345f1820d002907ee309802106c600042b3834903f6064c45686390cf6108e51487b7185107ee21185990b36185c30880210002159c0fd8c2b066e0da4335876517c5108e000834904310eae08f83aa838f2efc60d8c111582071c611441d8c7a19da204cc311822302c611912b0cfe13ca0fdc001069209b46148bbd1452086437c81c317a20ecc60787830be203043b0825903f207ec96a8bd8877f1ffc0da43ab8f961cc488c848b17e61434558837f83761fd218dd12d021206d45614307945e0da450d42e9a63230aa169cab906fa3072106c09f014a05dc10642978df21bd4618423d873a289450b8a2d144628bc513852d0cba1be42f8867f26cd0866217826d000230a45de8a29182e086437c81c30cba0ecc3c387830f921ffc3b09155091e0f446e4929b181d087e62f89e8843330a45148c170df2070c08f8c48838f030408f8026829728bc1be89e881e330141be8ab2818b0ddc1ba8ac280cb0e9c6d481fb17b10086000802106360084184800116662d0c1d687830ec20a5c3bb87870ffe1be44fe8337281a08641d38b3b0cf204ac335859d0d92066c13b8b310a820d0a010c0e300ca00841368001069239247fe81f30aea067478e821d1eea448489e840b18c210bc7ff406580ca038c184802104da000406281f9249244f494d857510b6052a062c06500e20cdc1d380e3004243847c4841d0f4e0cdc1d3833909de13ac0e5859d02560a1414187d5107a140c0bb816080e3000426791c1235d019610f80710002159c136929b0b3616640fc8da922420bcc3d38409000a064c11e90a30c260fd4010833900ca09b48bf800d211a031400c801703f236a489086170c2200042b382c505a24b94266811309d2071c28b83151135019601080010c0a035c8e082e9206a40ac81c8fbb00ca40c2038d0e101c6166c10f929b004201c41d58337271e037c0728339099e184430980010ace0c1c17a883d05a622440fe80f108250c1e06f80e50b32166c00085670f4e0dfc0c980050a4a0284053830681e30c2417a82ef107a0b6c1df863901e1104e7058e99043a3a2a078c4130cee20143c680f1075b1be41d64413945a042456043ed97f228b4560935918610eae01080e3043e3e2400091c105d10bfe370889485d30cdc63092c4843f4384202826d2492038c0108f892382000433d41b9807a1114427414b98062fac5dd8bff0df2))) (q (q (ReplayFast.packedGroup 6 0xa7424d4473a5aa2002217c271019e000436880db0c2e18449bc913b0b36166421780c502d618cc09ac2d9026a0b5a217d379019e184430b827101b6157423986ef0ef61a4421784010a4211f40c382dc88fb44d43004473819e4de42cd913b0c26184400080db0dc211cc20884bf0c0111ce2ae86d1033a00f483e87910b82024c709882f0a2244d431a82d8878b004495943ad801a11f21c9c66506010dce400827504de083c17b80e510710d1638690c08647092c1268f008643438416e42bb84de09d406f826a845b09c4079d32f24b603d4079883d188508461168f2883eb09c409a41e3a5b232d209ac181007222a408980df01ca1d72086c06703821c9a067c5a5019e03ae0f985770e45033e067841b019e15cc2cf858b0b1210ec138913b26061a2435a87a8819f04d434180cf151e2a4408680eb1526172c806866f1d0208847b0410d819e04d421d80db021a08a45478601201a173453681e305b2143c31a41e38a1e44d2094c25b0251033e09a80cf01d635740f185cb201a04e473841e389be3582075c13504fa10ec2d286830aea10042cf857f0b123dfc71684d7078a44ec6ae93030d8a172c07580a108e5033e08681e308761694067841083cb4b6c26540cf81b60b7401c80db05ba0b5c07b8d33019d078e09a834101b60e4c1c7822903c60444298824924ee3a820f1c27104ea039406f8044819f036c16b913b07ca42c406781e504dd078693b826a821b09f42d2857508024d0c2cf857f0b1244ec89c81b104de09ac01e810c826b43042c585a5186a1042088c1351abd043604986c48203094413740db8202000406d814f021a394c0888a2900ce26ba088c0db167d043633d80db864a036c0868101146a00040fa86170c22184c80c824d1ffe044415d40db864a0434080821102321a0c2cd8a3503c63c9430886131e52036c53684371e3e41f479140db9e3e100421e845f01b629e2086c325021a010c08c81010002394c0fa86170c22184c80c84f7049a1bbc7ff865702220aec0f0843900ce0d144d841e183c20d145a642bb9d6e010c15d8827203618bc8da41e19d6e042c21c410d864a137c34181010232000421c81e313c6385a080c101029e04340f0867b03e90c3650c8a2d13fa053c82a8a2f0c7e14b2086c101029e2cfc191867b0203043451a811902020c841868323a19e15fc9f2430d821a137c21c410d82020434186832106462a52186c10d0202078c6ae81f4821b0c9408c810103c607d4186827506e60454744810d13e90dce05483c71e52173453641f5a19e07d4793430d89be04040f1830d0202078c01f811519a60dcc0c08f1c861b04640994101864a2d44341826f219e07d479380431756283c5d48b750a921bdc1b983ad03863ffc3c387ff061a2d740808b9b0cd64b5417382631f5e218412490188203179c15d81008a932ea45a886cd175a406c2e585792031097e12f93828a8f3c341258f348a57286403389aa83ef07dc295452d9cae131e7c08f2a898b42c484284c5098e165496d4211842248a48da44f79e4e4064124824d1f5e13dc7ff42318c4e1e9a108c52d064a151c9bc8548825308c41089249042604a4a104549a19e07d489e93e48a8f4f8480d93e1219e07d4793852902223adc15d8b508a5714ac712452d864a14b49f381f48a5b0c94294852d0a8e1b1c2a485a48a8f0c949bc85468aaf385c724824d1ca9154e4238f1c8aa32864596806d178915267938fff049a184c80c45479e4e3ffc15b901a852303ec1484541a5a64a8a1afc35f179d14b62d08e171c92395c15b8bcc89031204642837119b50c1e1838271875209be138826e8a5300042d244f581822f4c00a8bc326b22aaa041c0e3010513ce2458440899b145491844b99e06174c778430781c60c1a257c2830eca1b84332823b26ea109a239c9e508e634da256c65d14d1127e1a0809a893b127426884d314b1127666584df14a1124626f8a0a811b3a8c74c8ebf011a3b02247c10d021627ba138c00104e1123624f9022890f03ec0f2429f853e154a240cca115e111fe5a583c8883f0f7c20f816a88cf01ec0c08202860f063c183916a82f70d042b888370d6e17820bac17b02ea06da188c48b0621116e37488908433115c27440fb81f6086214ec0050ddd0a3694a855d053908ae07f80fb04560a32218c43108b316dc434432584f622dc192832b26a90c961928b7888ab0e141bc8c4484af095c1a0851527bd113e365919e81e303c45f54433874e2202217d3032275108e1c78702878f4ffc9ef439ba7360f1c1cd4421a0be129476a441b887648c2204c2dd112e0b621f6c37d18f10fae1118464863f0c7c502435d85060d741ddc6e103350eae3328226873b47cc858431b83860c6a188c1bb06210d7e6278bc681830e0406043578df20d7a075c54b01d50a2e21f828a80b7016c294409783f2025a1a4c6f309190c6e26892f68623047c257430b89be1dc2183c17d02ee1a12174ccb70c7a32e215ac2b5056e3aea169c0ed17f10a5e1698bf085030d24875423d9e7a3bcc79d8f3f011a3c120dac0010da206d2114c23d0451091602e9125048909b642d8b82849f0ca41938a7a847b2224193832d19a508a65ba8bab0656283a040c6f10101089e9a5824e843f290c429421981fe06da106d3591a3d07ee0e784c8838f) (ReplayFast.packedGroup 6 0x1172063c4e30b36166438085150502031c16e4211a24e11720dac37b13f505fe2d6828882f3060c8c540c5a3ae222c93b4035818a13bc01a413590422e0a096c12d0ff9031606280b508e613a2067c2451715031687080b5080a166c2cc80010da205e406781930c26033c30880b509d2185c00086d104e203143d384bd0b1e4b5435e817f026a187c0da413584de09c412e823b036e05d428281350729033e05a84e904e2185c30882c504de09c430986170c22033c13581b10fba000495a843f030e0842067c2712202061c06740c780021b441f39101087e0e5c06387648423000436881b5000a14820bcc0b509d2166c2cc92d5042209bc1388613016a185c30880010da20804049825d053a05ac11d85bd0f4e12f425a8179058e1b0409f82d50022474c28d8e12858f193422e421188062cfa100c21106460802144c56d218a07ba140c7d12461095e1278a4e83cb31840f242458bf6269a113d1dd03d507468069005200d05ee00086d1074a1d9437081b50c5e0d6a0b8c68d115e296c1b38a488223328424040b5816a00d4309825681972d045a285c9166d02d605a80cb0b4a00042d082812666394a05ad1f10169031e20482d902e20a2417f866c816b00d40658567050210442c5826f04e202d4870817b04ea167c2d881cb23721e7c06385730db60744113826b210a0174088809f10f5044608883150eaa1df416b411185ba3ff400a80c106be0442113c0cb0ace02d413a81d10dae162c2cf857304de031c01a81cb050216c421d834104e2024c1739277044e02940bb90870f1207642b18486844f4384065828126f607f416e830d02222144060835e83a309c401a8517070505ee2c5826f04e2000438086110b3614fc84581a50166493428a843f0a120f241f982c501e605ec1359085048a18dc1a7417b800209c4709801110b104ce8dc82748197032c05ac271006a04cc05a861302f504ce87085a52452000438086112116429495a924d034a09bc28a9101072e22a4918840902e2074205ac03504de43841388133000246e406f879f0db644040c38397016a10440798226816b111405a42278b16167c2b9840902e21752099c03504de094405c90e104e209d430f87010c22166c2cc8187256a0f249268515088a0e641cb841111520b143b286df02e20bfa065c0cb006a09bc06381cb000209c403d8341087646e436c86db0dfe43840998183014a027c0bb923111360b7415d82270486421c07d828e8267032c01a80010b4a43848dc86db0dae1b641a0827100f60e0c12a80b5082204cc2c583251002167c181857324ee0b7416b82bb00720dca05ac03d008602d404982ba826700d413880cb070609bc00085a521c2095c8dc86ff08760d04208858b0b3e16c42b9852526ee0b74099937704aa024c12d824303e20a3c96a834a82670844099820107020b1a1c1c03504de031c0e5800123721bfc36c843b00f602840538509088a48c4079842d024a126c0fd40cb806a032c02082748197032c01a83218a2a02ca065c6e704e203cc13880cb109208c430581f305ba0c948018fff094a3aca065c03504e208c413a826f0e0218441908119064a02cc92684450a120e0c06588b301350e0e1d5820102660e0c1bc83d88757155c709825b0022131c1688b5a864309c419082318ae6193421d86250461074640f826a8163162c4424035884602c4860858b1eb216940e88035082207cc1d544238c2602c206dc61304e902c687081d1006a108c2c6842f01b6108c09481d1006a0a54302800108fa0a041378e5320323c9c7d78251005e15b40f785ad0e8e1d2c3ac90bf007a08d42eb8087086a02c223ec2812015111e8c4826e885f0a042d8442383a200d41d5c0cb167d0c0623280d122fd07de053882c83c33ad4252900e83a300d433d40eb8f5205aa067d2df0269032e0fb93e4808715d42bf4035806a169407580350196010c22383c6819700d42d28345008700d406780db0452010a057c6030195010e1a080431e4e406427b80af0b62093493b87a908463ffa01ad0e1006a04a40678613045202ba04dc09b03a209341248fba8137151c7ae4035885e033c06d826f006a026a065c0d304d500d601e857b0bf200043688617281248a42ba816b0b1200d427b880103d20eac18283010196024404981a30ef9026e13785f9085e0004067804301b65024805831f100207840c492d508fa4e9c2c5826b013622120f0c31f1002062425381e108fb4b540d890f90cd20c12217c0cf01b60a5421780010c2211f40ce86d1007a09bc40081e9019609ac049802903b2017a23ec5990b36184430b80db052a033c21780010da2010c208826f10024b5425790f904d6446c1e483f3249a05f40bb8562885f394c7938f7d27ca00bc86783f50c26406480a93c90e8e1c1c805819d20fa40443729012819f4384067434f8c22185c00086d105a212fc1a7429d80021b442ae86630eca090a067c0cf227504a612d826e819f033c30b829d04e218443e886130ae600043689379058a16640c9816b0f4e19ac2178129210a170483e8410885f033c13880010da24de43088617053a15cc16281930f4e19ac341880123f6100a099c1111d420924099429da6f2033c308861704e210bc06d859b0b3244ec09a862f0c22185c13880010da2200431b90b10cd6)) (q (ReplayFast.packedGroup 6 0xac2698ab881b32ac40158ab900022afc37d8a97064e1e8c3c387ff281a2b02015cac101b22afc380802a81b30374558402b81b22acc27191b9132a0704015818d156e429455881a3034e1be419583b30f0e1ffc090846d156a1424086865709920f141684121817a147c54b410d95620cac09040dd80560364559818d156e138c08680dd1569063627183dd075e0eec23240dd8656070c06e84f715861e7c4ca410d821a2ab432f8ab106561e8c3c387ff024314544338ac2821b2ac419587a30f0a1fa43c587ab0f021e1c3e181c301b22acc271930527e204ac85883d107c60f9455b848924f626548dc81cb0dae1bfc56180dd156a142455d863509be12a40de910907e62aac557814504c903762f6846b0b9d036627080dd15621be419580d9021a2b0a06cc0d9157e11d428840d983860ecc3c587250f0e1cbc000899500d2036451e410d95621be40e1832b07660efc3c340dd821a03744ca410d89c2000455f8ab106560d3a06ecab1017f070403484e10df20caca0880dc805717ac0868ab3158200ac05f8abf000217dc2fc8995156e2aa405e89e900d2070452287210e3e1cbc3e48761031a4be44038aad157207e496a830907ee2ac205fcac1005617ac4f48ab103860cac090402b9582043455986ed0db617ac43a887100560e0455e8ab70bee180c55f8aa908f611d437b83a3132a2ad40e591b90a2a13ac28484cf15862aec31e867f0f260d2432d865f0cb217142e38aad0e8204ac3899285028a0e7c40187fb0f021d848b89211083202fc8b1439f9582043455e86db15660e0455b85f7157e11d455a847b132a1454561863d2372133c24589e8870311c423784e6832b02f452283c10e3d043636d85eb13d22af41c08ab70a5e2b041cf8abf0dee137c2828ac30c7a04344ca91b909c62ae40ca8abb0a122ad423585c90c121fbc3ff848b8fe22a5a0cac65d0cfe122c88c87c70f921f3c3ed8195221104364f48abd07022adc560839f157e043454b4505957a141c4ca85050a23145455a4507958227a455e86db23724fbc271850b15564c2c55c87c1157514164f48abd07022adc560839f157e2ac427bc0bd038211ac8c393be873f00040598abd0a122aec28a89e91582137c561863d0cfe2ac45618001132a07042fc85f30dc60cac92380810cbe0d8c1b48065155a2abc141925c870313d455e89e90bee2afc55c85eb15821bdc32e84d909ee26540648a97065a50341c0839f10060f443e58461223210fc2458ab5157617242858ac289ef1bdc36e8a9689eb0f7436d86e909c61c5a273cabf00022652079c18301e5090612086ee84bf42bc12f4075805e01d2153c2a7253d0a46165829089970bcc10941e383c6174426540cb8a82032a1e1d2490785139605480f2848316f412044dd9e5a3e0c9ed8e5881db03b466d838515e1136e9f58e6c89af00f4427883c8997173466c44c7a67e2fda25bc4b710dd13168fc8bfa897f10ec8da44bd8d9219ca1f9c59d23760fca258c6b90e05129e22e8ed304364fa222bc45721751246205940287ff4a5c1ff448d8a9614d2243c26310e512062358cd881834e5c5904065818201921ecd1cb031101961ec806488ff10241cc447d84a202e2076c0ed06f60de4594419984e222320cbc197033207044dd44598c2e1162220cc0d156a2fb42208c068333065c52a40d983320362239c2491f6500860108e7088ab02cc0be883e87b311541ec44518bf216421ffc3ff08c10b5600591f305a90f860e2916101b10f4e36f841082e305c4033842c853b0a7479f431b86560c6a134c5b904d109961d38264827b0c6409e42ff876a0f4a162c6e905fd075e15381d6819b0f84066425f84be1bba15cc37720050ad616293bc8527474c059911d05250ace23f80ae855b18d424a849b0b3a098407e426984d23402155c2b508a20aac1598e8a85570ab41558e94856b154c15a8f2b05723a22228c2af05520ac4764442f885e2e742698a12885f1344248442d937a265c4dc836713410f7e1ef85ff08bd03461e4924901a1088e11190988847136432e811f24de12c21fcc01125d50336066846483f7496c91c81fa87770694852435b85060eec1ad43c38b3a0f0a1f6c49510350dc6246902885230afc0f840d188c2117c0688590835b0bb41778291035a06da0e3c6a5038e0fb419d83710d490f9e262855a819b033427243ab8cbe491a1c1cf3f1f22087473543818dee181c44c4373843a38da1b2cc9b19a60d9c591435f8bfa0cda1aac7a921810a460db835505210d3e27387a2838f071c65543238cca1c3a186c337060742c489d428f88a20cda12bcf471ce608747cc422b84560a3a127c24f19820cb412b42d5800a141a163c437203d0b161b293bb15c90a761fc8e1a848b1f5462141b5848a06d44f6424586f2215a118cbed14422ad4606936f181503c642180f081df2db45be8b8f140e138c18d8b88806b184c01a40c789ba136c5384035a1c2031c21a8001016603bc01a832510020e9c28c92b5030608c416e40c781de00d405a92ef064a20041d392d503d213ac28b932f21c2184406340efa1c2091400091d3016600d438086110a1a14640c180ef05020b4422e4245a1c200d428b8245016a133c28a8399201a3ff478f824d09e9091613880350a2e03cc30887010a12145414082d90c6a) (ReplayFast.packedGroup 6 0x5621dfc271077d036613880d881d709c4075432784e20c9a247c27109c90d26138834884bf09c412f412184e20482022c2710089121e1388486850309c4140448b84e2212a239c271098502c613880b0886309c421840fb84e203ea237c27110dd05d6138817482a709c40a9446984e222aa232c2710d61118e138882888c309c443b445f84e2202222cc271107911561388684824b09c409240d584e20352168c27105a1112613887de887b09c43ea442f84e218b220fc2710fa110661389284882b09c43d4441384e21e9a07ec27101f91036138877a880309c43ae43fb84e21bba0dbc271036d0636138818c87ef207c01a43f3a45248c21f7c2b100f90dbe1b7802b00e301c426243a98dc21a3a180c4690002169a16dc1bb25e909a60df8a4c84831924325816a8447058c084848f1465038613880e0827f107c11140d1a1c20b6a04ed189013a09a2046c5f723120c02024cebd0aea47d475e84451d7a04fc0468ec307da3b1c7608437081a382c06884011d7e11340248b87138a019c533413f9d7a15d483e408d9d7a00f4024808d087a3812046cebd238e0ea42098ec3007a0fb476380491d8210dc09f83f508023afc046844d254a384c1348517172904fea018ebc80c3018405a401784e222cc12d801707020902079c271027d01ce3d280c480933b0c021cebd0a52038c70590e11d1600bc1fa80d7081610047628ebf0092010c74c84130b0a01cc38a870701e61b941f740438002010a1f7c44b082a3b021f6c0db078f000422483c687cf0c4c35141518df60542125c24b049a091c753424b9d26092c74243a5874a4f52036ce8d1d361f6410e8e0c80d726fc035806d131d0f8e0008a1087bb0b7c19b43db88c6206a1ebd05b0d3e41721e0c1bf24810eee3ac87690c3a0e1a1d4c1f31d790bfe22685ab05fd0e9e30b843a874b0e941268472874b3c141258f2c82e7027c0b981d910790d560a492a8868b0e9c335877a86271b0c25e40f380920fec1eb40cd84e203ca00dc01b019907f613881fc80ab015429b41578002055a0a5c0010da207e46d486fd02950ab62fc84ae848b10bc189412d874a04b2101c3a7055907ee10181fa847316541f340cd801a03320eec271048906d62c58056802b06d400a415981b24fa20abc0e302b2055c2d28445068905662da93de82af503c0ac826f07521a2c0ab86ff06a9055e137823901c60ea42da81dd0ae24f7c2cf80a702ad07762da81dd09d2073c05393de877305a405a42539416283450a89e709e6280a0ceccfd0df2329a0a0c1410df61bd46904141996a1bcc65c407d9dae30d477481ed02820c1c708940308023b6402483f500fa07cc74a8831033a094c86841eda80606ce2058307016905061839403081602d41838e1103e63a5410e81411d3d067612481ed1d5101f676b800100fa3aa401e92a5012606cc21e8edd015a3b9428b819d1db209a42268b9480fb3b940d986131dd216b41838e11000218140f98e9504921efc4d1843708ee3b7459f8b3500fa1c041dd908a83670c1c70883b91d7608840d943b9860e38440a08e9f043a06ce8708e9482830c1c70881db0b1a09bc12d826303663aa430b86131dd2438474a802f0782050476b85750eca0bcc19b41b383660cec1838e111b26096c1318ea907b600b419e8ec907723ba4a0d8e95005e0f021dcc58d0da906ce0d98f591dd106ce13785c3060e3844128825b1d5216b48708e95005e20c412482330eb21d1c1dc81ee8283096c754826104c6428c2c682511b260f6c8708e9507ba3b2416d81b302810f761838e1121c23a540178d9302ea1b541ca8ee910620a542d6824903de441411943c1849216b48518d93067609bc131826107b600b419e8ec9078205d421a80b309ae3b5a1edc2eb1b0e1ca400c857d0c2e15fa1e0c56d1b263b240ba8395072e0a5434c85d903dd0efe22c83408777102c76b41ed805e04a41378e9f04a208746ea87530e8e07b41dcc29506710ebe28c80b2874709d413785f904d50e2637986fb07110e7e12e826e84d3117c134846082af037c41e815707710dce1b98f66824318bc090423584de08d411c82830dd21b8c9a843818dc21b6404b84ca86531be419491b086231974188434f8d76489c90b42d785ba0a3691582d6846b007c0078239101508161758336806f15bc01782b1044207b2016cfed0aea08140168e47238e3fb2016cfed088a3ac40168ff11fda15d48cc87910816003c0088ff909420a347fb402d9fda00dc7b9804721c23c6c10e8eb11fea46641f783f508163fbc3728ff9005a1e6a03fc05100fd00de01b80431fd900de6e28037214600047f6803d088a115201bc58d04de096c7d4825124be391c01b86d51ff500de8708f1b1fba08841a7802f0ada09242d681eb0e8e1d643f982351fe2021c1c080371d620b649384381887a3fb21a7d0e11e363f8c16b829b048e2cb2070c033258642e407087cc8693202440f43278ae603ac91842658db21b4a075c6b50d5a1f44075422ba6060fb2113c3db0092012c71541bd9cda4fa410e8ed280eb011c10e8074835b01a44d241a78ada089a0c6c4b7036d05061238bc0824306b4115410d89ea063206ec149228103660c18044805727a455e80d9132a2a5c0338ab1064e070c0158ab9023e03740a0872f0f0e0ecc37c8ac081bb)))) (q (q (q (ReplayFast.packedGroup 6 0x17e440540eb85c245aa039c6fd00e501e603c800101661e9435f868b115a1bf400086d1087e1054075826f047605ea052c4d30149084636b83a880e30db403841c581c6426a007c00f042101e61c8807882bb06ec134401b8032006a0abc4cf061905361e582d481d715cc075414387ea0f6208cc0e301c1041e5d58107171e055c08c8274820f2de40a68bb305362de40ab814d1426070c5d78bb3020e050a0a6cb7917561464552822516f22eac28c8aa5037e055c5d786fb07621e2c39e8bab0a322a94509850b02121fb45d241438b92113c9da410782ae2ebc5d58107170a11ec23a89a9171e046628a80a902b9041e083814d154a284c0848143023105361b18b7902ae2ebc37d8bab0a32284c5d981c307621e143f4814d071a2d0c2298b68829b284c21c83250672042c8a481ec820f2de45d581430872041c28c832506722ecc328814d0571041e21c8b79154a0dd408a81070091050e0ab8baf175607140ae82a5171e11e423589a9172e050c3cf42a58a2a2eaa0e2cbab038a145c5c741c596f22eac50981c30a320a945d941579756055c55285191766145c5c78b79000226a40e282a5968617441bd919d0a1a2e9208cc325067204620abc163000202cc0ab8baa85370dec5a1422586f22d0a0abc1570a122e920abc1570a2a2eca0abcaa51426055c5bc415d97662de4552917b0f161cf45098bb316f22a941be915682af05240ab41079426041c5524157a2f60df487383e881770574034403b817600ec51040bb82ae29cc31e8a70807729c40ab8a73017629bc2e58a4d25de0dec01d4157944202ec5378a4d0df629b428c806906f2142c2498a6a81b7055c06d415d822a057203cd177000200cc03c40bb94da281c000898f149a071453892ef0df20a6c5358225144202ec26784e3095a0ca205dc701211602ec0344225949a4bbc14d8001131e07145389241044a09ba14dc001131e071453892410f0a1fa43c387ff1442143403483790a1629cc3a1863d062508963c587250f0e1d5c5038001131e29740358593044a299c0fc82b28447024c9c34211803e024c40541f38b920a920f0cf910ef240ea0e0d0b107a5009e2cc8026832b078402c41858842416a0b5c61102d505761118048829f000430f405180a24332091c4b3080a473400c9229224d02be0579384823713bc9bc8058823304540f64061822a4c940a781ec80b3018472991c7201500fe2ba815c805b033402c90a30362068c2c681db023245fc10b85f902560bf4016857703e6185c2098463016e0a0422e402d8b1a048c01f84cf00b2046410b82f70256428c00080cd005a06a408d88b30c2602340c2915d05b208442d08a1913562f2c5e28bc903820652108c201030e0fc20c2c58d00b2046410b82fd0826185c091812b0346428c8bf85f9019a07b40d881db0b36064c205846305020f32091c1190002428c0d181a908aa02d208cd0a307721694205858d019a0164851821721d210ec0958123042100fe20284ba805b163402c821705ee45fc14a90a304c612a401f8119005900fe14a805922fe098c254858d042e0bdc851803f022a061414d41ad80624af2035c9bf00d606b45034303822a012217dd11308290b5e17284e882430a5409082aa82ff09240bf42d385864ada076c0ed05a50a861ef82a10b3d09f61e28e131015093e3b3841e83db07b475a419b892202d20c8c57308764d0c1a0827d064d047e9508dd4817f093c17c409f8612185c1928611013e0a040c390e105ad02f605a840b0069029608f9306813f1464114409982ee029404f81d908b101a65838099017a00044cd89ef038201a458084d91536019c8be872f0f0e490457240bd80d22c0458384d1160a026458380691602197444c88050f1a2b9404c87a313dd026617d8b0680d32c0c5838ae50df20264566866b025602f457a89ef09c2070c19583b30f0e1e0c39787570eee0c0c0008701133601a405f8a3d08e2064457f85f707f619f454d822503f216740cd827715ae0ad41a14303817a169204cc0bd13de2c1c32f8af509c20c6404c8b05113220143c687a315c9026658380990df22b9204ccb07000202644cd40bd96060c0c4cd810d15fe02f45728b0713de0cac37c83e1060627bc4cd806715350c0e58189ef00022c14271879f16120c0c572419588e20652181c1c3160e0cac9b087870ffe18f426f87f1153500ee379803b0ffe0f9c33988130d9e4eaa01dc6f30fde204401d42fb93de0cb454d4097812e4b0217ccb6f172e282418d8b92818f031c66842af87f600142184293805e4f2a138c2af07dd03060608b0283cf0b0419c40338ae600ca0efc4cf060500ce31581df04ea079c37e86ad02fa0f3c947865307f609c417d828505f2122c21e8035009a00cc014427182fa05dc28d86fd04e200d401992a5052512fe00086d103cd12f607180b485c3146c861401d85c2007224bc2e10fd5107e1708816877b121c19b412182420a7a0b5c573083e05aa170d1f1092d063627e818c85330b8414c83bc896f5024914807b246215cc8da93fb01d512be07480df014a027c40081d9091512a6079865089431014205808d081e00d2152c6f318a109c622f8460825f138c8dc40f3897e1bf4079402d90fa04bc03e82a3005904be15285e8803b04bc098801c82e709c40b9415984e2) (ReplayFast.packedGroup 6 0x438479f82491d9e1f5c07980c723da128c82640c78e8e1da487080c7060e0e0a079cecf009a414c018833b094641348f6810705be438479f8249009a414c3eb874b217e16b4018833b0946413450082bd204215ac37b833f0e8e1da48f680c71f220c1c73587531bb2457c2c1865b092d03ae92f80ae806301348708f3f1fd203ac7678031049215b415181ef0e8e1da419e90210676414c3fc82df030e03cc19b900681e70c240cf40eb867a07d481040d5809a414a063c2df05d61fe47f440bda09e101481d401d826e007205dc00100c62c9c1bc8cd8814b16bc7464083848e0eea033d04f20a61294767405b8a562cb2029c5bf084d013e20885a4809b06440058033009302d4000818f23b6013c02682c680170124005926b00f6016c02980010b3205ac2ae84cd0165014e019804924d601ec2b9843b06720cdc16082250346014a024d0e1009215cc0009343068210ec2bf81e724d601ec19b82250352000415d873324ed01262b9803306120fb402d926b0016012419c82c104ea166403d816b017610d43028295060e0cdc13780d5101e019c81c8f351cc600bc0bf8fbb04b647ec0634067964a18e439f850f014a0d9433b918d01d6200c4dd8cc70e62019c8be4049810615cc947803306720cdc3248049017a31842ce866b10ba052a05ed13b0a161252024c0830066055c02484350f3e02ee02d80b2813715b411f4083a4d601ec05e4049809215cc04d858d0afe0cdc17980830bf249ac03d85730176077c8f980b7082502ee28a87010501020e041833705820124935807b006610ac89d85150179026e04182c10092026c91b85150175031e183855d0aaa0b04005926b00f6016c01985730002104413783370b3a43e408e83a30dbe003470940bb835e44ea04dd26b00f602f4041804924d601ec01982410a2a162c984913a810701248da86510c5214540ef8334809349ac02d803b00d2137c0848cb7009202ec1ba8438809332dc03482cf00920de4605400b8ae6168c0059403010615cc2d1858b0066062407990e10b0e162493580f90136031c28a9378813750241f6809b0f4a169207ccbfd0a2a3002079c05b0b4a10d400080b280b70ce4166805b096d03561a2839c80b700cc2b9805b02d247ec391405b8b32000407982cd00f60fb4019857302d6157407c8513081a479429986ab23a605dc0be861b0472104409890f500b6042c245825d01a904c6159826e81f315cc2cc82cd00f648d40b540f3859a01ec28d80bd8ae6002c91b816b0b3d01e60d68e8c80670644079859900fe1b44019855d02d500ce07991f700f21f6401985730c9a145409480bd05aa0a3a03cc0f300fe03e4874841b0b1201e207cc0f30c22185c140807f0da216640b586130d0e170421f803281e70bdc1f940798da209d40c98412806700cc2d2803322ba12342c6807905820d7a03cc03322ba163407c4033880a111c03c8191026215cc0a6807f069e02cc35686b5082a1b44019818321c218440b580f30b824f1c094828e80f343d403c807f016501e60c8859900fe1b442898078826301fc36881910b320ebc03c40eb8cee46344018a4714a60e8452840a5820e19dc8c6880315321f2c3c080a4815f39ac0988ece80ff00040c84079a46e05aa02bc07900ae00041fa913d0aea01fc0598515087e10a417e407980ae163402a848b00e7027c016405780ae0fd403986110c260004a04833900f249dc05780eb0a320c82075c155066d01e61c7807880430084735407380ae1f641fa807280af184402b4073a80600d202bc30b01d6184c1fa9403006a06242c5807304ca0cdc0a7866b00ad01ce03980af8b16000413780af07450c2e07583f528120004368816b0b16500c0c440eb87ea000485c80ea81f31f6407c803485fb13bc0c442f78d7a12da170c10900910b6e1fd83bd070104560c1811482d7185c0b540ff8356068420080ff01a1052e2b9814b0afd0b560c88573251e00d2163c48b22d50b1627d841282170b1422d866c810309d45bb83e31752041c1cd82d50a322ec40408b530672194408581ed03024a9a040c2db16be2ea416a851917620e6c1f181c301022d9c9a686950a2e2e8c1638b8c81032ea408382d50a322ec431e83e30736070c340836901010b6e5d4810705aa14645d8863d07c6137c1cd81c307550b561f1810709be1be41cd8aa326da2d02163c483168105363ad814d0a390ae614180d0813749dc04d426786e240920adc00114ae11ac52740efa5de03ba032c36f06a6019209fd13b00b1018e5158063183230b418d8bf6823b04fc1f540639456309c5fb81c300c61464617811d06c60ddc1b48bcf17ca30b419584df0c7a491c32f8bdb050622d417387e4823b018c28c8c2f0dea070c1d887870ffe30b419584df0839018e0158063185e2fdc263917b0f161cf48ab802a80c730b4015810909be018c5ed831905721cbc3c383c117ed018e61386ff185a04740318bcf0056056c5fb93ad0615056e345930125fe15641fd815b04cd0ae618c82da823b00ac3358bdb185a047418c8bf707821e1c397837e80c7309c0158bf7063a018c2858c20854b0ccc09483f1072a09d41a88617090e0cc214dd021058e409a134ca9f06362a62052ca0316e602945b840dda2d209ba052c0dd0d92029211dc09304bd08961a0832282f7)) (q (ReplayFast.packedGroup 6 0x15c13783c9106a4a2457d928d06f205240ce816480bb000400c80b30a1e111428a83c5249a166c0e2805d080a01b419b83f680db13a437e80010da20b94095834504320b44228889e80bb00640e280010da2064c0598445087e493405a833704de104c1e4866b07a500660c386130a26146428d826f009a215400c940921c60f2202cc4d321c9013e01c840102e6044a025c0e30335011e01c817303b20662011c00107ea1692010cbf5185230ac92087870ffe18f41ab8bd8803f090c1d140198602007200bc4df00b10046274813e800f11940ba852080070c1c00191450022005c890881f04c6006400386d90dc20ef2003c58d1036079400383a7224d005e1798c6107b6104c027401181064cdc1f68185103601742cb924921ee42143cb92c109f2085402a80210002185c20984fb05a2004400b860b049a016a008c01f002200049728175015900862cb92c1210a492440d8055004210ec19c92e5096214f40db84fd040500862cb8055042a4b0402e8797210a206c1fd84fb06724b94232817502661482003c81b085e0fec27d822a800707e4023821d00de000c1838e6f2122095a001c3ed21f608740e981f90fb201b40de829304ae39c40918e67000e161402580210b4a10ec1fa8023095612d4869879b0ea243240018e58804712649098e43013639a2010c21d0246399c2c283b5000e39c40e986110c2e10bc03a8499092a484c72184f11cd2008430e85ab089a008a03ac21d0c22185c21781231cce012c2c281d303f212ac25a841309f618d4721861d00ea0cec03b911105f61a5c2d185bb07ea0bfc734407780ae1acc8698e590f361d448644075876a075c15385ad0b561db41b98e690f32493c225822680df07e422e819500ea01bc03b84030c22185c1fc8086808f02241fa80830fb2386c02383ed21f64fa40e98f471e8a048c0748f3b000e161404583410876029425591cf0f2a1e849028f3d0c7616ac22682ff082e187427886351e2d022e79d8585000e0fb47a283f503a607e43088617085e009c04584b5014b12649098f171e7a026e30e82fe8117001c1f68f4508260efc2de863b0479022604187d91c36011c1f690fb27d2074c7a38f450246169479d9229000e0a741da858509d612ac25a91cf08261e6c3cc84fb0ede18d424d84f91e2e039c2ef861d06761d0417f85ad1e7a446c782408788e60b4425a82c4810702947a14075894e169421d8075100201de0ca840f080501d696a84991dc6449a037c0e30805019e176848a80a30e3c19c4037831a126a018c04d21f500be16b8336803b47c4003401782ea0a92004c283066d001e183800920a2438479f804d20a615bc735802f000e15542c0858b0b1a40ec7cd8f91070601440188251200e01dc6ea824d0ea640843a3909710663b3a003d0e11e7e39ac017800920a20134829801d0c0a184430b8017000e3e4401a804704de094401b9021212e3b3c41987470ea60f7410340378ade093434f80770a86069a003c00702523f0a00bce6b000e3f0c8708f3f04420e0c00b9006803b001c7e190e10b3e15343c783831cd6001c7e1859f0a9a1e3c7c8804721c23cfc017800920a20134829856f00a2094400e85a5020e0fd401b807700ea161426f80bc806f001c7e1878f1f22011c02690e11e7e09348109277212e09d41a380d707aa4f5a00ec59f0a9a01441288e6b000e3f0c3c78f91008e153c004905121c23cfc02690530ade401c00e82b1006e413c3a3874d0cde04e43a987f70eea0cbc087820905be3fa42a2864700ce1a7c169902080a3001c9308fc2803b39ac803801d0b4900c67c88e6b21c23cfc01b87470ea6001c7e1811f207500768708f3f009a414c01b874f0e361d1c3a9802f07ea1014083903b062e0782004c00701b63f0a003c00707da4142003c0071cd61c44028400780a200c42d690e11e7e09242b68dd9005e020c803822103d61d1c3a787590e3608dc00380870112022c0049021030249a401580d7003a01ba004d0e11e7e0924018802f0ada020c803822103d61d1c3ac809b0b5a08cc2f7874d0efe1da43a980511bb20aa41c480091fd203dc80390e11e7e0aa4017856d044207ac3a6877f009a414c057869f0716058c83d4009855208dc0448009000e08cc1c3827905320b8c310824f04b102be1b180f88107438479f802f00a216b4124856d212e40840418295057e0b3c0f78fe920a60eec3a3408381aa014484b9021030600e48708f3f005e16b43e982b70e8e020c08b8fe88137438479f802f00a216b412480af0442401c026905321c23cfc063809b052a0452063c6990d3e495c81040afa1c23cfc0178051006216b4124856d03d61efc3a384350eb208dc043817900020202028cecf006216b48708f3f0492013482987d70e8e1d6408082328063438479f8249067600c402680c7200e0144079904d140247b40578221043639ac92f8f90815f0b7c87082dd1e7e414c76787d70e9a1dd43a38753200e0ac4085832f103202bc075904f01c6038420381e08217438416e9053200e19bc827810b015e27f2085c40f023103ce82984a31d9d014601c80c7200e438479f80f30442086c73580511f2103e6870828c81e7438402680c7006203cc161828c81e7438479f8249009a414c063900705622cb2063c03124c6013482980310676) (ReplayFast.packedGroup 6 0xe40238199012a04ac1e4829b004a0f4a009c28301a20c540fe8358801f005c19b8339057a003c00a801304dd00560078017066e00dc074822f08b206e400b8339066e003c13780df01ca4fbc16682cb057a002435c86b30a1e121c0a9828f1035003e00b8339002a4fbc19b800104de00ec22c82f105ea0aec00786b904bd00ee00a801706724fbc19b803b05e6119201dc01706724fbc000849f057500560048523072e00240008703002e005419b40378002020400480170612283c55093c102122dd40a8878b0e7a05ba015c30900050026294807f001214540e5937b01be011400b90e1005600dc9f78338806f1e7c202800108760d0427180df002e0fb401b866d04ca0bbc17a826f00a249dc88540378a16145406f81cb0f3e138c22491e907da438401886ff08ca048403a402b802e1e5c7bb84650dd5008e08382450c7a01f408482688013005c184800100120d8c294806f057a0cdc011826f072e004c034814102ba00ac271812b21621164244814502be11040b281e31972062c658402b8002050401d801706120dac97080428027094405c80df014e08bc22c801310d61212011c0090a52072c00084350876008c27184050a4a005c06f826f08de0e5c1059189061e1a9a011c017001201bc166843523e20b2c87083ed0612000400180cb03090056105815f0126097c17a845880130004011804b0a52008c1fa800900560df400a4023806e01ec0e580170612008c02c8529002a002401580a100de06fc62d878b0e7a029c0b6816f028a0414005833701a2075414280c3036d0166011800100b20a54870844500c60fb401880e301ae0e9409484dc80b300043228302806f005c01b8001004601bc02c864321c2038c14a81cb07da035c00591f121f6137402ac01700161634375805501b1016600b806f066e0a0c0f88524806f00dc0118014806f008c00b83ed0612038c06b8529001200ac0378c5b06fa0a54870878b00ae1cf40b78105006e17240b38f370c7215bc9ed86eb1f1500de8ab803a802b00dc294802b00121bcc1f68015196e00ec11880430b960e1426f84e32071005600b806f01c601ec28480a1014e111400a84e3025e073c20886d900160f940fd84c901a2040c0fb4015802a018402c4015802e0c241c2801501da0a5c1888bf280c3005c1f690e100620a5407180d7066e09bc10784dc80b3005c05380a100f607dc03f80ff03aa1162021c017061232dc0ae803b05d2486c65740378a5200ac004806f0b9200dc08680c901c610d40e5937b002e01bc870829507da035c292849d008601c402b8f3720720ffc29c829b0062140427f93db0832025c7c54043a2de07c4141812c806f172400e846b0de6005c0ad8bef03760e140f9818b18fa32f414882e080570024379801d006e00ac034846b0b922b9c578810d15d219744f684d9002e0c24292863d04e6108c1b783d1013a45ba015caf113da1bcc00b83090a122bac015863d09be172ca0a88110ffe19da01bc0090086436c02189f90012005c184863d002a00da021c009002e01bc184801d008601a423580690b92070c9b087850fd2178c3c387730a4a01645888adf021a07c413b828315a101660e184df0c7a1bcc9b0924727521e12021c1c3002e0c24284802b0b960dec8ce80370c7a2c7a004c0e3039601ec0048af313f62ca402184450636037c58e84e3024a10441f281f680872ca44fd801d00d211ac589810d06362c72004c0170612002452d8cdb03761bdc021806d1986043466684d902124daa021ca5b0376336c00b806f21c20fb4184801d0a12333c5fd810909be0524954848f0e72010c397813d06da092c02c8c69199a04a445a400980de1bec03080090a122a3400a8492801301bc03086fb002e14948408009149101be19c801680c3005c030806f06ce149403b8009801207c203bc01d056a04442358c91021a0c6c64b406f802e06fc18491592741018600b83090a1205443c5873d22ae0de41aa8c24806f04ec9254017802e033407280df0a5206cc07180b50066000421d8036809f49dc2dc80c4802f005c114404b80c602ec1c2837b15dd0096267801d00020304659820d0981005e870852901be005c00083c70096145405080a9091e0134012806105ce0c941cc8200804b029c28a801703b6072c16c82dd01f600a4012845e8097013407180b50002138c06f81cb009610ec237404b81c602d4271840501c602d48f4801d000209bc8c4807725de0e6c23580be802f01bc04181cb002e0fd402580df078e00c4043804f009a0212027c0df08ce013a043d2d508de12642ae854f0aca0e4a042c0e301ae05647368ed304e24f6a041c01700de4b540718083010a049c4608143063d0216037855f010608bc8cc4083a5aa0c14275808480df200400bc04b009a005c06f806e802f005c054804d0a52072c27180df0a120114224845c80df072c06c8194802f14a41e3804d07ea01bc0008341002e07449028077819a117201bc19508ba03f401b4075803a038c06b81591146136a00bc107007603bc00b406f80de061c0e58001097a10ec2d284e301be11bc8ff804d045a129a037c04d00de12bc13d880105ba07a4997406f81c6000425e91ff080501b600e8001090232e202ed2d509d9015e8f88e588033017400c8001003a02cc287843f0a2a))) (q (q (ReplayFast.packedGroup 6 0x48f885990b360024309825526f6001c19b932f07a60344858866b00a100060078491000200940098011001e0334006800b066e0084033835e8003004c008800d28120334005801501460ce419b80210572000200ac00f004e004c00880cd001a002c19c833701a20bb4141828505de10f40db81610a06104a009c011001a033400c808f002a5024914801d00160ce419b80d105060bbc20986970a12004c2868022802b13bc00740138c26015c03084430535004600f800f04fe003401582bd04de00641cb8011035606c41cf826106c221b419b4011801a185c19b801121460bd411d80748023003400780190c22185c0088027036d004602c839704de21ac1a8808304d5003e0068011003e47c4007870121161424014400f8022003c009814f0851004e0068011001e007400590e106120234034909723e2000a008c01b001a003c851801d0016438400c8613005e005401680d1053e500c00892cd1126004c1db402f8036003c00e80190e024294845940303420164094801100ca207a00dc00f001a002c00c826f0bf2006c380908b280601b401280f10a120b44133401b801a428c00a801b005b0814006401b801a002c068801a802b060c00a806a80370034870800b0612045414f8b4f2806000a007c00d001e007c00d870121161424a018029a4b20034005861100da0b4440d401b801e0074014801b00d100a6014802b86720032014c00d21c2002c00791f1059600aa00dc26f029e0f22009c89300221a7c1eb83fd1ce5004602b83fd2049003e0068339066e002c00882350506034401c8081001e0d6a008c00d00160ce48f883370022006401480d1003600e40c18081034206a40d5809101ea05840bd8013033219541e1805e8053502400582ef057e104c42f834b09f642c200dc00b067247c419b90e10b3a034426a8183002a1cfc0588f8904d9004600e800d0016006438090a52116500c0d081a328120cdc19c835d0c2200442ce80d1247600ec00d81c704cd004600582ef0826217c28484fb0046099a006c0b5002209bc2fc800d0e02145c286804d019a027c248803705a21172006c00d04de02d4014802f04b60984016402f88160172016c5f9016a00fc13540298022003413790e10c2600d412d8261009a033404f8073005205d497282ab0402016a006c00d002202d40e4849102ee00b2006c80100320032016c34900690046019802f00da02d41168019002200b401882c88067016403f88b3006900b600c90e1045a01640178613040200cc01683f68067013423f403184de17e40f6870109c60134205847307990046137802f0052016411690e10032184c008803504b6013440f847f081208041558550805f08b4870801910020c940268408802309bc2fc80b5007a00fc03e400d82360034008402d888a0092014d1f11c95008e15a805508ee071a010d0e10dd5006e0da8188801b184c2cc8049099e102c20784e3006a008c016801b10fe084c10b800d00e2096c8468021040205d402c401b880a166c2cc801a8047012427184050b36166410f801b88ae19ac018400980460334017800b0672438419b93f123e200240c3834c801300bc011833721c2006c004852101ba149a004c5f71b4e166c2cc80cd00821c0429f81a5214e10fc03d8525003e1094004401b8b3616642fb801b0dfa00a402583fb04de1e5c1e480d300a500be01185f70036476c05a40238c26001c25040098b36002402284690661001e019859b0b3203340118339005e13a400384b501a2014631a8031800a104a017c339004600cc06684e309320344003c01f00461844017800704dd00be38084e30a2e01b423940078c220cdc19c82bd0046166c2cc84e9051e12d40958413000a09840034023867200cc20587d9019a39b43088337019a4384017861708d200242d4803301a2006420590fb052a10142cd859907ea1f64184801d05ca0b5c97282ef05060fec1df80050b7a0a8401180310c8202147cb84371f1d00c61fa81bd01dd008e03c8605086a145c011806f0bca12e41d28288805f006401984050b36166415e801f006200bc137833705ae145c1cb807705b60142017c701005d02169ed821d08da0be2011c02304a5020e243846080f30a4c03c401f830e0092000c001003d0206000862280b7000402d4027800214ea004c009004d01fe000822280fb000413e407b80120aba03bc009042101d600083a280e300040cb406f800205c2036c001078901ae00081dc80d3000409a40638002033a030c00100d50166000924c80ab0004216405180120ab2025c0090865011e0048764808b002433240438012051a01dc001051500160048004806f00048e94031801207fa014c009016d009600080b2802f000413a401580020732009c0090051003e0ea800988fa09ba000c00f00120002007c1870001002603d801701320cda000c0170612038c000803706720cdc870800f00f6002c2d291f1001208bc137845901fe07dc107938f080a08b4001400980020d0400b800b0672037c072800f21c20cdc9bd801324ee00249f7805505750026000801706720cdc00780e501be002c9bd801307da43848f880310b4a0fd414a80e301ae0dbc00486eb09b9002600b8339066e003c07280df00164dec009836f04de47c400085a500f600241f6830901c6) (ReplayFast.packedGroup 2 0x14168932700b20f4a007c001001a0cdc3098007000647c42cc859b00120064308861700b20e5c1e9866b008d000e0c3800d066e0ce400180ab0146060c005802101a2010c30b826f05de0a14027817a80070034005800123e2002400e90e10612184c0078183000e01040018062801f00ac006801f0016)) (q (ReplayFast.packedGroup 1 0x48f880090c26001c19b8005007248e41d681c0800b00042cd800d06720cdc005800f01a20a1c25f828505de184c003800323e2166400486170826) (ReplayFast.packedGroup 0 0x5c1838003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28201 : (runProg 6 (evenMask 217) (s28201,get4 s28201 0) p28201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h110 h116 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,Z7641,(R u1 Z3 1)⟩,⟨Z934,(R (R Z4924 u76 76) u84 84),Z934,Z934⟩,⟨(R u116 Z1847 116),(R (R Z5378 u48 48) u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2850 127),Z6683,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4146 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1261,(R (R Z5043 u48 48) u76 76),Z1261,Z1261⟩,⟨Z2053,(R (R Z5659 u48 48) u96 96),Z2053,Z2053⟩,⟨(R u63 Z3128 63),Z6883,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,Z5159,Z1389,Z1389⟩,⟨(R u110 Z2330 110),(R Z5788 u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3298 127),Z7190,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4718 u48 48),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1518,(R Z5272 u84 84),Z1518,Z1518⟩,⟨Z2594,Z6011,Z2594,Z2594⟩,⟨Z3613,Z7342,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R (R Z7690 u34 34) u104 104),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4943 u76 76) u86 86),Z984,Z984⟩,⟨Z1901,(R Z5409 u86 86),Z1901,Z1901⟩,⟨(R u49 Z2930 49),(R Z6757 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4206 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1295,(R (R Z5069 u48 48) u84 84),Z1295,Z1295⟩,⟨(R u42 Z2140 42),(R Z5707 u124 124),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3198 u46 46),Z7070,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4524 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5187 u48 48),Z1408,Z1408⟩,⟨(R u110 (R Z2397 u106 106) 110),Z5815,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3394,Z7229,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z742 79),Z4767,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5303 u48 48) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6206 u104 104),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3665,(R Z7381 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u76 76),(R Z7739 u34 34),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z4983 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u70 Z1960 70),Z5531,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u42 Z2979 42),Z6807,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4294 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R (R Z5086 u86 86) u124 124),Z1318,Z1318⟩,⟨Z2230,(R (R Z5730 u96 96) u124 124),Z2230,Z2230⟩,⟨Z3225,Z7120,Z3225,Z3225⟩⟩,⟨⟨Z590,(R Z4584 u124 124),Z590,Z590⟩,⟨Z1464,(R (R Z5205 u84 84) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z5854,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7251 u34 34),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),Z4863,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5328 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z6431,Z2750,Z2750⟩,⟨Z3708,(R Z7445 u34 34),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4104 u76 76),(R Z7780 u104 104),Z141⟩,⟨(R u88 Z1161 88),(R Z5016 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2025 u104 104),(R Z5586 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),Z6833,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 Z390 70),Z4366,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1343,Z5137,Z1343,Z1343⟩,⟨Z2262,(R Z5759 u124 124),Z2262,Z2262⟩,⟨(R u127 Z3253 127),(R Z7153 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4644 u124 124),Z669,Z669⟩,⟨Z1499,(R (R Z5245 u84 84) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R (R Z5871 u48 48) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,Z7292,Z3536,Z3536⟩⟩,⟨⟨Z864,Z4897,Z864,Z864⟩,⟨Z1798,(R Z5354 u86 86),Z1798,Z1798⟩,⟨(R Z2801 u86 86),(R Z6551 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3810,Z7586,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7646 u34 34),(R u1 Z12 1)⟩,⟨Z940,(R (R Z4929 u76 76) u84 84),Z940,Z940⟩,⟨(R u116 Z1854 116),(R (R Z5386 u48 48) u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2883 u24 24),Z6731,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),Z4168,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1268,(R (R Z5047 u48 48) u76 76),Z1268,Z1268⟩,⟨Z2083,(R Z5668 u48 48),Z2083,Z2083⟩,⟨(R u127 Z3153 127),Z7041,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4480,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨(R u110 Z2376 110),Z5795,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3320,Z7194,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4730 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1522,(R Z5279 u84 84),Z1522,Z1522⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6131 u34 34),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3617,Z7348,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3927,(R Z7696 u34 34),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z4948 u48 48) u76 76) u86 86),Z1023,Z1023⟩,⟨Z1917,(R (R (R Z5413 u48 48) u86 86) u124 124),Z1917,Z1917⟩,⟨(R u113 Z2946 113),Z6764,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4250 u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1299,(R Z5073 u86 86),Z1299,Z1299⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z5715 u96 96) u124 124),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R Z3202 u46 46),Z7081,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4538 u48 48) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,(R Z5192 u124 124),Z1412,Z1412⟩,⟨Z2401,(R Z5826 u124 124),Z2401,Z2401⟩,⟨Z3418,Z7236,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4782 u84 84) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5307 u48 48) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R Z6254 u34 34),Z2700,Z2700⟩,⟨Z3680,Z7422,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4070 u76 76),(R Z7746 u34 34),(R u1 Z92 1)⟩,⟨Z1083,(R Z5001 u76 76),Z1083,Z1083⟩,⟨(R u110 (R u70 Z1970 70) 110),(R Z5549 u124 124),(R u110 (R u70 Z1970 70) 110),(R u110 (R u70 Z1970 70) 110)⟩,⟨Z2998,Z6818,Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4308 u86 86) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1325,(R Z5113 u124 124),Z1325,Z1325⟩,⟨Z2238,(R Z5740 u96 96),Z2238,Z2238⟩,⟨(R u63 Z3237 63),Z7127,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4600,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5218 u48 48) u84 84),Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R (R Z5858 u48 48) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7260,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),(R Z4872 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1760 u106 106),(R Z5332 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2767,Z6474,Z2767,Z2767⟩,⟨Z3719,(R Z7452 u34 34),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,(R Z4118 u76 76),(R Z7801 u104 104),Z159⟩,⟨Z1171,(R Z5023 u76 76),Z1171,Z1171⟩,⟨Z2031,(R Z5607 u96 96),Z2031,Z2031⟩,⟨(R u127 Z3062 127),(R Z6840 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4408 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5142 u96 96),Z1366,Z1366⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5767,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3257 127),Z7172,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R Z4678 u48 48),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨Z1504,(R (R Z5256 u84 84) u124 124),Z1504,Z1504⟩,⟨Z2541,(R Z5915 u34 34),Z2541,Z2541⟩,⟨Z3553,(R Z7300 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z886,(R (R Z4905 u76 76) u86 86),Z886,Z886⟩,⟨Z1809,(R Z5362 u86 86),Z1809,Z1809⟩,⟨(R Z2805 u86 86),(R Z6566 u34 34),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3823,(R (R Z7590 u34 34) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7655,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R Z4934 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1866 u104 104),(R (R Z5395 u86 86) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6747,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4176 u48 48),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1286,(R (R (R Z5052 u48 48) u76 76) u124 124),Z1286,Z1286⟩,⟨Z2122,Z5686,Z2122,Z2122⟩,⟨(R u127 Z3164 127),Z7048,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4498 u48 48),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,(R Z5170 u124 124),Z1400,Z1400⟩,⟨(R u110 Z2383 110),Z5806,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3325,Z7201,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4745 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1536,(R Z5284 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z6163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R (R Z7355 u34 34) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3978,Z7707,(R u1 Z43 1)⟩,⟨Z1038,(R (R Z4968 u76 76) u96 96),Z1038,Z1038⟩,⟨Z1922,(R (R Z5417 u86 86) u124 124),Z1922,Z1922⟩,⟨(R u113 Z2955 113),Z6777,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4266 u86 86),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1303,(R (R Z5077 u86 86) u96 96),Z1303,Z1303⟩,⟨Z2214,(R Z5720 u96 96),Z2214,Z2214⟩,⟨Z3212,Z7106,Z3212,Z3212⟩⟩,⟨⟨Z579,(R (R Z4548 u96 96) u124 124),Z579,Z579⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5196 u84 84) u86 86),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,Z7240,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),(R Z4815 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5311 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6311 u34 34),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3691,Z7432,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4078 u76 76) u96 96),(R (R Z7752 u34 34) u104 104),(R u65 Z117 65)⟩,⟨Z1129,(R (R Z5006 u76 76) u96 96),Z1129,Z1129⟩,⟨Z1989,(R Z5564 u124 124),Z1989,Z1989⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6822 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4326 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1331,(R Z5125 u124 124),Z1331,Z1331⟩,⟨(R u42 Z2245 42),(R (R Z5747 u48 48) u96 96),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3242 63),(R Z7131 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4608 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1483,(R (R Z5231 u48 48) u84 84),Z1483,Z1483⟩,⟨(R u113 Z2528 113),(R Z5862 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7272 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4882,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R (R Z5338 u86 86) u124 124),Z1765,Z1765⟩,⟨Z2773,Z6514,Z2773,Z2773⟩,⟨Z3737,Z7466,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,(R Z4125 u86 86),(R Z7822 u104 104),Z163⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5027 u76 76) u124 124),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2037,(R Z5628 u48 48),Z2037,Z2037⟩,⟨(R Z3092 u52 52),(R Z6846 u34 34),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4428 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R (R Z5146 u96 96) u124 124),Z1375,Z1375⟩,⟨Z2295,Z5778,Z2295,Z2295⟩,⟨(R u63 Z3265 63),Z7177,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R Z4694 u48 48),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨Z1510,(R (R Z5262 u84 84) u96 96),Z1510,Z1510⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5970,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3572,Z7330,Z3572,Z3572⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4913 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1815,(R (R Z5367 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z6610,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3829,Z7611,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,Z7680,(R u65 Z25 65)⟩,⟨Z969,(R (R Z4938 u76 76) u86 86),Z969,Z969⟩,⟨Z1894,(R Z5405 u86 86),Z1894,Z1894⟩,⟨Z2912,Z6753,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R (R Z5062 u84 84) u96 96),Z1290,Z1290⟩,⟨(R Z2133 u106 106),(R Z5702 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,Z7057,Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4512,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1404,Z5180,Z1404,Z1404⟩,⟨(R u110 Z2390 110),Z5810,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3353,Z7225,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),(R Z4757 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5291 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 Z2679 116),Z6190,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3649,(R Z7361 u34 34),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4034 u48 48),Z7725,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1063,(R (R Z4977 u76 76) u124 124),Z1063,Z1063⟩,⟨(R (R Z1948 u6 6) u46 46),(R Z5469 u48 48),(R (R Z1948 u6 6) u46 46),(R (R Z1948 u6 6) u46 46)⟩,⟨Z2965,Z6784,Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4278 u86 86),Z300,Z300⟩,⟨Z1307,(R Z5082 u86 86),Z1307,Z1307⟩,⟨Z2223,(R Z5724 u96 96),Z2223,Z2223⟩,⟨(R u110 Z3219 110),Z7116,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z585,Z4570,Z585,Z585⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z5200 u84 84) u86 86),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u110 Z2492 110),(R Z5835 u124 124),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3454,Z7247,Z3454,Z3454⟩⟩,⟨⟨Z758,Z4848,Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5316 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6331,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3699,(R Z7437 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u76 76),(R Z7758 u34 34),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,(R Z5577 u48 48),Z2016,Z2016⟩,⟨(R u63 Z3019 63),(R Z6829 u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4350,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1338,Z5132,Z1338,Z1338⟩,⟨Z2252,(R Z5751 u96 96),Z2252,Z2252⟩,⟨(R u127 Z3249 127),Z7144,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z5236 u84 84) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R Z5866 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4893,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1789,(R (R Z5348 u48 48) u86 86),Z1789,Z1789⟩,⟨Z2778,(R (R Z6541 u34 34) u104 104),Z2778,Z2778⟩,⟨Z3763,Z7567,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z167,Z4132,Z167,Z167⟩,⟨Z1256,(R (R Z5032 u48 48) u76 76),Z1256,Z1256⟩,⟨Z2046,(R Z5653 u96 96),Z2046,Z2046⟩,⟨(R Z3096 u52 52),(R Z6864 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4450,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5152,Z1382,Z1382⟩,⟨(R u110 Z2326 110),Z5782,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3271 63),Z7183,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4710 u48 48),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1514,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1514,Z1514⟩,⟨(R u113 Z2572 113),(R Z5991 u34 34),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3591,Z7334,Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R Z4919 u76 76) u124 124),Z917,Z917⟩,⟨Z1825,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1825,Z1825⟩,⟨(R u127 Z2841 127),Z6654,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3854,Z7626,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7642,(R u1 Z4 1)⟩,⟨Z935,(R (R (R Z4926 u76 76) u84 84) u96 96),Z935,Z935⟩,⟨Z1848,(R (R Z5380 u86 86) u124 124),Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z6686,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4148 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1262,(R Z5044 u76 76),Z1262,Z1262⟩,⟨(R Z2054 u48 48),(R Z5660 u96 96),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3140 63),Z7037,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4470 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,(R Z5161 u48 48),Z1390,Z1390⟩,⟨(R u110 Z2331 110),Z5791,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7191,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R Z4720 u48 48),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨Z1519,(R (R Z5273 u48 48) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2607 49),Z6022,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3614,(R Z7343 u34 34),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7691 u34 34),(R u65 Z30 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4944 u76 76) u86 86),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1905,(R (R Z5410 u86 86) u124 124),Z1905,Z1905⟩,⟨(R u49 Z2932 49),Z6758,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4210 u84 84) u96 96),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1296,(R Z5070 u84 84),Z1296,Z1296⟩,⟨(R u42 Z2146 42),(R Z5709 u96 96),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3199,Z7071,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R Z4532 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R (R Z5188 u48 48) u124 124),Z1409,Z1409⟩,⟨(R u110 Z2398 110),(R Z5816 u124 124),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3395,Z7230,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4768 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z6214,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3668,Z7390,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4052 u76 76),(R Z7740 u34 34),(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R (R Z4987 u48 48) u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u110 Z1967 110),(R (R Z5540 u96 96) u124 124),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u42 Z2981 42),(R Z6808 u34 34),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4298 u48 48) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1320,(R Z5087 u86 86),Z1320,Z1320⟩,⟨Z2235,(R Z5731 u96 96),Z2235,Z2235⟩,⟨(R u63 Z3232 63),(R Z7121 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z591,Z4586,Z591,Z591⟩,⟨Z1470,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5855 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7252 u34 34),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R Z4864 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1750,(R (R Z5329 u86 86) u96 96),Z1750,Z1750⟩,⟨Z2753,Z6443,Z2753,Z2753⟩,⟨Z3710,(R (R Z7446 u34 34) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4106 u48 48) u76 76),(R Z7781 u104 104),Z149⟩,⟨(R u88 Z1162 88),(R (R Z5017 u48 48) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2027 u104 104),(R Z5598 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3056 127),Z6834,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4368,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1345,(R Z5138 u96 96),Z1345,Z1345⟩,⟨Z2273,Z5762,Z2273,Z2273⟩,⟨(R u127 Z3254 127),(R Z7156 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,Z4646,Z671,Z671⟩,⟨Z1500,(R (R Z5247 u84 84) u96 96),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z5903,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,Z7295,Z3538,Z3538⟩⟩,⟨⟨Z875,(R (R Z4899 u48 48) u124 124),Z875,Z875⟩,⟨Z1799,(R (R Z5359 u48 48) u86 86),Z1799,Z1799⟩,⟨(R Z2802 u86 86),(R Z6552 u34 34),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3811,Z7587,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7647 u34 34),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4931 u76 76) u84 84),Z941,Z941⟩,⟨(R u116 Z1858 116),(R (R Z5388 u86 86) u124 124),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6737,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z211 1),Z4170,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1282,(R (R Z5049 u76 76) u124 124),Z1282,Z1282⟩,⟨(R u42 Z2084 42),Z5671,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3154 127),Z7042,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4484,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1396,Z5166,Z1396,Z1396⟩,⟨(R u110 Z2377 110),Z5802,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3322,(R Z7195 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),(R Z4732 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1525,(R (R Z5281 u48 48) u84 84),Z1525,Z1525⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6147,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3618,Z7351,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z3931 u96 96),Z7700,Z35⟩,⟨Z1025,(R (R Z4949 u76 76) u86 86),Z1025,Z1025⟩,⟨Z1918,(R (R Z5414 u48 48) u86 86),Z1918,Z1918⟩,⟨(R u113 Z2947 113),(R Z6769 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4254 u86 86),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1300,(R Z5074 u86 86),Z1300,Z1300⟩,⟨Z2189,(R Z5716 u96 96),Z2189,Z2189⟩,⟨(R Z3203 u46 46),Z7095,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4540 u48 48) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5193 u84 84) u86 86),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,Z7237,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R Z4785 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5308 u48 48) u84 84) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6255 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,Z7423,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R Z7747 u34 34),(R u1 Z104 1)⟩,⟨Z1085,(R (R Z5002 u76 76) u96 96),Z1085,Z1085⟩,⟨Z1977,Z5550,Z1977,Z1977⟩,⟨Z3009,(R Z6819 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z340 79),(R Z4310 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1326,Z5114,Z1326,Z1326⟩,⟨Z2240,(R (R Z5741 u96 96) u124 124),Z2240,Z2240⟩,⟨(R u63 Z3238 63),(R Z7128 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4602,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z5223 u84 84),Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z5859 u48 48),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z7263,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z793 79),Z4878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1761,(R Z5334 u86 86),Z1761,Z1761⟩,⟨Z2768,Z6476,Z2768,Z2768⟩,⟨Z3722,Z7456,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z160,(R Z4120 u76 76),Z7807,Z160⟩,⟨Z1181,(R Z5024 u76 76),Z1181,Z1181⟩,⟨Z2033,Z5609,Z2033,Z2033⟩,⟨(R u127 Z3063 127),(R (R Z6841 u34 34) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4419,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5143 u96 96),Z1369,Z1369⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5774,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),Z7173,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4680 u48 48),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1506,(R (R Z5258 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u49 Z2546 49),Z5931,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3559,Z7302,Z3559,Z3559⟩⟩,⟨⟨Z887,(R Z4909 u76 76),Z887,Z887⟩,⟨Z1812,(R (R Z5363 u86 86) u96 96),Z1812,Z1812⟩,⟨Z2806,(R Z6567 u34 34),Z2806,Z2806⟩,⟨Z3826,(R Z7595 u34 34),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,Z7662,(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R Z5396 u86 86),Z1871,Z1871⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6749,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4178,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1287,(R (R Z5053 u48 48) u76 76),Z1287,Z1287⟩,⟨Z2125,Z5693,Z2125,Z2125⟩,⟨(R u127 Z3165 127),Z7051,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4500 u48 48),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1401,Z5171,Z1401,Z1401⟩,⟨(R u110 Z2384 110),(R Z5807 u48 48),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3326,Z7215,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u48 48) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1545,(R Z5286 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2634 113),Z6166,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,(R Z7356 u34 34),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3980,Z7710,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,(R Z4970 u76 76),Z1045,Z1045⟩,⟨Z1923,Z5419,Z1923,Z1923⟩,⟨(R u113 Z2956 113),Z6781,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4267 u86 86),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1304,(R Z5078 u86 86),Z1304,Z1304⟩,⟨Z2217,(R (R Z5721 u48 48) u96 96),Z2217,Z2217⟩,⟨(R u110 Z3213 110),Z7107,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z580,(R Z4550 u96 96),Z580,Z580⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5832 u48 48),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3446,(R Z7241 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z752 79),(R Z4824 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R (R Z5312 u84 84) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3694,(R Z7434 u34 34),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4080 u76 76) u96 96),(R (R Z7753 u34 34) u104 104),(R u65 Z118 65)⟩,⟨Z1141,(R (R Z5007 u76 76) u96 96),Z1141,Z1141⟩,⟨Z2002,Z5572,Z2002,Z2002⟩,⟨(R (R Z3015 u106 106) u124 124),Z6824,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4328 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1333,(R Z5127 u96 96),Z1333,Z1333⟩,⟨(R u42 Z2246 42),(R (R (R Z5748 u48 48) u96 96) u124 124),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3244 63),(R Z7132 u34 34),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4614 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,(R Z5232 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z5863 u48 48),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R Z7273 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4889,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5339 u86 86),Z1770,Z1770⟩,⟨Z2774,(R Z6535 u34 34),Z2774,Z2774⟩,⟨Z3739,(R Z7469 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,(R Z4126 u86 86),(R Z7825 u104 104),Z164⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5028 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R Z5630 u124 124),Z2040,Z2040⟩,⟨(R Z3093 u52 52),(R Z6847 u34 34),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4436,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R Z5147 u96 96),Z1376,Z1376⟩,⟨(R Z2316 u46 46),(R Z5779 u48 48),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3266 63),(R Z7178 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4696 u48 48),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1511,(R (R Z5263 u84 84) u96 96),Z1511,Z1511⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5982,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3575,Z7331,Z3575,Z3575⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4915 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1817,(R (R Z5368 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z6611,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3830,(R Z7613 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7681,(R u65 Z26 65)⟩,⟨Z972,(R (R Z4940 u76 76) u86 86),Z972,Z972⟩,⟨Z1897,(R (R Z5406 u86 86) u124 124),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z6754 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4188,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5064 u84 84),Z1292,Z1292⟩,⟨(R Z2134 u106 106),(R (R Z5703 u48 48) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3186,(R Z7058 u34 34),Z3186,Z3186⟩⟩,⟨⟨Z512,(R Z4516 u96 96),Z512,Z512⟩,⟨Z1405,(R Z5181 u124 124),Z1405,Z1405⟩,⟨(R u110 Z2394 110),(R Z5811 u48 48),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z4759,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1553,(R (R Z5299 u48 48) u84 84),Z1553,Z1553⟩,⟨(R u116 Z2685 116),(R Z6193 u34 34),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3651,(R Z7363 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4036 u48 48),(R (R Z7734 u34 34) u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1064,(R Z4978 u76 76),Z1064,Z1064⟩,⟨(R u110 Z1955 110),(R Z5499 u48 48),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u42 Z2968 42),Z6785,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4280 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1308,(R Z5083 u86 86),Z1308,Z1308⟩,⟨Z2224,(R Z5726 u96 96),Z2224,Z2224⟩,⟨(R u110 Z3220 110),Z7117,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z587,(R Z4574 u48 48),Z587,Z587⟩,⟨Z1447,(R (R Z5202 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u110 Z2493 110),Z5836,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3455,(R Z7248 u34 34),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4855 u48 48) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6410 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3701,Z7439,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u76 76),(R Z7761 u34 34),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R (R Z5011 u76 76) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2019,(R Z5579 u124 124),Z2019,Z2019⟩,⟨(R u63 Z3023 63),Z6830,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4354 u48 48),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1339,(R Z5134 u48 48),Z1339,Z1339⟩,⟨(R u42 Z2256 42),(R (R Z5752 u96 96) u124 124),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3250 127),Z7146,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4634 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R Z5237 u84 84),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z5867,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3524,Z7282,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4894 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z5349 u86 86),Z1791,Z1791⟩,⟨Z2781,(R (R Z6543 u34 34) u104 104),Z2781,Z2781⟩,⟨Z3765,Z7573,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4138,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5034 u76 76) u124 124),Z1257,Z1257⟩,⟨Z2049,(R Z5654 u96 96),Z2049,Z2049⟩,⟨(R Z3097 u52 52),(R Z6867 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4454 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z5153 u48 48),Z1383,Z1383⟩,⟨(R u110 Z2327 110),(R Z5783 u48 48),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3273 63),Z7186,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4712 u48 48),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1515,(R (R Z5267 u84 84) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z5995,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3594,(R Z7336 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z922,(R Z4920 u76 76),Z922,Z922⟩,⟨Z1827,(R (R Z5372 u86 86) u96 96),Z1827,Z1827⟩,⟨(R u127 Z2846 127),Z6655,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3858,Z7632,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z7644 u34 34),(R u1 Z7 1)⟩,⟨Z937,(R (R Z4927 u76 76) u84 84),Z937,Z937⟩,⟨(R u116 Z1852 116),(R Z5381 u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2859,Z6687,Z2859,Z2859⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4158,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1264,(R (R Z5045 u76 76) u124 124),Z1264,Z1264⟩,⟨(R Z2055 u48 48),(R (R Z5661 u96 96) u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u127 Z3151 127),Z7038,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4472 u96 96),Z459,Z459⟩,⟨Z1392,Z5162,Z1392,Z1392⟩,⟨Z2338,(R Z5792 u48 48),Z2338,Z2338⟩,⟨Z3317,(R Z7192 u34 34),Z3317,Z3317⟩⟩,⟨⟨(R u110 Z716 110),(R Z4724 u124 124),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1520,(R (R Z5275 u84 84) u124 124),Z1520,Z1520⟩,⟨(R u49 Z2610 49),Z6027,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,Z7344,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3903,(R Z7692 u34 34),(R u65 Z31 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4946 u76 76) u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1911,(R Z5411 u86 86),Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6759,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4218 u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1297,(R (R Z5071 u84 84) u124 124),Z1297,Z1297⟩,⟨(R u42 Z2152 42),(R Z5712 u96 96),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3200 u46 46),(R Z7072 u34 34),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4534 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5189 u48 48),Z1410,Z1410⟩,⟨(R u110 (R Z2399 u106 106) 110),Z5823,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3397,(R Z7231 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),(R Z4775 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5305 u84 84) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z6226,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3670,Z7397,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4058 u76 76) u86 86),(R (R Z7741 u34 34) u104 104),Z88⟩,⟨Z1075,(R (R Z4989 u76 76) u124 124),Z1075,Z1075⟩,⟨(R u110 (R u70 Z1968 70) 110),(R Z5541 u96 96),(R u110 (R u70 Z1968 70) 110),(R u110 (R u70 Z1968 70) 110)⟩,⟨(R u42 Z2984 42),Z6816,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4300 u48 48) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5104 u96 96),Z1321,Z1321⟩,⟨Z2236,(R Z5738 u96 96),Z2236,Z2236⟩,⟨(R u63 Z3233 63),Z7123,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1471,(R (R Z5207 u84 84) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z5856,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R Z7255 u34 34),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z766 15),Z4868,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1751,(R Z5330 u86 86),Z1751,Z1751⟩,⟨Z2755,Z6446,Z2755,Z2755⟩,⟨Z3716,(R Z7448 u34 34),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4108 u48 48) u76 76),Z7786,Z156⟩,⟨Z1167,(R (R Z5019 u76 76) u124 124),Z1167,Z1167⟩,⟨(R Z2028 u104 104),(R (R Z5604 u48 48) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3057 127),Z6837,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4374,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1355,(R Z5139 u96 96),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5764 u48 48),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3255 127),(R Z7157 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z683,Z4648,Z683,Z683⟩,⟨Z1502,(R Z5248 u84 84),Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z5907,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3540,Z7296,Z3540,Z3540⟩⟩,⟨⟨Z876,(R Z4900 u48 48),Z876,Z876⟩,⟨Z1800,(R Z5360 u86 86),Z1800,Z1800⟩,⟨(R Z2803 u86 86),(R Z6562 u34 34),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3813,(R Z7588 u34 34),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R Z7650 u34 34),(R u65 Z19 65)⟩,⟨Z943,(R (R Z4932 u76 76) u84 84),Z943,Z943⟩,⟨(R u116 Z1860 116),(R Z5389 u86 86),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2886 116),(R Z6738 u34 34),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z213 1),Z4172,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,(R Z5050 u76 76),Z1283,Z1283⟩,⟨Z2109,(R Z5678 u124 124),Z2109,Z2109⟩,⟨(R u127 Z3162 127),(R Z7043 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4490,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1398,Z5167,Z1398,Z1398⟩,⟨(R u110 Z2378 110),(R Z5803 u48 48),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3323,Z7197,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4735 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1532,(R Z5282 u84 84),Z1532,Z1532⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6150,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3619,(R Z7353 u34 34),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,Z7703,(R u1 Z37 1)⟩,⟨Z1026,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1026,Z1026⟩,⟨Z1919,(R (R Z5415 u86 86) u124 124),Z1919,Z1919⟩,⟨(R u113 Z2952 113),(R Z6772 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R Z4258 u86 86),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1301,(R Z5075 u86 86),Z1301,Z1301⟩,⟨Z2191,(R Z5717 u96 96),Z2191,Z2191⟩,⟨(R u110 Z3209 110),Z7096,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4542 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1414,(R (R Z5194 u84 84) u86 86),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5828 u48 48),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R Z7238 u34 34),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z749 79),(R Z4789 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),(R (R Z5309 u48 48) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6291,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7424 u34 34),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),(R (R Z7748 u34 34) u104 104),(R u65 Z115 65)⟩,⟨Z1094,(R (R Z5003 u76 76) u96 96),Z1094,Z1094⟩,⟨Z1978,(R Z5557 u124 124),Z1978,Z1978⟩,⟨(R (R Z3012 u106 106) u124 124),Z6820,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4314,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1327,Z5118,Z1327,Z1327⟩,⟨Z2241,(R Z5742 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3239 63),(R Z7129 u34 34),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z643,Z4604,Z643,Z643⟩,⟨Z1481,(R (R Z5224 u84 84) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z5860 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z7267,Z3493,Z3493⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4879 u48 48),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1762 u106 106),(R (R Z5336 u48 48) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,(R Z6494 u34 34),Z2769,Z2769⟩,⟨Z3733,Z7459,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,(R Z4122 u84 84),Z7810,Z161⟩,⟨(R u88 Z1218 88),(R (R Z5025 u48 48) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2034,(R Z5621 u48 48),Z2034,Z2034⟩,⟨(R Z3068 u124 124),(R Z6842 u34 34),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4422,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R (R Z5144 u48 48) u96 96),Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5775 u48 48),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3261 127),Z7175,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R Z4688 u124 124),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨Z1508,(R (R Z5259 u84 84) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2548 49),Z5935,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3560,Z7305,Z3560,Z3560⟩⟩,⟨⟨Z888,(R (R Z4910 u76 76) u96 96),Z888,Z888⟩,⟨Z1813,(R (R Z5364 u86 86) u96 96),Z1813,Z1813⟩,⟨(R u63 Z2814 63),Z6583,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3827,(R Z7596 u34 34),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R Z7668 u104 104),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z4936 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,(R Z5403 u86 86),Z1873,Z1873⟩,⟨(R u88 Z2900 88),Z6751,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4180,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1288,(R (R Z5054 u76 76) u124 124),Z1288,Z1288⟩,⟨(R Z2130 u106 106),(R Z5694 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),Z7052,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4506 u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨(R u110 Z2388 110),Z5808,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3351,Z7216,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z733 15),(R Z4752 u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5288 u48 48) u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z6167,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,(R Z7357 u34 34),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u96 96),(R Z7713 u104 104),(R u65 Z63 65)⟩,⟨Z1046,(R (R Z4975 u48 48) u76 76),Z1046,Z1046⟩,⟨Z1924,(R Z5429 u124 124),Z1924,Z1924⟩,⟨(R u113 Z2958 113),Z6782,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R Z4270 u86 86) u96 96),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1305,(R Z5079 u86 86),Z1305,Z1305⟩,⟨Z2218,(R Z5722 u96 96),Z2218,Z2218⟩,⟨(R u110 Z3215 110),(R Z7108 u34 34),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z581,(R Z4552 u96 96),Z581,Z581⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5198 u84 84) u86 86),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5833 u48 48) u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),(R Z4838 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6318,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3696,Z7435,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4086 u76 76),(R Z7754 u34 34),(R u65 Z126 65)⟩,⟨Z1142,(R (R (R Z5008 u48 48) u76 76) u96 96),Z1142,Z1142⟩,⟨Z2003,(R Z5573 u48 48),Z2003,Z2003⟩,⟨(R (R Z3017 u106 106) u124 124),Z6827,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z349,Z4334,Z349,Z349⟩,⟨Z1335,Z5128,Z1335,Z1335⟩,⟨Z2250,(R (R Z5749 u48 48) u96 96),Z2250,Z2250⟩,⟨(R u63 Z3247 63),(R Z7135 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4616 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5233 u84 84) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R (R Z5864 u48 48) u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3508,(R Z7276 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4890 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1787,(R Z5340 u86 86),Z1787,Z1787⟩,⟨Z2775,(R Z6538 u34 34),Z2775,Z2775⟩,⟨Z3741,(R Z7472 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z165,(R Z4127 u86 86),(R Z7826 u104 104),Z165⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5030 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2042,(R Z5643 u48 48),Z2042,Z2042⟩,⟨Z3094,Z6854,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),Z4440,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,Z5148,Z1377,Z1377⟩,⟨(R Z2318 u46 46),Z5780,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3268 63),Z7179,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4704 u124 124),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1512,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1512,Z1512⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5986,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3585,Z7332,Z3585,Z3585⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4917 u48 48) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1818,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1818,Z1818⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,(R Z7617 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7688 u34 34),(R u65 Z27 65)⟩,⟨Z973,(R (R (R Z4941 u76 76) u86 86) u96 96),Z973,Z973⟩,⟨Z1899,(R Z5407 u86 86),Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z6755,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4190 u84 84) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R Z5065 u84 84),Z1293,Z1293⟩,⟨Z2135,(R Z5704 u48 48),Z2135,Z2135⟩,⟨Z3192,Z7066,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z518 15),(R Z4520 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,Z5182,Z1406,Z1406⟩,⟨(R u110 (R Z2395 u106 106) 110),(R (R Z5812 u48 48) u124 124),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3359,Z7227,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),Z4762,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5301 u84 84) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6194 u34 34),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3661,Z7368,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4044 u124 124),(R Z7735 u34 34),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1070 u86 86),(R (R Z4980 u76 76) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u70 Z1957 70),Z5509,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u42 Z2977 42),(R Z6786 u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4282 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1315,(R (R Z5084 u48 48) u86 86),Z1315,Z1315⟩,⟨Z2225,(R Z5727 u96 96),Z2225,Z2225⟩,⟨(R u110 Z3222 110),(R Z7118 u34 34),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z588,(R Z4576 u48 48),Z588,Z588⟩,⟨Z1452,(R (R Z5203 u84 84) u86 86),Z1452,Z1452⟩,⟨(R u110 Z2496 110),(R Z5837 u124 124),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3456,(R Z7249 u34 34),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),(R Z4858 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5323 u48 48) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6411 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3703,Z7442,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4100 u76 76),(R Z7762 u34 34),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z5012 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2022,(R (R Z5582 u48 48) u124 124),Z2022,Z2022⟩,⟨(R u63 Z3024 63),Z6831,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4356 u48 48),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1340,Z5135,Z1340,Z1340⟩,⟨(R u42 Z2257 42),Z5756,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3251 127),Z7151,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4636 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,(R (R Z5243 u48 48) u84 84),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z5869 u48 48) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z7285,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4895,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,(R (R Z5352 u86 86) u96 96),Z1796,Z1796⟩,⟨Z2790,(R Z6546 u34 34),Z2790,Z2790⟩,⟨Z3773,Z7577,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4140,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1259,(R Z5035 u76 76),Z1259,Z1259⟩,⟨(R Z2051 u48 48),(R Z5655 u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3124,Z6872,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4456 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z5156,Z1387,Z1387⟩,⟨(R u110 Z2328 110),(R (R Z5784 u48 48) u124 124),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3292 127),Z7187,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),(R (R Z4714 u48 48) u124 124),(R u110 (R u70 Z712 70) 110),(R u110 (R u70 Z712 70) 110)⟩,⟨Z1516,(R Z5268 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6002 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,Z7338,Z3595,Z3595⟩⟩,⟨⟨Z923,(R (R (R Z4921 u76 76) u84 84) u86 86),Z923,Z923⟩,⟨Z1836,(R Z5373 u86 86),Z1836,Z1836⟩,⟨(R u127 Z2847 127),Z6667,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3859,(R Z7633 u34 34),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R (R Z7645 u34 34) u104 104),(R u1 Z8 1)⟩,⟨Z938,(R (R Z4928 u76 76) u84 84),Z938,Z938⟩,⟨Z1853,(R Z5385 u86 86),Z1853,Z1853⟩,⟨(R (R Z2881 u24 24) u52 52),Z6711,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1265,(R Z5046 u76 76),Z1265,Z1265⟩,⟨(R Z2056 u48 48),(R Z5662 u96 96),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u127 Z3152 127),Z7040,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z471,Z4478,Z471,Z471⟩,⟨Z1393,(R Z5163 u124 124),Z1393,Z1393⟩,⟨Z2347,(R Z5794 u124 124),Z2347,Z2347⟩,⟨Z3318,Z7193,Z3318,Z3318⟩⟩,⟨⟨(R u110 (R u70 Z717 70) 110),Z4728,(R u110 (R u70 Z717 70) 110),(R u110 (R u70 Z717 70) 110)⟩,⟨Z1521,(R Z5277 u84 84),Z1521,Z1521⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6130 u34 34),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3616,Z7345,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R Z7695 u34 34),(R u65 Z32 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4947 u76 76) u86 86),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1912,(R (R Z5412 u48 48) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2943 113),Z6762,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4238 u48 48) u84 84),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1298,(R Z5072 u84 84),Z1298,Z1298⟩,⟨(R (R u42 (R Z2158 u34 34) 42) u46 46),(R (R Z5713 u48 48) u96 96),(R (R u42 (R Z2158 u34 34) 42) u46 46),(R (R u42 (R Z2158 u34 34) 42) u46 46)⟩,⟨(R Z3201 u46 46),Z7080,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4536 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,Z5191,Z1411,Z1411⟩,⟨(R u110 (R Z2400 u106 106) 110),(R Z5824 u48 48),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3399,Z7233,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4780 u48 48) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5306 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6231,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3677,(R Z7413 u34 34),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4060 u76 76) u86 86),(R Z7742 u34 34),(R u1 Z91 1)⟩,⟨Z1081,(R (R Z4991 u76 76) u96 96),Z1081,Z1081⟩,⟨(R u70 Z1969 70),(R Z5547 u48 48),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2987,Z6817,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4306 u86 86) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1324,Z5112,Z1324,Z1324⟩,⟨Z2237,(R (R Z5739 u48 48) u96 96),Z2237,Z2237⟩,⟨(R u63 Z3235 63),Z7126,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4592,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z5212 u84 84),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z5857 u48 48),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z7256 u34 34),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),Z4871,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1759 u106 106),(R Z5331 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2764,(R Z6454 u34 34),Z2764,Z2764⟩,⟨Z3718,(R Z7451 u34 34),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4116 u76 76) u124 124),Z7789,Z158⟩,⟨Z1168,(R Z5021 u76 76),Z1168,Z1168⟩,⟨Z2029,(R (R Z5606 u96 96) u124 124),Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R Z6839 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4406 u48 48),Z406,Z406⟩,⟨Z1364,(R Z5140 u96 96),Z1364,Z1364⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5766 u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3256 127),Z7165,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4676,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1503,(R Z5255 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z5911,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3543,(R Z7297 u34 34),Z3543,Z3543⟩⟩,⟨⟨Z877,(R (R Z4904 u76 76) u84 84),Z877,Z877⟩,⟨Z1808,(R (R Z5361 u86 86) u124 124),Z1808,Z1808⟩,⟨(R Z2804 u86 86),(R Z6563 u34 34),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3816,(R Z7589 u34 34),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7651 u34 34),(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z4933 u48 48) u76 76) u84 84),Z960,Z960⟩,⟨(R u116 Z1864 116),(R (R Z5393 u48 48) u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u88 Z2889 88),Z6746,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4174 u48 48),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1285,(R (R Z5051 u48 48) u76 76),Z1285,Z1285⟩,⟨Z2121,Z5679,Z2121,Z2121⟩,⟨(R u127 Z3163 127),Z7047,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z480,Z4494,Z480,Z480⟩,⟨Z1399,(R Z5168 u48 48),Z1399,Z1399⟩,⟨(R u110 Z2382 110),(R Z5805 u124 124),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3324,Z7200,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4742 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1533,(R (R Z5283 u84 84) u124 124),Z1533,Z1533⟩,⟨(R u113 Z2632 113),Z6151,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7354 u34 34),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3959 u48 48),Z7706,(R u1 Z38 1)⟩,⟨Z1027,(R (R Z4951 u76 76) u86 86),Z1027,Z1027⟩,⟨Z1920,(R Z5416 u86 86),Z1920,Z1920⟩,⟨(R u113 Z2953 113),Z6774,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4262 u86 86),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1302,(R Z5076 u86 86),Z1302,Z1302⟩,⟨Z2212,(R Z5719 u96 96),Z2212,Z2212⟩,⟨(R u110 Z3211 110),(R Z7097 u34 34),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z573,(R Z4544 u96 96),Z573,Z573⟩,⟨Z1418,(R (R Z5195 u84 84) u86 86),Z1418,Z1418⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5830 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,Z7239,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4795 u48 48) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R (R Z5310 u84 84) u124 124),Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z6310 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,Z7429,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4076 u76 76),(R (R Z7749 u34 34) u104 104),(R u65 Z116 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5004 u76 76) u96 96),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1980,Z5558,Z1980,Z1980⟩,⟨(R Z3013 u124 124),Z6821,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨Z2242,(R Z5746 u96 96),Z2242,Z2242⟩,⟨(R u63 Z3241 63),(R (R Z7130 u34 34) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4606 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,(R Z5225 u84 84),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z5861,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z7270,Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4881 u124 124),Z811,Z811⟩,⟨(R Z1763 u106 106),(R Z5337 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2771,(R Z6495 u34 34),Z2771,Z2771⟩,⟨Z3735,Z7463,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,(R Z4124 u84 84),(R Z7821 u104 104),Z162⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5026 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2036,Z5627,Z2036,Z2036⟩,⟨Z3087,(R Z6843 u34 34),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z423 1),(R Z4426 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R Z5145 u96 96),Z1371,Z1371⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5777 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3263 127),Z7176,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),Z4692,(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨Z1509,(R (R Z5260 u84 84) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2550 49),Z5962,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3561,Z7306,Z3561,Z3561⟩⟩,⟨⟨Z889,(R Z4912 u76 76),Z889,Z889⟩,⟨Z1814,(R (R Z5365 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u63 Z2815 63),Z6599,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3828,Z7604,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7672 u104 104),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z4937 u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1892,(R (R Z5404 u48 48) u86 86),Z1892,Z1892⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6752,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4184 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,(R (R Z5057 u84 84) u86 86),Z1289,Z1289⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,Z7053,Z3175,Z3175⟩⟩,⟨⟨(R Z510 u106 106),Z4510,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1403,(R Z5179 u48 48),Z1403,Z1403⟩,⟨(R u110 Z2389 110),(R Z5809 u124 124),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3352,(R Z7217 u34 34),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z734 15),Z4756,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5290 u84 84) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6186,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,(R Z7360 u34 34),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4008 u96 96),(R Z7716 u104 104),(R u65 Z65 65)⟩,⟨Z1048,(R Z4976 u76 76),Z1048,Z1048⟩,⟨Z1927,Z5430,Z1927,Z1927⟩,⟨Z2961,(R Z6783 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4272 u86 86) u96 96),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1306,(R Z5080 u86 86),Z1306,Z1306⟩,⟨Z2219,(R (R Z5723 u96 96) u124 124),Z2219,Z2219⟩,⟨Z3218,Z7113,Z3218,Z3218⟩⟩,⟨⟨Z582,Z4560,Z582,Z582⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5199 u84 84) u86 86),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5834 u48 48),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,Z7246,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4845 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5315 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6330,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,Z7436,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4088 u76 76),(R Z7757 u34 34),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5009 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,(R Z5575 u124 124),Z2015,Z2015⟩,⟨Z3018,Z6828,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4336,Z353,Z353⟩,⟨Z1336,Z5129,Z1336,Z1336⟩,⟨Z2251,(R (R Z5750 u96 96) u124 124),Z2251,Z2251⟩,⟨(R u127 Z3248 127),(R Z7136 u34 34),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4620,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1493,(R Z5235 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z5865 u48 48),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R Z7277 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4892 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1788,(R (R Z5341 u86 86) u96 96),Z1788,Z1788⟩,⟨Z2776,(R Z6539 u34 34),Z2776,Z2776⟩,⟨Z3756,Z7481,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z166,Z4130,(R Z7832 u104 104),Z166⟩,⟨Z1235,(R Z5031 u76 76),Z1235,Z1235⟩,⟨Z2043,(R (R Z5648 u48 48) u124 124),Z2043,Z2043⟩,⟨(R Z3095 u52 52),Z6861,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4448,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5149,Z1381,Z1381⟩,⟨(R Z2319 u46 46),(R Z5781 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3269 63),(R Z7181 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),Z4708,(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨Z1513,(R (R Z5265 u84 84) u96 96),Z1513,Z1513⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z5990 u34 34),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3589,(R Z7333 u34 34),Z3589,Z3589⟩⟩,⟨⟨(R Z915 u86 86),(R Z4918 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1823,(R (R Z5370 u86 86) u96 96),Z1823,Z1823⟩,⟨(R u127 Z2840 127),(R Z6646 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3847,Z7622,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R Z7689 u34 34),(R u65 Z28 65)⟩,⟨Z978,(R (R Z4942 u76 76) u86 86),Z978,Z978⟩,⟨Z1900,(R (R Z5408 u48 48) u86 86),Z1900,Z1900⟩,⟨(R u49 Z2927 49),Z6756,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4194 u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1294,(R Z5067 u84 84),Z1294,Z1294⟩,⟨(R u42 Z2139 42),Z5706,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3195,Z7067,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4522 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,(R Z5185 u124 124),Z1407,Z1407⟩,⟨(R u110 (R Z2396 u106 106) 110),(R Z5813 u48 48),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3392,(R Z7228 u34 34),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),(R Z4764 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5302 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6195 u34 34),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3663,Z7375,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R Z7736 u34 34),(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),(R Z4981 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u110 (R u70 Z1959 70) 110),Z5520,(R u110 (R u70 Z1959 70) 110),(R u110 (R u70 Z1959 70) 110)⟩,⟨Z2978,Z6791,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z314 15),(R Z4290 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1317,(R Z5085 u86 86),Z1317,Z1317⟩,⟨Z2229,(R (R Z5728 u48 48) u96 96),Z2229,Z2229⟩,⟨(R u110 Z3223 110),Z7119,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z589,(R Z4582 u124 124),Z589,Z589⟩,⟨Z1456,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1456,Z1456⟩,⟨(R Z2505 u104 104),(R Z5853 u48 48),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3458,(R (R Z7250 u34 34) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4859,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5325 u86 86) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6430,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3706,(R Z7444 u34 34),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,(R Z4102 u76 76),(R Z7768 u34 34),Z139⟩,⟨(R u88 Z1159 88),(R Z5013 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),(R Z5584 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6832 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4358,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1341,(R Z5136 u124 124),Z1341,Z1341⟩,⟨(R u42 Z2258 42),(R Z5757 u48 48),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3252 127),(R Z7152 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4642 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,(R Z5244 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z5870 u48 48),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3527,Z7286,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4896 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,(R Z5353 u86 86),Z1797,Z1797⟩,⟨Z2800,(R Z6547 u34 34),Z2800,Z2800⟩,⟨Z3774,(R Z7578 u34 34),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4142,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1260,(R Z5042 u76 76),Z1260,Z1260⟩,⟨(R Z2052 u48 48),(R Z5657 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3127 63),Z6876,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5157,Z1388,Z1388⟩,⟨(R u110 Z2329 110),(R Z5785 u48 48),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3293 127),Z7189,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4716 u48 48) u124 124),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1517,(R Z5269 u84 84),Z1517,Z1517⟩,⟨(R u113 Z2577 113),Z6010,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3602,Z7341,Z3602,Z3602⟩⟩,⟨⟨Z924,(R (R Z4923 u76 76) u84 84),Z924,Z924⟩,⟨Z1846,(R Z5374 u86 86),Z1846,Z1846⟩,⟨(R u127 Z2849 127),Z6682,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3860,Z7638,Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28201 ok28201)
