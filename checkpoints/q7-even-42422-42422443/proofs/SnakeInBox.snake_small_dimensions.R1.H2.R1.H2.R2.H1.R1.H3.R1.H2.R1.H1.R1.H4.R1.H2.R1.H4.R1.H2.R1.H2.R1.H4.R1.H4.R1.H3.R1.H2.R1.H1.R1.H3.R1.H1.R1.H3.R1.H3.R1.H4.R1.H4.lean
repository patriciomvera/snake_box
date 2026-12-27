import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s17410 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297942731852075089960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 666607512983797768) (lf 131403384971407) (lf 131403384971407)) (lf 1843415) (lf 1056865)) (node (node (lf 1695887) (lf 927836086473392172) (lf 1695887) (lf 1695887)) (node (lf 3825655861) (lf 1098989367538040844) (lf 3825655861) (lf 3825655861)) (lf 12987084341976450596896) (lf 3375457)) (node (node (lf 14698111115) (lf 1008906378532159542) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 828753598149492774) (lf 1630403) (lf 1630403)) (lf 7584211023) (lf 878301994438541356)) (node (node (lf 8486322021408760414342) (lf 1004403882979688484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 9002947967751213940810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1693419988264583224) (lf 1080977173353726030))) (node (node (node (lf 872488965) (lf 1080956277062434856) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 747672312182259720) (lf 32439284441139) (lf 32439284441139)) (lf 9224371956933029609626) (lf 3490079)) (node (node (lf 12013707411) (lf 8265105209906579554348) (lf 12013707411) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 9002902902068126203924) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1925315) (lf 3424633)) (node (node (lf 270351) (lf 860288693024784392) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 9002857882564526833714) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248952529) (lf 107214061240366)) (node (node (lf 12416524453) (lf 945860936248999974) (lf 12416524453) (lf 12416524453)) (lf 16175079633) (lf 16980599003) (lf 1117012567442522202))) (node (node (node (lf 1105927) (lf 7822203208151649861676) (lf 1105927) (lf 1105927)) (node (lf 64325255864371) (lf 882795691481792524) (lf 64325255864371) (lf 64325255864371)) (lf 6510321693) (lf 3522871)) (node (node (lf 14295474325) (lf 1080959575597154350) (lf 14295474325) (lf 14295474325)) (node (lf 4094124077) (lf 7305712384087305895972) (lf 4094124077) (lf 4094124077)) (lf 16443547845) (lf 107212853116956)) (node (node (lf 794657) (lf 105015306240012) (lf 794657) (lf 794657)) (node (lf 1053955576127045770) (lf 7748569360841078079544) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528306159701) (lf 119859854393396)) (node (node (lf 8633859947400709554314) (lf 882810542673657912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 46734814781461) (lf 1153060609606975676) (lf 8855211860285916020764))) (node (node (node (lf 1122439) (lf 1116987273641361452) (lf 1122439) (lf 1122439)) (node (lf 31339772796967) (lf 101162317971468) (lf 31339772796967) (lf 31339772796967)) (lf 9298167940976811344028) (lf 3359055)) (node (node (lf 1515671) (lf 1135009369000722484) (lf 1515671) (lf 1515671)) (node (lf 103916332482716) (lf 882795694166409252) (lf 103916332482716) (lf 103916332482716)) (lf 16175112361) (lf 107213658587176)) (node (node (lf 1026915284316102818) (lf 14966161420) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 6241689613) (lf 7674755369545411149892) (lf 6241689613) (lf 6241689613)) (lf 8121147479) (lf 954870335869190202)) (node (node (lf 7315365933) (lf 945863686705791044) (lf 7315365933) (lf 7315365933)) (lf 14832804037) (lf 2056415) (lf 7600833269868454576168)))) (node (node (node (node (lf 1335429) (lf 927833887449972776) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 74774038544392) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 2040021) (lf 17249018097)) (node (node (lf 14026924169) (lf 1116987273641525292) (lf 14026924169) (lf 14026924169)) (node (lf 3825639465) (lf 7305649324896429572116) (lf 3825639465) (lf 3825639465)) (lf 942187) (lf 3490145)) (node (node (lf 51131384569877) (lf 9150593966940080570422) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 9002947947960004640806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194343) (lf 954870334929666092)) (node (node (lf 31338833174565) (lf 1004410480049553444) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 9003002010946742485066) (lf 6510223439) (lf 6510223439)) (lf 16712130745) (lf 981901280086278228))) (node (node (node (lf 1409392645) (lf 8265096200508301541416) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319405306755432466) (lf 7674674271766769500168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6510321755) (lf 3309861)) (node (node (lf 14161240211) (lf 8265123224305089069100) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 9003001981259928535060) (lf 138001394393259) (lf 138001394393259)) (lf 1597603) (lf 3187075)) (node (node (lf 1269911) (lf 990896930509520904) (lf 1269911) (lf 1269911)) (node (lf 44535120437257) (lf 9002857885863061717048) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219) (lf 981891932828155950)) (node (node (lf 1400875) (lf 1098983323579875366) (lf 1400875) (lf 1400875)) (lf 120410953392339) (lf 16846250203) (lf 1135030264486920288))) (node (node (node (lf 11208302727) (lf 8855220876281263800364) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 90167201529868) (lf 29140480991253) (lf 29140480991253)) (lf 68725718556701) (lf 3375425)) (node (node (lf 5838921751) (lf 1080959575597318190) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 7231952429390097743908) (lf 68723570860085) (lf 68723570860085)) (lf 1958119) (lf 927848736091652124)) (node (node (lf 417827) (lf 105015977410572) (lf 417827) (lf 417827)) (node (lf 7315529803) (lf 8117450201319434911804) (lf 7315529803) (lf 7315529803)) (lf 68727329169461) (lf 136352529055796)) (node (node (lf 3020251173) (lf 1004418177973239864) (lf 3020251173) (lf 3020251173)) (lf 64327672045589) (lf 1153060609204125884) (lf 1008892084880834588))) (node (node (node (lf 1138699) (lf 7822239236948668891180) (lf 1138699) (lf 1138699)) (node (lf 11437512781245968695334) (lf 103361341259788) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 778331) (lf 3490127)) (node (node (lf 101165137297544) (lf 136347495497780) (lf 101165137297544) (lf 101165137297544)) (node (lf 138551150084252) (lf 891802893421166628) (lf 138551150084252) (lf 138551150084252)) (lf 131956832239784) (lf 981891932425502760)) (node (node (lf 1368103) (lf 860278798225293332) (lf 1368103) (lf 1368103)) (node (lf 12249052440094292082700) (lf 9002920942854914785348) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 16712130791) (lf 113262784528456)) (node (node (lf 59927477723149) (lf 1098986074036666436) (lf 59927477723149) (lf 59927477723149)) (lf 14295802005) (lf 1958111) (lf 8264916056523206393896)))) (node (node (node (node (lf 1597575) (lf 1008898681950601256) (lf 1597575) (lf 1597575)) (node (lf 385065) (lf 9002677715489687502856) (lf 385065) (lf 385065)) (lf 104576584825608357357961242) (lf 3326211)) (node (node (lf 13959807112) (lf 8855364991469339918380) (lf 13959807112) (lf 13959807112)) (node (lf 12416639145) (lf 801722104780570644) (lf 12416639145) (lf 12416639145)) (lf 1990885) (lf 3342691)) (node (node (lf 121506572230805) (lf 1117015860944044104) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 7453331375972059414570) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911023) (lf 1080958479508570156)) (node (node (lf 31338833174537) (lf 1098983323445657636) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192783) (lf 1098999263142969436) (lf 62128917192783) (lf 62128917192783)) (lf 17249018041) (lf 1135023667417153620))) (node (node (node (lf 4630683653) (lf 8855446054063609479208) (lf 4630683653) (lf 4630683653)) (node (lf 837769598262853778) (lf 846751503984590856) (lf 837769598262853778) (lf 837769598262853778)) (lf 51133398294557) (lf 3227943)) (node (node (lf 46731190509587) (lf 9150593961442522431532) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260044443) (lf 8117315080136474017828) (lf 138001260044443) (lf 138001260044443)) (lf 7315693637) (lf 3506557)) (node (node (lf 1237135) (lf 105013292728332) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 7748515317645549535288) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 1135014320159031342)) (node (node (lf 102816082665643) (lf 122606955888682) (lf 102816082665643) (lf 102816082665643)) (lf 8929188018558074372242) (lf 70926889492541) (lf 6346436651858344083484))) (node (node (node (lf 11208417415) (lf 837764092583641132) (lf 11208417415) (lf 11208417415)) (node (lf 64325524332597) (lf 846770192460890124) (lf 64325524332597) (lf 64325524332597)) (lf 139103053766869) (lf 3547567)) (node (node (lf 1761431) (lf 8855392014166615818286) (lf 1761431) (lf 1761431)) (node (lf 8389107765) (lf 9002839860469435924516) (lf 8389107765) (lf 8389107765)) (lf 16040911047) (lf 1008913529384468508)) (node (node (lf 1466531) (lf 122608834625548) (lf 1466531) (lf 1466531)) (node (lf 5033730061) (lf 891816087560699964) (lf 5033730061) (lf 5033730061)) (lf 139104933028053) (lf 954870335600754742)) (node (node (lf 24741897609229) (lf 1004411581171810364) (lf 24741897609229) (lf 24741897609229)) (lf 12544308438262509879316) (lf 974959) (lf 8855274910680699322396))) (node (node (node (lf 13624369291) (lf 8855256905078282829868) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 990899676335603724) (lf 101717107859607) (lf 101717107859607)) (lf 1827035) (lf 3408215)) (node (node (lf 6107389979) (lf 1117009263874179124) (lf 6107389979) (lf 6107389979)) (node (lf 499769) (lf 936838889694953508) (lf 499769) (lf 499769)) (lf 1925227) (lf 1116999921246863400)) (node (node (lf 88859811120685952419553314) (lf 1004406080929234964) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100948774286038799349235726) (lf 990899677409542212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577781975) (lf 123158389325896)) (node (node (lf 11611226276) (lf 122608834936902) (lf 11611226276) (lf 11611226276)) (lf 134704470204565) (lf 8658067569) (lf 783718697629237288)))) (node (node (node (node (lf 1335443) (lf 8264961092519480180776) (lf 1335443) (lf 1335443)) (node (lf 925741) (lf 738665112927502344) (lf 925741) (lf 925741)) (lf 138003542139035) (lf 3277077)) (node (node (lf 5570207763) (lf 8265096202707324796972) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 7748515297854340235284) (lf 33539064487979) (lf 33539064487979)) (lf 1990887) (lf 3277173)) (node (node (lf 120956816408724) (lf 105012487356424) (lf 120956816408724) (lf 120956816408724)) (node (lf 43435608825863) (lf 936842188229836842) (lf 43435608825863) (lf 43435608825863)) (lf 8657969261) (lf 1135001675037114412)) (node (node (lf 3825541129) (lf 860288695038050342) (lf 3825541129) (lf 3825541129)) (lf 62128917192777) (lf 8389615675) (lf 1117010368419266646))) (node (node (node (lf 11074183301) (lf 6715398563727063498796) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 765702099425329164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510321749) (lf 3162419)) (node (node (lf 83418980840616371454885892) (lf 9298276000423524368428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150619963546) (lf 7674611236765148987428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6778560549) (lf 3539327)) (node (node (lf 1826959) (lf 105014500835340) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 7748524324844804292664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846315699) (lf 13086818356)) (node (node (lf 102816082649227) (lf 122607492759602) (lf 102816082649227) (lf 102816082649227)) (lf 51132995625029) (lf 114852675792889672658288700) (lf 774704901304713244))) (node (node (node (lf 1122313) (lf 963864884029063212) (lf 1122313) (lf 1122313)) (node (lf 64325524299813) (lf 882806686598234124) (lf 64325524299813) (lf 64325524299813)) (lf 139103322218653) (lf 3457353)) (node (node (lf 14429642887) (lf 1008906378532012084) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 7305793448880598712356) (lf 103916399599773) (lf 103916399599773)) (lf 15503777959) (lf 878296496611885096)) (node (node (lf 88255274414891845003001860) (lf 122609640030220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315529797) (lf 9002947960054632546364) (lf 7315529797) (lf 7315529797)) (lf 1117027414004498644) (lf 1080971125167358006)) (node (node (lf 4094009381) (lf 1004411581708681284) (lf 4094009381) (lf 4094009381)) (lf 16443416787) (lf 2105583) (lf 774711498374479912))) (node (node (node (lf 5301985295) (lf 8264979109117012951084) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 936859778536783884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12987084341976450695248) (lf 3391835)) (node (node (lf 14698127515) (lf 1117015860944044084) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 6936777503711955402790) (lf 565315) (lf 565315)) (lf 16846250155) (lf 94568939159596)) (node (node (lf 100616656707719) (lf 1099000914557960212) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967751) (lf 9002947965552190685254) (lf 131405666967751) (lf 131405666967751)) (lf 70926621122617) (lf 954876383787122766)) (node (node (lf 3154468903) (lf 122609640243282) (lf 3154468903) (lf 3154468903)) (lf 14430134471) (lf 8658034785) (lf 7895990182247599030312))))) (node (node (node (node (node (lf 1106053) (lf 819747494782468136) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 738665108095467528) (lf 855780147877691534) (lf 855780147877691534)) (lf 2040023) (lf 17249050873)) (node (node (lf 11745222795) (lf 954857684640268332) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 114356457701388) (lf 66524279136309) (lf 66524279136309)) (lf 15101305041) (lf 3408225)) (node (node (lf 14698373275) (lf 1116992771199664182) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 7453331373773036159014) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 837764099630121004)) (node (node (lf 8486322024707295297670) (lf 860290893927120932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 8117513259410799607882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693423836756623416) (lf 1117005970372755534))) (node (node (node (lf 1409359877) (lf 7822347321140702724136) (lf 1409359877) (lf 1409359877)) (node (lf 63225878470707) (lf 9002812823478508863496) (lf 63225878470707) (lf 63225878470707)) (lf 9224371956382669815962) (lf 3178789)) (node (node (lf 14161191059) (lf 8855401020266358947884) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 8117513229723985657876) (lf 103916399648939) (lf 103916399648939)) (lf 1925283) (lf 3449251)) (node (node (lf 221207) (lf 1004403881100640264) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 9002902918560800620594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140753663541456) (lf 927848737299611694)) (node (node (lf 11342749833) (lf 990896932522786854) (lf 11342749833) (lf 11342749833)) (lf 131956429430990) (lf 16980598971) (lf 1135026965952036954))) (node (node (node (lf 2617319431) (lf 7895990184446622285868) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834789) (lf 891802890870751244) (lf 33538661834789) (lf 33538661834789)) (lf 68725987057693) (lf 3359035)) (node (node (lf 14295408773) (lf 1116988373152989230) (lf 14295408773) (lf 14295408773)) (node (lf 4094124061) (lf 801730900873592868) (lf 4094124061) (lf 4094124061)) (lf 16443547813) (lf 837759151358033948)) (node (node (lf 303139) (lf 122607492284428) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 936849884811231288) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 68727597867093) (lf 123158389325876)) (node (node (lf 8633913990596238000266) (lf 1004410481391730744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 64327135158293) (lf 9445872513900345000124) (lf 9150359765465805717532))) (node (node (node (lf 1122437) (lf 1135001672419278892) (lf 1122437) (lf 1122437)) (node (lf 31339772796951) (lf 882808885621522444) (lf 31339772796951) (lf 31339772796951)) (lf 1135030266232520860) (lf 3408207)) (node (node (lf 1220745) (lf 113254932742196) (lf 1220745) (lf 1220745)) (node (lf 138551150198956) (lf 9002893903664964468772) (lf 138551150198956) (lf 138551150198956)) (lf 16711983273) (lf 927848736896958504)) (node (node (lf 8412490009117514285188) (lf 134153237331980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315431437) (lf 7748542345840383574084) (lf 7315431437) (lf 7315431437)) (lf 8121147447) (lf 1008913531397734458)) (node (node (lf 7315234829) (lf 1004423676336767044) (lf 7315234829) (lf 7315234829)) (lf 16443482325) (lf 2056383) (lf 7822194198753371848744)))) (node (node (node (node (lf 1597573) (lf 954855485616848936) (lf 1597573) (lf 1597573)) (node (lf 3154485289) (lf 6051198663690790535176) (lf 3154485289) (lf 3154485289)) (lf 2040033) (lf 17248952545)) (node (node (lf 1163400) (lf 1135001672419442732) (lf 1163400) (lf 1163400)) (node (lf 8120639541) (lf 738671709997269012) (lf 8120639541) (lf 8120639541)) (lf 106994141370981130044981282) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 1008919572671742024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554259650) (lf 6936777505910978658346) (lf 125358554259650) (lf 125358554259650)) (lf 16175194319) (lf 981879287706239020)) (node (node (lf 22542605918217) (lf 891817740586237988) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 1098989367538319434) (lf 7583965263) (lf 7583965263)) (lf 2040053) (lf 1008922877850550356))) (node (node (node (lf 2483134469) (lf 8855392010868080934952) (lf 2483134469) (lf 2483134469)) (node (lf 102816619585683) (lf 7748461248061741924360) (lf 102816619585683) (lf 102816619585683)) (lf 68725987057755) (lf 3326245)) (node (node (lf 14161436819) (lf 8855419034664868462636) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 6789149506826970382372) (lf 102816351084699) (lf 102816351084699)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 1269903) (lf 1004423672310235144) (lf 1269903) (lf 1269903)) (node (lf 1477224663142154308) (lf 7305793459875714990136) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 7718199347) (lf 1008913530592428078)) (node (node (lf 32438747504683) (lf 860288695306485802) (lf 32438747504683) (lf 32438747504683)) (lf 133605361377491) (lf 16846250171) (lf 1117024662070427760))) (node (node (node (lf 13355786375) (lf 9150368781461153497132) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1098968476816801804) (lf 64324987412517) (lf 64324987412517)) (lf 8389369885) (lf 3440961)) (node (node (lf 1237139) (lf 1116988373153153070) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 7305739405685070168100) (lf 68723570860061) (lf 68723570860061)) (lf 2023655) (lf 954870333855924252)) (node (node (lf 1351843) (lf 107764957872140) (lf 1351843) (lf 1351843)) (node (lf 5436432397) (lf 882808888305942588) (lf 5436432397) (lf 5436432397)) (lf 112434528969722038816768052) (lf 138551552344116)) (node (node (lf 4094009387) (lf 122607895412792) (lf 4094009387) (lf 4094009387)) (lf 64327135043605) (lf 1056887) (lf 1116978477548339228))) (node (node (node (lf 2885787659) (lf 7896026213243641315372) (lf 2885787659) (lf 2885787659)) (node (lf 11437512781245968695318) (lf 891820483057057804) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 778327) (lf 3424597)) (node (node (lf 1269787) (lf 963883575726948404) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 9002902910864219226148) (lf 1564859) (lf 1564859)) (lf 136354878750888) (lf 1008913530189774888)) (node (node (lf 30239724216359) (lf 860285395295158292) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802430476) (lf 936856481880997956) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16712130743) (lf 116561319460936)) (node (node (lf 103915460059301) (lf 1099000917779185732) (lf 103915460059301) (lf 103915460059301)) (lf 16443416725) (lf 1958079) (lf 8855211866882985787432)))) (node (node (node (node (lf 1204363) (lf 1080956277062271016) (lf 1204363) (lf 1204363)) (node (lf 7583686697) (lf 6567779555349635563528) (lf 7583686697) (lf 7583686697)) (lf 104576584825608357357895706) (lf 3178761)) (node (node (lf 1704072) (lf 9150512896649229615148) (lf 1704072) (lf 1704072)) (node (lf 16711622839) (lf 7674674278363839266836) (lf 16711622839) (lf 16711622839)) (lf 1876163) (lf 3285391)) (node (node (lf 121508719730843) (lf 8855446074954330406990) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 846770195682263082) (lf 1630279) (lf 1630279)) (lf 16040714415) (lf 1080971124496269356)) (node (node (lf 3825541157) (lf 1099000915631702052) (lf 3825541157) (lf 3825541157)) (lf 6510223433) (lf 2039993) (lf 981902379597906006))) (node (node (node (lf 4630814725) (lf 9150593959243499175976) (lf 4630814725) (lf 4630814725)) (node (lf 1089973376620322978) (lf 8117477194329896861704) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8389369947) (lf 3195179)) (node (node (lf 46731190509573) (lf 9298167914032467279916) (lf 46731190509573) (lf 46731190509573)) (node (lf 7010609527555859234970) (lf 747687705345048612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693605) (lf 3359103)) (node (node (lf 1564823) (lf 122605478772748) (lf 1564823) (lf 1564823)) (node (lf 6107553867) (lf 882806689282687032) (lf 6107553867) (lf 6107553867)) (lf 16443662515) (lf 107214597963828)) (node (node (lf 96218878664843) (lf 1004403883919212594) (lf 96218878664843) (lf 96218878664843)) (lf 8929206032956583854226) (lf 68727329366077) (lf 6420223628153316507676))) (node (node (node (lf 13355901063) (lf 94562832252972) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 882798990016725004) (lf 31339638464533) (lf 31339638464533)) (lf 121510733455517) (lf 3195205)) (node (node (lf 12282159251) (lf 9150593962542034059310) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 7231970443788607258660) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 1116999920441557020)) (node (node (lf 1351717) (lf 111063492804620) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 8117477222917199183932) (lf 7315628107) (lf 7315628107)) (lf 9298276040563618513108) (lf 963877534855512118)) (node (node (lf 59926403964965) (lf 122608163848252) (lf 59926403964965) (lf 59926403964965)) (lf 12544308438262509764628) (lf 14093889000144529899614) (lf 9297996768450533867548))) (node (node (node (lf 13624500363) (lf 9150404810258172526636) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 107759387836428) (lf 100617327796375) (lf 100617327796375)) (lf 1827031) (lf 3424599)) (node (node (lf 10537361555) (lf 1008923970718318644) (lf 10537361555) (lf 10537361555)) (node (lf 466977) (lf 9002947946860493013028) (lf 466977) (lf 466977)) (lf 7315742763) (lf 783720904101576748)) (node (node (lf 88859811084653856798556166) (lf 882810540257738772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 9003002007648207601732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781943) (lf 131954482479176)) (node (node (lf 12617883818) (lf 1098987173548294214) (lf 12617883818) (lf 12617883818)) (lf 9003002017000365523092) (lf 8658067553) (lf 783718698971414568)))) (node (node (node (node (lf 1597587) (lf 9150404808059149271080) (lf 1597587) (lf 1597587)) (node (lf 925737) (lf 9002749773083725561864) (lf 925737) (lf 925737)) (lf 9224371956933029675210) (lf 3293461)) (node (node (lf 5570453523) (lf 8855392013067104190508) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 8117450179329202356244) (lf 67623924949035) (lf 67623924949035)) (lf 1892547) (lf 3309941)) (node (node (lf 990895282651873428) (lf 860277697908342792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575865442498) (lf 9002947950159027896362) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7584194641) (lf 107214061076526)) (node (node (lf 11342766245) (lf 1004403883113906214) (lf 11342766245) (lf 11342766245)) (lf 132506252353743) (lf 8255135803) (lf 1135024766928781398))) (node (node (node (lf 13221666949) (lf 6862972516317008347180) (lf 13221666949) (lf 13221666949)) (node (lf 33538930286643) (lf 801730896981164044) (lf 33538930286643) (lf 33538930286643)) (lf 68725987057749) (lf 3309875)) (node (node (lf 10537312403) (lf 819750793317351470) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 765702103854563364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2007269) (lf 774708756574732316)) (node (node (lf 999903581216882830) (lf 122606686879756) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 120410416439435) (lf 891813888537444408) (lf 120410416439435) (lf 120410416439435)) (lf 16309182643) (lf 113262784528436)) (node (node (lf 129205167055019) (lf 1098983324385181746) (lf 129205167055019) (lf 129205167055019)) (lf 64327672045651) (lf 114852675792889672121417788) (lf 774704902646890524))) (node (node (node (lf 1188972292462395396) (lf 981879282806980652) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325524299797) (lf 891813885987192844) (lf 64325524299797) (lf 64325524299797)) (lf 139103053717661) (lf 3490121)) (node (node (lf 14429905047) (lf 1116992771199516724) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021037) (lf 7453367401470543560740) (lf 139100906021037) (lf 139100906021037)) (lf 16712081639) (lf 878297596123529256)) (node (node (lf 88255274414894044026257412) (lf 120959097602060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436383245) (lf 990895279363031100) (lf 5436383245) (lf 5436383245)) (lf 1135041812513980628) (lf 1116999922186387510)) (node (node (lf 3020201997) (lf 909834889686761540) (lf 3020201997) (lf 3020201997)) (lf 14295916693) (lf 2105535) (lf 6715389554328785485864))) (node (node (node (lf 1171595) (lf 8855274919476792344620) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651826838) (lf 945866977925742604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944728738600452128) (lf 3473755)) (node (node (lf 12550627475) (lf 1117024657037197364) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 7231952430489609371686) (lf 614467) (lf 614467)) (lf 15772246187) (lf 94562496708652)) (node (node (lf 6715398561535624495238) (lf 860278799299035172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 7748569370736682729546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1693423836756623476) (lf 963883583041880142)) (node (node (lf 7449468971) (lf 122610311331932) (lf 7449468971) (lf 7449468971)) (lf 16577650899) (lf 1056889) (lf 8264925063722461151272))))) (node (node (node (node (node (lf 1138821) (lf 837761893560385576) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 828737101985054728) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16711950549) (lf 17249050865)) (node (node (lf 11745222791) (lf 1008900880974020652) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 120953527566348) (lf 3825655849) (lf 3825655849)) (lf 1153045214564942032) (lf 3440993)) (node (node (lf 8043618171440365453450) (lf 9150512902146787754038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 846767996659007526) (lf 1728707) (lf 1728707)) (lf 7449731119) (lf 878304193461829676)) (node (node (lf 1384489) (lf 1004406082002976804) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 945866979670638666) (lf 1712209) (lf 1712209)) (lf 1693423836756607032) (lf 1135020368882270286))) (node (node (node (lf 2483101701) (lf 8855364989270316662824) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 7231952413996934955016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1810525) (lf 3195173)) (node (node (lf 14161207443) (lf 9150548925446248644652) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 9002956945263654748180) (lf 138001394393267) (lf 138001394393267)) (lf 1990851) (lf 3506553)) (node (node (lf 188431) (lf 860290892048072712) (lf 188431) (lf 188431)) (node (lf 44535120453701) (lf 990889781804892210) (lf 44535120453701) (lf 44535120453701)) (lf 1990771) (lf 954870335063883822)) (node (node (lf 12416524425) (lf 105014501408806) (lf 12416524425) (lf 12416524425)) (lf 1728595) (lf 16846315739) (lf 1080987068958376032))) (node (node (node (lf 4764803079) (lf 8043564137036567134252) (lf 4764803079) (lf 4764803079)) (node (lf 33538661834773) (lf 909817289648668684) (lf 33538661834773) (lf 33538661834773)) (lf 8389369941) (lf 3522875)) (node (node (lf 954848892909928580) (lf 927837185985019950) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 9002812838871671652388) (lf 8389107771) (lf 8389107771)) (lf 15369543845) (lf 878304192388087836)) (node (node (lf 319523) (lf 105015708942348) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 9002947957855609290808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867061) (lf 131954482479156)) (node (node (lf 8633913991695749628042) (lf 891817741928415288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 64327672045637) (lf 1153060609606779068) (lf 9297933718055750565916))) (node (node (node (lf 11342520453) (lf 819749695013699628) (lf 11342520453) (lf 11342520453)) (node (lf 65424767508531) (lf 891816085010481164) (lf 65424767508531) (lf 65424767508531)) (lf 1135030266232471708) (lf 3440975)) (node (node (lf 1515669) (lf 119852807815220) (lf 1515669) (lf 1515669)) (node (lf 138551150198940) (lf 7674737337554715590692) (lf 138551150198940) (lf 138551150198940)) (lf 16712081577) (lf 954870334661230632)) (node (node (lf 1026913085091496068) (lf 134155384815628) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7315628045) (lf 8117477227315245695044) (lf 7315628045) (lf 7315628045)) (lf 7986667575) (lf 1116999922454822970)) (node (node (lf 59927477723173) (lf 107764958199876) (lf 59927477723173) (lf 59927477723173)) (lf 14832803989) (lf 2023663) (lf 7895981175048344272936)))) (node (node (node (node (lf 1138823) (lf 963862685005807656) (lf 1138823) (lf 1138823)) (node (lf 385069) (lf 6124985639985762959368) (lf 385069) (lf 385069)) (lf 136354475983060) (lf 3162371)) (node (node (lf 13959807112) (lf 7822347323339725979692) (lf 13959807112) (lf 13959807112)) (node (lf 66524279119913) (lf 6936741465019331723284) (lf 66524279119913) (lf 66524279119913)) (lf 1892581) (lf 3539297)) (node (node (lf 85837127663781805736280076) (lf 1080977167783411784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561454579844) (lf 7231952432688632627242) (lf 116561454579844) (lf 116561454579844)) (lf 16175194287) (lf 1008900885470511148)) (node (node (lf 3825541159) (lf 990896932388569124) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412361) (lf 990907373990936658) (lf 53331750412361) (lf 53331750412361)) (lf 16712114361) (lf 1080980471888609364))) (node (node (node (lf 4630618117) (lf 8855401018067335692328) (lf 4630618117) (lf 4630618117)) (node (lf 133603213631667) (lf 828737105475076104) (lf 133603213631667) (lf 133603213631667)) (lf 53332555816989) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 9150566939844758159404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 6936723459416915230756) (lf 138001260109995) (lf 138001260109995)) (lf 1876069) (lf 3391869)) (node (node (lf 1564827) (lf 105012488142856) (lf 1564827) (lf 1564827)) (node (lf 1477224663142154248) (lf 7453367412465659838520) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16577896691) (lf 1080971124630487086)) (node (node (lf 32438747488267) (lf 1004403883382341674) (lf 32438747488267) (lf 32438747488267)) (lf 8929206034056162730178) (lf 16846119099) (lf 1135039060579942512))) (node (node (node (lf 11208351879) (lf 9297942734051098345516) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 846767993437601804) (lf 64324987412501) (lf 64324987412501)) (lf 123709890978005) (lf 3506497)) (node (node (lf 1237127) (lf 8265069182209072152622) (lf 1237127) (lf 1237127)) (node (lf 4094074925) (lf 7674674287159932289060) (lf 4094074925) (lf 4094074925)) (lf 1892551) (lf 963877533110681628)) (node (node (lf 1368227) (lf 122608700391436) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 9002893916859104002108) (lf 6241738821) (lf 6241738821)) (lf 112434676543674628493180980) (lf 107214598111286)) (node (node (lf 3020251149) (lf 1099000916973879352) (lf 3020251149) (lf 3020251149)) (lf 12544308438262509879364) (lf 1007735) (lf 1134992876326256668))) (node (node (node (lf 11476787339) (lf 8043600165833586163756) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968597014) (lf 909834881834975244) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 778319) (lf 3490133)) (node (node (lf 3959660571) (lf 1008919572671742004) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 8117477209723059650596) (lf 1564855) (lf 1564855)) (lf 136355549855912) (lf 1080956280485314600)) (node (node (lf 30239724199943) (lf 1004400583371014164) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 8117513256112264724548) (lf 1695823) (lf 1695823)) (lf 16577880279) (lf 117660831105096)) (node (node (lf 103365704237220) (lf 990900782491205702) (lf 103365704237220) (lf 103365704237220)) (lf 121510330671253) (lf 9445859000902036996286) (lf 9150359772062875484200)))) (node (node (node (node (lf 1335435) (lf 1116985074618105896) (lf 1335435) (lf 1335435)) (node (lf 925743) (lf 6789140484234552836104) (lf 925743) (lf 925743)) (lf 121510733439179) (lf 3211529)) (node (node (lf 1204243) (lf 9298086849239174463532) (lf 1204243) (lf 1204243)) (node (lf 16711622825) (lf 7453367392674450538516) (lf 16711622825) (lf 16711622825)) (lf 1876131) (lf 3441009)) (node (node (lf 121508719730837) (lf 9150666037728258162766) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834058006599) (lf 9002857878166480322602) (lf 47834058006599) (lf 47834058006599)) (lf 8855513644349823500462) (lf 1116987276527599660)) (node (node (lf 2751766537) (lf 860280998456541222) (lf 2751766537) (lf 2751766537)) (lf 7583965257) (lf 2056315) (lf 1008923977362178134))) (node (node (node (lf 11074084997) (lf 9298167911833444024360) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177395601554) (lf 738671705165299724) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6241869853) (lf 3309867)) (node (node (lf 46732801187861) (lf 9150666019036560490540) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 6936741473815424745508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3383707)) (node (node (lf 1826967) (lf 105014366601228) (lf 1826967) (lf 1826967)) (node (lf 7181295691) (lf 9002893914660080746552) (lf 7181295691) (lf 7181295691)) (lf 16577880243) (lf 102265520603188)) (node (node (lf 129204361732267) (lf 882810542271004722) (lf 129204361732267) (lf 129204361732267)) (lf 8929206034056095482002) (lf 68726792364093) (lf 8855193845887406506012))) (node (node (node (lf 13356032135) (lf 927836086473228332) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 93465736462348) (lf 64325255864357) (lf 64325255864357)) (lf 139103053766813) (lf 3375433)) (node (node (lf 14429642899) (lf 927841584031383604) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 846766897147379748) (lf 8389107757) (lf 8389107757)) (lf 16577781959) (lf 1135014318951071772)) (node (node (lf 88253503491431971867082756) (lf 122609103093772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6241738765) (lf 909830486070214716) (lf 6241738765) (lf 6241738765)) (lf 1135043461982863588) (lf 981891933365026870)) (node (node (lf 59927477723179) (lf 1099000917242314812) (lf 59927477723179) (lf 59927477723179)) (lf 14832804051) (lf 2105595) (lf 1008892084880998428))) (node (node (node (lf 3020136461) (lf 9297978762848117375020) (lf 3020136461) (lf 3020136461)) (node (lf 7010591510958326464662) (lf 1098986069003108364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827023) (lf 3490135)) (node (node (lf 10537361547) (lf 1117010363385823284) (lf 10537361547) (lf 10537361547)) (node (lf 1056825) (lf 9003001990056021557284) (lf 1056825) (lf 1056825)) (lf 16040943787) (lf 878297596391964716)) (node (node (lf 88859811120682653817520134) (lf 122605479493652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 1098986069003436100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577650871) (lf 136352529055816)) (node (node (lf 12617883812) (lf 111063493083210) (lf 12617883812) (lf 12617883812)) (lf 12618104422856248672278) (lf 1056893) (lf 7600842277067709333544)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264979106917989695528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155862459154472) (lf 6789149491433807593480) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 8191345281055680184474) (lf 3391773)) (node (node (lf 10134659219) (lf 9150539918246993887276) (lf 10134659219) (lf 10134659219)) (node (lf 11584825526706189451290) (lf 9002893894868871446548) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1892515) (lf 3252619)) (node (node (lf 120958896808090) (lf 860278797419986952) (lf 120958896808090) (lf 120958896808090)) (node (lf 963883583311200390) (lf 6936804531906789441586) (lf 963883583311200390) (lf 963883583311200390)) (lf 13577380161132323242064) (lf 878301994572759086)) (node (node (lf 12416524455) (lf 860290894061338662) (lf 12416524455) (lf 12416524455)) (lf 15101206735) (lf 16980599027) (lf 1008926176385433690))) (node (node (node (lf 13221798021) (lf 783720897994670124) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 828752495148040204) (lf 31339638579237) (lf 31339638579237)) (lf 53332555767837) (lf 3359031)) (node (node (lf 14295408787) (lf 954858784151732270) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 6789203550022498926628) (lf 1548349) (lf 1548349)) (lf 1876165) (lf 878297595318222876)) (node (node (lf 270365) (lf 105014769303564) (lf 270365) (lf 270365)) (node (lf 1053962173398212802) (lf 9002902921859335503928) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9224480056519836713138) (lf 116561319460916)) (node (node (lf 6862972516324592599178) (lf 1099000916571226162) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 51132995624981) (lf 139104664395965) (lf 7822194192156302082076))) (node (node (node (lf 9740205152082650513412) (lf 1008900880973856812) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 909828284765110284) (lf 64324987297813) (lf 64324987297813)) (lf 1135030266232520916) (lf 3162443)) (node (node (lf 1237141) (lf 954865381221548084) (lf 1237141) (lf 1237141)) (node (lf 139100906021021) (lf 7674728330355460833316) (lf 139100906021021) (lf 139100906021021)) (lf 16175128745) (lf 107213658423336)) (node (node (lf 95119098552453) (lf 122610311200780) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529741) (lf 9003002003250161090620) (lf 7315529741) (lf 7315529741)) (lf 1135043461982748884) (lf 107214866546746)) (node (node (lf 7315234853) (lf 1004413780731969604) (lf 7315234853) (lf 7315234853)) (lf 134705007206611) (lf 2056439) (lf 6862963506918730334248))) (node (node (node (lf 1171591) (lf 9150422824656682041388) (lf 1171591) (lf 1171591)) (node (lf 9076653868811560468630) (lf 990902974870536204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12987084341976450695200) (lf 3490139)) (node (node (lf 14698111123) (lf 1135043453861691444) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 7305739406784581795878) (lf 680003) (lf 680003)) (lf 8389533805) (lf 107213926858796)) (node (node (lf 8486322024707362447522) (lf 1004400584444756004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 8117504252211544850506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710259515448) (lf 981897981551394894)) (node (node (lf 3154436111) (lf 134153237332076) (lf 3154436111) (lf 3154436111)) (lf 9076798001593970114710) (lf 8657969249) (lf 8855220874082240544808))))) (node (node (node (node (node (lf 1204357) (lf 92363808997416) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 846751500762972168) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1843413) (lf 17249050849)) (node (node (lf 13892968591) (lf 1080958476085690412) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 134148204101644) (lf 8120639543) (lf 8120639543)) (lf 942183) (lf 3473761)) (node (node (lf 1286173) (lf 9150539923744552026166) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 9002857875967457067046) (lf 5704851525) (lf 5704851525)) (lf 16175194347) (lf 927836092177694764)) (node (node (lf 2751782949) (lf 882810541331480612) (lf 2751782949) (lf 2751782949)) (node (lf 5436465225) (lf 990902975944425546) (lf 5436465225) (lf 5436465225)) (lf 2040055) (lf 963886881576763476))) (node (node (node (lf 4630585349) (lf 7896161319033439420456) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 7305739390291907379208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53332555817045) (lf 3260709)) (node (node (lf 12013756563) (lf 9298122878036193493036) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 990873289130475540) (lf 103916399583387) (lf 103916399583387)) (lf 1990819) (lf 3539321)) (node (node (lf 10551960966120767406094) (lf 882810539452432392) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 40136939708425) (lf 846777892263657528) (lf 40136939708425) (lf 40136939708425)) (lf 7852679251) (lf 963877534318641198)) (node (node (lf 828755251310133384) (lf 122606687453222) (lf 828755251310133384) (lf 828755251310133384)) (lf 50033618231379) (lf 16846315707) (lf 1117015865977405536))) (node (node (node (lf 4765048839) (lf 8264925065921484406828) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299827) (lf 936838887815544844) (lf 64325524299827) (lf 64325524299827)) (lf 6241820701) (lf 3350935)) (node (node (lf 1237015) (lf 1008901980485648430) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 6936804524210208047140) (lf 33539064504349) (lf 33539064504349)) (lf 6912794663) (lf 107212853280796)) (node (node (lf 352291) (lf 122607894986764) (lf 352291) (lf 352291)) (node (lf 5436432453) (lf 7453367414664683094076) (lf 5436432453) (lf 5436432453)) (lf 66528305913909) (lf 136350381572148)) (node (node (lf 1417261) (lf 1004413779926663224) (lf 1417261) (lf 1417261)) (lf 51132995510293) (lf 1139548161054572732) (lf 8855220867485170778140))) (node (node (node (lf 1384585) (lf 7600878308063751618604) (lf 1384585) (lf 1384585)) (node (lf 30239992635415) (lf 909830483788398604) (lf 30239992635415) (lf 30239992635415)) (lf 794719) (lf 3457359)) (node (node (lf 1515657) (lf 123151745351732) (lf 1515657) (lf 1515657)) (node (lf 1135011022429847708) (lf 7748524313849688014884) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 136355549855972) (lf 963877533915988008)) (node (node (lf 1026915284114751620) (lf 1004392886789505044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479684) (lf 909834884116725828) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16712130803) (lf 1135014320964337722)) (node (node (lf 59926403915789) (lf 122608700719172) (lf 59926403915789) (lf 59926403915789)) (lf 16443416773) (lf 2023647) (lf 8043555127638289121320)))) (node (node (node (node (lf 1204359) (lf 981877083783725096) (lf 1204359) (lf 1204359)) (node (lf 7583686701) (lf 6567707497755597504520) (lf 7583686701) (lf 7583686701)) (lf 1794139) (lf 3293443)) (node (node (lf 1704078) (lf 8265069181109560524844) (lf 1704078) (lf 1704078)) (node (lf 8120639529) (lf 7305712375291212873748) (lf 8120639529) (lf 8120639529)) (lf 1925349) (lf 3309923)) (node (node (lf 85837127663781805736230924) (lf 1080987063388209224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 828755797172748330) (lf 125357547602052) (lf 125357547602052)) (lf 16040943791) (lf 1008913530458210348)) (node (node (lf 2751782921) (lf 122606553235492) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434569) (lf 9003002015344788996178) (lf 62127843434569) (lf 62127843434569)) (lf 2105593) (lf 1117009268907638868))) (node (node (node (lf 2483200005) (lf 8855419032465845207080) (lf 2483200005) (lf 2483200005)) (node (lf 133602945163411) (lf 9002839845076273135624) (lf 133602945163411) (lf 133602945163411)) (lf 6241869909) (lf 3211559)) (node (node (lf 1220629) (lf 8855446056262632734764) (lf 1220629) (lf 1220629)) (node (lf 138001260109979) (lf 7674593222366639472676) (lf 138001260109979) (lf 138001260109979)) (lf 7852630117) (lf 3416479)) (node (node (lf 1826971) (lf 1098983321566609416) (lf 1826971) (lf 1826971)) (node (lf 1477224663142137864) (lf 7674728341350577111096) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16846332147) (lf 1116999921649516590)) (node (node (lf 90068884478223274941366282) (lf 882810541734133802) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8043744303020015894674) (lf 2072701) (lf 1135043458626453624))) (node (node (node (lf 13355835527) (lf 819749693805723692) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286629) (lf 91266713174028) (lf 33538930286629) (lf 33538930286629)) (lf 139103322218715) (lf 3522881)) (node (node (lf 1499287) (lf 9150512897748741242926) (lf 1499287) (lf 1499287)) (node (lf 4094074909) (lf 828752498637864996) (lf 4094074909) (lf 4094074909)) (lf 1892519) (lf 981891931620196380)) (node (node (lf 1400995) (lf 108864469516300) (lf 1400995) (lf 1400995)) (node (lf 7315480645) (lf 7748524327043827548220) (lf 7315480645) (lf 7315480645)) (lf 139104933028069) (lf 927848737836482614)) (node (node (lf 7315234859) (lf 882810542942093372) (lf 7315234859) (lf 7315234859)) (lf 12544200348022960848916) (lf 1007727) (lf 9150404801462079504412))) (node (node (node (lf 11476885643) (lf 8264961094718503436332) (lf 11476885643) (lf 11476885643)) (node (lf 11437512780695877238806) (lf 936856480001851404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1843423) (lf 3359063)) (node (node (lf 6107144219) (lf 1117005965339246644) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 909817291930681380) (lf 1564847) (lf 1564847)) (lf 136355549839528) (lf 1080971124227833896)) (node (node (lf 56628540203047) (lf 1004403881905946644) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 9002956971651933814852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880247) (lf 119859854393416)) (node (node (lf 103365704237220) (lf 108864469827654) (lf 103365704237220) (lf 103365704237220)) (lf 134705007206549) (lf 8658067577) (lf 9297933724652820332584)))) (node (node (node (node (lf 1597579) (lf 819747495990444072) (lf 1597579) (lf 1597579)) (node (lf 368681) (lf 7674584199774221926408) (lf 368681) (lf 368681)) (lf 138003542139091) (lf 3293449)) (node (node (lf 3422724115) (lf 8043735273822407524396) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 7674728321559367811092) (lf 136351858475176) (lf 136351858475176)) (lf 1925351) (lf 3482023)) (node (node (lf 103364630364308) (lf 9150666047623862812768) (lf 103364630364308) (lf 103364630364308)) (node (lf 56630151028807) (lf 882798992701292586) (lf 56630151028807) (lf 56630151028807)) (lf 1974385) (lf 1116999921515298860)) (node (node (lf 31338833158153) (lf 860285396503117862) (lf 31338833158153) (lf 31338833158153)) (lf 7584096337) (lf 8389615707) (lf 1080981571400237142))) (node (node (node (lf 13221568645) (lf 783720896652492844) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376418857106) (lf 81371108376588) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 68725718605853) (lf 3244337)) (node (node (lf 10182981059645083369476) (lf 9298239971626505338924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029082) (lf 7231889378995314442276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7852564517) (lf 3408255)) (node (node (lf 1564815) (lf 122606552645644) (lf 1564815) (lf 1564815)) (node (lf 5302214667) (lf 7674737348549831868472) (lf 5302214667) (lf 5302214667)) (lf 16846315731) (lf 107214866432052)) (node (node (lf 129205167038635) (lf 891817741525762098) (lf 129205167038635) (lf 129205167038635)) (lf 1744981) (lf 114852675792889672658419804) (lf 6420241642551826022428))) (node (node (node (lf 7305658333200028598407) (lf 954857684640104492) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 846777889042399244) (lf 64325255864341) (lf 64325255864341)) (lf 139103322218709) (lf 3424585)) (node (node (lf 12282159239) (lf 954863182198259764) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 9002857874867945439268) (lf 8389107741) (lf 8389107741)) (lf 16577781927) (lf 774711505823563816)) (node (node (lf 88255274378863047984037892) (lf 115461539381260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315480589) (lf 9002920938456868274236) (lf 7315480589) (lf 7315480589)) (lf 1135043461982863572) (lf 1008913531129298998)) (node (node (lf 59926403964941) (lf 891820491177246788) (lf 59926403964941) (lf 59926403964941)) (lf 14295916741) (lf 2105591) (lf 6420241649148895789096))) (node (node (node (lf 1171471) (lf 837764093523214380) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 108858899480588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3359067)) (node (node (lf 12550643867) (lf 1117012562409111604) (lf 12550643867) (lf 12550643867)) (node (lf 1441222253529727008) (lf 6936741474914936373286) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16846250187) (lf 94561490010147)) (node (node (lf 100617059377319) (lf 1098983322371915796) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 7748569368537659473990) (lf 114912858300615) (lf 114912858300615)) (lf 9150697582724241866934) (lf 138551552344136)) (node (node (lf 1433647) (lf 122609103372362) (lf 1433647) (lf 1433647)) (lf 12618104422856248573974) (lf 8658034801) (lf 7822203205952626606120)))) (node (node (node (node (lf 1089541) (lf 954855485617012776) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 7674593206973476683784) (lf 1466419) (lf 1466419)) (lf 9224371956933029675162) (lf 3522845)) (node (node (lf 10403094675) (lf 9298113870836938735660) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 7674737328758622568468) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1990891) (lf 3375481)) (node (node (lf 270359) (lf 860285394489851912) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 9002839868166017318962) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194321) (lf 878304193596047406)) (node (node (lf 11342766217) (lf 882810541465698342) (lf 11342766217) (lf 11342766217)) (lf 16174948559) (lf 16980599019) (lf 1080983770423492698))) (node (node (node (lf 882795696851320965) (lf 7600842279266732589100) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 31339638579221) (lf 846766893925957644) (lf 31339638579221) (lf 31339638579221)) (lf 8389402717) (lf 3424567)) (node (node (lf 10537312389) (lf 1008901980485484590) (lf 10537312389) (lf 10537312389)) (node (lf 4094124085) (lf 6936777502612443775012) (lf 4094124085) (lf 4094124085)) (lf 1876133) (lf 89620667072540)) (node (node (lf 6509830173) (lf 122606955347980) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 909828287046959160) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007157) (lf 117660831105076)) (node (node (lf 8633913991695816810658) (lf 1004406083345154104) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 64327135158341) (lf 1153060609606975708) (lf 8264916049926136627228))) (node (node (node (lf 9740205152082650513412) (lf 1080958476085526572) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1499191) (lf 936849882931986444) (lf 1499191) (lf 1499191)) (lf 1008927827197329564) (lf 3391821)) (node (node (lf 1237129) (lf 1116994970222805044) (lf 1237129) (lf 1237129)) (node (lf 139100905906333) (lf 8117450188125295378468) (lf 139100905906333) (lf 139100905906333)) (lf 16712081637) (lf 878301994170105896)) (node (node (lf 125905692598437) (lf 12818677772) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315628101) (lf 7674737355146901635140) (lf 7315628101) (lf 7315628101)) (lf 2023543) (lf 927848738104918074)) (node (node (lf 4094009357) (lf 936856487451033668) (lf 4094009357) (lf 4094009357)) (lf 121510330785941) (lf 2056431) (lf 774711499716657192))) (node (node (node (lf 1433743) (lf 9297996777246626889772) (lf 1433743) (lf 1433743)) (node (lf 1515577) (lf 111057922768908) (lf 1515577) (lf 1515577)) (lf 106390194929471084095471648) (lf 3318163)) (node (node (lf 12550627467) (lf 9150422830154240180278) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 7674674288259443916838) (lf 1614019) (lf 1614019)) (lf 1957999) (lf 819749701120606252)) (node (node (lf 8486285992611741450374) (lf 860288694903832612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 936859780415881290) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872528070710259515448) (lf 1008919579315667022)) (node (node (lf 131403384971431) (lf 134155384815724) (lf 131403384971431) (lf 131403384971431)) (lf 1761493) (lf 1056881) (lf 9150368779262130241576))))))
set_option maxRecDepth 524288 in
private def p17410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d60a2817482e305140b84173828a05ca0acc14302b1056e0a1815a84530524114455d86061572209c46908250dce23683728c9f194432746458ca21912320c6510c81049e34581268cdb1a2c33646698d1619a232dc68b0cf9191e345865a8003191c000462b8c8e18aa307c67f0c1d199e34b86668cb31a5c32c466b8d4619aa339c6a30ce5195e35186568d271abc35646798d5e19e232fc6af0cbd188635a86208cef1ad433b466f8d6a19ba330c6b50cc1190e35a86428c7b1ad431e46918d261a6231bc69d0c6d1836354860c8ba71ae42e9468f8d6e174a310c6b30ba5122e348848a8c231a3c24541278c42049a000c6110001183e30780008c1b18340004bf580760fb459f43f588d60fd21fbc46b07ed0dc6236837086df11b41b7437588da0dd25f6c46708f911e6233847888f7119c23d4beb82822faa15ac2eb05692f4e0a68bd2979f0bac5e74bd5860a2f525bfc53b16fd2e6e0258b9a972f05445cb4a09829628225aec2ef16b92c8622a8b2087e312fc1f84b4d80762d32102c2ef040905960a5816482c3052c0b0438388ea0e0a0dec14f037907060a781c0837f053c0df441b88e2106a186c2ff06190c2e17f830a868b0c0c1a2433f86060cfa19ec30306790df623a837c86f711d41bd438188ea0e0213bc2ed04ed09ee176827a84fb0bb413e43ad860a0eb215dc2eb05750ace17582b2830305340c04183829a060a0e1c14f038508c60a88230846b054411a43b5860a0ed21d7c305075d05ee0a6817a86430c0419043fd88e60ff213ac2ed04e909e617682788473054411c423382a208ca11bc151046d07160a781c486470c04191431f86020c7a18dc30106350c76180831c86830c0c1a0434386060d0a1d9c3050765108e2388422883f11c420f441d88e21072210c47108411216237848497af0a4c5f64a55829e2952254c4a917ad2fce2618bb8978f052c5e34ba782a22e9a5ccc2ed173109c60a68270862300ec1884bf1812201340bf46758d1619d231fc6a30c7d1a6e30d869a81070214041801c86130be41844bef893600440bf4bed85da15ac067827897d7119c300847c97d30bbc03f8b5c97cf04f416180ed02152db61e18b6c8ce3040403d813a882317e42358411074e19dc33c86b50d5e1a04338847d023e0fd230fc5f9087a2f6c09f868d0216194430f441181e2166c1d38410856b168c15a448188ce12025f2c47308de10325f1c4cf09d52f86284850709552f7e17680cf04e92f7634286a18d461a825edc467027e10f423e4a81869e0d8c5404b8f95522dcc1e08b8e97b318142e04bab8c0a2eac26b84aa97af126c0088180856f0bac15b4129825203a25eac0a307652f4e024818089af135c26985ec97a306c415a42278292089a1d8c30501460ec25e7c5a3056d2eae3028baa979b0c141d846178cfe185a5e5c0cf04f52b5e18084cd063d05f60a684cf02f90ae617582b8950b0bac2d182b894fb03dc08e4a5589f601cc0e1420985de0822528ca5514a2073c5344a5583c2072c52a4a7183be2b5a1a6ca7d069a29c41a78a84869b29f45e5834d14e52f2e1a98a7d94fe29f41af8a6c97930d541a88b70978f131401e8164978b186405b461b8cfe186a5e1c5bd07c6155a5e0c0b502152efe03f808e977b17d417b4bbb8b3a180c2f645898b1216462c885ec8c731aa431c4bb9829600e40b24bb7810202325bfc0ab0769194e30a865296d712fc0b140d588e6035400e80f302751876341859f8d5e18722cec59f0b3a12aa53cc07f0121058e0a5816282ff05340bf4a6f94f22dac5378b6094f329e41a8834f150529e65bf836314f12ed627b8341067a00542d284aa9767168422a85c4976303bc2094a6f86ae0d3c5374baf8c9a1a263458688975b0bac2d58bab8a0e17b25d4c47105d616b42f64ba78a7602ac11a4ba5849a0f2c04b80b89747055c02e86ab8c4a18563558614974314342914b9f808a017a5cec5a30bd92e6e249848d063d2e662ba80db04f10c3e00b8005061d2e5e29c85ad046d186631386930c312e56285852296bb14341044a09897e0582501ca0303ba076c5044a039406078c50c458f8b0e163c2f6409f8606027a138c4cf033a09c40288180813f13ec0398340813b027c04e813a840f0bbc10345c988ea144c1c145c78b8e17542e44ac582a22b121bfc47506fd1976354865c86230bfc1884b5781a204ea5a6c2ff07d20c32571c2ff098a0c3a317c6ab0c5d0fc625d84bd15c50c4626083f10621080e1778202967f0bfc188462d8d5218b21edc2ff061d059e0a5816681b3028c1ed80c481ab035406c801c965b035c069801c819b0334065801c9643168407c841e8abb06cc0da83408aaf1574248855690370a2c140828910352c760ee81db0392295256bc1e3039a2c4a562c0a10a6608d255fcabf167e0d8c5964abf86ae0d445994abd86ae0d445a54a0181ee03d458e41578286055a128c14d093208b40c1423b8476280455f8ad7047a2c8211dcabd04a208ec1278ac4957f090412a8abe963f0c0c17f8b4d16ae0d345ae4a01957a280258ec0a1003a129411b4abd963a091c12c8abc963b2b441218b1e94032b1c58e824b1651242e1ca83970716242a015c04d00a204ea014c029005600840128a34805700a4505802b140100a60118029005e280a5c9c14105ed) (ReplayFast.packedGroup 6 0x23e406a8601028206a4616847f0d021984342866b073e23bc474850500f20474614837306ea23dc1988313062a03e422988f5022e23c40578307079e0e9421185dd054303441fe41a998660e8447c80d5028218041cf88ef0e921d1c3e5844108fe1a043218677157a230c177850d00fe2ec45ae820711be06a40da80ed0586306415088f70b2a166423888fd0c0a2f642f684d709762f4255ecc33074223e430081410f96110423f86830d26167c3408661073e23bc108850500f230a440a837311ee1f2c06a8abd05ae0b0c47e88df0c0a168408182b703ea2f642e2853302be11442ac4abd81aa23a45f386050b4207d42e2815f02ba11441ed88f1157a0c1c5314be7874223e43e584410282180447e8c1111be2f9c2cc83570b7530ce47d8c31842a230c10d83a9102929f646d8814823b035453e811d11be03ac07c88f718523064331c6790cc52a1607b8a84985f168c2e24c2d81aa10fc21488fd11ee18145d94c2b8ada17b2614c333184b14141b945358a6a17b2611c03902cd066607b8198983f13e40e24c158b42113c2e24be781da0b0c08646a3807203a20ccc1b10d46177c15c40d583320352087c07f183e024206acbe7182a03540878c2311fa0b7c430820d184a230a613c1410c0212025abc47316ad309603f8b5d033e022a611c2bd182a0e8447c8601028210fc23f868d0c9e2e4c13f80d5021e1d243a388db183601ec03e8c21817e02ec00e4c1f833e2d725ffc67307ed2f9e06a8a0180ce024a137c68908f1043e137810f11f2181c5008bff180a23ea500c26f021e23e430380d5183e280447d410f98261f2c09f8be710c209bc06a82bd183e23ec30282e10c02110403a847f041a1a14341868d118619cc2cf864f0a1a01fc087810d172602bc09180ef04fe23dc03380e917520244068855f073e23d41fb88e9062a23ba60fcbe704322182287c2030412143c0e1447b8b3e1a0c23d4be784de035460a860517ce23e41d084850a4601944748457089e1384283850b167e301447888f7067a23bc60ec30706662d825f3c26f182a181460287cb01aa09bc16d84410c02237c09e82bd08fe1a0c346859f0c9e2f9c5c980af04fe306e03388db026203a260cc59b0666104a032c06501252cb6596827a982b305447d4c1780f20dd260ac0d5042a230c1d4c07f11b509be13782e8853b16b4211426f853a23e4609829d04de23ec1728bb11186304406a88e9075223bc0408067012130461c2839f11d223bc1d4c7cb11fa23e4221813f0be611fc34086610a0a01e41b9837506620ccc18a88f711ea16b4081842308420ea42324c07862a159406483f684df1f2c47e829d04de23e246dc0670115196e067827884df110c2f9813f01aa0af41cb84fd08fe1a14341863f0d2616ec2e685950b2e166447b88df08e2040c1758215118606c403f82bb0406087c0b4817711b63044137429d8cb60a7406a860b14030e8429185070a1613845004a7980fa0242500c093011e019403d83db068229ba351c1b1040d196e47d82e90cb6035410a88c300ce29e232dc8fd0f960b9406a82bd073a23bc32d88f70b5a040c10a88c300fe06c410182bb090605dc5d3841e8cb713f42f8844b01de165c19985bb0cb6104a14ecbff180e23ea0ccc385011e0204477838711d1035606a8815053a06643e5429d982a280406a8605053a1a8c47c8815057a04fc220860108fe064c346864f1725305635188f918270e4c47440d59402205406a852117913046063813a981f07140f84bc984222f22606c04902fd1a8e500860b0d45302e267817e981311642424c078c1630161c288e9070e2e544774c0381f21082600c4d906410236095808c8cb7196c3584bff872a23a25fec0c102312fee08185ad08412806500881497f310fc23c4bf78c9a1a242404bd18a5a12aa14ec0d5053a20540ccc2df03312f2e03f8206853b1f2c35188f908820a7230ec61d02192eae03f8baa8abb2ebc23f429d902a066406a87cb0d4623e44748393053a205410d88fb027e0af416d88df0c020844076847f11861a0c03f850d17422d742cf820717c60e7c08681eb0aba12f433e8aec853b20540cc821b11f623e409f82bd05b6237c300821101da11fc46186810d1a01fc28686430c9e081c17b81a904fe0a14150829d11b6166c10f88f7173211442064bb58a020c541ba4a01843623ea351c815043623ec1d08ba10422230a34ec0350d51035606a88fd0d3a035447e84070d451ae606f813a81ab23f45da88e9102a03540ccc21710c103562fa82bd0e921d1c50088f902821ae4342868d0cae193c5c98199050a086c10888db11f6230c176807f0a1a2e840458207070a0e7c0318061036623bc06a88f5062a0cb2500c21114022f265df88c2976b0ba417288150436084447d88c3176301fc0d88bab8a1a081a5d2c513040d280610d83a111f51ae61c9847e8d6f039c04946b5897a0c2a359c6850ce60fd2357c68917d51ab601c86a9897e0592351c44511e1184630786108703142c1c044698b2e11a234ec43f11f11a66055853b046d1a5e0a68baa88231584208468b85da2f2a23ec5f908f919fe0a88a008ce311c4338467d86ae2f22328c2ef17a111a62348bb086730c0c5da422580622e920aac1490449050e0a18154835f051c0d742fb85f60ce223fc46708fd)) (q (ReplayFast.packedGroup 6 0x17c4ca82ed05de133c0c1804102fa06140cf819b130e249c4f48025158a26d411e8309028624643144309838e07242a589ae80bf0bb4177817d033a067c099899505da0bbc267818302fa06140cf819b00be261c25b8927004a09540ac86290c2e010402d405f85da0bbc2678183008205f40c2819f033618ec3298309078a2634494805f13d90c2625a88cb06120c9c4f6835f13dd232e494835f1259194e17682ef099e060c0078041000605f40c2819d033e066c31d88cb0ca5246630b805a8613009c1844653896a24644c5891b004e0c9c184c3090ca6017248cc4b504aa00cc0ac86290c2e016c48c48cb896a14fc17582ed076e031408a88cb130600cc0ac86290c2e016c492c2f11249260e1788982932b0bb4177817d030a06740cf819b0c7625fc4e08921138a12e401983271332055c3148617132926660e381c90a9626aa4cbc2ed05de05f40ce819f0265246648c8363125926565cf89c48a970bac17682ef037e152c0de405f864e017a4bdc2eb05da0bbc11982310932003c0c1493985d60bb449c496985d60bb44f48311136924e64db831113e5247617582ef11c313ec03981c48d3712f434d47cd8c1a188c0ac469b847e1a6c1ed46ad83b62e8a34dc2ed05de000c26781828c770bb417784d900aa060a2a5c497001a060a260c04b06410b9e260830a820f041c2d782e68a6700140e2423985d60bb4055c0ab0a7608e21f4c4bd0d6509961cf809084830a1c05b869b0a9508fe132824112f608fc0d183e9026704cc07443e9848225ec0d0823e862314cc1194265934a0c4413289a905da0bac47e89970bc6176c1f4899d0b82091c2d987cd058623821f4c26506220bac120897b047e178c2ed82e505c216fc0af893906c62fd44cf431184ca0bb417588fd132e09044bd80390bc6176c177831102ce123c0df89a5132a0fa408a85bf05c50c464d282ed05d623f44cb8265062226541f4811512720d944d143e99352178c17585db133a170412385b305322382188c24112f608fc0f5899d05e206844cc4265934a0c444cf83631271090631d8997048209244b4823d17e5090611f8241034a247401283e9133e12f4072896904ca1ab4314861b016e0edc18546ad848208fc0d2891d004a06140ac84b313490fa6120823f034a2474012818509720564314861b0b2603946088968848308fc0c286ad133e098c1db83d707ce0fa44d089a912d202641204263897a04cc13146ad847e061425c803302b218a430d86ad12d2099405b83cb1352162c3568969006608fc0c284b902b218a430d8c1184ca02dc1e589a90782268429883b7101712ec2ac46ad847e054c07181a68c7708fc0c282eb05da08cc1188ba711fa14cc04a89a112d226a41e1825d048300bc25b8bc502b108fe11f897b18260bb4120880305de202a11fc24105da0bbc11f8c25132e2f1c4cf824113521ab44b4826500620f2c6088529044e18ec30d80b6984b0bac1768233046212440038164982330441268996847f08fc401880b842222ea359c03707b5099617582ed012a025c1188996848309042c98c248483309409984090482267c25e8263967e205401d80e8848309044cc8c2518621024405840b080626a4616897b05d60bb41e583bf078a25a447e80e3132e24741318265032e2034359881090170a144054c318b163092359c6b317d530b661285930d5a04cc25f8165006a03a2612c24105da035414b82871331304e608899705da304a120cc11132e0bb4120897b182708f41258999182626a2120cc11132e08fc4d4824d048225a45f9c0e5133108fe608899705da2fcc4b4823f1332304e2c68296898700d4261816498230bac1768233046223f42488533000e25a40b289a904ba25ea0bdc2ed05de01240bd4381873e0e025dec2d1177930262cc8620840b053c0a68204980b0e9c199842f170514d629c85348b7716642dd4a9395262d1412e8acc97ff182c1d0848497cf15842bd46ab80f2309202fc025032e12dc12a805f0d56056207ac07b00fa0072079c0f501e62f46031806100392f3e2b9827c96fb10a4199838916f92f262b280c904d9187630e8bec970f29540a7842300de03f40e184a100392a1606d83fc922f15842bf4915869a19f45b28363170d029605480a5027523de17580f70275234e07b82b8919f032447b48cb91fa08ea087c915070a18145ca810e8e8f0704036808e88a70b74542410f870a114c08788cb0e8e083448b48cb91a6232c1c688ce922f22c4444838d11251d1e1c282df0e8e024a48ac38508a6023c04089151216245a48ac397071224525d2c0f7179d2e5e5e784ef8a661562218c0ef08622f02276c4ed091a13ba05ec0bd0186007247cc51311f12af62ee8b9704f129f6333868691fb028411848fb860a0c0c20e48f9810e082247bc56504d523d62a480b5155123c65ff866491df03f409d48e98256108246fc177040a080c2f2813104f5230e0438ba481ab30c447d88c311f2182c60280d49187304c06a4815806e0c3206ac0d51792280440a486180f6023a3e5c6730d091d2633c86828e8f068c0fa44538c0e30220d4c60517410476603866f0d02120206ac0d510c20834461807f042e29f206acc3301aa1d243a381a9023a230c286807f16ba081c04581b30092018c00e80f30176045a08ecc330742) (ReplayFast.packedGroup 6 0x2bcc2c284830d4a09bc45745198bbe17642e084bf0c4e152c0f085190b660854426807f034a022a34ec5630b05146e28d8adf06a62b6a28dc34f06be2bb228cc5190a36152c0f0827f09fe0fc40d284e314361a7445c888b042a0c9c42685850a261a9444a8669069e0dba34ec54b034a146c57985b515ea20c434e454b83c2152c0f084fd0f99189e25f86268097012c56b48318a2602da3e6c21b0fdd189e25e86268c732f7424046318c7218ec25f86308c7718ec0d286ad8c321a76247848d0a2a1a6e040808a8d2301fc101465d906e0b444264653897e154231dc59309d918e625f8ad48c6f217c2a2828b165118c61788ace8c1b1834316c2d1057e21fa315ca67069e298a314c62915b60d5c520462986c60d3c522462795a60d8c51f426184c22d2a311c85f057e21ea30dc2150f6d186603f808a8c2f04ac045461396ea2e2c1a88a868c1b218c162885084c329a41a88b5480bb098402e458d95de0d44524454b8a9622da2a8c55103c2077c5244551947e078c56a454d86f22e6a006c48f091a00322a5c2d110bd07fe2d988b6801b07fc0bf800d038105be2f7816e8893112447a43d9814e0f620adc2eb02b514ee03c8c2883330b640cc453181e23062295c38f176906be0eb81ae82f3035c0bc4159819e0562294c6011725068e01a81a2870302041c0452588e22c8225cc12b011d12de10682110dad06be03584f3035d12be01c8489822a0312243c4c9099617b223ec56304d5118625f81a6882b11fc53e83748347068c5b543f98936124c27343eb809e04ea0bcc17904f50f7e1ef824b04922a821efca8f04ba2c8a1eec1a30d390f66097812d078314d411b43b788ea020409d43b5876a0d7c1a78b52876b2d241a98b4686db17642ef85be868b19c45e8847111dd0c861d0808e821704fc08543118bf2245a184c25d049a25f217dc36313e10b2e418838d1049098631686128483045422f4225822a11bc23883ef0449028e1ef80a2847b2f742c142398b1a2f920bec47308ea05f2114c3e3045108c6239847108ea0cfc19e8013093e0ed2114c46f08e21172113c47108ea01cc27d8344844b16f42304223807a2b8a10ec6a10b0507961f585be812f047c240409588e611c404a8099012e25644a1853b0769028e239847101460eba0d6c30516fd05f6025831c82eb16b408182b882e70154600416f88ce10ec2a1847d02db2f742bf415b8c0a2e720acc29104f50556023817282130424125824d14150426507825d1425041e2d0841a817313ec1a140b789060e8a02fc45d01f21192020c0f9084500ce2ba8a84805f05cc10e86370c61009649a805f00820edc4a58033097200bc05b8941126225240f28249012e056c31186290c72186c05c8109004a256c11483dd0a56255a05bc3b702aa12e40198941126225240f28963012e056c29486230c52189c31c861b0d2208a411282cb0a9900be4a58041076e24d402f80b7020e2504498802f12c5041e25c8033001e25044988945012e0924130818902b2188c31c82270a560f644ab40b7926a252c25c803300820edc02f89411262025c124802f12c602dc30c8106805f14a41248097097200cc01781c702d900be0078187005d05b611e815a82ab08e44b5825d1375041e17582ed02b605640e3818505c6154414b40b7876e02da020c041129500be01784b7020e0562020c231126a017c0078033097225044988249012e055449e816d128a09840c481590c4618b431c8227090e1494295817512ae0104023894f05d60bbc1fc8321179a125c00981c482db05b41e383cb12b6258c2de817c82db017c4a08155127a025c12484b900660be400782eb05da0bbc46b88dd117a088c0b581590c4618ac0b74155812e09240aa800f05d60bb417788d711ba05b445e4155812e092425c803307820f1c1e5895712b6258c2988155128a05c62c68bc282ab003c130818902b2188c31686390cba089c0aa8489090e05c40ba81ad0082011c4a783f9063a0eb41b6840f082a0bec4a9410785d618a4313861b0d2202e4083854c847b025c5e2416d835a05b211cc24b049225da0b6c4b900660be40a2816b02da1f32118c949126a017c0968941022e090c0f28230804b0a64012834f12bd05be007814505d60bbc0b7423183ea08c20b7c16f02da122c30684f100d20712118c2eb10a20b0c3dc41e583ca257a0bec58d0aad050e32786a680bf017c49a823f12c60bac17682310466127c1778013038a149404a814302fa003c11c8931129624f40fc83cb0062095c17682ef048222ea11ccc25034225120bec17d096a12bc4f2417d85d60bb40be84b1062227f202fc21f00be12e425b896880bf017c4a58143126208e44ab8033047a061c007423d84ba08f40ac423f85d60bb4188423d878602645e2417d843e25a20a1c2eb05da23f202fc2eb05da0c444b14027893e08ca012c93d123a254a007c23f05da0bbc34d817d0336067c4ca805f132e00940078033004e246a007c2ed05de133c0c1800f000605f40cd81431322260c1848115126a0d844c6414385da0bbc2678183008205f40c2819f0c7612e40a1823d12f624e448f83270d5a2502184c3eb0189050e25c82ed05de05f40c281590c52185c17682ef099e060c020817d030a016c17682ef02fa067c49789250b162f0c4654025932e))) (q (q (ReplayFast.packedGroup 6 0x83400084df0ffd0c5e000800d0a1a177c2ec8317030a084449e883705120cd42a7884c866b0504300843f0aba0a245de4317801a13840068001062e142c0a0860108ee143427f87e1127a01e418c8415084a24bc1b687ee8633100c41843178a1a137c42541538be62fe2000c00d0a16143400080b3816608344c340b388ee2202000c001042e0034270800d0a1a000410681530fe102c610888368003054c2fc800d0a16143425685df09fe17940a08853106e215437d86f709021a1434086830cd61a8433086930d56305c4b48331066a0cdc189831706320c5442c80d107fa0ffc1d288570af610e41838863079a0f3c22a85410f72122c05880b3000115ee2fc8543087616142bd82f10b9a16e20a9c00d0a16143432a8153042e197623b88aa82a7195410b8152851b0cc422a4153801a143432a828d0bf2177c2ec821102820fc424082bd0cba1a1435081530b81195632a820d0f8912be05084ae8f8b0034285847711021f1414585df0bb20fc415e84bb0b8112be1f284ae8f8b0034286848f0bbe0a2c1f8862d857a0b4431682cf0fde1f14469898d838201b446d416d8bf2151c21c816c92ef0afc1f84655801a142c2868977051619544c3c477118b0e4c4624977801a143427087d6821703b41c6813f087a042a456c9771159260e16e85c092fb01b40e0497b84221f8c3f38c1d0fc125de330853a92d708442a587e8900325ac1068217100125ae42682110fdd198e29886630a7525a642a89638a76216a462c8c7071223124abc1dd12ad257e03c87eb81921faa4adc54901a9255e58c81c915e1254e3fa83870fe51fee10682170ff5253e1c484148fd70c542b287ea92930f542114945842e08343f94919923208441c3883e92870b442a54941838201b4045493d8fda084442549398422211a49ac83d0fbd24be21f87e8910322041c98387111d24a61688378910322141c4888082db05b423c483d842220f248cc7e1070e1f7a477c8ef1157084445548f1906e08443ec48ef8fd2235e1c487e0919730345f848ab907e0e244234871963a23ba0ecc1d90aa1153e2a785c1057a0fc222ac455180520be2fc848088f7108c1ea8464821711ec085482d963607e458441098212232a412c5f308762fb23f5c8f106e91a56143869c8caf01fc2714655859a0fc2318c6010aba14a22ffc3150ac20fda2a6c5fd090114762fe847887bf0f7c494450f859e0fc2226c12506e90b2e16587fd0c6208444244379871a0fc2155c2ab0275003624a837900190ece053813a86df2afc5308a59069e2972196c2cf0a95080610a884681b7036c13d41a58bbe176416e85c482ab131c0aa41538a7e1612006c1a50bbe0cb40ee8b1d03b624bc3fe800d0402144c2878a4f013e061c53f8219104a0ccc41784210ffa144c48c808b02a611344158815060e29ca196c1a50a3a1fac1088193030e0654424851300fe2244249888701160e1c047854d0766228c18a836f0caa0cb21b7c5eb09fe18f43308bc906de21c419980cf068a22aa1b6c54f06d9147610d863100fe144c27f87e10bfe0e2c356808f00b2153446b83b310620cb41c586550cae198434a836f0a3a0d5c1a784bd14d50ece24984910bd617a42f280d1068a0ff41ff80a507650b2e3fe86310fd5054e41285eb05962a0c2a68a77062a2d5c416410982a604245088249144524c62a187e28c3f02d430f492f83b21ae60ee81db14d106960d2837980ce1ab20d2c6ad06f206942f585e90ffa01fc25f88ef001a143c35c48f580a20602477c8ef11e924b61f0830c92532bac544824d158124964928ae08b1b1634570492583c6290248fc1e315d1247610c891c8ffb08643fe49198432246248ec20d11911ff610b820d0ff9246610b882085970b2c41048f59576073452448ef83c6073c51c48cb8212286a45ecaf1039e2ae243dca1711962b7231dcaf103c6291a287c12b0a1e080a313c08111b516ce110847c89c70e8c0484379897e189c31d84e300ce0de2271c7eb06f20844424851309da124425d84bd1122221c0258403081221ec4514379891a23bc0d384e3097a22d444385b3142a2b2445e832906f22b32477c7eb09da08444248513097612f44488491091a221c201840911460c6c43dc89b062a2b6443d8aea90a317bc2a2857e84e309c409d4627897e18ec3568067097618c4313851309da012c20180e310a22a24565825715d52376145828110e522f656488bd14290de61bc8055063d235e10d87de91970c9c57248bd864e2b2a43fc215109521ee1e583bf15120ec45734851843620c63f088310fbd09b634f86a70c7a193c136811f05ed143e153806f0a1d20c618a87e48f9b17e428c421d85ee087432546538282146231bc31507ed18c610a821b0fad189e10d87d88b6b158c2bf43f182820fc22d9c28b10bd16c6098808a8a972fac5d7852887e318045fb852883ff085441e41a58ca6176431881a50bbe12fc1f8854b05e212ec2e081ff15a1152e2ec85df0976170445b854b0fd6138c31b88b48a972b1c144885e87e306941f884bd05e22b241b18a3c8a3308f424043f18bb206942ef85e5158e12ec2e084fd0f9a138c10a88b9109a0a1c43a826f82ee05620d2c4bb04fe177c2ec85c1097e189c0f0854b0a3222dc2d885b50b662bd41f881a509c6286c45a88870652) (ReplayFast.packedGroup 6 0x14a2061c82f0ac208f203bc0c300ee13940d2428d859e10c20d2c3a9018601dc285840b062e0cdc49a8335079e0a3427f87d70fc20c640a0860103490f3e28485e5019e09ec28f88ca866b030c1d48077052624d42858337066a0a3620183cf051a08440a086010aca20fc24087cb09650cd61d480c300ee24d42858477052613fc3ed833508060f3a03bc0c300ee0ea442482cb087a102c457443d8806228c44384ff028218041fa862711210fd61c68315034b0fd4240410f899213a2061c0770752000427f810f034a212c45a87150e2e142c44983ff114a24f444480c310e6101c1d588b08187019c5f085e5019e0a4432d80e90a3e08bc06180f501210696087840702b2138c0d243f594fa305a0d2c1590a160ea418b8337087a0fd40d2443d87fe043a19bc65d11ad06961d483cf0a12141c00081a5066e0a321fac10f07fe17941d4850907ea039c606868a87eb0ea41e780930ac20fd4145828f0fb10fd60a085f9070a14621e7c7e50422210a1d5c079071a1faa19ac7e90fae1f8446b895e845b0e84500410f821e05641d08a0102c507fe09e82cf05ed058e0ac8509000213aa0acc0010a9d043e1e78159116222741d480010a0e1424227893d045a1f0c4c687170e2a03540b188dd087607fc087845307e20afc43e422d8bca03543008141087a2f6c16786830a96167c13f88dd058e196c116887c851b20e410887da840305340a581a6834b069425584b70de5069637a82110db105661e783350a12142c28383a90002177c27f85e502b2211c386870f111e105442e8939062e11b42a385fb051608043df816310de158c2bf86a50d3e1a9c33a86690c7a188432783ab034a14ec355828d11510eae2b1885d051617ec2ab862d11660bdc4428597023e12cc454847d1142087c1d5853c84030a2c2fd8547027a0b3c17b816f8c961a840064159879e0cd42848507075200041fa81590df220dc37e84ad028208443ec8163109e158c100828702de218a100c84f0002141c28484ad075220dc2fc850b034a10e423c83370d022164330820112d1058e03385eb0bd21794067829104f203a40bc822f017e19fc2c04159851614441e783350a8e0fd42fc850b075200040a0843b09de07fc0d284810d0a1a0435086610afe0c442b1815910d608040b141ff830a142c28383a90bbe225431681fe89df0f3c28580010bca033c148827909de147c4408b448a230f3c19a85470bf2142c1d4828b028223bc24086850d4216121fac3cf066a0fd4271c0670883147c04943f5875223c41d4828b07ea110410887b6888310f419643f58f621f5c21e82cf12d50cd61d48899066a141c28585df09fe215c0a08841111a01e42fc828b0882138c1c484810d0219841b9833108aa0fd2271c62d06f2220a220c7bd08820cb21e7c077000222d4457889b09c61f0445a889b0bbe176442f828b08760f3c45b443b8876250a271c43d10be0cb6145832c89af11b4298859b0b950fd64468333112d0f3e44d84390a960af431185c101ee2e5a100c3ab0a49058e41c886710da0e2429d403582c600d404941ff86f2222a0d2c50b1101056638086ff17c10326098808e80ef01dc20580010a2e153a03bc07708120ea41e780770752032406085170596306c1d485170596080443f807701920e5c2fe827f052219542b181590af6116c2c185190d3e047c0d2863d0b6615720acc5450bfa138c3528689087e1472064c3a9079e0ea4100861b027e0e5c43f854d0d0a17f428b82cb000217ac2ef85e90bb217940ac828b0d1d01de1d482010a22135c2a083a90a2e0b2c0ff84030b720e5c14a806700ee186c29586550aca03242e683f50cde1a042da45cd874a0e9c29286788a57177c2ec80cf01d2162c2e081150b7d01de2fe83a90a2e0b2c5ed86810cc2236c03b80810a5617322a0c3a9040215041e7468f8d420ea434e86548a830ea4288887f0bfa151c1cb868f0d4a15041d48517059600042f585df0bd217642f281588d1f1a242dac4390a39150632a828b0b69138e28b82cb04fe0a442bf85630ca9135e1d485110402145c16580670af6135c20185b9072e080421d81ff0a3a1a0433085170d36173427180770a55135e1d483cf075214442bd887f08760e5c28e86850d420a2c2a0415982b2135c27342c781da0b1c5e04679842a211232ac2151071173610a883e84ef05340a882768b9719e434745b9842a210a2c0c0f5027515ee10a884c8abb085441d454f8992139a2a0c5430019144610a8840879f085441b43a987520f3a19bc1410c020a1c24083370d0912ce0648636866f1a8419b853f122d12b637e86f90955122e4bb8876889f1c5438b84aa882b1c3438784aa879f1434000851109d10cde2b280c90bbe1794339863f066d055e2598156879b053c1b6c14d0d210cde1fa88cf074a087c29e400d8b0a172c2c04001801a138419b8001001a142c2868217041a254a19bc00d09c20004006850b0a1a246449a433584222102000c001001a142c2868491091e123425d84bd09be138425f851f0e8e232c059893d126a0c5c5ff8401080e0c6c19a8801089e0cf41d6897b107e210c4208845062a0e9c5bb4335866a0844498882c866b20fc4218841062a150c5bc431792721fa2059c95711790006006850b0a1a02cc18b8217001a1384006850d062e)) (q (ReplayFast.packedGroup 6 0x23ea2e4c445085e1e8a2b2c2ff06060d321dac0870b91048e091873c84431d4401987868247048c3c882d1094a124c091855b04421e2c205863b163d0886091879111f61e2417f830308560ed45ad4123894a124c09185590b8d048e47d8789094a006c3018751046a0d2c3b0859b0442100c205878705020afc3c58565024614a2301c603094a006c5eb8c2f046d16465538b25049a2e422c6c7ed05161f62158c6290b19074e09d8273056216440e94633830e039c4bf462f83e223841a6462787fe1192307c28b0a95130626084ed0096176e1cf85da8be30094055836306a227d22f1c4f905520712260c4cd080613022edc081011d155e40982150fe10aae03c8505129d09ce13982aa89cf020403d8340893301fc104437f8102142c1cf837e8577033c47a41d9857a07620dbc1b70b560aea0d7c60f0c6a06ba248c4990922139a2a7c1770411105e2b586268827155c5cc41af83f206ba1d9c47318550dde24c849109d50b8e1cf809e82430ccc2cd80f10a620b8c33d81210cce0dca1aec42906660b8e23f874908250a662f8854e85070f740f8415985920a0a036c1bd00da056213cc417075908fe24b848f09cd034e17680d30766074e2b5827883a3074c58b8ae103a229ca0e7c34909060d32055c94b039e02ac00781f1047e063c1ee8926847f04dc04581cf135e279431e81af0c6618bc007815513ae08fc4ed835d13be0ddc025423f86ae27920e7c9e505d60bbc47081ce8157279417580ab14aa073e4ed8357129502ae4f282eb05da0bbc4d7863d039e20ec41c80ab106e23f411089b481570a644e782ed05de20e4175883b12e602ac4da8221106d02ae2f182eb0bb60bb417780ab047e27844f482e305c20f0c2df845b10810a6617782eb1076178c2ed82bd058a0a6442689b5047e170231ec00f03f226ba1ecc6090a450abe06782ed0bda09f415783d8828b14144af4047828a011a2a6c54d125618f41f489e28c7b25741b189fa8a9b016414fc13901150a0e14182210ac616642a6863d0c860a7a30ec13f0c390406266831a81fb040407e4653967e0d222d4c4cd098103f607e801c8b4b1684211437d86f60df42ef88e8853b040c14e456d8b4a16a4255430b87fe0c2a1a1c07106851316265856d095500f601e84c502cd18c60a08630863f0bb42b585ec817301cc05c405580aa0c7a324c4df09b612aa26cc0010a4500ae0158182863f136418f4645892e123c27546418a6a08ca31dc63b0f221ebc2a3874a8c7718e43c785450e7909c61388b5c8c73150c4ad43fd8ada17b429b83fc8a5f133c0c0452d8a5e14b42f646378b460aea316c609174115a630583a11741159e2b485670955189e149868a86770cec1c14515946a093451d44d5873e142c3028522895b0c6c25684d50bd9081628a8b3c82e705cc10485130959020e102801d010601241044623819e03a22aec85305a2222a186c3a7062a2d3a065c1510196033c2ae426b80760c32091c64b0c9218fc321812304d5186e26f84db0b39184626e84e10b3911563d982150f691046213841086b7141460b43598b42115206dc57501b50d2e16e8ba4869329bc0f3c34b06b20d741a48a6c83af075c0f3835906ba29620f3ca5f06c62cba0ebcb4316660d6c5304037806e24b20b5c86902d621020e9c1d303ce075c55b41d394a6074c52045d98f2e1e7c1d3878c869717641a5835b16cd1766539834714fd174e05381048b6716cc10d821111910e561ca8393070e244a269c04909a51736108821b11a10e761ce8bb68b97022c03f8940832f172c56781971431172e2e58197031228822e5ca2d03162c020cbc19703222aca023c0470c2116ee3fb82151055134e269817e8b7308343fa45b58b6a086c108872c8b6b1bbc10a86da8b671fcc10a882085430a842064585871224321d7ca41064e290a10ec63b03ba2a0c0ed863a827b04f410e40a5814a0eba2c1c90b121d160655183bf153500be263802e858f111c163457b896607c2188c5f90c720c422aec235094a033227ac407018912ce2f585e909ea0714259806d027511f62b182830442174c3208645053f11f4091c123053d0d361a689150cfa0d941b08b6683db053c0a581ec8aaf1a64019454f89fa16ea26bc42f09ad153634f88508a830a2c0ff453d828212021e9c30707a514ae34985b6818717e40614515945e0c9c59a4335871a17e419a45118ac6142210ec563050e0872284c5fb0ca513fe09e82cf04390ea603383a887ef0fdc1c483930ed100be023802e89df02041ce808e896701bc25944e39516093456144d181020df2264c24b152108762fd821c80af01f402b44b389ea0712256c4d10635035e03e80d700ad10c6246843088db1e0c1c3877488af0afc16782d10fa511360a7814b03e110f61458902879f02841e74431891e14521e7c3cf01e90fde3bf83870ee10f3e252823487531104356854e86eb0b3c15f87d0866f02041d143358ac2025a0b1c6c7059e1ce204bc31506ea199433086730d02025c31b406580ca058a027c04f063d0c662b08315089a0fda18bc221119d08b603f82ca82b301bc09d406582b208b428f80010a1a141c285807700ca0c5c18c88cd070e231a18cc50d0a16231218bc20d00ed02ce0ee8b1280cb1d1c059806502cd08f622b8bfe834b29c452841438286) (ReplayFast.packedGroup 6 0x352061c12506020a3418280c30f420c0c02085dd012e0a82061c1250f4e0c041c0878307120a3404b878f08720bfc181840f0666030c22e8beb0d021a0c33086770cbe14ec298872f0eca2ec416e87170eea0c1c1b3836903d22d1a061c3010702030c3c1428d824a1e9c369813f012e1e3c21c8303060a2fac341859f051a117c14e8765058e0352146c1250f4e025c3c78439065a1b4c5f586830b3e04fc08387a1051a0352196c1250f4e1b4c09f80970f1e10e418083050f5e119441280dd0d020e0433b878308d21e84188c62904d90b562ac8bd884db0c0c182842300be106a0a1c55f0541049604b878f024a0fe41d0837b0f060bfc180877508da2d7c18a84010f310496183877481bb025c25284930aa6037208fc303060a301206ec7ab012e1e3c17f83050f5e111427e8b8d16e20efc5c840c38eea025c3c782ff060610bc199830716c9025e2508493094a025c24d80dd089e101c3d387750286180429e86850ce605041ff879909d6030c39783a907ea084c3c140c38a26197406140dd812e101c3d387750286180429e86850ce60ffc3cc81c7042e083403286f10e5e084c03f854f01871e0c603875a812f030c092840704da0ffc04b811f0f260b5414880670c46030436680dd0e7d0b56249849b09d5030e092840704da0ffc3b682d501861d4a16ac303071a0e643bd837f0f2d030e14380c284db04941ff8794824b101c1808303024a0e1416a423b871a0e643c041258476101c09287430516158427f86d0824b08ec04b811f062214fc20387430f3a1dc42b085fb051615fc35286750cd204943d2867906321a44289877e824b0c0c1bf877f0bfe0c54092833306e108ee04b85f904da14f434286a104760cb436083110a7e2f9a196c5f902821584145851886230bfc18280c108b60fca11dc5f90a7a1a34327811f047615043a0423b8bf214f4216832d06221c6c289873b066608ea188c1410bf20c041fa873b070208543a2426d823e1ce43b7826d01ba1b1a136c73905fe0c14060845b07e614fc0a0828b062108ee34086610d0a19cc2ff8315024a0dc2109c301060619f208fc451020d0376216832c812f025c3d7874b051617ec1ff879b0ac2101c3d487770282146436783990f59025e11d80dd07fe101c08f85f3012e09b43cc877502820fd4109426d87fe15842b1876d04da054c346864f07270b44145852884db0c041818385071a134434d4097847603741ff8407023e025c13686a50d12054c1c1c38506020c0c16ac4d107ed025e11d80dd07fe101c08f85f30f321dd40a182d50a0a01e404b42d581ba101c109c78306020c0c26883810d1e1eac10983a90de1050e1808303070a0e342688782823f1e9c3ca86550bde11ac0a1811f0d3e09b6145885082870c0433c85050f4a0e043bf411f86060c143108c090b2e19ea06ec23b01ba0ffc203826d05aa15142f782d1023e144c393872b0286245a08fc3830caa1e543b8877f10a21a9435386750c9e17fc08f8bbc87070b441fb83f085ab1cbc3d387750a2624a43c1426d894a006c13f828b0e5e0a2414086f10c6a1d6a11dc0dd094a006c06a85ef07fe101c39f87430e7209b438d85130e7605041c684810d0a19cc6038733047609fc14786350db908ee289873b028217bc1c6823b0a3109b62038743047617bc1ff873f08d61ce416a839302a61a04136862085ab0c0c18285990b2e1cdc14e874084db0c0428185050e8a0e0439d423b86020c142b085630ccd037606e82d105aa1bf206ec4a50926155420383ff0016059c00d82ff06020c0c182806504da105421283f30dee038c06e80c108560ba414e841b11f608dc55e812b011a08ec3998383070a1cfc39d8739028a1c6a20ac415041a1cac38d860f0e5d09b603284a5092615542038437082a085c1364415894a124c250849b082a1bf4307844e886f005c25082ff06060c1421283f3018210ac14e81c3086d09b613680d50e861b742a5807f0a9e0a1c399426d84da152c14582810de21d6c03f854e84db17d43d386eb0caa0a2c03f84990a9e21440b4826d0ead1bde17f830501ca0fca36cc20d04321cb2367c385071a0e6c3c246ad80ce03a21fac50507e9030e0a085090186158c3a945b58602144c1c085b48cab0c0418285610ac6195234ec60b0742148a34dc301060a1d3c019877a8a571e4c019875488ff14ac3414163884a18040a0847f0d1a193c39c8631177a058c22d87768d330c041818385072213443b446918e5608543d2468f86020c0c1d1867d81020e0a33dc79d053a1d8a33cc5010a061dfc289872a88d30ccc234466f825e17b2333c73300661cfa328c2850e39122600d800b091108d6180851307021c8410a8772840701fc0d88651046a080a332c5030a021e0c289872e8cbb129400d82910c6b05dc46f8bdf036208da065c01700160d2c06588f68b4b0c0c18285a487370c04181863486f70c04181850b07360dea11ac1770469196e18183050eba0a743b746558eae00cc3ca45fd85fe0c0c0e745f78bf211e22efc5df0f4e17f43d545df8bee17e43d244438ede2df43b4443786060c1447d841b0256177c103410786060c14083442b885610dc221879c88571b4421586ce8c8710a409045138a260c041818087070518f621c842f0f3918d6285837a8c531774150460381f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d14201840b08120a5403387a50f1a037421d85d90f5a0a74075835906e903c600b84e5002103be00880ef002d0046078813f0246005c008849b03020c041c08be904221c8438e87230bfa1cac0a08601071a120434286730806301c393410d812e005c17f83010b2628940868a26827f0044078849b03021bbc36f8be90db61b8418083810dc6141400b840308161b9c1d586ea824b14141d541238936124c27441218c020fd208ec09705fe0c045958329166d04361928a2881e3005c149809705fe0c0c1b740eb812e0c0418183f10a960e1411d842506f9037604b82ff06020c1459c8b31064e28aa04bc2f505e603ac00b80970b6a0374201840b01e21b9c37186eb07ea1b6a078c09701ba2fbc00b84170422194206ec0970926126c27485b5002e2fa42548bd70ad6126c15d850d1756100c03f82ef05e2129400d849300160c040b282371762074c15189d3130a27440c981dd1061025e17a82f301d6005c06e840300ce102c2728587012e09bc289807f01220e1407882190e020a0437e40f181e21e0204bc01709ca1b6404b40f18eb21e9408e879681bb019c30c801708120c14201827f05e203ac252801b0022002c180830301ba1c6c393872505021c741768bd7019e188c11b80c50cfe0a7416c83b70e520c3439140dd802e1024205840305ea0bcc13f80eb00360044005821501ba0a0407887a50f2e1d641fa82ed17ae033c3118781018a19fc1db40f189ca005a075c235002e03ac033840b01e21dcc10a86570e4103c600b84e501d503be272877281d71b84144873881bb0c0439c87450e861cfc38d838107ea1cea061c30106060e141c7839909a21dfa04bc713042a1bd203ac4c70132011a00bc01705fe0c0c0f34017802e025c07780eb01de01d400b80dd0186025c252849305fe0c0c182810d0aa603c422e829d04da1d8c3b385950bf2150c1098a8116d1043603a83f9002e03740618097094a124c17f8303060a1564078810d16c62da41e18547152a1cdc244814314da2d1c0ef86fc821b005c03a8493094a025c2ac8303060a043453d83631709043617f8303077e07a2078c2ff06060c145b28b83077e2e22077c075002e025c2528493024203c42ac80ee81e30bfc181830501e2120c5b283bf170503c617f8303060a2d841df8b7a81df0c0c5c08483171101d62fe8017012e01d4075c4250c7a041c0784075802e037418183050246103c14e8763024a01d4183865a80eb0c14181829d01ba1494362813f0b4a03ac2d080c30bf211e4341865f0b3e01d424984a5012e0fe400b80eb01ba1b140e380ef05a901d61828303053a1b1400882ff00161c145c3807514a60dac0ea810c824b0c14091809706020c42091c1250245050e2d182db17b104961fc83010701048e1fc80dd012e12942498123024a1d7c3be814308be11742ac81528353158c143857e82a718142d189828287030c2fc8017012e129424982ff0286154c3c285430b2e054c5b9414381ba1d7c1fc80170186025c252801b09260bfc00583050b4618142ac873b0b86151c16e80c5171d04960618017066606c4092874082471e74199877e81e3050c22281a90da903be06e80c3057a187c39b82db0df9005e06e80970ec208843c880170f1a03c416d80ee81e3168c252801b0432086c10a87090dca080c39240ef84321c2200bc09701ba1d8411087910b461294249801705b60b5200bc0c30bf6025c182830301ba1d8414e87890e12005c36580ef086a0b4c03a861d041a1e2c2b48724802f025c38482210f2203743b080f10186005c25080f705ba114c1a581230382087c21284590a1a1e2c5f586850c7e085c372849902d205dc3a8828704d1088604b80dd0ec20c14181829d0b5e0bfc2fe845d0699037604b84a5092603742a9863b05fe0c0c0f442138b6e1abc3584153887e0d1c1a7847f02a507a63098a8116d20d5c53a41a9884a180c2e441438896111c3c840dd81ba169409584930936022c03384ea824b0a2c0b64121884a1592078c0c3012e0c0418280f081bb17f406e879d012e1e2421c8beb0d0a1a84061879d0bf2025c1808305081a00cc34a875481bb0374090842906062fac34086770a620dfc06180970ef21044092869a8243037404b801105fe126c18083050f1610bc090838507021dfc3b88663060e1cac055840d00fe2fa40198b570302019c30b4121818617ec1cd877f024214140d4872a824b17e40928bea81e315842b1822081bb177c06e814303d201fc07881210f3e086c46d86e883d307a428085050e5907a62ef81210f3e085439441b186020c142b085630a5504860d88429071204820d8c0c3012e195426b878a81e3173c28087a50f3e05041c480f106b9050e2ef80c3012e1de43bf87810efa10441cb84270d3611e4092c6850d421a5206ec09706020c1410985e50541030e04b830106060c143c781250f4e119c21c828d01861eac2ef8665072e147434086830d2603743b281e90532050a06ec0c3024a025c1818305053a06c422e80dc83630c14181829d0f4204943d380c30f560e5c04b878f087214743408661051a114c06587830a761cbc0d882190e2d032e23a8081019507a609287a701861eac1cb80970f1e10e428e86810cca177c146846706020c0c18281e902871ebc1ac87a10b36050c31041e98592) (ReplayFast.packedGroup 6 0x7ac1518a0902ce066c00282090379008e11a83dd124600844d9824912de008c2388473035a272404c84bf128e0bf42f48139135a272c10381471336066c267823b02c9051e0358147008606ba051c9cb06c6251a04dc2b9044e271c4e58357128d00860108245048608d4123809b014625bc0fd854d07de086204dc24b12f1008611a8021049a026c4df89d5014707ec2a683e30471026e010809b046a09344e681fb0a9a16f4114409b8042093410f809b03422f1c0a480a312c905260fd81710a99028e101836313d5026e057821f03f6026c2a64021843e08d40fd854d049e00844b78241013705c40fe4021829208d40fd854d014608940e989c913020bf404d83dd042a088449181eb1396266c4a389ad0086008403581ae83a708940e98212849727340e98992844b07ec2a68225046a092c07289cc842708d4109424f92e208d407289be849307ec257854c846b08d4120c3dd053d08ee001817e846b07ec2a6846f08e208f411a823a847b07ec2a683e3043108ee11d899304ae259a11dc25304aa25e211ac3e5169a08d412a824f0482275211ac989126e0d8c4c74221897e066c5dc42198b162f9210ac4bf1845084e4b380e51301080e4dc824d13fd07f60fe897912ce092c4b641fd861226f4124899283f711d423881fb067a07f20fdc1fb03fb07f44b0835513ed07f61b2835312a907ee247847108ea0cfc18781fb13ce0d944a641fb86be0d844b041ef89c6097426441ed946e097452441e7887e18c20e9c4bf03a505d61eb86b48207040c2d68175056e01cc5d3829c83ab05440a6829117bd046e0a8814d17be1bfa029c05307d501ce03984fb038103de07b82dd0235074e0d08bb8839b16842e041cb8826015406d400b801615b20e4c00b098903f600580fc8107002c04141b1801618420d5c00b0c35066600585668303002c596416380160d12079c00b01e503d600580f482a7002c61040bd801602f20a5c00b17c104fe0058696824f002c5dd412380161672066c00b01990076005801c823f002c25541078a2a292a077c1db03ba29ca076c12d0cdd03ae24a849d09d5032e29b8278818f0f9c17340b3872a160a00cc151079d00562fd86948013032c05980ef09aa052c0a781ef01de0024251801506820d6400c80dd029a053c383870b06662c440fc8b02816702cc0f680c70e2102ce00c80b2818f085406e4019803205440a780ef056a07b438182cd0e6900660a5814f05820afc0f786f8801303b40a886bf029e03bc15a86c301d6031c004801901ba06ac0f686ba803305440a5814f1616041c55a40098032002427a40ed83da03b208ec495093a13a2086c21101b903b606380ef092a0054251800901da13bc3838341021a08f41d08652821b05440a780ef056a1c0c06e8711021a0e2c38584350cc504363038c1481d705440a780ef056a07b407540c783da031a076c151029e03bc15a80eb0165031e06380ed0396072408f40ed81ba031c0fd8151029e03bc15a814b029a1c0c3868467096e03ac300810d0536019c0d38291052a1bfc37c847d0e29031e06380dd03da12da063c0cb0296053c06381ef0e19031e0a5814f03de032c08e846702a2053c07782b501ba052c0a686bb01d6050430080ed15ee2c2c0fe80c7024e193417b827f027d031e0a8814d018e099c37f829104e904760658151029e03bc15a81ed0e05041e1248a8c81df032c0a8814f03da1c6408380ef05ae0acc07b86ba820f041c0f68153052a129c24a86f90aaa048c08e4153820e05340a5813f80ce069a08fc0dd029605340a7811e823b03740a6814f0239048e08680dd029605340a7824b023f2ad40fc8aac823b2c1c0fc8b14821b03740a8814d029e2c2c0fc8af8820f037410881ed0dad03c631b82e081df0b1438140eb81d61aec161870281d70b0416986c281bb053c1b6844d0de6032e0a5814f10e102ce0a5814f016628fc0e68ab48167072405940c38016024c4308bd0812f133c0cf8bd2808f0204132401b8016169c2d58648802f131c0234011884610742d084648017005c205801100161d0a008c0110436025c289801a812f004410a800b0e35006e00884770706002c28b8097002e1b7400d829500ce0e8c514401b8016004439c84770706145c1d1801a8017002c10c80108017005c00580cb0816030c00840cb8196002c00d810d012e005c07180e70b160f74549401b812e005c17f8593023a0c9c597400b81d6002c06e84a500360c14181829d046e103c2128011012e005c3b6865b0bfa1dc434c851d0d0a18fc18b8bd70e99037600b840b0ee2002c008809701ba1a640b140dd81d6032c008876d0ede1dac1d38699012e005c18285931681002e075800b01b903ae20180168017032c00b8409060a0c0c20d85d5090a041c301830106fa0a7400884a50036124c00580c50ab603ac07783910ef21b24224878481df1294249855b0016006c062878b0f52112436840eb894a124c2ad809705ca115c1f88b590f1615243d440dd8602032c18184d101ba1db43b78769023e1daa06ec0170606101422187708197005c20580cb0022145c34885130745032e1c280110a2e025c1f8821505a20b3c15f80dd01d60e8c28986bd01961c7a075c7310daa1d9c03f819881bb004428b80770d1d004607880ef0022025c00b8303060a)) (q (ReplayFast.packedGroup 6 0xddc031806104f609d4101808900420074053823683930fa41928ac9030e2bea0e3c2a50465017e000840b00be142c28f81a30387164c44081c080bf105c5f4800109be1acc02f800f015620f4183840902d5017e1ec810d09be1acc044839f0816037c010840902c6017c1a6807180e20cfa0e0c1d303d906fe10888448373084441f4191812a070a062c2a5018901ce1448072831714fc5ec4017899a005a0c4c89306f222c2078c0f105d104fe007813f0322062448d4161851e0a14439401d85d6007209fc00f1242062c4bf401d803a084a07ec0fd068502860508552802f02341ce80168253143426940d39036034a07dc8070502205a06ec80d10061fc440881251011034e09f8073851e0352036c4cb0aed00f603781c3038203ec2868082806b2444480813d0fa900960e482a0803f04a4311802a800700ac0d34001806a01fc17781c7007a068c4388025003e000c06e80010412133c0698bd2807b186401ac003003e1ff2012c003003e13b2001c02517d2133c5d583cd00fe0bbc00f80030c5a022c0828bd2800700945f484cf175601fc177801f0006071c04582bb0c8a018c028803d00de070a012c01f0006071c03684df0c12067c20587fb128a087c1c680350a3e058443881b9037e0fa404484c1080601cc18a80e303b200940ed898a837f069409a4035803e071c01a821c80db007c00181c700ca19141bb806d0a4207740d1808910e206e40df82a705d600b404c8b5702e215da0eec01f038e022c4be8a0910e101b60e38093011e068c03641bb832a063c558418397c62f3a000c001021d01ce10b807282cf0c1c0554073841a1fe2027c4bb0142155200fc8db009e01f4039808100fe019c0e38b4d15ae247410a801f140501ce46d807f009e071c60d81a1052a08fc036c97d10e100ae267802a809f019c00181c709ca137403288db012616c430b81a500fe01ec290804f03420a44438814f03720704036802d093e0a8c2bb80e500d7019c1fd83ff015a1ad401f80f4809f019c04983a10a42011c26e88db009e01ec03e81a50b62138427282011836054c05e840d024e308c17482e1034e06c40b3806a80770bac016803b00e5059e0e48575030606ec5d5401f803e0c9c0b3801f064e0ebc0ee8a7683b3037c10982a700d906e627c81b881bb0374107820b0dd9005e00b832283730aa40df41a5826e022a0cdc0650129059e0ed891e829305241a6401980720062008c03901b20f94008415588ca118c1ea829c81df0f1c09c40cd82720f2c5c740738b4e047a02ec3b30ae2047a021c5730ade047a01ec1f701ba0bbc0dc82a7019a008200fc0ef1249000e0ec81c71412071c00181a500e6076401e81df0441000e0e381d9007a06140fb81df046a12fc0d1819b02ce089c47c81e10006007c56b804303c60c9c02e815483bf08ec17881de847706840ec423985de033402841e396a2078c53242359696078c5314231940a29641938a5a8453185c08b42279462078c50341e1949a078c58241df844e07840ef8a60844f295c0f18b26844b118c232800b12910046008845e844309840f1862a8333066402c421f842e16e20ecc55103b21ae210cc06f0427037c010405391ba014c4274207826e023a101c5d70bca148a0fec1f1054e07d20fdcacb030e2bf20f6cacd030e2bfa0e9c18d03262aba0e8c1ed150d06f63458417099613aa097c41702e213ac265812e835f229c4458895109a22cc092887481ff0ab40f9401b85d6006c016401d81fe03ec00e41ad87d2024a0cfc39f172905f603080f3004201ec0a9811882e30bb4067802082b7157c3e6405180fe0082026c051009a008209cc13902b62a941e28a9882b70ee41dd8a9c8273160455441058112034e067829317ae00840b180d3027203cc037810482930d0419f84f7083d051e290802c827f206c4018053850e035200bc01700a504ee00b86408273005c1394135802e163a036c01700d904be00b82ae81a7005c06940a5802e0292093c01707f9031600b83c08147005c13840a1802e14b204ec017095900ae00b802a8137005c18f4099802e121a04ac01702b501d600b853480d7005c09f4069802e162202cc017024d00ee00b8bac8063005c04e402d802e17b2010c13b002f0a7c23a802105f217a409c8471007608f402c8099002e27dc4b0897513fe089c01684b51362081c118833d00d600dc4fc84f1134e149c03a4017804200ec11e805901320d8c01084b105f20a7c2f4813908e211d44b28933012a25540188227127e081c118833f09e600dc4ac80691276149c00b409980420d3c010835112c101660108475053e012c17d8950806f01240cf8c0a8043008414f81fb006e153201dc0e3053d008614f83dd0076008402c89dd044e07440f8885280b300ec010847511c611c419988e480770a7c0be89d901ce00ec18a89c307ba2624010847500ce064c404403b853e05f44ec803b08ea11cc01088eb071a0a7c02c832f0cb21a1c613403b804211bc239847511da0c544794021804204e4073808a80470f8c4054021804208d42f08135025e179c4d9823d139a008c4df825904b626044b7822104f6026c47e4023846a08f44e68021136607ec2a68023130209744b780a1022a02644e183ed0076031204cc2350145008e11a8021136617a409c84bf0046) (ReplayFast.packedGroup 6 0x1f62006c017000200f400680670402011c03283850742147c29080230362017c01d88b1110a223c43780150d4a19d43238c07114203441ff86ad169a2264183832b01560c4c093885d1016151c102405f80ce0bb4311802d0aea10341f281e48077000400b803d001a01941c280670076080401181b10a42011c61383f10d0a0af4339866b0d422f642e280c10a7e10944498873180e229406883ff0d5a227405783d280772224288886480470194290851f074200340338047007a005c000805f004622c4459803b10de0bb40468623169a013c42e8545040900ee0068067008e01941d080010046223c4598017007a22c402f80150d4a19d43368c0711420ffc60d8899015e150c22283d28047005c0068067000200f403283a10a42147c1c280470402138426e83f1004600ec284405f8002017c032ca01001b00f400580010fda17ec032860500f20e141cf83a10a3e1f843ef87e902820de461387cd057a1a142af85d10d42025400687dd0a7e190c0e687e680f301943028001002e002c01e84d50fc21f7c03c87e9080e1f8c0d68387060e2cba03cc7df0fda05041c687cd09b2158c5f181bd0fb50196005800100ca1fa41d0800b00021fbc01e87ed00ca1fa420387e30a8610043058017172a20c408089c5167a01dc26c80a080cb000400587ef007a1fb403287d880bf0e841c2805e807b005c005800109ca137c26d86d700f20e7c28f803d0246100c4188101138a04d203cc001001613943ef840b0fd2182400b8b950fc201e41c6840310622cda048c17717d1023602a84cd01b60c6a03ccad7009629e201dc55f00761832017c1f9005d01a6444884b1162224c1fa88a480af02240104017802e067402b405d80ba00b202fc0911109015e000800b00f20e843f4839f070a005c0b4800f029a09fc0a0808d00ae2eac286807f014601bc02f87ed0c8a056c0c8405f835601a202bc05700bd023603c827f007901e600b819d002e05a40078049899e12e4021404182d2003c024808d0099005e0208be904fe002c0008017070a0e7c1d0805700be0a4404e83a1073e0e145f480010162211c437885d1162223c2fd850500f21efc0ff864b0c9a19cc3508669063222840d4854707fe226203cc00117d20e84423839f111e141403c88b1070a0054352866906e614ec1988359115102c61c280b107e2309c15e86850d42030600481b103160032058c39f070a18145f480011096224c06a850f0f860de461382bd0d022ecc456409d9112214c44288650ac6143c0b687bb1106116c06080f70915017e13f87d70fb20a5c3f087df0fd201e4282809c802f280402f804109aa2fa413f800b00021f5c3ec82970fc21f7c17680790a0a02743f48bff080e100422c80e501ce1f8c41880170f6202d41c38a9e813b1fb41bc8335057e1f943ee85750335017e02084d517d2002c000840b00af0a4c14a87e90fb61f5c3ef87e1024a100c3f2404197d209fc000805f0d6e0e141cf83a1007a0a44033809d108e21bc459885d1162221444781590ac617bc2a2850510f20bac38685210a3e068426e84e10afa00ec35286a70bba19d4334864f06320d6c355853b03fe2284189833111521efc068805701f219c40208b5702a62e9c035409d813a21d445c8863035e158c0b683ff113d02761f88c27057a0b443068681106e2154081866112c50246445855d03cd00f61d0800b00021f643f787e905a200f2032c54502de0e4a02fc27f00160004304840b052a1f643f782d10002002c3f487ef007a2e5444081e6807b0e140f340239112035445c82d10311002e0c2803d004603f409f800b099e185c021c2bb009a01440bf400b807a008c0c280fd027e002c02380010086058412f811b019e09ec31180db0bae17742f2809d0d3a035c20680bd00f6022a021c05f142a063c5554023801600f40c280230c8a04342e58baa80470004005812917d2019428f8521030a1914075837714120bb401e80470c2e022c27380e5037202c404880230d6a12f406383e117fa010c2e3809505c1008e1a6802302cd024605881851412013c40081670d6a0f840ba841d037e0ccc21981bb1465019601e8047012201f456b8185001628245f48001035a05ac032869c82d7220441e887b030e065450f416783d20ac412e8187032a2832094c185052e002e01e8619001600f40c2810d981601f4045400b807a06940008077030a00f42c980fd021a136c26f840b008e002a07ecb6b0b621a8a005c05f032e10242c381350d6a002c19c851b00b2117202fc187032a064c50e403d830a0184031805f0c0a03f40a6817b025200dc2978bab00fe05c4291803d020a191207ec1a30002059c07e82ed001e058431940fd800201dc030816701ce061432280eb07d2068c02f860500c6148c044821301fa0dbc0c982b082cf2fa400084170386003c073883d0812098c0b3816a8387102c0d180010392142c28f81c28393017c086809b835604d202fc06300c2061402f809b006e19142978bab00fe00f40b8409b830a017c094817b00c6018430484db006e14bc15d8bab00a2026c27c803c80bf068c02f800101ce0724176800f02c2074e0c3897e8393037c030805f0bb62b5c0c2864501d6068c1f48be900c600040e9883d02c207ec0e481c10112008407e836e83a7037c0c2805f01d6))) (q (q (ReplayFast.packedGroup 6 0x16a005c539038d001e17780508003000403b4005800a102c002869d088200141f48569006e0f7400380050742080c064827d00ce002c0f8800d01a60112003c3dd000a1a74283856900160c8403d802a800b00140038bd70021004e0048153022d00460038011000a0bb400580130126185c2d8839f0c8a00a424684bb097a12fc0f881f50086027c045805104fa01ec2ee81c505b2050c02f4029830613aa009c011000a002c009851f0a4202243228171005200dc09784bf03e207f401e40298022004c0758005011205c41cf80cf05da058c031804b0a3e0e141f4800b17622eac5f481b301062f8c0548031097612fc019807101ce10341f98425056207a41b7825501aa15e4014847900e62042014c6810cee0a3c40488050a62203a009c00701920014101801105da012413e4007800e136c008800505da004c30b8043082d004e0098007000a15ac1768028805707c400d81c4805318240a884db0016147c26f802d00ea047c27c82828027054400280070c12148c26f814b045e030a003c01300220014176800b0a3e14843228377005212fc27580990d52001c11b80c501fd00a600d80cf05da07c4015808b0c3200a2015c1510112015c0b1806f01e6174a011c3bd01de2dba009c01102a2030c00980050456029c00382390016024c1ee8645181d006e0f882a303e9006613b81808023139400281d500ce022c03d8291019e03a403e80bd0126011c04882ed081a2e6406d857503960154150825117aa16b42208146800b00140338617034a186401580050016014c027800d00ce0804045807b183601f405e840d02a6024c1c28619034a16c430b80af0c0a067c0008517034e118422081b115ae0064093805d036e202c2e085bf057a109400883310036008c01782810879008e01180d50bee1a04330828711aa1aac45d402f851600bc1408908805f0a043e78907120a042c47f401b857a006c2a58034803706140d3822303d6006c1188363005e2c32029c005001a002c0338c1b11b6176c30c82010c2e06945a6807b00fa00ac0a980bd034e11940ae80d9029100be595802f15f5013e272800480372c04587802f1675001600d80d3000a136c26f804f000a161c26f84db001611340298441034a0162029c0050036162c005844d0286161c26f84db0c0a067c1f483dd03e223841a482b103d2147c12a805900ca03ec20180dc809f0bbc1e6850d00d6066200dc0690c2e06942d8805100d2006c32283770b62002c002844d001a022c074807b00fa02f44058143038a01b40f8401b80d211040d2800b000a113404d40058016014c04981a50a42006c0278223097a0f6c0fa81f117c613ac0028be90bc60262027c01b01a6014c006804f00db12fc2d8806c8037014c2d881a50c2e014402980930a421104005844d0b0e006c0d2813509be01e40fa81f302ca13e4299407980a611040d2800b09be04d42d8800d011601ec2f181f100db2ee4074406b801606d45d540538016014c1ee81f480a701a402980d280cb0634007405387ba18240cf84df09b60fa4005844d012e2fa40f8809f069a0d2428f80890b0e019402981150be101a61f483dd009d016e0e9800e80a700b410c85e2809f003400581f1008b075c171836e803316c4045801901d1010600480f4805301ec0e2401581a60fc400a402391b2035409e87c8801b008c034800c802b206441a88111066056440e400d801a0e8435b400d8016039c072808b0bb6186430b807b001a08a40fa81f30446027c1a6801502aa307a006c0230342008c00682e5052a061400580e70126022c03e81a50c32176c0728041000207c4014809f0546055427084410a422b5c027805302120f7c022805b0c2a18940358157020e0d941ab8aec80d716440f781d106aa2e2a029c06b061601b2006c023052a002c07380e101ca0b640d0800b089a022c03d8617034a024c30c81f1001a07142f1849f04661484029406d80d6189c1a6406b91ce23b41c3806a80cb089403280ec80d723b446c88bf028a23ca034c0e7052a03940708619034a185c0d0800b11b601ec226860503ea07c416d85e30966071409d8053805a01ac02940658832118a020c0410046002c0d081f480bf00541a64053893e13e4036802c80830af413f804101260e141f8404180ce008a01ec06f038900ee5c780cd16da04e2011c593052d005e273834c802b11ec231400d801616c42bd400b80020034005803b0742217414580151161002e0058067008e003400b80010046024401d838500821814272803d00a617e40a08c2705161a0441b88550cc20fd429d885910b615d40e580771751014e23b81410c0201a42ba81cb00ee0252020c02300760e1400b800b00ce188c0578091008e08040068001002a00f402085f900ce188c06782ed08ee0504613828b0d0220dc42a866107ea14ec355885910b60cc42ba83ff039619c45fd817902a61192020c4771172224c42581410c02309c21f82ab00d21a14189803307fe19ac1d2889d0c720f4201ec8890516214a01dca010015008e006800100a60056272800b801a002c00080230016000400686010029008e3f4840b0b19005600a858d05da000400581410dae182420b87df00460e7c3f084030fca0fd43eb8bab00fe0414045402380822e8460540158016000400687db0502) (ReplayFast.packedGroup 4 0x18420180030062113400e8163014a117c01184c30c5d008e0118028804f012c00d40258036102c07380268037001400184ec801302d4017400380ce012c0338093000a0024018806711b600dc095813700f601f403f8081026203a4001840109220ec413584830291000e100840d000600e40af80d915ae08fc0124003800608fc0158b988013019c04980e511b6020403f807b026204ac01880490802120c0d0829100ce00dc00286b5007e00240fa81f10036178c04f80ad084212441d6404991b602040264031808e019c002822d011e011c033800509da01240a6817b0062025a024c067000100c602480050061013600283a2808f011c025c40b004d011e013808b006e001435a823f09ce073a022c431021d00ee0238044806f00dc0338005081213b2004c6170076053c0a8800903e203c201bc407004f001401b80928037006c013802a806f0cdc045401f806e007a021c395008501260828416803f04cc00f404782e60214043831c808b230c05c83b4808702cc1cb8584807b04ac08b403b81ea022a010c111004100d60a980e8806701346054001800a0b2c0008498804700ec09c83c9004500be2ab821b005d00c60008bcb059500be10888c08023004410d8454805b125c24784e8805317342dd401188aa08443e3400d80ca)) (q (ReplayFast.packedGroup 3 0x24276811d0b26000c04585b100f601f401a401187460cec22e400980ce000c01b808b0b6201ec03e800904d602fc05d801102a6128c00b40098006019c045807b00fa185c00980930b62002408c4011822a010401040098006001408983b7016d000e00e8207003a2efc00d8037004e205407180df0816100c00e80250006001425c83b70086002401983dd0381002602185b300460c1c54b80090021008e41488230fee209c40f8141024100760018037000a009c40a801d05de02ac2d9830700510076002801b08160e8c013808901be100c00e83cd02c600ea00ec0050036102c01380df006e205404480e300c6) (q (ReplayFast.packedGroup 2 0x11c033800f02d20004023800305be001c0968119057a0f740738067000e0bac2f5813705da0bbc01b8005040e00341c28483002a100c2d4802d0022303a003c003000a002408e801301e600dc03184ed01ce037c07182130806161c0be8007076e00f400f807b01ea006402281350196002c0564013800a) (ReplayFast.packedGroup 0 0x2038c0234001800e04b40018117000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17410 : (runProg 6 (evenMask 217) (s17410,get4 s17410 0) p17410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s17410 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5221,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1171,(R Z6713 u70 70),Z1171,Z1171⟩,(R u108 (R u76 Z2275 76) 108),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5374 u100 100),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u32 Z1395 32),(R Z7015 u70 70),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R Z2479 u44 44),Z3758⟩,⟨⟨(R u79 Z659 79),(R Z5613 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7341 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2814 63),Z4264⟩,⟨⟨Z967,Z6188,Z967,Z967⟩,⟨Z2028,Z7802,Z2028,Z2028⟩,(R (R Z3095 u44 44) u52 52),Z4640⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5274 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,(R Z6777 u118 118),Z1236,Z1236⟩,Z2345,Z3465⟩,⟨⟨(R u65 Z440 65),Z5404,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u31 31),Z7144,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2535 113),Z3860⟩,⟨⟨(R u15 Z728 15),Z5982,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),Z7587,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u116 Z2902 116),(R Z4332 u100 100)⟩,⟨⟨(R u116 Z1011 116),Z6270,(R u116 Z1011 116),(R u116 Z1011 116)⟩,(R u72 Z2076 72),(R u127 Z3153 127),Z4704⟩⟩,⟨⟨⟨Z88,Z5320,Z88,Z88⟩,⟨Z1292,(R Z6907 u70 70),Z1292,Z1292⟩,(R u38 Z2363 38),Z3579⟩,⟨⟨(R u76 Z498 76),(R Z5428 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u32 Z1502 32),Z7218,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u113 Z2575 113),(R Z4136 u90 90)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6050 u70 70),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1920 u102 102),Z7667,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2968,(R Z4404 u90 90)⟩,⟨⟨Z1072,Z6454,Z1072,Z1072⟩,Z2145,(R Z3225 u118 118),Z5085⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5338 u90 90),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1343,(R (R Z6980 u70 70) u118 118),Z1343,Z1343⟩,Z2397,Z3680⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5531 u90 90),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7255 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u116 Z2686 116),(R Z4216 u100 100)⟩,⟨⟨(R Z912 u90 90),(R (R Z6096 u70 70) u118 118),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1942 38),Z7741,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u63 Z3024 63),Z4488⟩,⟨⟨(R u24 Z1091 24),Z6546,(R u24 Z1091 24),(R u24 Z1091 24)⟩,(R u108 Z2173 108),(R u127 Z3255 127),Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5227 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1180 u88 88),(R (R Z6729 u70 70) u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u108 (R u76 Z2284 76) 108),(R u127 Z3295 127)⟩,⟨⟨(R u72 Z386 72),(R Z5380 u100 100),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u32 Z1405 32),Z7044,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u49 Z2518 49),Z3762⟩,⟨⟨Z690,Z5648,Z690,Z690⟩,⟨Z1736,Z7382,Z1736,Z1736⟩,(R u127 Z2837 127),Z4288⟩,⟨⟨Z972,Z6196,Z972,Z972⟩,⟨(R u38 Z2032 38),Z7814,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u116 Z3106 116),Z4656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1260,Z6822,Z1260,Z1260⟩,(R u38 Z2350 38),Z3495⟩,⟨⟨(R u65 Z450 65),Z5408,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z7169,Z1482,Z1482⟩,(R u113 Z2539 113),Z3866⟩,⟨⟨(R u79 Z747 79),Z6014,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1831,Z7642,Z1831,Z1831⟩,(R u49 Z2921 49),Z4352⟩,⟨⟨Z1023,Z6290,Z1023,Z1023⟩,Z2110,(R u127 Z3164 127),Z4720⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5324,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1296,(R (R Z6915 u70 70) u118 118),Z1296,Z1296⟩,Z2367,Z3614⟩,⟨⟨(R u15 Z531 15),(R Z5470 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z7228,Z1507,Z1507⟩,(R u116 (R u113 Z2621 113) 116),Z4160⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6058 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1927 38),Z7693,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2984,(R Z4416 u90 90)⟩,⟨⟨(R u24 Z1077 24),Z6472,(R u24 Z1077 24),(R u24 Z1077 24)⟩,Z2155,(R Z3229 u118 118),(R Z5111 u90 90)⟩⟩,⟨⟨⟨Z194,Z5345,Z194,Z194⟩,⟨(R Z1363 u31 31),(R (R Z6990 u70 70) u118 118),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u63 (R u15 Z2417 15) 63),Z3686⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5549 u90 90) u100 100),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7263 u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u116 (R Z2696 u100 100) 116),Z4236⟩,⟨⟨Z917,Z6106,Z917,Z917⟩,⟨(R u38 Z1946 38),Z7747,(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u127 Z3049 127),(R Z4560 u100 100)⟩,⟨⟨Z1096,Z6566,Z1096,Z1096⟩,(R u108 Z2177 108),(R u127 Z3260 127),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5231 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z6747,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,Z2318,Z3327⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5394,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u76 Z1428 76),(R Z7105 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u113 Z2527 113),Z3774⟩,⟨⟨Z704,(R Z5784 u100 100),Z704,Z704⟩,⟨(R Z1762 u100 100),Z7436,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z2850 127),Z4302⟩,⟨⟨Z978,Z6230,Z978,Z978⟩,⟨Z2038,(R Z7851 u118 118),Z2038,Z2038⟩,(R u116 Z3115 116),Z4672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5307,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u90 90),(R Z6837 u118 118),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2355,Z3501⟩,⟨⟨Z466,Z5413,Z466,Z466⟩,⟨Z1493,Z7184,Z1493,Z1493⟩,(R u49 Z2547 49),Z3878⟩,⟨⟨(R u79 Z751 79),(R Z6030 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z7646,Z1871,Z1871⟩,(R u113 Z2946 113),Z4368⟩,⟨⟨Z1051,(R Z6344 u118 118),Z1051,Z1051⟩,Z2133,Z3192,Z5057⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5328 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1301,(R Z6935 u70 70),Z1301,Z1301⟩,Z2380,Z3620⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5491,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u32 Z1513 32),Z7237,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u113 Z2632 113),Z4176⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),(R Z7703 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3003,Z4444⟩,⟨⟨Z1082,Z6500,Z1082,Z1082⟩,(R Z2159 u44 44),(R u63 Z3241 63),Z5135⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5349,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1375,(R Z6997 u70 70),Z1375,Z1375⟩,(R u127 (R u79 Z2443 79) 127),Z3718⟩,⟨⟨(R u15 Z634 15),(R Z5570 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z7276 u118 118),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,Z2700,Z4248⟩,⟨⟨Z939,Z6128,Z939,Z939⟩,⟨Z1999,(R Z7764 u118 118),Z1999,Z1999⟩,(R u127 Z3061 127),(R Z4576 u100 100)⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R Z6596 u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,Z2182,(R u63 Z3266 63),(R Z5208 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5243,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z6762 u118 118),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,Z2331,Z3417⟩,⟨⟨(R u1 Z415 1),Z5399,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z7131,Z1452,Z1452⟩,(R u113 Z2531 113),Z3847⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R Z5954 u70 70),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1772,(R Z7472 u118 118),Z1772,Z1772⟩,(R u24 Z2874 24),Z4310⟩,⟨⟨(R u24 Z987 24),Z6246,(R u24 Z987 24),(R u24 Z987 24)⟩,Z2047,(R u63 Z3128 63),Z4688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1287,(R Z6902 u70 70),Z1287,Z1287⟩,(R u38 Z2359 38),Z3553⟩,⟨⟨Z484,Z5417,Z484,Z484⟩,⟨Z1497,Z7195,Z1497,Z1497⟩,(R u49 Z2551 49),Z3886⟩,⟨⟨(R u79 Z755 79),(R Z6038 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z7654,Z1897,Z1897⟩,(R u113 Z2956 113),(R (R Z4384 u90 90) u100 100)⟩,⟨⟨Z1063,(R Z6444 u118 118),Z1063,Z1063⟩,Z2141,Z3200,(R Z5074 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5334 u90 90),Z141,Z141⟩,⟨Z1306,(R Z6972 u70 70),Z1306,Z1306⟩,Z2390,Z3656⟩,⟨⟨(R u79 Z556 79),(R Z5517 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,Z7248,Z1534,Z1534⟩,(R u113 Z2636 113),Z4192⟩,⟨⟨Z888,(R Z6080 u70 70),Z888,Z888⟩,⟨(R u38 Z1936 38),Z7717,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z3015 u90 90),Z4460⟩,⟨⟨(R u24 Z1087 24),Z6536,(R u24 Z1087 24),(R u24 Z1087 24)⟩,(R u108 Z2165 108),(R u127 Z3250 127),(R Z5194 u90 90)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5359,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z7009 u70 70),Z1390,Z1390⟩,(R Z2475 u44 44),Z3735⟩,⟨⟨(R u79 Z648 79),(R Z5582 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7321,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2744 113),(R Z4258 u90 90)⟩,⟨⟨Z951,Z6168,Z951,Z951⟩,⟨Z2009,Z7781,Z2009,Z2009⟩,Z3084,Z4624⟩,⟨⟨(R u24 Z1130 24),(R Z6668 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u108 Z2217 108),(R u63 Z3270 63),Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5222 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1176 u88 88),(R Z6714 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u108 (R u76 Z2278 76) 108),(R u127 Z3291 127)⟩,⟨⟨(R u79 Z340 79),(R Z5375 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R (R Z7020 u70 70) u118 118),Z1398,Z1398⟩,(R u108 Z2491 108),Z3759⟩,⟨⟨(R u79 Z660 79),(R Z5615 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7345,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2815 63),Z4266⟩,⟨⟨Z969,Z6190,Z969,Z969⟩,⟨Z2029,Z7804,Z2029,Z2029⟩,(R (R Z3096 u44 44) u52 52),Z4644⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5285,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1248,Z6817,Z1248,Z1248⟩,Z2347,Z3488⟩,⟨⟨(R u65 Z441 65),Z5405,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z7159,Z1478,Z1478⟩,(R u113 Z2536 113),Z3861⟩,⟨⟨(R u15 Z731 15),Z5984,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z7604,Z1817,Z1817⟩,(R (R Z2909 u88 88) u118 118),Z4340⟩,⟨⟨(R u116 Z1012 116),Z6278,(R u116 Z1012 116),(R u116 Z1012 116)⟩,(R (R Z2077 u100 100) u102 102),(R u127 Z3154 127),Z4708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5321,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1293,(R Z6908 u70 70),Z1293,Z1293⟩,Z2364,Z3589⟩,⟨⟨(R u76 Z500 76),(R Z5429 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u32 Z1503 32),(R Z7225 u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u113 Z2576 113),Z4142⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6052 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),(R Z7671 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2977,(R Z4408 u90 90)⟩,⟨⟨Z1074,Z6456,Z1074,Z1074⟩,Z2146,Z3226,Z5086⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z5339 u90 90),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1344,(R Z6982 u70 70),Z1344,Z1344⟩,(R Z2398 u102 102),Z3682⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5543 u90 90) u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1548 u90 90) u96 96),Z7256,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u116 Z2688 116),Z4224⟩,⟨⟨Z913,(R Z6098 u70 70),Z913,Z913⟩,⟨(R u38 Z1943 38),Z7742,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3025 63),Z4500⟩,⟨⟨(R u24 Z1092 24),Z6556,(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R u108 Z2174 108),(R u127 Z3256 127),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5228 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1183 24),Z6731,(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u108 (R u76 Z2287 76) 108),(R u127 Z3298 127)⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R Z5381 u100 100),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R u32 Z1407 32),(R Z7051 u118 118),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u49 Z2524 49),Z3763⟩,⟨⟨Z694,(R Z5764 u100 100),Z694,Z694⟩,⟨(R (R Z1759 u100 100) u102 102),Z7412,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u127 Z2840 127),Z4294⟩,⟨⟨Z973,Z6198,Z973,Z973⟩,⟨(R u38 Z2033 38),(R Z7817 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u116 (R u108 Z3111 108) 116),Z4660⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5295,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1273,Z6823,Z1273,Z1273⟩,Z2351,Z3496⟩,⟨⟨(R u65 Z452 65),Z5409,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z7176,Z1490,Z1490⟩,(R u113 Z2540 113),Z3868⟩,⟨⟨(R u79 Z748 79),Z6016,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7643,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u49 Z2932 49),Z4356⟩,⟨⟨Z1025,Z6302,Z1025,Z1025⟩,Z2121,(R u127 Z3165 127),Z4724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1297,(R Z6916 u70 70),Z1297,Z1297⟩,(R u38 Z2368 38),Z3616⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5471 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,Z7229,Z1510,Z1510⟩,(R u116 (R u113 Z2622 113) 116),Z4164⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6062 u70 70),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1928 38),(R Z7695 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2989,(R Z4420 u90 90)⟩,⟨⟨(R u24 Z1078 24),(R Z6488 u118 118),(R u24 Z1078 24),(R u24 Z1078 24)⟩,Z2156,(R u63 Z3233 63),(R Z5113 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5346,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1364 u31 31),(R Z6992 u70 70),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u63 (R u15 Z2420 15) 63),Z3710⟩,⟨⟨Z618,(R Z5560 u90 90),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7264,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u116 (R Z2697 u100 100) 116),Z4240⟩,⟨⟨Z922,Z6118,Z922,Z922⟩,⟨(R u38 Z1950 38),(R Z7752 u118 118),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u127 Z3051 127),(R Z4564 u100 100)⟩,⟨⟨Z1107,Z6568,Z1107,Z1107⟩,(R u108 Z2178 108),(R u127 Z3261 127),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5232 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1189 24),Z6751,(R u24 Z1189 24),(R u24 Z1189 24)⟩,Z2319,Z3351⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),Z5395,(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),Z7111,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2528 113),Z3823⟩,⟨⟨Z707,Z5832,Z707,Z707⟩,⟨Z1765,(R Z7442 u118 118),Z1765,Z1765⟩,(R u127 Z2852 127),Z4304⟩,⟨⟨(R u24 Z981 24),Z6232,(R u24 Z981 24),(R u24 Z981 24)⟩,(R u38 Z2041 38),(R u116 (R u108 Z3117 108) 116),Z4676⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5308,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1283 u90 90),Z6859,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u38 Z2356 38),Z3519⟩,⟨⟨Z477,Z5414,Z477,Z477⟩,⟨Z1494,(R Z7186 u118 118),Z1494,Z1494⟩,(R u49 Z2548 49),Z3880⟩,⟨⟨(R u79 Z752 79),(R Z6032 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1873 38),(R Z7650 u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2947 113),(R Z4372 u90 90)⟩,⟨⟨Z1052,Z6404,Z1052,Z1052⟩,Z2134,Z3195,Z5058⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5330 u90 90) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1302,(R Z6936 u70 70),Z1302,Z1302⟩,Z2381,Z3633⟩,⟨⟨(R u79 Z550 79),Z5504,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1514 32),Z7238,(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u113 Z2633 113),Z4184⟩,⟨⟨Z864,(R Z6070 u70 70),Z864,Z864⟩,⟨(R u38 Z1932 38),Z7708,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3012,Z4448⟩,⟨⟨Z1083,(R Z6528 u118 118),Z1083,Z1083⟩,(R Z2162 u44 44),(R u63 (R Z3247 u31 31) 63),Z5137⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R (R Z6999 u70 70) u118 118),Z1381,Z1381⟩,(R u127 (R u79 Z2446 79) 127),Z3719⟩,⟨⟨(R u79 Z645 79),(R Z5573 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z7277,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,(R u49 Z2707 49),Z4254⟩,⟨⟨Z940,Z6130,Z940,Z940⟩,⟨Z2001,Z7765,Z2001,Z2001⟩,(R u127 Z3062 127),(R Z4580 u100 100)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6598,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,Z2187,(R u63 Z3267 63),(R Z5212 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z6763,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,Z2342,Z3418⟩,⟨⟨(R u1 Z426 1),Z5400,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,Z7133,Z1465,Z1465⟩,(R u113 Z2532 113),Z3848⟩,⟨⟨(R Z720 u80 80),Z5962,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1812 u100 100),Z7473,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u24 Z2875 24),(R Z4316 u90 90)⟩,⟨⟨(R u116 Z1000 116),Z6248,(R u116 Z1000 116),(R u116 Z1000 116)⟩,Z2064,(R u63 Z3140 63),Z4692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5315,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1289,(R Z6904 u70 70),Z1289,Z1289⟩,Z2360,Z3560⟩,⟨⟨(R u76 Z486 76),(R Z5418 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,(R Z7200 u118 118),Z1499,Z1499⟩,(R u116 (R u113 Z2569 113) 116),Z4126⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z6040 u70 70),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1912,(R Z7658 u118 118),Z1912,Z1912⟩,(R u113 Z2958 113),(R Z4392 u90 90)⟩,⟨⟨Z1064,Z6446,Z1064,Z1064⟩,Z2142,Z3201,(R Z5078 u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5335 u90 90),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1307,(R Z6973 u70 70),Z1307,Z1307⟩,Z2393,Z3658⟩,⟨⟨(R u79 Z557 79),(R Z5519 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1535,Z7249,Z1535,Z1535⟩,(R u116 Z2678 116),Z4196⟩,⟨⟨Z889,(R Z6086 u70 70),Z889,Z889⟩,⟨(R u38 Z1937 38),(R Z7728 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R Z3016 u90 90),Z4464⟩,⟨⟨(R u24 Z1088 24),Z6538,(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R u108 Z2166 108),(R u127 Z3252 127),Z5195⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z5360,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1392,(R Z7010 u70 70),Z1392,Z1392⟩,(R Z2476 u44 44),Z3738⟩,⟨⟨(R u79 Z656 79),(R Z5584 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7333,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2745 113),(R Z4259 u90 90)⟩,⟨⟨Z964,Z6170,Z964,Z964⟩,⟨Z2024,Z7797,Z2024,Z2024⟩,(R (R Z3092 u44 44) u52 52),Z4628⟩,⟨⟨(R u24 Z1133 24),(R Z6696 u118 118),(R u24 Z1133 24),(R u24 Z1133 24)⟩,(R u108 Z2218 108),(R u63 (R u32 Z3271 32) 63),Z5218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5223 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1177 u88 88),(R Z6719 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u108 Z2280 108),(R u127 Z3292 127)⟩,⟨⟨(R u79 Z343 79),(R Z5378 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1399 32),(R (R Z7032 u70 70) u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R Z2504 u80 80),Z3760⟩,⟨⟨Z669,Z5630,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7351 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2826 63),Z4268⟩,⟨⟨Z970,Z6192,Z970,Z970⟩,⟨Z2030,(R Z7806 u118 118),Z2030,Z2030⟩,(R (R Z3097 u44 44) u52 52),Z4648⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5289,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1256,Z6819,Z1256,Z1256⟩,Z2348,Z3489⟩,⟨⟨(R u65 Z447 65),Z5406,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z7162,Z1480,Z1480⟩,(R u113 Z2537 113),Z3863⟩,⟨⟨(R u15 Z735 15),Z5986,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1819,(R Z7628 u118 118),Z1819,Z1819⟩,Z2912,Z4344⟩,⟨⟨(R u116 Z1016 116),(R Z6286 u118 118),(R u116 Z1016 116),(R u116 Z1016 116)⟩,Z2083,(R u127 Z3162 127),Z4712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1294,(R Z6909 u70 70),Z1294,Z1294⟩,(R u38 Z2365 38),Z3596⟩,⟨⟨(R Z510 u90 90),(R Z5465 u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1504 32),Z7226,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2577 113),Z4144⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6054 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,Z7672,Z1923,Z1923⟩,Z2978,(R Z4412 u90 90)⟩,⟨⟨Z1075,Z6458,Z1075,Z1075⟩,Z2153,(R Z3227 u118 118),Z5087⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5342 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1345,(R Z6983 u70 70),Z1345,Z1345⟩,(R Z2400 u102 102),Z3683⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5546 u90 90) u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7258,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u116 Z2691 116),Z4228⟩,⟨⟨(R Z914 u90 90),(R Z6100 u70 70),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z1944 38),Z7744,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3037 63),Z4508⟩,⟨⟨Z1094,(R Z6562 u118 118),Z1094,Z1094⟩,(R u108 Z2175 108),(R u127 Z3257 127),Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5229 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z6732,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,(R u108 (R Z2289 u100 100) 108),Z3317⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z5390,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨Z1409,Z7071,Z1409,Z1409⟩,(R u113 Z2525 113),Z3764⟩,⟨⟨Z695,(R Z5765 u100 100),Z695,Z695⟩,⟨(R (R Z1760 u100 100) u102 102),Z7424,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2841 127),Z4298⟩,⟨⟨(R u24 Z975 24),Z6218,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2035,(R Z7838 u118 118),Z2035,Z2035⟩,(R u108 Z3113 108),Z4664⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5300,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1274,(R Z6827 u118 118),Z1274,Z1274⟩,Z2352,Z3498⟩,⟨⟨Z455,Z5410,Z455,Z455⟩,⟨Z1491,Z7177,Z1491,Z1491⟩,Z2541,Z3874⟩,⟨⟨(R u79 Z749 79),(R Z6022 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1843 u44 44) u52 52),Z7644,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u113 Z2940 113),Z4360⟩,⟨⟨Z1037,Z6304,Z1037,Z1037⟩,Z2130,(R u127 Z3166 127),Z4728⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1298,(R Z6921 u70 70),Z1298,Z1298⟩,Z2375,Z3618⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5484,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u32 Z1511 32),Z7231,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u116 (R u113 Z2623 113) 116),Z4168⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6064 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),Z7696,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z2990,(R Z4432 u100 100)⟩,⟨⟨(R u24 Z1079 24),Z6492,(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R Z2157 u44 44),(R u63 Z3237 63),(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5347,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1366 u31 31),(R Z6993 u70 70),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u63 (R u15 Z2421 15) 63),Z3713⟩,⟨⟨(R u15 Z621 15),(R Z5562 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7268,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u116 (R Z2698 u100 100) 116),Z4242⟩,⟨⟨Z934,Z6120,Z934,Z934⟩,⟨Z1977,Z7755,Z1977,Z1977⟩,(R u127 Z3056 127),(R Z4568 u100 100)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z6586,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,Z2180,(R u127 Z3263 127),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5233 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z6752,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,Z2326,Z3352⟩,⟨⟨Z406,Z5396,Z406,Z406⟩,⟨(R u76 Z1440 76),Z7129,(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u113 Z2529 113),Z3828⟩,⟨⟨Z716,Z5835,Z716,Z716⟩,⟨Z1770,Z7443,Z1770,Z1770⟩,Z2855,Z4306⟩,⟨⟨(R u24 Z982 24),Z6234,(R u24 Z982 24),(R u24 Z982 24)⟩,(R u38 Z2042 38),Z3124,Z4680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5309,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1285 u90 90),(R Z6884 u70 70),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u38 Z2357 38),Z3524⟩,⟨⟨Z478,Z5415,Z478,Z478⟩,⟨Z1495,Z7191,Z1495,Z1495⟩,(R u49 Z2549 49),Z3881⟩,⟨⟨(R u79 Z753 79),(R Z6034 u70 70),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1874 38),Z7651,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2953 113),(R Z4374 u90 90)⟩,⟨⟨Z1053,Z6410,Z1053,Z1053⟩,Z2135,Z3197,Z5070⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5332 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1303,(R (R Z6944 u70 70) u118 118),Z1303,Z1303⟩,Z2384,Z3652⟩,⟨⟨(R u79 Z551 79),(R Z5513 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1515 32),(R Z7246 u118 118),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u113 Z2634 113),Z4188⟩,⟨⟨Z885,(R Z6072 u70 70),Z885,Z885⟩,⟨(R u38 Z1933 38),(R Z7710 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3013 u90 90),Z4452⟩,⟨⟨Z1085,Z6532,Z1085,Z1085⟩,(R u108 Z2163 108),(R u127 Z3248 127),(R Z5153 u100 100)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5351,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1388,(R Z7000 u70 70),Z1388,Z1388⟩,(R u127 (R u79 Z2447 79) 127),Z3722⟩,⟨⟨(R u79 Z646 79),(R Z5575 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z7289,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,(R u113 Z2739 113),Z4256⟩,⟨⟨Z941,(R Z6164 u118 118),Z941,Z941⟩,⟨Z2002,(R Z7768 u118 118),Z2002,Z2002⟩,(R u127 Z3063 127),(R Z4584 u100 100)⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R Z6622 u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,(R Z2212 u44 44),(R u63 (R u32 Z3268 32) 63),Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5254,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z6767,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,Z2343,Z3452⟩,⟨⟨(R u65 Z434 65),Z5401,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1468 u31 31),Z7136,(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u113 Z2533 113),Z3854⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5966,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1813 u100 100),Z7567,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2880 u52 52),Z4320⟩,⟨⟨(R u116 Z1005 116),Z6250,(R u116 Z1005 116),(R u116 Z1005 116)⟩,(R u72 Z2065 72),(R u127 Z3151 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5317 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1290,(R Z6905 u70 70),Z1290,Z1290⟩,Z2361,Z3572⟩,⟨⟨(R u76 Z489 76),(R Z5424 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1500,Z7215,Z1500,Z1500⟩,(R u116 (R u113 Z2570 113) 116),Z4132⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6042 u70 70),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1918 u102 102),Z7659,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2961,(R Z4396 u90 90)⟩,⟨⟨Z1070,Z6448,Z1070,Z1070⟩,Z2143,Z3222,Z5081⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5336 u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1308,(R Z6974 u70 70),Z1308,Z1308⟩,(R Z2395 u102 102),Z3661⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5525 u90 90),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1536,Z7250,Z1536,Z1536⟩,(R u116 Z2680 116),(R Z4200 u90 90)⟩,⟨⟨Z902,(R Z6088 u70 70),Z902,Z902⟩,⟨(R u38 Z1940 38),Z7729,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R Z3017 u90 90),(R Z4476 u100 100)⟩,⟨⟨(R u24 Z1089 24),Z6540,(R u24 Z1089 24),(R u24 Z1089 24)⟩,Z2168,(R u127 Z3253 127),Z5196⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),Z5361,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1393,(R Z7012 u70 70),Z1393,Z1393⟩,(R Z2477 u44 44),Z3739⟩,⟨⟨(R u79 Z657 79),(R Z5586 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7334,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u38 Z2767 38),(R Z4260 u90 90)⟩,⟨⟨Z965,Z6184,Z965,Z965⟩,⟨Z2025,Z7799,Z2025,Z2025⟩,(R Z3093 u52 52),Z4632⟩,⟨⟨(R u24 Z1135 24),(R Z6710 u118 118),(R u24 Z1135 24),(R u24 Z1135 24)⟩,Z2241,(R u63 Z3272 63),Z5219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5225 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1179 u88 88),(R Z6720 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u108 (R u76 Z2281 76) 108),(R u127 Z3293 127)⟩,⟨⟨(R u79 Z346 79),(R Z5379 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1401 32),(R (R Z7036 u70 70) u118 118),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u49 Z2515 49),Z3761⟩,⟨⟨Z671,Z5636,Z671,Z671⟩,⟨(R u38 Z1723 38),Z7352,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u127 Z2834 127),Z4282⟩,⟨⟨(R u24 Z971 24),Z6194,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z2031 38),(R Z7813 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R u116 (R u108 Z3105 108) 116),Z4652⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1259,Z6820,Z1259,Z1259⟩,Z2349,Z3493⟩,⟨⟨(R u65 Z449 65),Z5407,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z7168 u118 118),Z1481,Z1481⟩,(R u113 Z2538 113),Z3864⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5990,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1822,(R Z7641 u118 118),Z1822,Z1822⟩,(R u49 Z2920 49),Z4348⟩,⟨⟨(R Z1017 u88 88),(R Z6288 u118 118),(R Z1017 u88 88),(R Z1017 u88 88)⟩,Z2084,(R u127 Z3163 127),Z4716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5323,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1295,(R Z6910 u70 70),Z1295,Z1295⟩,(R u38 Z2366 38),Z3613⟩,⟨⟨Z512,(R Z5469 u100 100),Z512,Z512⟩,⟨Z1506,Z7227,Z1506,Z1506⟩,(R u49 Z2610 49),(R Z4152 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6056 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1925 38),Z7689,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2981,(R Z4414 u90 90)⟩,⟨⟨Z1076,Z6464,Z1076,Z1076⟩,Z2154,(R Z3228 u118 118),Z5099⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z5344,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1355,(R Z6984 u70 70),Z1355,Z1355⟩,(R u63 (R u15 Z2411 15) 63),Z3684⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5547 u90 90) u100 100),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R Z1550 u96 96),Z7259,(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u116 (R Z2694 u100 100) 116),Z4232⟩,⟨⟨(R Z915 u90 90),Z6104,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1945 38),(R Z7746 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u127 Z3045 127),Z4512⟩,⟨⟨Z1095,(R Z6564 u118 118),Z1095,Z1095⟩,(R u108 Z2176 108),(R u127 Z3258 127),Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5230 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1186 24),Z6735,(R u24 Z1186 24),(R u24 Z1186 24)⟩,Z2295,Z3325⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),Z5393,(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨(R u32 Z1412 32),Z7098,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u113 Z2526 113),Z3773⟩,⟨⟨Z697,(R Z5783 u100 100),Z697,Z697⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7432 u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z2847 127),Z4300⟩,⟨⟨(R u24 Z976 24),(R Z6228 u118 118),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2036,Z7839,Z2036,Z2036⟩,(R u116 (R u108 Z3114 108) 116),Z4668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1277,Z6828,Z1277,Z1277⟩,(R u38 Z2353 38),Z3500⟩,⟨⟨Z459,Z5412,Z459,Z459⟩,⟨Z1492,Z7181,Z1492,Z1492⟩,(R u49 Z2546 49),Z3875⟩,⟨⟨(R u79 Z750 79),Z6026,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7645,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u113 Z2943 113),Z4364⟩,⟨⟨Z1046,Z6310,Z1046,Z1046⟩,Z2131,Z3177,Z4732⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5327 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1299,(R (R Z6930 u70 70) u118 118),Z1299,Z1299⟩,Z2377,Z3619⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5486,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u32 Z1512 32),(R Z7236 u118 118),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u116 (R u113 Z2624 113) 116),Z4172⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6066 u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),Z7699,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3002,Z4440⟩,⟨⟨(R u24 Z1080 24),Z6494,(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R Z2158 u44 44),(R u63 Z3238 63),Z5125⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5348,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1367 u31 31),(R Z6994 u70 70),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u127 (R u79 Z2437 79) 127),Z3716⟩,⟨⟨(R u15 Z622 15),(R Z5564 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7270 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u116 (R Z2699 u100 100) 116),Z4244⟩,⟨⟨Z935,Z6124,Z935,Z935⟩,⟨Z1998,Z7758,Z1998,Z1998⟩,(R u127 Z3057 127),(R Z4572 u100 100)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z6594 u118 118),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2181,(R u63 Z3265 63),Z5207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5237 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z6757,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,Z2327,Z3357⟩,⟨⟨(R u1 Z414 1),Z5398,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1442 u90 90) u96 96),Z7130,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u113 Z2530 113),Z3830⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z5869,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1771,(R Z7451 u118 118),Z1771,Z1771⟩,Z2859,Z4308⟩,⟨⟨Z984,Z6242,Z984,Z984⟩,(R u38 Z2044 38),(R u63 Z3127 63),Z4684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5313 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1286 u90 90),(R (R Z6899 u70 70) u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2358,Z3547⟩,⟨⟨(R Z483 u12 12),Z5416,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1496,Z7192,Z1496,Z1496⟩,(R u49 Z2550 49),Z3882⟩,⟨⟨(R u79 Z754 79),(R Z6036 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1875 38),Z7653,(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u113 Z2955 113),(R Z4376 u90 90)⟩,⟨⟨Z1058,Z6414,Z1058,Z1058⟩,Z2136,Z3198,Z5073⟩⟩,⟨⟨⟨Z139,(R Z5333 u90 90),Z139,Z139⟩,⟨Z1304,(R Z6971 u70 70),Z1304,Z1304⟩,Z2386,Z3654⟩,⟨⟨(R u79 Z555 79),(R Z5514 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1516 32),Z7247,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u113 Z2635 113),Z4190⟩,⟨⟨Z887,(R Z6078 u70 70),Z887,Z887⟩,⟨(R u38 Z1934 38),Z7711,(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R Z3014 u90 90),Z4456⟩,⟨⟨Z1086,Z6534,Z1086,Z1086⟩,(R u108 Z2164 108),(R u127 Z3249 127),Z5193⟩⟩,⟨⟨⟨Z300,(R Z5353 u100 100),Z300,Z300⟩,⟨Z1389,(R (R Z7007 u70 70) u118 118),Z1389,Z1389⟩,Z2454,Z3733⟩,⟨⟨(R u79 Z647 79),(R Z5579 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z7296,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u113 Z2743 113),(R Z4257 u90 90)⟩,⟨⟨Z948,Z6166,Z948,Z948⟩,⟨Z2004,Z7776,Z2004,Z2004⟩,Z3068,(R Z4588 u100 100)⟩,⟨⟨Z1129,(R Z6624 u118 118),Z1129,Z1129⟩,(R Z2214 u44 44),(R u63 Z3269 63),Z5215⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5270 u100 100),Z35,Z35⟩,⟨Z1235,Z6772,Z1235,Z1235⟩,Z2344,Z3458⟩,⟨⟨(R u65 Z437 65),Z5402,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u31 31),Z7138,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2534 113),Z3858⟩,⟨⟨(R u15 Z727 15),Z5978,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),Z7577,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2891 116),Z4324⟩,⟨⟨(R u116 Z1006 116),Z6254,(R u116 Z1006 116),(R u116 Z1006 116)⟩,(R u72 Z2066 72),(R u127 Z3152 127),Z4700⟩⟩,⟨⟨⟨(R Z87 u70 70),Z5319,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1291,(R Z6906 u70 70),Z1291,Z1291⟩,(R u38 Z2362 38),Z3575⟩,⟨⟨(R u76 Z496 76),(R Z5427 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u32 Z1501 32),Z7216,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u116 (R u113 Z2571 113) 116),(R Z4134 u90 90)⟩,⟨⟨(R u15 Z762 15),(R Z6044 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z7665 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2965,(R Z4400 u90 90)⟩,⟨⟨Z1071,Z6452,Z1071,Z1071⟩,Z2144,(R Z3224 u118 118),Z5084⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5337 u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1341,(R Z6975 u70 70),Z1341,Z1341⟩,(R Z2396 u102 102),Z3672⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5530 u90 90),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1546,Z7253,Z1546,Z1546⟩,(R u116 Z2684 116),Z4204⟩,⟨⟨Z903,(R (R Z6094 u70 70) u118 118),Z903,Z903⟩,⟨(R u38 Z1941 38),Z7734,(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3018,Z4484⟩,⟨⟨(R u24 Z1090 24),Z6542,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2169,(R u127 Z3254 127),(R Z5198 u100 100)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z5362,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1394,(R (R Z7014 u70 70) u118 118),Z1394,Z1394⟩,Z2478,Z3756⟩,⟨⟨(R u79 Z658 79),Z5596,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2806,Z4262⟩,⟨⟨Z966,Z6186,Z966,Z966⟩,⟨Z2027,(R Z7801 u118 118),Z2027,Z2027⟩,(R Z3094 u44 44),Z4636⟩,⟨⟨Z1168,(R Z6712 u118 118),Z1168,Z1168⟩,(R u108 (R u76 Z2272 76) 108),(R u63 (R u32 Z3273 32) 63),Z5220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17410 ok17410)
