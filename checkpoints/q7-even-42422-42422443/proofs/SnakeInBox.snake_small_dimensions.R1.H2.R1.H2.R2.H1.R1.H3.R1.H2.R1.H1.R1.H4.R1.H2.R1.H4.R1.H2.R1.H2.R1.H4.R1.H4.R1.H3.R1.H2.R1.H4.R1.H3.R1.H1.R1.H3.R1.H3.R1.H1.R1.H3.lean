import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s20227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991674574110772) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 131948912312360) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769417) (lf 127552476479496) (lf 66526963769417) (lf 66526963769417)) (lf 1056863)) (node (node (lf 9731956871) (lf 963882481382768716) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 9150503894947532996662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1044926379994693668) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 87970997764232) (lf 7527082309176361648144) (lf 87970997764232) (lf 87970997764232)) (node (lf 1630279) (lf 1135017065582428232) (lf 1630279) (lf 1630279)) (node (lf 1974507) (lf 8560118010396182773810) (lf 1974507) (lf 1974507)) (lf 3211625)) (node (node (lf 6510092321) (lf 7527172387765978988572) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 14966636582) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 878300893853155356))) (node (node (node (lf 1597579) (lf 1135007172595253302) (lf 1597579) (lf 1597579)) (node (lf 8929061901273685835922) (lf 819754092523339828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 91265370996748) (lf 121510733373595) (lf 121510733373595)) (lf 2023663)) (node (node (lf 5570256915) (lf 1117005970372755534) (lf 5570256915) (lf 5570256915)) (node (lf 136351858475188) (lf 8855355991966666555450) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852564517) (lf 1098979471933243428) (lf 7852564517) (lf 7852564517)) (lf 3227955)) (node (node (lf 14698111123) (lf 900799096754339856) (lf 14698111123) (lf 14698111123)) (node (lf 8486430125394151096454) (lf 9150666036628746534988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1098979471933276216) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 9150512887853136592924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6510206993) (lf 778300) (lf 6510206993) (lf 6510206993)) (lf 66528306077753) (lf 1080953531236483100))) (node (node (node (lf 11208302727) (lf 109964249595968) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 900818887963639860) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057741) (lf 747678904554389524) (lf 68725987057741) (lf 68725987057741)) (lf 8657838145)) (node (node (lf 10182836931262867980292) (lf 1135026965952036954) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 927853678659469376) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 945866977925742628) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 87971467575444) (lf 9298140877041540218896) (lf 87971467575444) (lf 87971467575444)) (node (lf 127556839325832) (lf 1135024762163822678) (lf 127556839325832) (lf 127556839325832)) (node (lf 2105585) (lf 945866977925742652) (lf 2105585) (lf 2105585)) (lf 878287698908119056)) (node (node (lf 22542605918217) (lf 1080962874132037672) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309215443) (lf 1826904) (lf 16309215443) (lf 16309215443)) (lf 1153058410315186360) (lf 10939531304))) (node (node (node (lf 900799099506311300) (lf 918844286085726280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134152768102548) (lf 1080962874132398132) (lf 134152768102548) (lf 134152768102548)) (node (lf 778327) (lf 9002839851673342902292) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 1237139) (lf 8043483056850111528976) (lf 1237139) (lf 1237139)) (node (lf 1564855) (lf 918844281589432392) (lf 1564855) (lf 1564855)) (node (lf 136904835899593) (lf 990883183661121574) (lf 136904835899593) (lf 136904835899593)) (lf 3293529)) (node (node (lf 1826977) (lf 9150395794262824747036) (lf 1826977) (lf 1826977)) (node (lf 8634004080183119200394) (lf 1564684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867061) (lf 127556905664586) (lf 68727597867061) (lf 68727597867061)) (lf 927848735286345744)) (node (node (lf 10994736881380117200906) (lf 927851479636181032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426915254355) (lf 990866690986508296) (lf 65426915254355) (lf 65426915254355)) (lf 9298289549712696230074) (lf 107214061436974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769597188259894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031301390908245950482) (lf 7379508373079091216430) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 9932275724) (lf 51133398278219) (lf 51133398278219)) (lf 1007679)) (node (node (lf 13892706443) (lf 112161125564492) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 1135007169977778230) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 828760191729549348) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 101165808386184) (lf 9150395787665754980368) (lf 101165808386184) (lf 101165808386184)) (node (lf 98531217785703672605851654) (lf 8043708269816829296716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974501) (lf 990889780730888242) (lf 1974501) (lf 1974501)) (lf 3408241)) (node (node (lf 1335331) (lf 900805693824106524) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 1564714) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130803) (lf 878304192388087836))) (node (node (node (lf 872488965) (lf 900827140340645946) (lf 872488965) (lf 872488965)) (node (lf 64325255864371) (lf 7379535397975390371892) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 97860561813516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958079)) (node (node (lf 12013707411) (lf 117658683703382) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232299) (lf 927843784262795322) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986815079) (lf 115454224334884) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 7600977371862391160848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5973286983) (lf 9298122896727891165262) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 134152767569976) (lf 16040943823) (lf 16040943823)) (lf 3416479)) (node (node (lf 25841275035655) (lf 8855419025868775440412) (lf 25841275035655) (lf 25841275035655)) (node (lf 5167980561) (lf 127556167467068) (lf 5167980561) (lf 5167980561)) (lf 113643749955258445950812216) (lf 1135014318951071772))) (node (node (node (lf 11208417415) (lf 113262784528448) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 918833286473154612) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853197) (lf 81369766330388) (lf 14832853197) (lf 14832853197)) (lf 141304157634800)) (node (node (lf 1220755) (lf 136352529055840) (lf 1220755) (lf 1220755)) (node (lf 68723839311925) (lf 1135019264605519936) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129454227497) (lf 11140415526) (lf 62129454227497) (lf 62129454227497)) (lf 3293511)) (node (node (lf 120956816408724) (lf 9150666003643397701648) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979607051) (lf 9298239996915272777818) (lf 58829979607051) (lf 58829979607051)) (node (lf 7718199347) (lf 134148203937852) (lf 7718199347) (lf 7718199347)) (lf 810737552788455440)) (node (node (lf 57727112241161) (lf 918834384642424872) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482323) (lf 15571083368) (lf 16443482323) (lf 16443482323)) (lf 8389615723) (lf 138549404860456))) (node (node (node (lf 5033271307) (lf 963880284506996808) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508519) (lf 9298276004821570879540) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827023) (lf 108861583835156) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 12282159251) (lf 819734300642836496) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 7896134315027861192776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080992019110461640) (lf 11140792358) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539291)) (node (node (lf 1826971) (lf 7379535384781250838556) (lf 1826971) (lf 1826971)) (node (lf 6241755211) (lf 12819005460) (lf 6241755211) (lf 6241755211)) (node (lf 13724936103172250566708) (lf 15570108504) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 981891930814890000)) (node (node (lf 61026049810447) (lf 1117002666804314152) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254295) (lf 8117315064743311228936) (lf 65426915254295) (lf 65426915254295)) (lf 14020102025499227619420) (lf 1135002774548742190)))) (node (node (node (node (lf 1335429) (lf 918834390481076278) (lf 1335429) (lf 1335429)) (node (lf 102816485367955) (lf 1135002771931004974) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961290) (lf 127550328438796) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105591)) (node (node (lf 1187857) (lf 1117004870861127756) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 981886979388473402) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 909824986230177828) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 3959660571) (lf 9297996761853464100880) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 963882476886474828) (lf 113812943986823) (lf 113812943986823)) (node (lf 2072805) (lf 127555295051826) (lf 2072805) (lf 2072805)) (lf 3178869)) (node (node (lf 417827) (lf 8043699236229295472668) (lf 417827) (lf 417827)) (node (lf 5302231113) (lf 1099000916571226162) (lf 5302231113) (lf 5302231113)) (lf 16577880279) (lf 918823944650850332))) (node (node (node (lf 2483200005) (lf 981886984287633466) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 918833285130879028) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 127550328635404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067577)) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1135009369001033786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 134148203708452) (lf 16040927463) (lf 16040927463)) (lf 3440955)) (node (node (lf 33537050976269) (lf 9150503874056812068880) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259986953) (lf 1117005965339394126) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 13556596796) (lf 16040714415) (lf 16040714415)) (lf 3359103)) (node (node (lf 100617059360903) (lf 1116978477548699676) (lf 100617059360903) (lf 100617059360903)) (node (lf 7584096329) (lf 14966898758) (lf 7584096329) (lf 7584096329)) (lf 141303956283625) (lf 10939269160))) (node (node (node (lf 9740061023700435124228) (lf 10939531328) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716973740181) (lf 7896134304032744914996) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103053766813) (lf 747678907909849108) (lf 139103053766813) (lf 139103053766813)) (lf 3293443)) (node (node (lf 1286293) (lf 1135039058432458864) (lf 1286293) (lf 1286293)) (node (lf 11658900736126696767540) (lf 1117005965339246656) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 66527500509225) (lf 828753594928267302) (lf 66527500509225) (lf 66527500509225)) (lf 3260747)) (node (node (lf 221199) (lf 900805692213231644) (lf 221199) (lf 221199)) (node (lf 120410416455883) (lf 1135043453861691488) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 111063962566726) (lf 16443662515) (lf 16443662515)) (lf 837759150552727568)) (node (node (lf 57728185999369) (lf 1080966172666970152) (lf 57728185999369) (lf 57728185999369)) (node (lf 16376365266) (lf 108858027212870) (lf 16376365266) (lf 16376365266)) (lf 16980599027) (lf 107214061174830))) (node (node (node (lf 42333143965709) (lf 1080973872671359048) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 100062001102902) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288929) (lf 134150351650836) (lf 6510288929) (lf 6510288929)) (lf 3440925)) (node (node (lf 10134659209) (lf 918813493921382416) (lf 10134659209) (lf 10134659209)) (node (lf 11806492703664705568800) (lf 8043744296414825070664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266859) (lf 8560280133385698639910) (lf 8255266859) (lf 8255266859)) (lf 3490145)) (node (node (lf 1564815) (lf 9150422815860589019164) (lf 1564815) (lf 1564815)) (node (lf 14832738507) (lf 778276) (lf 14832738507) (lf 14832738507)) (lf 16980582645) (lf 1080971122617221136)) (node (node (lf 16040452263) (lf 1080976068271767592) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 8560117987306438590472) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 14020102025498824769596) (lf 900827139937992756)))) (node (node (node (node (lf 1335431) (lf 100066497658934) (lf 1335431) (lf 1335431)) (node (lf 6863008549520194945170) (lf 900815589428756526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 828753594659684364) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 87970662170760) (lf 113260637192270) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416639157) (lf 1135009369000771642) (lf 12416639157) (lf 12416639157)) (node (lf 1597603) (lf 101159096746020) (lf 1597603) (lf 1597603)) (lf 3326251)) (node (node (lf 10537361547) (lf 1080943082922835984) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 9298140910026889052236) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 12348522552) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 55528088969221) (lf 9298077833243826683932) (lf 55528088969221) (lf 55528088969221)) (node (lf 6510207049) (lf 14966784056) (lf 6510207049) (lf 6510207049)) (lf 16577650871) (lf 981874339434151964))) (node (node (node (lf 4764803079) (lf 1116999922454822970) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286613) (lf 7527172400960118521908) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 14093533196) (lf 53332555816989) (lf 53332555816989)) (lf 8658034785)) (node (node (lf 1220629) (lf 119859854442586) (lf 1220629) (lf 1220629)) (node (lf 137451705688218) (lf 109957605818432) (lf 137451705688218) (lf 137451705688218)) (node (lf 16040911047) (lf 720932) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 85837127537679366701088780) (lf 9150512881256066826256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 9298276019115222040654) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194345) (lf 15570108476) (lf 16175194345) (lf 16175194345)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 819754091852234792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 14966997074) (lf 1728595) (lf 1728595)) (lf 1153058410315284712) (lf 113262784528424))) (node (node (node (lf 13490004103) (lf 136350381572160) (lf 13490004103) (lf 13490004103)) (node (lf 101167217918100) (lf 963869282746941492) (lf 101167217918100) (lf 101167217918100)) (node (lf 1135028616763637916) (lf 7748434233061047418900) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3293449)) (node (node (lf 12147990677) (lf 6862891436130552741904) (lf 12147990677) (lf 12147990677)) (node (lf 516155) (lf 138546787385408) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 11140562982) (lf 136905372803303) (lf 136905372803303)) (lf 3277139)) (node (node (lf 1319067) (lf 810733699129049116) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 1004393985495842824) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 134153707094086) (lf 16846315699) (lf 16846315699)) (lf 900827137522073616)) (node (node (lf 58827831894059) (lf 6442975272) (lf 58827831894059) (lf 58827831894059)) (node (lf 134155184259220) (lf 1044909887320064008) (lf 134155184259220) (lf 134155184259220)) (lf 16846315739) (lf 918841538044854318))) (node (node (node (lf 1171471) (lf 1135017068199903304) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 900819987475267638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942187) (lf 91263491948580) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 12416458901) (lf 1116971880478474256) (lf 12416458901) (lf 12416458901)) (node (lf 680003) (lf 9150566955237920948296) (lf 680003) (lf 680003)) (node (lf 1925323) (lf 127550328635434) (lf 1925323) (lf 1925323)) (lf 3228003)) (node (node (lf 4362346525) (lf 85768349941788) (lf 4362346525) (lf 4362346525)) (node (lf 5302214671) (lf 134155384815652) (lf 5302214671) (lf 5302214671)) (lf 16980549861) (lf 89620666974236)) (node (node (lf 16174669969) (lf 1080977167783411752) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 1044909887320457224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719069) (lf 963877534721294388))))) (node (node (node (node (node (lf 155653) (lf 1116999922052169780) (lf 155653) (lf 155653)) (node (lf 30240126951443) (lf 136347495694376) (lf 30240126951443) (lf 30240126951443)) (node (lf 12691900407449987498056) (lf 134149546344456) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1007735)) (node (node (lf 11745239183) (lf 963882483530252364) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 927841585239539766) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1098969576328445988) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 101165808402580) (lf 7600869285471334072336) (lf 101165808402580) (lf 101165808402580)) (node (lf 47834058006599) (lf 9150666034429723279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980467917) (lf 9002839868166017318962) (lf 16980467917) (lf 16980467917)) (lf 3260777)) (node (node (lf 1319069) (lf 7600959364060951412764) (lf 1319069) (lf 1319069)) (node (lf 113813078204559) (lf 1004411579695415334) (lf 113813078204559) (lf 113813078204559)) (lf 8121147479) (lf 819744752848519196))) (node (node (node (lf 1335443) (lf 1135014320695902262) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 7379517383576880857140) (lf 1482805) (lf 1482805)) (node (lf 138003542139035) (lf 990883183660941324) (lf 138003542139035) (lf 138003542139035)) (lf 2023647)) (node (node (lf 5570453523) (lf 1135020366734786638) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9150503897146556252218) (lf 1531963) (lf 1531963)) (node (lf 1908965) (lf 491556) (lf 1908965) (lf 1908965)) (lf 3277107)) (node (node (lf 12550627467) (lf 8855337954478412857360) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 8043744299713359953998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 12348751928) (lf 16175194347) (lf 16175194347)) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 963856088607408156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 1826876) (lf 7583948817) (lf 7583948817)) (lf 66528305946681) (lf 1080971123422527516))) (node (node (node (lf 13355786375) (lf 112161125400640) (lf 13355786375) (lf 13355786375)) (node (lf 33538661720085) (lf 8855337974269622157364) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555702301) (lf 828743699055018004) (lf 53332555702301) (lf 53332555702301)) (lf 17249050873)) (node (node (lf 1243022086335799300) (lf 131952334995552) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 68723570860085) (lf 112156629106752) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 1044956066809085988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881)) (node (node (lf 990879889489084564) (lf 1080943082923098128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15570903176) (lf 1080983764853325914) (lf 15570903176) (lf 15570903176)) (node (lf 1990771) (lf 990902974870536252) (lf 1990771) (lf 1990771)) (lf 89619861667856)) (node (node (lf 57727112241189) (lf 837769590141796392) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 14967079004) (lf 16309248211) (lf 16309248211)) (lf 1153058410180968632) (lf 13087014952))) (node (node (node (lf 1138699) (lf 918844288233209928) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 1116991671688233012) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 9932603412) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 1237127) (lf 702640713149677584) (lf 1237127) (lf 1237127)) (node (lf 1564847) (lf 8855355999663247949896) (lf 1564847) (lf 1564847)) (node (lf 136905372803273) (lf 1044926379994873894) (lf 136905372803273) (lf 136905372803273)) (lf 3359067)) (node (node (lf 1269911) (lf 9297969746852769595420) (lf 1269911) (lf 1269911)) (node (lf 8634058123378647646346) (lf 778252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727329300533) (lf 14093582418) (lf 68727329300533) (lf 68727329300533)) (lf 963859940119330832)) (node (node (lf 1433647) (lf 963880277192015912) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 1044909887320260616) (lf 48934106587159) (lf 48934106587159)) (lf 2072701) (lf 1080959579020197934)))) (node (node (node (node (lf 1106053) (lf 100066497396790) (lf 1106053) (lf 1106053)) (node (lf 92487031319405306755432466) (lf 837765192497971246) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978123) (lf 91262015537164) (lf 67626206978123) (lf 67626206978123)) (lf 909407)) (node (node (lf 11745222791) (lf 112163273048140) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 900822184887844922) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 97860561813540) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 1269787) (lf 9297969740255699828752) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 927853679867445324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517069) (lf 1044932977064640562) (lf 16980517069) (lf 16980517069)) (lf 3457393)) (node (node (lf 303139) (lf 8855337961075482624028) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 1826858) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130791) (lf 89620667170844))) (node (node (node (lf 2483101701) (lf 918836589504331834) (lf 2483101701) (lf 2483101701)) (node (lf 33538661834789) (lf 9150422829054728552500) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 12348489740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1827007)) (node (node (lf 14161191059) (lf 117660831187030) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 963872581281824826) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 5906071588) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 1286173) (lf 7896125277042280857616) (lf 1286173) (lf 1286173)) (node (lf 7047028807) (lf 981897974907617358) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 8560280143281303289912) (lf 16040943791) (lf 16040943791)) (lf 3473789)) (node (node (lf 56628003282983) (lf 9150566931048665137180) (lf 56628003282983) (lf 56628003282983)) (node (lf 7584096333) (lf 134155384815676) (lf 7584096333) (lf 7584096333)) (lf 136905775554793) (lf 107214597963816))) (node (node (node (lf 13355901063) (lf 117660831105088) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 8855355988668131672116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353243) (lf 1098959680723779604) (lf 16980353243) (lf 16980353243)) (lf 3162371)) (node (node (lf 10537312403) (lf 138549404860512) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 963883575726948416) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642313) (lf 909818389160345638) (lf 66528037642313) (lf 66528037642313)) (lf 3342663)) (node (node (lf 120957017759892) (lf 9298239956233342550032) (lf 120957017759892) (lf 120957017759892)) (node (lf 99740291179273090748661770) (lf 9298276025712291807322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 1044956066809086012) (lf 16577896691) (lf 16577896691)) (lf 878300893047848976)) (node (node (lf 31338833158153) (lf 1116992771199516712) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832787605) (lf 16376127604) (lf 14832787605) (lf 14832787605)) (lf 8389615707) (lf 138551552344104))) (node (node (node (lf 5033517067) (lf 981894683016511560) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 900819985864589366) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321753) (lf 115458653700116) (lf 6510321753) (lf 6510321753)) (lf 3326229)) (node (node (lf 14429642899) (lf 837748699420753936) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 927851480844189768) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425608) (lf 120957419880486) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3318163)) (node (node (lf 1237135) (lf 7527109337371195686940) (lf 1237135) (lf 1237135)) (node (lf 5167996941) (lf 14966489108) (lf 5167996941) (lf 5167996941)) (node (lf 16712114419) (lf 16375513176) (lf 16712114419) (lf 16712114419)) (lf 89619862126608)) (node (node (lf 11142328850567594852366) (lf 1135017065582231592) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 8560036922513145774088) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025499227619388) (lf 837768497676632116)))) (node (node (node (node (lf 1597573) (lf 918841538581725238) (lf 1597573) (lf 1597573)) (node (lf 133603213615283) (lf 7527172397661583638574) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 134148203511820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105583)) (node (node (lf 1140957193) (lf 1135019267223158860) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023605) (lf 102261024358458) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 945853783786012708) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 6107144219) (lf 918813493921579024) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 9298122895628379537484) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876173) (lf 134152364916786) (lf 1876173) (lf 1876173)) (lf 3195253)) (node (node (lf 1368227) (lf 918820092333621276) (lf 1368227) (lf 1368227)) (node (lf 6510207053) (lf 105015708975160) (lf 6510207053) (lf 6510207053)) (lf 16577880247) (lf 918841536836894748))) (node (node (node (lf 10000343173) (lf 102265520914490) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 98962489475124) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 134148203708428) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 14161240211) (lf 1135024764781297750) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 9298239979323086733370) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577798375) (lf 13288128548) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 51129237020685) (lf 7896134284241535614992) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047159881) (lf 1135020364117311566) (lf 7047159881) (lf 7047159881)) (node (lf 8855513644349823500462) (lf 14093533244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3383707)) (node (node (lf 127005875364007) (lf 1134992876326617116) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510157841) (lf 14966931530) (lf 6510157841) (lf 6510157841)) (lf 141303956283577) (lf 13086752808))) (node (node (node (lf 9740205152082650513412) (lf 13087014976) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 927840485727911988) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980353229) (lf 8117315071340380995604) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 12147925125) (lf 1135039060579942512) (lf 12147925125) (lf 12147925125)) (node (lf 11658900734477227950108) (lf 117654187327552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108807751488355205487820872) (lf 101166210285606) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293515)) (node (node (lf 778267) (lf 918820090991149084) (lf 778267) (lf 778267)) (node (lf 129206509478091) (lf 1826879) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880275) (lf 115462009143366) (lf 16577880275) (lf 16577880275)) (lf 89619861864464)) (node (node (lf 10920940896786378440712) (lf 1135009369000722472) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14765670548) (lf 74769206706184) (lf 14765670548) (lf 14765670548)) (lf 16980599019) (lf 900815593925050414))) (node (node (node (lf 9887580933094851559428) (lf 1080973874818842696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 1116992771199598646) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 91262283989028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3490077)) (node (node (lf 12416376981) (lf 927820693310341136) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 963880277863219272) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 97860561813546) (lf 7181262891) (lf 7181262891)) (lf 3514795)) (node (node (lf 1826959) (lf 9297996768450533867548) (lf 1826959) (lf 1826959)) (node (lf 14765629642) (lf 1826852) (lf 14765629642) (lf 14765629642)) (lf 139104933028021) (lf 1116999919636250640)) (node (node (lf 1071961176664227982) (lf 1117004865827602472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 9127297032) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980599029) (lf 918833290969448500)))) (node (node (node (node (lf 1597575) (lf 107214598307894) (lf 1597575) (lf 1597575)) (node (lf 8929061901273753084066) (lf 918829987938271278) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139091) (lf 91263491948556) (lf 138003542139091) (lf 138003542139091)) (lf 2056431)) (node (node (lf 1204243) (lf 113262784675918) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 900822186498523194) (lf 136901614297269) (lf 136901614297269)) (node (lf 8929278100447367282850) (lf 12348489764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 12550643867) (lf 1134986279256588304) (lf 12550643867) (lf 12550643867)) (node (lf 127007486173319) (lf 1080976068271931468) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 101160975827000) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 10773132748219717271556) (lf 7896134290838605381660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7583948873) (lf 1044940129259290680) (lf 7583948873) (lf 7583948873)) (lf 2039929) (lf 981891931620196380))) (node (node (node (lf 4765048839) (lf 1135009371618508858) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 7600959377255090946100) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605901) (lf 720908) (lf 68725718605901) (lf 68725718605901)) (lf 8658034753)) (node (node (lf 29139004465157) (lf 1080983770423492698) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738222026805) (lf 1080973869248479296) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911015) (lf 14764703780) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 9298086833846011674640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128106595147913) (lf 981902372954128470) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974511) (lf 909835981346619452) (lf 1974511) (lf 1974511)) (lf 102265520676922)) (node (node (lf 1035927981061849222) (lf 837768490630152232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 720959) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 9445854497302812360888) (lf 117660831105064))) (node (node (node (lf 9731907717) (lf 136352529055808) (lf 9731907717) (lf 9731907717)) (node (lf 134152768102578) (lf 9150548929844295155764) (lf 134152768102578) (lf 134152768102578)) (node (lf 1826911) (lf 801722103438393364) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 12147925125) (lf 702640711002193936) (lf 12147925125) (lf 12147925125)) (node (lf 516151) (lf 1135039055815114816) (lf 516151) (lf 516151)) (node (lf 132506789404873) (lf 909818389160493094) (lf 132506789404873) (lf 132506789404873)) (lf 3342675)) (node (node (lf 1319063) (lf 7379508363183486566428) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 12818907144) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 115462277578826) (lf 16309182643) (lf 16309182643)) (lf 918823943845543952)) (node (node (lf 10994520702000933650442) (lf 136347495432232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16376365204) (lf 747672307484622856) (lf 16376365204) (lf 16376365204)) (lf 16846315707) (lf 927837191689322542))) (node (node (node (lf 3154255887) (lf 1135017070347386952) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 8855337975369133785142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 11140382756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 12416360585) (lf 783705504295010320) (lf 12416360585) (lf 12416360585)) (node (lf 1630403) (lf 9298140907827865796680) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 720938) (lf 16040943819) (lf 16040943819)) (lf 3309923)) (node (node (lf 6509830173) (lf 1080949679992602652) (lf 6509830173) (lf 6509830173)) (node (lf 7449731143) (lf 122606687060006) (lf 7449731143) (lf 7449731143)) (lf 16980549813) (lf 107212853018652)) (node (node (lf 1974417) (lf 117654187327528) (lf 1974417) (lf 1974417)) (node (lf 53332287348809) (lf 1098953083654209544) (lf 53332287348809) (lf 53332287348809)) (lf 17249050845) (lf 98966986031156))))) (node (node (node (node (node (lf 286725) (lf 1135006073083625524) (lf 286725) (lf 286725)) (node (lf 92484965266054652776169490) (lf 6862999539014284247086) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1549304248956297288) (lf 8560280116893024223240) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 1007727)) (node (node (lf 13892722831) (lf 981896879892283468) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 981884780768084022) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 4026875940) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 101165137297544) (lf 810727104206766096) (lf 101165137297544) (lf 101165137297544)) (node (lf 56630687899719) (lf 9298239987019668127816) (lf 56630687899719) (lf 56630687899719)) (node (lf 2072811) (lf 11945869362) (lf 2072811) (lf 2072811)) (lf 3285391)) (node (node (lf 10805813393) (lf 7896107269240841109532) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 1099000915765919782) (lf 131405532717199) (lf 131405532717199)) (lf 8121147447) (lf 878301993364799516))) (node (node (node (lf 1597587) (lf 102265520652346) (lf 1597587) (lf 1597587)) (node (lf 33538930286643) (lf 7896026217641687826484) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855819) (lf 1044926379994693644) (lf 138003407855819) (lf 138003407855819)) (lf 2023615)) (node (node (lf 10134659219) (lf 1135020368882270286) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 9298077849736501100602) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 108856349261860) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 14698111115) (lf 9150485859658302554128) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 963883576398102606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 120958627840056) (lf 16175194343) (lf 16175194343)) (lf 3375485)) (node (node (lf 1368103) (lf 9298122869240100470812) (lf 1368103) (lf 1368103)) (node (lf 6510190665) (lf 122609640030268) (lf 6510190665) (lf 6510190665)) (lf 66527500640313) (lf 1116999920441557020))) (node (node (node (lf 11208351879) (lf 112163272884288) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 9150485879449511854132) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 81367887282196) (lf 68725987057693) (lf 68725987057693)) (lf 17249050865)) (node (node (lf 10537312403) (lf 131954482479200) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 1080976068271767616) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 1098999263142838308) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 990879889489084564) (lf 1116971880478933008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1117012562409160794) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 1044950569250865212) (lf 7852679251) (lf 7852679251)) (lf 783715955024183312)) (node (node (lf 31338833174537) (lf 100059853537320) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 15570821224) (lf 14698569875) (lf 14698569875)) (lf 2056315) (lf 131952334995496))) (node (node (node (lf 1812045835) (lf 927851487487967304) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 1135006070466150452) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 81369766526996) (lf 1827035) (lf 1827035)) (lf 3178773)) (node (node (lf 1499287) (lf 8855139796094808195088) (lf 1499287) (lf 1499287)) (node (lf 35738222010401) (lf 9150503904843137646664) (lf 35738222010401) (lf 35738222010401)) (node (lf 9150666052579048063176) (lf 1098969576328626214) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391835)) (node (node (lf 1269903) (lf 819740900531290140) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 1826828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 134154512400466) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 963877532305375248)) (node (node (lf 25841409253391) (lf 109957605818408) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254343) (lf 6789149491433807593480) (lf 65426915254343) (lf 65426915254343)) (lf 68727732084797) (lf 1080971124630487086)))) (node (node (node (node (lf 1138821) (lf 107214598045750) (lf 1138821) (lf 1138821)) (node (lf 102816619602099) (lf 900815587818078254) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398212635) (lf 4026826764) (lf 51133398212635) (lf 51133398212635)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 1080976071694614604) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 918836583665762362) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 11945787428) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 1946378259) (lf 837748699823554576) (lf 1946378259) (lf 1946378259)) (node (lf 118211393167559) (lf 8855365009061525962828) (lf 118211393167559) (lf 118211393167559)) (node (lf 2072817) (lf 1098976173398392882) (lf 2072817) (lf 2072817)) (lf 3482023)) (node (node (lf 319523) (lf 9298059818845317169180) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 12819251250) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130775) (lf 107212853215260))) (node (node (node (lf 1409392645) (lf 918841538850160698) (lf 1409392645) (lf 1409392645)) (node (lf 33538661834773) (lf 9297996781644673400884) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675162) (lf 491532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445859000902036996286)) (node (node (lf 12013723795) (lf 1080981571400237142) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 981886979791339578) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 120952453562404) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 33537051025421) (lf 918813495263854608) (lf 33537051025421) (lf 33537051025421)) (node (lf 4899528713) (lf 9150566958536455831630) (lf 4899528713) (lf 4899528713)) (node (lf 16040911055) (lf 9003002001051137835064) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 30239724199943) (lf 9298140883638609985564) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510190609) (lf 13289119814) (lf 6510190609) (lf 6510190609)) (lf 136905775554745) (lf 102265520603176))) (node (node (node (lf 13356032135) (lf 119857706909760) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 9150503893848021368884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853149) (lf 747678906030800916) (lf 14832853149) (lf 14832853149)) (lf 3219847)) (node (node (lf 12147925139) (lf 138551552344160) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 113256140750912) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 801731997163995174) (lf 66528037642281) (lf 66528037642281)) (lf 3162443)) (node (node (lf 270351) (lf 837755296490520604) (lf 270351) (lf 270351)) (node (lf 99740291233316286277107722) (lf 1117024657037197408) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 1098999263142838332) (lf 16846332147) (lf 16846332147)) (lf 819744752043212816)) (node (node (lf 57728185999397) (lf 102258876825640) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443400341) (lf 16375513183) (lf 16443400341) (lf 16443400341)) (lf 8389615675) (lf 837765199141748782))) (node (node (node (lf 13624369291) (lf 109962102308936) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 918834384642506806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 70925010313305) (lf 9932832788) (lf 70925010313305) (lf 70925010313305)) (lf 3375389)) (node (node (lf 14429642887) (lf 79169132494864) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 8855365006862502707272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465800) (lf 127554489745446) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375457)) (node (node (lf 1564823) (lf 837755299040804892) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 12818284580) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980549875) (lf 127558113624156) (lf 16980549875) (lf 16980549875)) (lf 107212048171024)) (node (node (lf 11142328850567594819598) (lf 927853678659469352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 828737102253850632) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672658288700) (lf 878304193998700596)))) (node (node (node (node (lf 1138823) (lf 963877534855512118) (lf 1138823) (lf 1138823)) (node (lf 102816619585683) (lf 7600959373956556062766) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 91262283989004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105567)) (node (node (lf 9731956873) (lf 1135019269370642508) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119913) (lf 1080966172667019322) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 97862440861732) (lf 1990851) (lf 1990851)) (lf 3260715)) (node (node (lf 6107389979) (lf 927820693310537744) (lf 6107389979) (lf 6107389979)) (node (lf 118210990497927) (lf 981896875395989580) (lf 118210990497927) (lf 118210990497927)) (node (lf 2072781) (lf 9002902918560800620594) (lf 2072781) (lf 2072781)) (lf 3277173)) (node (node (lf 1466531) (lf 8855355975473992138780) (lf 1466531) (lf 1466531)) (node (lf 7583948877) (lf 122607895019576) (lf 7583948877) (lf 7583948877)) (lf 16577781975) (lf 963859940924637212))) (node (node (node (lf 1105927) (lf 107214866743354) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 1116991671687970868) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817037) (lf 13288128524) (lf 53332555817037) (lf 53332555817037)) (lf 8658067553)) (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 137451705688242) (lf 9298276008120105762874) (lf 137451705688242) (lf 137451705688242)) (node (lf 15638257863) (lf 13556596772) (lf 15638257863) (lf 15638257863)) (lf 3277117)) (node (node (lf 51131384569877) (lf 927820694518611984) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286921) (lf 9150666037728258162766) (lf 5973286921) (lf 5973286921)) (node (lf 1974385) (lf 720956) (lf 1974385) (lf 1974385)) (lf 3408255)) (node (node (lf 819750800901554310) (lf 9298239962830412316700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583899665) (lf 14093533247) (lf 7583899665) (lf 7583899665)) (lf 136905641238713) (lf 109964249595944))) (node (node (node (lf 9731907719) (lf 131952334995520) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573461) (lf 8855364995867386429492) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832738461) (lf 97866467393556) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 1220741) (lf 1135043458626453624) (lf 1220741) (lf 1220741)) (node (lf 1564735) (lf 119853210615872) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 8117396146029278461990) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342667)) (node (node (lf 516111) (lf 1134992876326158364) (lf 516111) (lf 516111)) (node (lf 113813212455051) (lf 1564767) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880243) (lf 13288276038) (lf 16577880243) (lf 16577880243)) (lf 107212047908880)) (node (node (lf 10920940896786378424328) (lf 109955995140136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 134155184259220) (lf 747672307484426248) (lf 134155184259220) (lf 134155184259220)) (lf 16980599003) (lf 900827139535339566))) (node (node (node (lf 9887797105876965343236) (lf 1117002669690388552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 801731996492808228) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 12416376969) (lf 79171279978512) (lf 12416376969) (lf 12416376969)) (node (lf 581699) (lf 9150548940839411433544) (lf 581699) (lf 581699)) (node (lf 1958123) (lf 491562) (lf 1958123) (lf 1958123)) (lf 3162467)) (node (node (lf 8191210140627507527822) (lf 900805692213428252) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5302214727) (lf 122608834625572) (lf 5302214727) (lf 5302214727)) (lf 16712114405) (lf 1134996725959720976)) (node (node (lf 1433745) (lf 1135019264605519912) (lf 1433745) (lf 1433745)) (node (lf 1108007568553951382) (lf 74772696760328) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599005) (lf 918841538447507508)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 981880382721572910) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439131) (lf 11140382732) (lf 121510733439131) (lf 121510733439131)) (lf 2056415)) (node (node (lf 3422724115) (lf 1080977171206242382) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 990893079265738788) (lf 7852597349) (lf 7852597349)) (lf 3522863)) (node (node (lf 14698127515) (lf 7527172381168909221904) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489772093634) (lf 1117004865827766348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 990893079265771576) (lf 7584210991) (lf 7584210991)) (lf 3424633)) (node (node (lf 10773348927599102173218) (lf 927827291588378652) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302198289) (lf 1099000916973879352) (lf 5302198289) (lf 5302198289)) (lf 70926621122649) (lf 89620667432988))) (node (node (node (lf 9597689991) (lf 1135014320964337722) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 7896107282434980642868) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398229021) (lf 14764703756) (lf 51133398229021) (lf 51133398229021)) (lf 8657969249)) (node (node (lf 1243022086335799314) (lf 1117012567442522202) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 35738222026781) (lf 1117002666804314176) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 16375513124) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 963849491537641488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15570903238) (lf 1080981565830070358) (lf 15570903238) (lf 15570903238)) (node (lf 16175194345) (lf 945864778902454332) (lf 16175194345) (lf 16175194345)) (lf 10939293760)) (node (node (lf 8486322024707295297670) (lf 98960341893160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668770955282) (lf 1564760) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153058410315284664) (lf 119857706909736))) (node (node (node (lf 13490004101) (lf 138549404860480) (lf 13490004101) (lf 13490004101)) (node (lf 1098979476296319124) (lf 981883681256456244) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794719) (lf 828743699323617300) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 1237015) (lf 7526974222785304559632) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1135043453861691456) (lf 516143) (lf 516143)) (node (lf 136904835915977) (lf 945847186716327974) (lf 136904835915977) (lf 136904835915977)) (lf 3178841)) (node (node (lf 1319055) (lf 7527082315773431414812) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 9127583752) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 13556711498) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841536031588368)) (node (node (lf 10994736881380318601250) (lf 138546787123240) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1761367) (lf 828737101985251336) (lf 1761367) (lf 1761367)) (lf 16846250203) (lf 927848737299611694))) (node (node (node (lf 5301985295) (lf 927853684363739212) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 909818389160312868) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 12416458889) (lf 810727102059282448) (lf 12416458889) (lf 12416458889)) (node (lf 1663171) (lf 1080973869248675912) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 15570108458) (lf 16846250187) (lf 16846250187)) (lf 3342691)) (node (node (lf 4362346513) (lf 1116978477548437532) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 12819152934) (lf 61028197556295) (lf 61028197556295)) (lf 16443547829) (lf 783715955829489692)) (node (node (lf 16107552912) (lf 1117010363385823272) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769431) (lf 108860778528776) (lf 66526963769431) (lf 66526963769431)) (lf 16980549853) (lf 107214464090164))))) (node (node (node (node (node (lf 155659) (lf 1135014320561684532) (lf 155659) (lf 155659)) (node (lf 92487031319406406334308386) (lf 810743594733699118) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794139) (lf 747678904554258444) (lf 1794139) (lf 1794139)) (lf 1007711)) (node (node (lf 11745222795) (lf 981896882039767116) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 9150566945342316298294) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925351) (lf 344100) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 101165808402568) (lf 8855247882485865283600) (lf 101165808402568) (lf 101165808402568)) (node (lf 47833655336967) (lf 7896134317226884448332) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925325) (lf 97862440943666) (lf 1925325) (lf 1925325)) (lf 3375473)) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 1071978770998051014) (lf 6375833642) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7986667575) (lf 837759151358033948))) (node (node (node (lf 7158066364012550996100) (lf 107214866481210) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579237) (lf 837768491032854580) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 1098969576328445964) (lf 120410684874907) (lf 120410684874907)) (lf 1958111)) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 8043708259921224646714) (lf 33539064422427) (lf 33539064422427)) (node (lf 2007269) (lf 111055640952868) (lf 2007269) (lf 2007269)) (lf 3424565)) (node (node (lf 14698373275) (lf 9298059812248247402512) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 127555697705016) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 30239724216359) (lf 981870487116922908) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583932489) (lf 120952655151164) (lf 7583932489) (lf 7583932489)) (lf 113643749955258445950943288) (lf 1134996726765027356))) (node (node (node (lf 13355835527) (lf 113260637044800) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 9298059832039456702516) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718491165) (lf 9932406804) (lf 68725718491165) (lf 68725718491165)) (lf 17249018097)) (node (node (lf 12147925139) (lf 136350381572192) (lf 12147925139) (lf 12147925139)) (node (lf 35738221977629) (lf 1117004865827602496) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454243881) (lf 91263491981350) (lf 62129454243881) (lf 62129454243881)) (lf 3260743)) (node (node (lf 120957017759898) (lf 1134986279256850448) (lf 120957017759898) (lf 120957017759898)) (node (lf 58829979639883) (lf 1135026961187078234) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 127550328864828) (lf 7852679219) (lf 7852679219)) (lf 878297594512916496)) (node (node (lf 57728185999399) (lf 900819985864507432) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 15570108511) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615731) (lf 136352529055784))) (node (node (node (lf 2885787659) (lf 963880282359513160) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 9150666023434607001652) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 1098959680723976212) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 1761431) (lf 9297861653864642740240) (lf 1761431) (lf 1761431)) (node (lf 70922862567481) (lf 9298077857433082495048) (lf 70922862567481) (lf 70922862567481)) (node (lf 1117024664621465828) (lf 111061815083046) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139)) (node (node (lf 1564827) (lf 837755296893321244) (lf 1564827) (lf 1564827)) (node (lf 1679437) (lf 122609103093772) (lf 1679437) (lf 1679437)) (node (lf 13724918087124272316468) (lf 14764703832) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 981874338628845584)) (node (node (lf 61026049810471) (lf 1080973869248479272) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 747672308961034248) (lf 48934106488855) (lf 48934106488855)) (lf 70926889558077) (lf 1116999921649516590)))) (node (node (node (node (lf 1204357) (lf 900827140072210486) (lf 1204357) (lf 1204357)) (node (lf 133602945179827) (lf 95663954591790) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626072694859) (lf 294924) (lf 67626072694859) (lf 67626072694859)) (lf 2105595)) (node (node (lf 13892968591) (lf 1080976073842098252) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 963872580610555962) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 891810587452260388) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 1946378251) (lf 7379535378184181071888) (lf 1946378251) (lf 1946378251)) (node (lf 127007486189767) (lf 9150512914241415659596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974477) (lf 11946098738) (lf 1974477) (lf 1974477)) (lf 3539313)) (node (node (lf 352291) (lf 7600977378459460927516) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 14966734898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130743) (lf 900827138327379996))) (node (node (node (lf 2483134469) (lf 963877535123947578) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299827) (lf 900818886352961588) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029609626) (lf 120952453562380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473)) (node (node (lf 14161207443) (lf 1117010366271782998) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 8855419042361449857082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 127550328635428) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 33537319477261) (lf 8855355968876922372112) (lf 33537319477261) (lf 33537319477261)) (node (lf 57730333745223) (lf 1080977167783559246) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 13288128572) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 88859811120682653817520134) (lf 1080949679992864796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583932433) (lf 13288333382) (lf 7583932433) (lf 7583932433)) (lf 136905775456441) (lf 107214866432040))) (node (node (node (lf 1122313) (lf 119859854393408) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 9298077846437966217268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733389981) (lf 91269397528596) (lf 121510733389981) (lf 121510733389981)) (lf 3285391)) (node (node (lf 10537312389) (lf 1117024662070427760) (lf 10537312389) (lf 10537312389)) (node (lf 11658630518499585720348) (lf 1080977167783411776) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 62129453998121) (lf 7453286337776762372134) (lf 62129453998121) (lf 62129453998121)) (lf 3244363)) (node (node (lf 778273) (lf 85766202261532) (lf 778273) (lf 778273)) (node (lf 99740291233317385788735498) (lf 1135039055815114848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1099005860212703292) (lf 16443662547) (lf 16443662547)) (lf 878301992559493136)) (node (node (lf 57727112224777) (lf 918836583665713192) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443482261) (lf 16376389748) (lf 16443482261) (lf 16443482261)) (lf 8255135803) (lf 95668450885678))) (node (node (node (lf 111061010333835) (lf 109964249792584) (lf 111061010333835) (lf 111061010333835)) (node (lf 93696104730989123407757334) (lf 963870381587300406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800609) (lf 127553281785876) (lf 53332555800609) (lf 53332555800609)) (lf 3391773)) (node (node (lf 14429905047) (lf 900799095143464976) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 9150512912042392404040) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621449416) (lf 134151559610406) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408225)) (node (node (lf 1826967) (lf 8855274910680699322396) (lf 1826967) (lf 1826967)) (node (lf 6241755149) (lf 1564708) (lf 6241755149) (lf 6241755149)) (lf 16443662517) (lf 1080953530431176720)) (node (node (lf 11745419407) (lf 112156629106728) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807)) (lf 14020102025499227422780) (lf 98966985769012)))) (node (node (node (node (lf 1204359) (lf 981884785264377910) (lf 1204359) (lf 1204359)) (node (lf 133603213631667) (lf 7896107279136445759534) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825607806998102042) (lf 801731996492808204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2105535)) (node (node (lf 10805715081) (lf 963883583041880142) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023593) (lf 1116994970222854202) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 1098976173398310948) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 10537361555) (lf 79171280175120) (lf 10537361555) (lf 10537361555)) (node (lf 127007083520135) (lf 8855419052257054507084) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135039063198040268) (lf 9002956961756329164850) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3342709)) (node (node (lf 29139809902597) (lf 9150503880653881835548) (lf 29139809902597) (lf 29139809902597)) (node (lf 5302231057) (lf 12819300408) (lf 5302231057) (lf 5302231057)) (lf 16577781943) (lf 963877533110681628))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286629) (lf 1135006070465888308) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 13556596748) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521)) (node (node (lf 7748434236364146507923) (lf 119857706958938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 918844280247222336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257831) (lf 14093533220) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 51131384569869) (lf 8855364976076177129488) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028745) (lf 9298239990318203011150) (lf 7047028745) (lf 7047028745)) (node (lf 1657395039200723048) (lf 14764703804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506559)) (node (node (lf 1035927981531652258) (lf 9298275991627431346204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7584096273) (lf 14094426194) (lf 7584096273) (lf 7584096273)) (lf 141303956185273) (lf 112161125400616))) (node (node (node (lf 110510650499207) (lf 131954482479168) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025301) (lf 9150512901047276126260) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353181) (lf 7305712375291212873748) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 1482901) (lf 6641530507245635469328) (lf 1482901) (lf 1482901)) (node (lf 532543) (lf 131948912312384) (lf 532543) (lf 532543)) (node (lf 108807751456828358694338600) (lf 8560118003799113007142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162451)) (node (node (lf 86441664369572614215221262) (lf 6862999529118679597084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410282221707) (lf 122604673597448) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 127556637229126) (lf 16846315731) (lf 16846315731)) (lf 900809545336029200)) (node (node (lf 32438747488267) (lf 112155286831144) (lf 32438747488267) (lf 32438747488267)) (node (lf 16376283284) (lf 9126903816) (lf 16376283284) (lf 16376283284)) (lf 16980598971) (lf 918829992434565166))) (node (node (node (lf 9887797112474035109892) (lf 1117002671837872200) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968418983) (lf 7896107283534492270646) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 828753594659684388) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 10805747849) (lf 1080943082922639376) (lf 10805747849) (lf 10805747849)) (node (lf 614467) (lf 981894676372734024) (lf 614467) (lf 614467)) (node (lf 2056427) (lf 120952453562410) (lf 2056427) (lf 2056427)) (lf 3195235)) (node (node (lf 2214830097) (lf 918820090991345692) (lf 2214830097) (lf 2214830097)) (node (lf 7449731147) (lf 122609640030244) (lf 7449731147) (lf 7449731147)) (lf 16712114357) (lf 1135014318145765392)) (node (node (lf 1974447) (lf 113256140750888) (lf 1974447) (lf 1974447)) (node (lf 1108007568553853078) (lf 990866690986704904) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050869) (lf 927848737702264884)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 8929061900174174208146) (lf 6863008549512073887796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 909818389160312844) (lf 138003542139083) (lf 138003542139083)) (lf 2056383)) (node (node (lf 5570207763) (lf 1080977173353726030) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 918836585008037946) (lf 16711622837) (lf 16711622837)) (node (lf 7047258149) (lf 1044936275599491108) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 12550627475) (lf 7600959357463881646096) (lf 12550627475) (lf 12550627475)) (node (lf 7896134315035445444742) (lf 1135019264605683788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960495) (lf 1044936275599523896) (lf 7449960495) (lf 7449960495)) (lf 3449251)) (node (node (lf 10773348921001831055364) (lf 8855364982673246896156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096335) (lf 1564732) (lf 7584096335) (lf 7584096335)) (lf 66528306077785) (lf 107212853477404))) (node (node (node (lf 10134560903) (lf 109962102112320) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 8043681235024925491252) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 15570108428) (lf 68725718605853) (lf 68725718605853)) (lf 8657969217)) (node (node (lf 1243022085866012676) (lf 1135026963804553306) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723839311931) (lf 1135017065582231616) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 909835981346619428) (lf 16577781927) (lf 16577781927)) (lf 3473729)) (node (node (lf 121506572230805) (lf 981863890047156240) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490503816) (lf 1117010363385905238) (lf 13490503816) (lf 13490503816)) (node (lf 1974505) (lf 990900775847247932) (lf 1974505) (lf 1974505)) (lf 734172510832263184)) (node (node (lf 31338833174565) (lf 900818886352863272) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698602707) (lf 778328) (lf 14698602707) (lf 14698602707)) (lf 1121531563521933496) (lf 119859854393384))) (node (node (node (lf 13490069641) (lf 138551552344128) (lf 13490069641) (lf 13490069641)) (node (lf 134152566751380) (lf 9150566944242804670516) (lf 134152566751380) (lf 134152566751380)) (node (lf 778331) (lf 8560117993903508357140) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 5838921751) (lf 7600761199080276983824) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 7600977402648716738632) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 91265371176998) (lf 136905372803301) (lf 136905372803301)) (lf 3211609)) (node (node (lf 1564833) (lf 810733701276532764) (lf 1564833) (lf 1564833)) (node (lf 8634058124478226456770) (lf 14966390792) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007157) (lf 120959835799626) (lf 2007157) (lf 2007157)) (lf 927831143100301328)) (node (node (lf 10994736874783047434250) (lf 918844280247222312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106587207) (lf 74770817515528) (lf 48934106587207) (lf 48934106587207)) (lf 16846119099) (lf 95668451147822))) (node (node (node (lf 9731956875) (lf 927853686511222860) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 918834385984782390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 990883183660941348) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 828750302433935496) (lf 7379508356586416799760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1728707) (lf 1117002666804510792) (lf 1728707) (lf 1728707)) (node (lf 16175161549) (lf 828760191998033970) (lf 16175161549) (lf 16175161549)) (lf 3178857)) (node (node (lf 6509830161) (lf 1134992876326354972) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 11140849702) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040563618513076) (lf 810737553593761820)) (node (node (lf 1466419) (lf 119853210615848) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 9127526408) (lf 66526426882121) (lf 66526426882121)) (lf 1153060609606975708) (lf 1080962877555081268))))))
set_option maxRecDepth 524288 in
private def p20227 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c174430985f20eea17ac2f50611105622f84148823117c20846c38d8a1b0a356c6c50d591a76362869c82af1bcc0ab46738de619ca35bc6f30dcd1a1e35b86868cc71adc331465b8d6e196a004c6eb00111b8637586e08cc31bac330470b8e1a1c2a353c71f0d4d1c5639487268dcb1ca437246f98e661be2328c7330ca11b8e39986e28d5f1ccc35746a98e661aa2382c7050e291ad638286b48d9f1c64367465f8e32197a36fc7230dbd1bd639086f48c971c8432546d78e421b5a306c7390c191bf639a860c8df71cdc30646f98e62183223dc6f908f51bde37b847a8deb1bd423d467b8dfa11ea33bc6fb08f5055e33d81568ca319dc0ab40098ca20022325c64b00110abe16c82ae85630b64158441788be105a209c45f082535de1d38d76869b0bdc1a643bd85f20ef2239c45d08e5380e0c08e028baf0b7c2eb4de78326379a6e8c4671ba1366e3208d9a9b9713cc6e54daf8ab636ba6c2c1951b09365e16c8d9686170bd418541f385c607ca1c7c469071d10a6232842886cb0bf41b2435f85fa0d7a4e5c19513950e262348388870f11a41c3438d88d20e3213dc2e104f509fe170827e85030b8414042b585be0ad2159c2df056506ee0c981ba836f064c0db41bd832606f210cc195043108760ca821c878f0bfc1e341b5832606d2191c2fb06450fe623383f887ef119c1fb43f588ce0fd213cc2e104f109f6170827c84430654110421b832a086a10fc195043d0c9617d832486430bec190431d85f60c7218fc2fb063d0d8617e836086c70bf41b143f188ce0fc21f9c46707e529ce2938a7288631194218442d88ca10b2215c465085510be232842e9a070bf46814e0985f638226f6c29d1c09126624c8dec9aff119c6bf414b832a052a6c3c2e11b0d383e0688100837313040dc46798cf2055a706c4890afd1a3e38f868e9bdf039c6f781008d571c7c3554e0b82360502704c04d09820c92045c08b010e009a703c48b003636a2702c2e10b1e039413e4e0388ba19042394dab875636aa644c123191138060738df09bff05e415e8111027537f6092807f02e9314e25184ea8ceb1b1433a4c518302314a07fc18701fd175e2eb82b4984312dc275452598a2337c0988c208a471494291849a9bf70b8407282789bf3045c013471d8e3e1c726fbc4b709cd37d617f83d69be704640a04df188ce165418983f69bdf119c6bd8de70b2a0fda629c45d0c8211cc6cf82ee9847314c611813119c137b6245801b03750ade16f82b69bd705640b180fe8d331adc34c4de99546379e02081ba954712fc25d862c841306441044997958e265c15e8aa28cb31bac32c4de5830e041a6f1c0e504fd37860c984b7036d377e03d81ec85730b7c15c4ddd85be175c15c4ddb8236051a6ecc52f0a56126a6ebc18f00ce07826afc36f06d6357a6eac6910cb9374e30c860f0b81374607383f48d430bdc27986a11b95373e0ac81630201373616f854d0aa20ad26e5c18f00d607826e4c54f07a5371e0ac8163020d371604f8031049236046e1c6d9017d19a637586689b83065407180ad0376122410e466b8d6e19aa6dfc487091217826bdc4c11af536f625184b70ba11c2639387290e1136ee31b82ec9b731744321862c9b6f0bec2348467064936d62d785b70c5936ce03581de8d3f1c8434f4db1830e04260428098820b04140ad81089b5f02d41e3426d85b609b26cdc2d71b3536b617d8047011e0c920dcc193009a07c40dc4dab876e0e7c494469b8d7219be399869a82bf057c0b880988ba71ca433745d18ba6174424d4da9832606e26bdc1931af5369e252857109cd369625285b509cd368e08984149b4314740d381ec871711a4047838a9b3f1b04378c6f30de1367616d828b1b3706041784d99830e02626cbc5cf022a0aba6cac46505be177c3164d9389ba16e26c8c5710bfd052e2ad80b5043905260a481590295363e24f81a0861712bc01d830a8caf19fc2e1c7230cad16fe2e186110b7d36360e7819e833b062c0ce4d8b831600bc0d14d89831609140d14d878b3203bc13e40f781ee03c40ba4d858ab2177c10f4d83813e03026c0c4a10492068a6bfc59901de0fd2696c17b02ae11cc33b87330dd91c0606086d98d06199e382866681e7055c37287290cf1029e07c80f302e9029605380a502e90e2e298838a8da7065412a8d2c8d1b11a41c546558caa1a32364c6eb0d911b3639086cc800b0014001822f0da51a4639086908c9f193c36c464d8c9a1c02369c2a50a8e082a351c64f0d451a861a586970ca7194c36946898e421a22349c6a101db1c6434940eb81d603b40134d7d81c603840134d7b809a06ea539c46506a20e2a0aac15502a2173415885ef13b71abc399872485df0b5c17749cb84a202a410e428985120a4c142829113950a261448a73050e276a144c289052a2712696c0a90aa20872686c15b02c6051a681c119023a0d8a64bc15d02ca051a619cd2d048a3272114c3331a71067e0c5819e844b08941148d02985330a46068233186508a61148cb1044e3432644c6170c1e0ae2112cc890476089411b8c96845308a411f8c8a9a0735ec644cd03045e09146444d03994208ac6814d7b993233fc1198d209af32b841db891c9aef0ec41cd8b0a9aeb2bf41d689229ae70e941d48391126935c61d383ab072a2baa6b7c18105d9) (ReplayFast.packedGroup 6 0x247e1db839f123d15664918aed07422bf22aac5590aa92a3e2e685ee827b01c40bb813c8e3715b42bc8dd88c732a4c73289671cd20f3c1e4855f1cc62a342298449153218e4486871b076e2a5238dce630a1e2a3231cca9103f6172c54b863908ba2a540fa8a0b05ba147473386f90e362a3c1d88a8a951f18e4733818700be0414080828301ce16a41fe8a8e9cd315c42bb8a99059a289a733c5810b0637445474e65952611545468e639cc60eb44864e63875607ec54a4e61830a051a32bc0530cae068272fc6430ae216f272ec07f0102009a72dc05b00aa009a72bc1110b9a0aba71cc59705010c5e18b84dd067909be2c380df04dd38d6222813c90030b144004b35966a0ec41cf8aee954f17342e58aa6822f03bc1fc40b3822e0502057c0b3015e05d24d6c3c508b110d62208443086a26b2710c3bf07e12abe06c8140928b17342e58aae927338844a28393127138861d683971661383e31b85cb0876391252bc18314ae383a59acb0307322cd24a4ce21169a25241d08b349c4338841db83a3166138864a2839f12713876298808f0719293606f8a4c9c370edc57f4e17844629a41124e158302385a708c393075a0e9448f44ef89de25144a483ab126113be27783ad076e2c82277cb4d075e2c72276c4ed08fa13ba6fec0c901aa009a6fcc3bf07e9376e253857e9b8300dc0d74d99878a0f4a6c4c5cb0bdd200e401813a992f06940ff8280985f080415746ad81be1ab2534c0a90431299e07783f694c7039c1fb46ad88c20b642c3820104da1ab43064a5f877e18642164a5b85fe0bf42154a5788aa3432526c58704d929161a88a2a946b04840ba4a2b8c1e184c4b0c42f1213059434648038ce61aca400c1110b9a38e409e441182ca10ba08cc3bf1afd04267108e1112c23624534818312c2296c0848ddb1455042608482bf146904264b08a5b1c42298c40188010822242452b852714be29a42858a4d074a291404281850212052468681470066059c08c8df894bf10444848a57010a298c52f8a4d074a291402f8d9894bf10444848a57010a3884293868d068a258452d8a63146a060470b86c10d6e061453981471b82297c0858e26921325840c28a5b14c6200c4008399148a052464b814714ce026202bc057004d10467108a631212104472b8a6888232424617815d082228d2617cc2f121110464b08e2114c605fc70b86bb0e2a1b0435b86350742295c29383ad149a29cc3468a5f086e10426fcc469071a05d41888df8985f38844b08a5b14c60e8452b85270766291440188010292325c0a38dc1185e0e3408b811901260c44013803317ed299e01980571c9d296e52d8a671c21296e52d8e1c94cf396c52dc45512c100fe019803f004d1bbe377847292c3298c52d8e1512c21454534496194b6385452d896114ae0e7c6fe496192c228d40bc8e2f0d821adc2228a671c6a0dca533ca671c36114c72e8a6794ce07ec52d4e5d9c36258451a817914d238bc35d87150d8219cc35b8637059610cc2248a5f0226172c09d85ed082602e42af83b907ad296e52d8d891211396e52683ad14c5362653183b71cae299a52dc90914d2298c4b08a3502f238bc36086b70de20b5c22e83b707660e841d684451c06299c5228a57149a36242938e3500f20e1c1868a5b1cb2297c22483729cb31adc08985cb02ae0f8c2094e57875a142c5264e5581ca040a724c11b03063922729c6730d8139460d88215004d0ac608882b09c9f045c08c802685630b141584e4d830603446e781409c9716443164e4981a205022aac5550c5919de26b864d0cfd194e32986769b8310cc21b8dc1028d38be1658e2e856317341584e478c6e391617785ef1c871c5435d40cb819e032a720c3bf1ba138fe2ef84309c7b142424d4e3b81ca09f271cc5ef0ceb19d43974411868a0d4452f85cb082217b41dc855f08aa0f4271bc115082938d61a283510e3e297a719c15d02d60402718c0411b5138be31b82ee9c5b04742174e2b89820c8a714c1650131389e2e584149c37386c5264e258306388e068814282ab17342f781550e4a19bc0f54e2194ce388452283b114c538865338e2112120edc5314e2194c60e7c52b8e1f830e017c0844e1d949a299c70dc3ab14c5386631f82ee9c2f19041774e15949a07ec1d58a668e1f1b0c3874e13807e0182708c1fb121137f60fd8a669bdf12dc6f34de98b96104a6f1c0c1000e01da6efc16b020d1bbe38a86ee9b13149c5398d890d19371634c867a9b83047452f403f807a00fc0ba40cb8196009a6dec4b51b77128c2734db382ae1bea6d1c527071936762518df69b2710cc1ed4d918306383a6c7c30d07ed362652f83450e3f172c38f4d81816a156c10f4d2d88ba34b26b7c1931bdd1ce61708de28e6f064c6f4473588ca37f2350c06b0d411cce16e8dde8e6303946e04729832636f2393c2d71b751c8e0c58dc48e4313cc6d9471f88be368a38cc0311b011c362508d888de7062c6c746eb8c823672373c58b1b251b163218d90840b0644102419b8316066a178c2d705e107ae16e81ea83bb063c0ee41e1831e07820efc18f03bd0d3e17b834e84df0b6c13741af831a06ba0f6c2dd03d90d2e17b834a8343062c0d041db831e076a0d1c18b0345082e0c8820a840f064410343bb85ae35ba176c2d705d90bae16b82ea85d3)) (q (ReplayFast.packedGroup 6 0x316c1158c48992b090c1168c948d370ba434d87328b87170c767832b18013b3e5fe85c3866e0cb46ab40518382170c0284ecd82d2059c2aa821e967f11742308b3e9d97080412645298a52126a763c61b0d193a9632185b8946b061c39a8e5b08ca28d2736c5770b7d37060bd813a9b5f119457b8987088a2bea328c3df1ce5182620986090ca13636233846509a7153c1e342038406119c23284d31772153c1e38b730136127c0188b951cd9134e1018b7316ca127c04f803109a62e8a101cbc10406198c18084c516d62dcc1e68bb907be0f3c5e18daf1b1a0d026d7c46708d62bca6c6cbc10c2a119c31184c501f617045cc85a5039a27f2380c5510afd0686018870103412e7611e81a0972b090c5d1420388ce11a4101440b8056102a5c2c27105412dee01884d296b3199405f4b49898a0cf2543c3c707ad1c0e00b81ba8dff00c405f46f78386073c5ac4657806e195a34cc02916c9198e1978bc080c7018c4da402980522dca26bc3cf179d12ae3318e8c80c72d2421c8b4e80531194014846909f20d940318eb107da00bc5e4849f16d62f0c25586610d0a067c20581cd16be03ec5cc44ab86ce00bc03b8137174511be12286d088db1a7c103440d879e2daa205c49f1b1900a60148b6b16e60f2c1e78bcf1792127c0c5840b17662ee41a38b8f05ee152411986d10cfa1bd42798b8a88172f2430e81691d8602a41e782b916e6062c24f840b0cfa2ecc5e78bb9068e2e2c17b854509e61bd2205c02f093e067c368840b039a070c1118b9d1d4a2e12205c02f093e067c36881cd0386088c1228219172a09c45bd437d830219041788d9f1c0500a634c802907b50d1e2338469095a12ac101cb81032338245d8402997861a645e4861508ce188c23485b917662f3c5e0859f005206445c083470812080c5dc8327065e362c5d8848906390d1e5c0816f08ce188c23288bd07a236bc5c7828101f62a1c1328b98840712b40c6859f093a0bdc2048bb91b160d1c2a186f70c9a135c0e18b7283232f3c5e0859f093a0bdc233846508d238245d884ab040610245dc82ff1b5e362c5c783470a86064437a87110ace08cc5b9420382de119c3118465117a0f446d78d8b091203ec13e8de680532f245e78bc10b3e01a417b8b530c4618542dc846708b611942348b5f00520ce41018b811c122ec41a08aef15fe2be457a837f06fa11bc236840d08160f9c1f28db284072f0419c8bcf0b3e12742338465031a12b40e4803709ae1bfc38186890c961c146e083d105fe36bc6c58b8f0a86080c2b3434788d20d1c598843901a226826c5c46708ca3ad250fc0a9043d1a6634c8b6a8da3127c6c5469997860f345c58bb309e62ee4204834d0daa1b4434c864f143e2e3c7638ec98aa202a412a821e9d8f0a8c6eb43ed86e23ac217ac03b095e0bd21f5c3ed07d63b161bf837d1b653b0e23384651d653b062bd85fe9d7f03640a2493388ce11a475f893d12560e4c4994ebf88ce11a475f83a1075a2c1a75fc46708d22c941cb8b109d7b18fc1754ebb830219042e5843705922a4475cce430bd93ade1ff840113f53ad605583c69d670bfc6d74eb188ca11a4757c4f906bd3ab6021831e8be318d42f84eab8bbe049c15c4e458c6e172c7224e2b809a38aa754c6470b8138a60ac8e289d4312dc750434d80d20db41a64ea7896a0c82752c2710431100e2cf84029b07091c0988d829d47175421444d3848604c438081a28143167c269406585f20284032864a9d4309c40dd4dc1895a370208bc599022d3a7e18e832500860d0a5ebc02f00562f5a745c12305653a0e051822b04163a0c0d14001800211dc0ce867d0d221a7c7454001840e0004351868303353a5e01882a5013a078434a86910d4619f4105847703453a2e103820508f2001c0f04e838d3e19f250fc0a30a920ef2502c007041526ee5028a1f034e26ea740c489090213aa6f0c43108b1370e16f82e10aa2094c10d4bc5813e370a5d6c1fb09d12df62d08566869b10241a643319bc22df47458bc516fa3a045d68b6f093e073c1988e829bc32dbc74b8b7c978b37845e2415f85c6057c0fe4e9d80ce2e226e2c4f31b8a372a74dcbc5093e2dba74cc4870a2d3a5e0158e8a9d2b0b7c17080a904413a4e17082a09d23123c2bf4e8f8c9619740394e6f85c239ba4acc2df05c22f2c4ac8b8c9d1b019c03a4e8b9cca2d6a32dc65b00a53a0e01c8e829d131a1432c80529bc337845be434b89e60d2a743c64f0d8d19de24f86770de53a16231807d02ad3a0e02985c38b8619fc0cf46d9813a08c436c4e119c2235cc575839712413a0617082e31cff130402681bc9bc30b841718de09cfb138c2dc4e7b80860c8a73cc06b09e60d3273bc2df05c228b605a855b0441258e27c85168d27066c32f80748003000400181e10d26082a4acc55104351a0615e8a2c8cbf197c340495792b2255c15f89628db302fc36c86f29ceb00c405f86d9034139ce2a480a3061139c638286829cdf39a41504e6d817e199c34181a29cd712842a387178ace1c5c34381a29cd3185c31285b89ccf0a7c06b81029ccb0b841718e63808206d2548c2c90e4d28a616c85cd0df1248e0ae81650281247e48f8a2f057e28a248fc2c305922a2a354c2bf01be161c100828504da1c9c35486b88c1b1b0c30645598ab2247c57583a31241) (q (ReplayFast.packedGroup 6 0x35b407d85151ec20a0c30d898b0c26189c39b86211eb614647af81f51576260c50a8afd0a4a2cd40d38a7a966b060459a4d7180863b3a59acb35099a2f8a6b6c05f131534e61868a6699bf351c66f81c31955335e0d38c1a98df35dc1c88b1a965f0e9c50045699ce215a21c8cd77074a0e445974c4f80823d924c1cd71130530fe09182b8984b353c67281c31961304666c8ca3038634e2602cc47189e070c6374bf5983a303c0e18c3e97c333ac65d81c31ad9262e0fd8be09307260c4c5839513012f860fa81871ea63c746d88099020214cc7904bdb97c22f6c0e781c119e112ee25d81b697c72f8c7ab4bf199be2fd40e08caa97d721545f4c3ab1085271e4ea89e9051a271a5f2c0d7020927264f989d7051a27225f1c70f1ea92b5e56b8ae2869701ac1a54be197d22f840e18c0497b330440e08c2497ab2f540e18bd897bb30440e48c0a97b7330c0e48c7e8f671ecc5f28be317b6071c5ee4be597ca07340df8bea97cb2f945f847b38f6607440e281cb19011ece3d98c770392327a3d9c1cf0382335a3d5c7c70f560a343d94f65897636a25f2c1c317c919de0e1867697cf3d945fc8bdf03862f9a7b2cf65195e072463c4f658382073c6714f6393be27841c989e49ec312c425184e895fb2bf45704871875621c275bceb7074a0ec44464eb791120e9c46149e393d227941fe89e293fb3adc4fe4f5f93ce27841cf89e495db0e4c5764f5d93be279c1d589e49eb715cc7524b2189a2133c590469380ce1a4a55dcabb1eb62b0c1d88ab69eb70eac1d38ab89ae335c41d3839b131d35c64ca8391133d2bf66b88afc9eb3044c21c8dc09eaf18fc1784ad7873e2b7a2ffc61b0c2617fa55dcac515760e9456b4f558c7e14da70cc63f0a6e1c3c70c4f5382b605ac04c4d379a6e0da46984f5185f60cfa4b6cf51057e0b2c4b64f5195620af44d94f41816a0f5a6fcc5cd022219d633a85ee969b37e422c4b35966a2d34598839b15fd2ad60908f4092e32ad415f82cb12e12ad64db82bd15693d3e25387009e233c14788491b91b2246a78cc16302d601bc6be4acf8d761c5454748fd92360b3447e41af807606ba4edc3a1159d243606c8f1891b3236446d82c5121925fe4ed82b085830b04161897e91b30afc16588d894230e5c5974a0b89ea145a503ca11140e0b0c5054cff98ba33fc1188c98923b144424d490b9c2224a448e48d792160b2416588d69217239c163890a950f11245434f138c423c4c2944f4d877e11627a5c0ab07a13bfe30d86211dfd3d2610088028ddf11143774f47806231b2299c48d092614ca7a2c63b05d93c7617d8f1c952725e454982c515b1367e6cf899912d70afc4b54d9f9b3e0af45524969857e25a27a1c4b906493d061e284309e7f154410e4f1d85fa3c7479ec08507113cee5238a41086e28fa799ceb307a92b6e25c831c952b11f4799497b95b625ec1628a9492e70aec16382c912e53ce62a88f2a9e6f37f4080487790ee3cd679a8f3707fa21a243bc87711913cde2008f34942f10041fe8a1690ef22c41fd88769e6b22ac1ff886e9e6711fc2994f31888e10fc58a4f1d89163c724f6c8410f1e0b1c3f848f393da23cc1c988f0949b23d41cc88f29407080452649fd94060fec4fe4f2f87a60f6c2a7857e9e5b0bfc1e84f2b9e120f5a794c853108a0e4c4244f2781de3c2414049db93b62a3a792c0dd050134b621c81131a593c3e2268f0e84df069c1374f23896213a2790c0c701a639722ffc57b0bfd3c7e1e083f49e3b12442994f1b87860d442144f1988aa052278bca290b9a0b1439285ec9e2b1b9437e48039c5e0b1408888029e270c3478145298a5a14a2788cf0b09353c3e1e18ed49e1b035c0844f0b85fe0bec1f84f09832a0bfc2ad849a9e0f07fc2ae4f0587823742781c3c107e13c061e08d7e95230a445484eff8862058c1fc4a15943228541c98a129dfb172c08985ed0ceb19d409d46ef8dde2a3a2d4c71d0e2a15842d4426d8d5609b2716c4511c593bee077828093db0eb44f64ef981f60d0a301c6130c4216e22d4c5eb0c0616a277bc7150be1367e22282cb1b3d17fe22b85fe9deb058c1404ef381de09fa778c1791ddf0b2c3934eed8dca1aea775ca55120e0e845304ee991ee23cc773c39f11e93b9602481ba9dc736041404943809a36a249bc93712860e4c4974e03815208726cfce031b3e0eea770c0af078d3b3606b82609d4f0cec0218ea69d2f010c190405180560142741c5491d0539961168e969b8b0bdc6e24e51832a39425bec49d16f91a6e0be869a8db300c436c4e3582f638d239bce650e6d316e1d98c5a9d0b02c47664b9d80622e726c1c02d1b05395e16e8e849b430b746d04e2f858a395a390c1791c5d063e0c787208e33062c38c43bb8c820eea76fc0851b453b7676e8edf10760af43d34edf857e0b2c3c34edd904a2174162878a93db27b41d089ee9db710641b14ed981120e22533c59914cd3b5e25884b30c593b4622683bf1da9156676885589dab047421645238c42186c2ae85229da72ffc1968d549da33b44769839d076a2cba769ced1126a0e6c4a14ed187660ec41cc89369d9f12e41904d73808e05d2494cd73125224b41ce8b0a92530ecc1cc8928992b32541d983b1074a24ba64acc9512860e9c4964c95876a0ea458d4c5b875a0edc5714c49992a) (ReplayFast.packedGroup 6 0x3c745ae40eb8242009a066c9ff08c211742318b2507ee0f047b48bcd06860cfc25a83150199036e14f85bc819b1174231889911363de42308b25029e04641df83d107ae3b445418433089602e44ce8b33019a38fc2188ab515520494013880301b6080452940cd88c611742258b331132226c7bc8461164a3b444ce80b9089210cc08c8a83077e053c210835d06c2123c066800f01b6294c10e82b71e922aa2066c46308ba226c44c8461164a03ac01383f5019a1634529856116610d7622e84631132226c2308b2506ba31be562849a93ff118c22e889b1132118459283f70782100c7b483bf07ae00cc2c8833b178d16461df8c6f1c420fcc30c859502c603ac24d835d08610fde231845d0b222bac5d789ff096a0fda4ffc45d08c616445758e970cb116461e08591077e27fa7bac529070e0e341ac816b1e6e126a789c6470c5a00647bc4a5d8a4e3c8a4ffc3c108c2117457989ff06a229741fb8ec7896a39ec32c4a5d88c211747c049ff88c2117452e8af28b230f04230845d0b222bcc4ff835114bb3dd458849ff88c211742c88af307823da44ff843102ca3df434649ff87823dfc230845d0b222bcc30d868d010a24f41d48f7a8dc3058c0b58ec70861164607383f707e20c647b483f50b1a13aa281c165070610c21e0cf6908c6117c230845d078222e459d8b2b116e27fc1f886e106322bdc7c38a5d1e260fd40428591127e126c1d4850316293e1e1e08a1c9e27117422f83c108c22cec2318b2b07e20c6445b88b91ed21a3452e83f50b222dc252ec45f08ba11840738b3a87e30fcc1f8816b0c420e324ffcbcd0782117c22e8b4713fe2d142b08a5d16ff035c1eb4a1d88be11742308b3b0c4237424ffc45f08ba0f0423080531675007e00f849a87ef100c5e343c185fe3da4231845f08c2117459d8b2b116e27fc57b83f706320f04042893f07520ed458a8b4316fe13fe27f849a8783117c22e89ff15ee0f0458a83a707522d0c0fd893e8783118c22f845d16562874346846116760fdc18c88b705fe3da41a983c109352dfe22f845d08c20f0459d4a1d88be11742308b3b116e118c59582ff1ed228721fbc45d08be27fc57b88b708c62cac2308b3b05fe3da41fb838d143b0f0429443f788ba117c45b84631656118459d8f6902d6021479b83f7127e18842c883a9070e126c1a98b1493ff117422f88b708c62cac2308b3b05fe3da43708a671c3a2a1450e8f13071a05ac0468f37037a27fc0d38b7e9f0b0d4c24d4f83870e0e24310816b07f13e061c38f3d0a4e24f41da8b3c88230e1c1c4861b08213dfe214842b0c36242271fc1271c7d3df6230845d1152118c592845f167622ac30d85270a522cf41e183a708523dee2248b109dff3bfc1c34f798bb2177424d4f778a4e1a327bac3a707522cf47b9c1fb12793dc649e83af16793dbe042838c9edb118c230845d16222c9457983a707522cf476f893c9ebf18841c083f897a33adc4364bbf86560ccc5e84b7189f2126a5b1c6df0e2511be29d862c88073d7c5b18bcd177e2dc45d0846f08061a12370c46308be118422e8b3b061a2caa201c6e108053da65e68b6317422dc42518bc71ece11bc34286e11ed13dae2d187169ed32efc201c46108ba100a7b3c4a31ec32f1c7afc333177d2ebe5d78329177d19665ae8335177d014e2c68dd080a30704015819f0d0a196401b8053076a0142104c5490411379602a8de488db06fc132819b000219f423c846c95bf0edc1d18a529217242c7088ae107422b7a7abc2e10b1e18b271ec5011c7901360268f569eb7137c26c849a9e573cac62ac249046631527abc4c106413cde2ca83f69e57311c11a8c8c9e4f121c23f84ea8e2f128438b4f218aae154c3164f1f8a9a152c3164f1b8bb23c6a78ec8ab1152013c79b4f0f8b16162424d491d8a0a2472782c29f09d93c0e14e87389de71634771c30d1b1e05ac1c645d189ba13842e8401f803e0d8a767c58d07ed1ab614286ac9ce313e41b24e59897a18b26bbc91f1aed270626589c089a7064c0f9401980220064030431f87b6134c1e94047808e0c7a716c17d05dd35de55f82bb1539010e030803d00860e326b8c04300c135b630786190b7903be0778a671afe250c7714d2b8ae23a9266ac0e50501030e1018bc8817b030c00180bc952712d419d84e894f7128c24384f71b6a139a4a6c2bf1299277617d8a7a939b253c4ee82c5139926d615f89b492db25b45494ad592f22b6421f8ad4993b2d0c5a7843f135d2ae65808ab905962622292c5250af63b3263fc5911e3d31be2c88f02966b17647874ac78baa38b2562c5911e092a062cc8ef2928713044a143eb88c60faa536c45f1cb127264e48a8114da2b1a540c28b052e2a02536c28f14d9271e4e38a7d94fa0a3c14b8a6a93fb035c1ed49e393fa278a53eca7d05162af229cc5391ec12a8667481bf197129ee25c849a942b071c0e68c7e93af335469581c3193914960fd852493170eac1ca889893071a3c35e45ff8bfe254a313cac515420af44ca45ff939e0af44eb45258a4a262c07d852d0a2213d42ff82531e5517fe2bd825e8a673c9c6bf45258bfe14943108d6d1ec23d6c4c58d7114c621dc07a80fb131618846b88a630c5202540fa8533146a15ec1eb8eb304bd149628a8525072331bc6bb839107322c32292c98b0532)))) (q (q (ReplayFast.packedGroup 6 0x1184592835b02a60c4c7bc8315007e0efc1a18ac500ba03ac1ae843081d70494075415388ba118c02b815286b7118c22e805706b6054e0a98aea86b7117402b84630242226c44c8461164a117c595833f00ba16420a9c0570cb23d847538bae819b015c231845f08ba2cac22680cc827b039c0c18100819b00fc02b846308be11745958b71023a048444d889908c22c9409e8b0b019a051c68681851be2384209ec05708c6117c22e8b2b08c22c940a9813d1551054e22e846300ae2b340a985151665054e01f855f0c0e053c30082bf16ba17aa09ec5df1da103367bc835d085d015e02b8611027a3904066413d819a015c1ad846108ba2c4409088a9115603340a98057027a28ac1ac849b08222cf4322805708c21174588813d0242054c45488ab019a28ac1ac849b08222cf4323803f0afe0e14397811d1d7d0e16230845d162204f45a08ad31346111c1658ba6827b0484230845d115222ac066815300ae184c307803f079204f41ac849b070a2a0c579438580ae184c230845d061e0e3419e808509b63dc21adc4491489059e1658166819b117422f805706b6033457b8f67116e118459d859b0c22298c18c8f111e4e3d82066c45f08ba11840668b3a86b7015c1ad81530c26117c22e88b9116e2d143238ef316862bdc7b383a7076a2c5449f808507ee3e14346435b88be118422e8b3a82cf17b47218f4482a7054c01f854f00ae184422f846108ba374459d4153807e153c02b86130c1e04f41a88153085a3b540b1803f0ada15bc230845d18fe2d0458889a314b2111c1668ba682a7015c01f85f9089a15bc562846108ba2d044d18a59059a2e8209ec3870a061a3202bc03f027a015c2a7854b02a6059c37083f482cf00fc2a7845b143a0d6a0a9c03f00ae153c09e845b06b60e041f84057807e129c09e8167070a054c22d845d00ae0efc22483f1061a100a1c2c2ff05fa0bec77f40578a52015c7ba8f7909360d64346817107de18b20b3c153027a00fc22f845b08ba22e445b83c907e20c3418c8af71ec23d9c294849b02ce1634793416787ea05ac0b6868d09fa18b20a9c13d007e117c22d845d02a622dc0b3838506320e041ad835c870b04f401f83850a9e0fc21c2c45f08ba054c45c88b7027a0e14294838d02d6059c01f8f3706b90e1601f845f08ba12941e2833d15ed059e22e845f02a622dc45c813d007e04840b38f83070e153c2944167827a2b140a9812108ba117c45b88b90a5211740a9845f027a0c3457b8319116e22e401f868d010a24fc1d483b5162a2d0c25384fe82a704f40a983bf1efd054e09e835102a605941c28a5f07f1054e1a8813d007e11741fb81530c3615341c6830d02ce100e5e881fb0841059e1ae803e82a704f401f845b077e10b40b181671ebe3c7c316858d094e04f41c6830d07ee0d6417e845d093621b46298f60827b00fc22f845b08c2117459d88ab115204f40a98b410ada17542bc852912c20d6424d8403071a12f45aa862c8807117423088ab115200fc0a98b410af215b422f8b3b027a1754294896106b2126c1a8845b02e20e0c76b833d1ed9054e09e845d08c222a4455845f167600fc0a98b3d0822100c78d8351094e14a4484860a8807118422e8153167a178c58883af127a0214201845d08c2054c2f1845f167600fc1ac872b894e145a208c45f08ba118459d852d08220d4458883a7075e2bcc49e830f1edd104622f845d08c22cec20884b5061e3d845794153827a117423088a91156117c59d803f0c0e053c30084a702a6268c59a811d0c161cac06c81450e5f149c22f845d08c22cec0ae8185071a29cc49e830f16220ea4579472b915622a429384a7166a047430585e30abe29642bf858b1b2a2aac16185eb0e5e1b0c1778ad28c173de424d8359085d054e22e846102a62e8209ec45d08c2117c59d844b089a2d044d1813d02a70b2c569413d807e1174230845f1676112c226860b134611245888b410866157c30381530c0217b43968673027a3dca305c46108ba117c59d84491622112c5a0803f0866157c3038601167a0ebc2f4893d0e560214385840313f6182c59f857512c5182e3058601099a14da5b8c54d0a9e3b525aec72f0d860bba541cbaf1d8e3d824ffc58d1b1d0fbe30c83ef0a050fe6042817102d6116c31683f905f60c64186803f08ba10842538f7887f30fe421283868843222443683a90ed5106647a83af1401100e34681210a4e282a1fbc52d06320e321e2cbbf178d0f061b8801e86bb0bf42538b7086b73c7c2a7854b02da0fd2090c4a7007d033630986111dc5015e244848d06323dd201fc0cd07ee0f047b4846108ba00fc02b82fb061a0c4418788a91ef20f441eb85030866112c22680b91682268c090835b08ba11844548dfc8243118422e88a9029e38fc3468aab0c4214a4783880280af00fc06683c100ae0d6c76c405787823da41fb80cd067e117423083f1115622a41eb835d0bb20f442248b11006604841c68da30c422cf42ae83af0152015c49e412188c2117445488ab02410d762948387071a0d6c090c08d1bf900fe06683f707823da422d846108ba0bfc090833f077e22a41e283c30a520e1c1c6835b084e10640ae8171007e0f6a090c2ff019a0fdc1e084031ed2118422e830d06220c3c45483c30a52126c1ac868d02ba05ac0448bc70676) (ReplayFast.packedGroup 6 0xa0c7038ce905fe358c17e8d5d05f635545dd87c70f560a3410680f30f5e1a2c67d86c905520a9c1f582f484f31eec18187b8838b0bec76981c4841b083413d82790c320b4a0e2c6ed1ea2006c2458bff0f6a126469181d1038a35a46748631037512663da848309160a6414f849909d633a40e48d688ddb3d445ff8cb90dda1ed40e786311ad11bb617f8d6305fa35743f88495004a203c10e8d0f046608c41008d6b18da274420483cf1acd18c6241848b09d213ac0fb8a20835f147428d87d912b221fa079c4af035d0086429863101e6217c012801b0042004c37888490dda281416846f185f60bf479e46ed86ce3ca2318c96f03fa03cc42f801b0026009401086310a160b42318c755143a0e5c424458587c2104a079c84501e61e3417e847388aa0dca1f4c4e3067903ce429880d01e6216c318858512de1f4416e82fd05fe11740bd844507d211cc37686f10df628a44b0480d92de1f4417d82fd0a3214841c3884887d30ff44bd884a81e7268c4b787d105ba214c22e863502f611144b9884b104e213c08985cb101a25fc536884110ae212429086fb07c20fa4079841290af0bec17e8f3d067a1d5427183b710ad20364b9884b12de1f4416e8d2d01be2034510c58f1c0e3c0a4d1c96f0fa20bec17e807b00fa268c3aa482790a6211417d82fd05fe38fc224842914b6186c0b2838f1092209c162844505f60bf469f83751a85211617d88451e52288476f8856908b214c42283ad0ea9288642282fb05fa0ebc79e8754943b0bec17e893c93473cf442448c1934623043d44a058a160e7c42b496f83ea25ba4fdc2750375274617e82ff105238fc43549c397ba073c5ec48c1918223324ddc3a1076e227a460c439118126d617e82ff1d45268e4d1843f088a22e24d1c79f086e1e6a2c2c2fb05fe16142c1880d022e212a4b7c1f712dd25fe17f840107f6216c029884a92f70bec17f83f381ce0fca4b9c58d1e1525be4ac884910ae0e8c3aa49678ae23cb24acc53112b1258641385cb1c7e213a4acc2fb05fa023c1c7495781f616fa49ec527070d242608e8a5a91d70a7472a468185960fba2fdc3ef12e61a022fac5fb0bea18b2474c3710d191cbe091806e8e4f0e7c4f04723857e2a3a384c4bd0b1a39ea370c39914c1081679582048d6b111477782cb1dee1aea299c4f509ee18b2189c3130b3214ca32cc2c10c71191628985070935183e2f985f507b5182e2fb85fb07b50b5616a837107b5181e31a844512fd18064bd860112de0b2c5594601857a26d223fc47f1d2117e64fc83a1140117a631086130b81179e53083ad120d16a60bf86a88b230b8c043806d02e915e61668a988aeb2ad422c454f872e2b322a6c2fb06263c0424d454b85f60c4c6374537872e27da281c8ed051a23a227fc2a5140a0782278c37112c5136e2c683f4851f0a3c510446d8bd2118e38485368863039477244218b323bea102c2051979003600a800d00c1104607d8def1c0a13aa201c5450e2d0fe60b5815d00ba035408043f78b1e3c0a1f8cdc90afd0fbe4ab89730582259a1e2c4671c950e16240851685ab0f6c76d83d685a7058c15b42d1908a210c013420981460822167c36b196909a654a8a0a84cf1884627827e84ab13e41b142079ce20dca102cf2b03b7344c1188c70835b00bc0d1865f00e506362518517090e11fc273412f8916120c2734065891a121427340518926121428b40078922120c28b40039c9e0502000cb9f17120e141118b6f06620b7c1708001054a2e345168b61176e00bc0018bcb1b863b245cb8b69037e2f140cd400380020a945c68b6116de00bc17082df145a2edc1c282230e1a1a143348d8316d209440548b9704aa2ef2000c38516de0b7c1708001171a28b45b08bb7005e000c1288dc3000e2da45e586850cd2360a001c2e105be00045c68a2d176e0be45b78b61005e3a741c28223066206345aa82d5172e06fc0cd867d0d0a1a0c34886610d6a076c0f081e703ca13c400181ad04d2099c0048065013608842a88bcb00a204bc0ab86fb05ce179c168405185a601cc16785e702fa36ca001cb6f06622e5c0df82df05c2270a000c38504462dbc198800300a22e5c0df8265033a11d4000405180062dbc003802f16c1001e1c2822316de0cc4171819b03461c340e08e9b17962d6c29f85b509da017c0fe4003870a088c5b783310cfa1a4434f8003172e0f1402884790416081c00381a703b5000e132846d00060812028c67d078a11d402843c58d22375c5b040518cfa1a7c1c2822308f2082c04e8b6900a203ec5ad405185be2d845b7833100a227440fd809311d50e165b7833105be0b841718385078a2e7c11589ba878b2e7c1c282a517110e165b782df05c22e344ac8a2d14d22edc3918b6880ef00b4098807686b70b14546425585be0b8410c82551d2a2f2c2a18f6a863b030c1ed43159b160f420b3c3b713ed054e1ba832907be2ba20a7c63705261c9c35e85a90d7504862ba856b09350336171852f0c59015e25a831c807f015c01f846308c211745928121019a26741ad8153062a0c4c1c28ea708c6117c22e8b2b113622647bc8461164a181c0a78601077e226c44c855f1ba2163459883c5085a10cc1e7844b020a2ccc141816715990f160928dfd1b9d0e9e2c68e40870b048402b846308be1174595889b1132)) (q (ReplayFast.packedGroup 6 0x504010811b057e1fb209cc403092a009409c821d01a2060c4754139838a04e412283cf03bd100e06c83eb8aee37d21f3c3fd119a03440c18141023620d41f0c2bf00410ef6096818f0777115c1bfc79f07fa1e941bb87a90a1a0eac3d1437785fe0084164878105df15dc5bf42e7858e0082096c12d05ce0ff44bd8f3505de066c1a7c07106f21db2177c3fd1116114c4668263031d0b9e096897b1e6a0b9c441812f8b360bec19e850f025d0b9e45583ad06f21d920cec48309162eb209cc19d04860712096c97b08660bf417f8139025a22ac453817b1c7e112c41788b50b9a38bc31a82c510061abc05c87251bea157c2f6412d82720b9c096819b85fe066c1ef8c3883370bec61a412d85f60bf417f818f025a356c1ef8d50825b04c417d812d07be066c1e78c6883370f7c17d8cb31ab209140cd412d85f60bfc17783cf1aa604b40bd846107ca0f9c1bb8635059a01a417f8cb7176a359401785e50e1a1c5c33e84790d9a3b141a7437785fe32dc6b28245005e12842b4870c85df04c417f8c6a831f0bec17f818e85cf0bec17e82ff117238fc2258835119a0b140c7cd3307be34ba09cc97b08660bec17e811305ce04e4455889b12b21f8416e802102f20ddc50e88c50c7e0bbc0c7807907110dde16588cd08a6222c28688c50de20ebc3b6413985ce25ec09c8309912e0bce17d82fd05e63cf43b242f3876e2874456413985ce00841fd830902720bcc3ee886506ee1d841bcc05f1ea10dde1db81f7113d0bce4ac86f10e8e0edc50e87e482730bfc09c82f3058e0ddc2b883d706920de404280d70e950de617d82fd07110d2606b87f685e70fec21982fb05fa0bcc03c838910ca0c143b042f38c820b5c0bd811305de063e22f82fb05fe1b0435c8157031e0f8c69e413982f610cc03d82f3027222941db8a1d11a504e616b817b0226117c21982ff08a615c41eb80b9069219e42e98139076e01c44478a1d10fd0d2617d82ff07c60f9c6a9430982f610cc45086f112b21dcc3f3807b05e6235422983ad11210bce16b8a6d06110b9e4bd843305e6114c1a482e700410c1602f833e85cf0bec17388b1073e0e6445683e910d10b9e32082d702f6044c22f82fb05fe0ddc17383751a7a0f8c207830486ef0b2c16388d506db201c2bb80d7053e09821a4c2fb1156233401082d702f20b2c173830914da0dfc69743098d821c82183c45f02ae19e437d86e50b090c1617382fb05fe0dd41bb83791a7a055c1f086fa85e7101c095897b08b20b94445850d072a2312173c2fb05fa0bfc69d83df1a810b9617d839311060fec43183a1067e017c3ae42d387762322154c2fd05fe37fc153882f1c7e229a153c179022604ea13cc5cb0c6e17b20efc2fb05fe345c1ef8d14838b0bec17f8c9307be323a0cec2fb05fe31641ef8c56833700bc201418f8dc611841ef83e70c11045e0fc80608037046c1594013997209e4009801b1ad6045c11883cf18d9045e00d8d6b002632e413c818f079e0bfc6b180a303163d1c6368b5905fe358c051854905fa357417d8d5505e61b5c18483070c9601a461d401b85fe358c00981ff19720bf46ae82fb1aaa063c19381c509060bcc24584a10466006c63681171a46066c0ce81cd154210446b4419b85fe358c2a481ff038a120c245867d0d061a7c382820916fa09946b4841119d1045e07d81c4802732e417f8d6305fa357417d8d55031e0bcc0098d6b0036045c11f819a822f0bcc0c782fb1aaa0bf46ae82ff1ac632e468780131ad6006c63685450942062c1938495004a077c10e821f022e0a8c3fc83051b8a33ea0efc2ff1ac615141288d23054e077c38b42a78906122c2cd85a109d635a200dc5450942062c0188719013e19f434386d706120ef418283070cf60d24325401384f20f3c6368cb9031e0c9c69a82ff1ac6027c0e2801b0906122c00982a7093e35a45d68060854f2dec61d4279831e0c9c0e2801b0026018465c8d67031e0c9c241848b054e348c15484e909d625cc17d8edf1aaa09e455081f91c0d0aa6691849509060bf417f8d5d1ac635a420481cd0f7e0f441e989b50852035c6e9857e854f071417f80fb07a5066617f8198831f063c17e82a59aba0dac61d427b8d0217ea106cd671aba0db461d418f831e34d20ccc0d107a5063e0cc818f041a1fd43c08515100e098e1658020841b32e411b82430337071469180fb18d9066617e819b033235720cdc2ff1ac5066665c818f0332066c22a87f48337090c0688c6c83330bf44848d6708120dcc443418f9972088c0cd818f0cfa06640d181df805e30ea0ccc18f0cba32e417e8d5d05f63554245849f033212846b48d6b0a7e30ec6d2812f00d2348c2b98aa1000e381c1b3837512b201d44dd889a831f0bf46ae827b1972122c348818f093e12846b48d6b0a7e30ec67d8da500d2077c69181e31c0e2a820c7c2fd1aba09ec65c818b05fe358c17d8d5505e6063c7038ce9154212bc69186f50a8a15246b582531a1d063e34881e3031e33ea0cdc2fd1aba0bec6aa819b12b20dd43dc419b8446381c674820d1a4634d467d82630cfa066c0ce8f470942095c6b5426385fa357417d8d55092a009434886891b9603cc15182a504c60884687427b89e633ea106c7b5041a017c0e2420d85061ed40fe897b0f7608342718e6c841b008469a82e705ca) (q (ReplayFast.packedGroup 6 0x1424286849b1d563b740cd819902f606bc0c78011075a1dd42e687508023008c00887f305a2220441588930d5220420d7c7b7075a1d0a0ccc1950ff622243b580711851063e0c786411b361af435d86ab0e2a06743f4880510420664459419d888a17ba09cc00702d60e0c76783510a4e191c047829d011a06d414f8283010a18642e285d50bbe14fc26185091ef23b740cd81390abe16e20cdc73f0f3a1e2c3c3877f0f4e1e0c2d48794827304e44448851119605e42238e46827304e40c7c843075a1d4a09cc17b0d6a04be44980df875a1dd2012c4a30a2d00863238e7c8027163c13f4007802625ec00382ff0272037c097879f07a20f4c0d7818f0abe02e43fe88cd059a009446088b9033619cc39682790041066e1538020804b037c003812f031e233409c879f035e1ff416682ff07a602e41e8855f092a009417e8e3f106a087c6f6881b040238bc35886a71d960a1c3e1412f825e001c17f80d707a504be06f87fd025e066c2c180df0272001c17f83d10abe1e7c43b87c300420a5417d863b02f20b1c7a286bd0e3a2d242d3419b9192037e0978139000e125424182ff07fa037c3d283d107a602e406b81090afe26d445e82e71eb2174c35d802105a60a443e34199850e09ba06fc139000e0bfc06f83d107a606bc0c7877b0abe02e43c087a906ee008417e82ff03022a4414886bd1d761a9c3cd824d1c7e07fc3c48ded04021e1206fc0df04c60084163818f06d9037e09783fb000e0bfc06f818f07a20f4c2af80b9033221ec06f800705fe0f442af83d3017206640c782fb03360fa4469419b876e0e7c3bb86f11149066621c817b0c6a3bf20c7c00712cd037e0c780df0c8200820c7c0071e59037e0d78571025e001c17e82ff07a6066471f8a5b0852063c764810b0b8a11146f68807107a208c10080df0b0e1f2c157828704da1ac20ccc12f07f621ac17d833d067e138c02f88bb076e1da20c7c0b90abe0bf417f8e3f14b610a4764810b0b8a37b46e0866d0ce61abc39685ed100e20f46178822825f04e400382fd05fe1e5c1e883d30abe02e406b87f9115605ec0978571116a111431a82cd1dfa229c71f882f1d92200c6f68201102904e60038198825b060c0a0807982c6040a003c19b05fe001c1eb813901ae1ff4068879f033a01e4096818f045608bc1a78c12800f06740cd813900f217f41b38007038a15dc4648021031e233416583e70f3d071624a82fb07d2376a0cec19b027201e41b383dd025a07fc17e82ff10ee37b440d819d035e1ff410088351c7e392422c41af85fe0bba0cec19b02720bfc2fe845707ae063c3cf80d700420b1c3fe419b827201e41b383dd025a0bfc1fd819b10ee06740d785fd07ae063c06b89ec835f1e3c0bd81ff1bda203c219887b08b218d4131840713a237e410080b907d61fc20cec1ff1bda203c0c1840301a21fc470582011051066e09c807906ce120c24881df0a2e063c1dd80790272120c248836703be145c0c785fd07ba0bfc1eb819d035e01c40cd41af81ae0084163874a833b1bc401082c705ca0d2203cc2fb00f2071409c819d07f606bc229887b089221ac2e584550f1e044c1ee887704c605ec31a812d03fe37b440780df00f210cc50e8865074217bc3ac872d03f2395c3ea419d80f204e417d819d10de14fc50e889b06060aa61998d56833b077c03cc1af027204b417d8079033a0aa419e82d705e611841ee81ff086621dc6f6845308aa112440d88cd0f3e22e42c386330b961bf438a82630c6617ba16bc2d705ba25bc3f042a9827204b40ff83fb05f60bf41cf83b7067a219479e82a880f304e409681ff08660bec17e88c507fa0fec467887308a611542248ded11a61e8c45d881f0c6a05ec08985cb05b6037c19f805f0ee201e44dd419d833a0c1c3f0812d03fe0c2417d82fd1e7a226c1cd830510dd0c2617984c505f60bf43b683a311360e241c3816b0c420c243838f5500410c2603d82f30cde07b40d28281103636843e14307833a256444d830707461db2183c0830906122c0c3809900be13a2179c51b0a3a226c4ac87e0833b06bc09c812d03fe06741db82a98c7a0ff421982fb05fa1dcc6f6845308aa11243a787770e821da416d80df02f6172c089839f0ec201e61c4838700f21464183419d86f206720d7c13908c20f7409681ff05fe222c1fe83fb1122218c6f688130b0e06bc2b883d70552138c44783b70eba1bc4172887e85530bec4ab8340835f0bec0d783e9111d06be44588950c6a07fc6f68813035e0aa422c840301a2060c3fa82011c1620b2154c43305fa0bfc71f844d105a1e4c1008f170fea157c5bf413992f604e20efc2fb038b14fc19e4139827204be45881c5110604bc43b413983be1e5c0968433004204e445a845311560b94184413983fe04e43fc82a91bda2052154c63705960bf417f8201050a20bc7788e3f0d821aec45386730e2a172c15382350bd904e616582ff0aee0f5c12d80b905060aa47298ef0825b25ec09681390f2e077e22a8883038b22ac1798393112d04e609681c50272077c22a84571129077e3c984530f5104e6096818f02721e7c1bb83fd0f4904e60e2818f0bc6115406883e71bea22442bb81390fe90716096818f06fe0ef41f381c511aa03440c1814102360f8441c41c5877a04b40c7837f080604e440380d10306) (ReplayFast.packedGroup 6 0xa2c002807100d61052038c6e90d86366c465406b8872232a002c2a305f61f241738821032a0acc08d87a7068a006c0d38193000a331c63c8c1b1b963754038400585f61f2417388210036069c0c98cc905f621740ca82b302361e9c163880505461f241738821068a006c0d3828b0326372c279806b0d2e198400282fd00e2305c60c8c271cca095c6034071890a124c01780750a2e224c0fd80710ee90bf60c98c0b18ee320c0988257188100161518dcb0d2219f434a86a30d2e198417d81950566046c3d387c905ce20841a2801b034e049c0c982fd18ea302c002813700ea116418142fd832a064c3868005005e305a17dc1950566046c17d82fd05ce0bfc182878b0516006c0938799034e042c15a85c505460c241a2879d086e1bac7768e2686131e2c164877f032a064c1a48c0b182e305460f8309183213cc03586950d223994351867d180e095c61380050e190d263c582c900361e640ca819306920d3c01783591996333c0338dd708ea147c74181ad082e1ccc34e86e886b3064c6e58cc8869f064c6398dcb18f90d26348867d0d2e1984242849303260d2401786d100ea33b429f85168693064c63d430580360654159811b05f60bf417382ff034e0ad42e2812703260b2c426843f060a0c1c63d8193183a0b2c166801b005e0d04287807510aa198428e86330d0a1b44386846c8683121424988430a2e01c40fd87528613064c60a8dcb183d01d600d81e303260d9c28781fd01223a3403a806919950c1e0038497090a124c24683c0860b0b2c093884d087e006c0ca82b302360bf417382ff034e0c0e0c98cea85ff202c165878285fb1ec4165877885f7006c17d82f3034e0bf217dc1950566046c15a85c505ce049c405881705f61e0a17ec1950566046c15a85c5024e1ec43de877905f705e421f8e4685e7064c66c42ef82f2391a173c19503260ad415986191de90b962318d8885b710cc21b87bd023a051a16bc28b1bf62062169c29904df06540c98dfa8037006c0fb826e84f31c8c722827885a318dc5478e451066049c45b42b78726230a157c79d057a20ca137c2af003609bc16882b711320e8c3b542d1803609bc3b7889d0742230a15bc3b7073e1d7a157c1f500350a9e7aa870f1d790a564e18bd517a50a1e0b581f284f31d9c093875084df023c29884d2849b070c618401b8fbe093413c87cf00361df40bc81950596111413787cd056a1714723401b8fbe006c126850f0fae110413cc50d0fd1006e00d87cd04df09343e781fb0e8a05f412687cf0a1a1fa415f85cd1c8d076e05c823503b509363f1824d0fbd006e0ca801a849b0edc126874484db0654242848d1a1614fc27341db832a076c658418f99ca32c40e08bfa824f049c0c7424d8fbe07ec3f1839f07621f6c70f87d2843f14ac0f9420d800e15c430c85d11d4907165808989087e2bda00cc58b09850046003808d011205c423486470a4e004400c84971e423c7c06583d68033004400c850f0389077e31b8eb905d507160038085011a02240ae816503be050406580fb091a0d0c19181c483bf001c2938085011a05c423485af1b6a138c26c84df06460e1c27e801f1eb63c4c0e2c1c5027304e476941c58eae21b41d6886080330044042816b13fe071400c8d90838b05ac76783190337001c71e4011800e0044293816b08d2191c0b880531e423b3c18c829d053e052c2c6862d02ca14340e2819b1c79071628082b30bc106be16489988333116418f40118a1a143c0084139866a0ca45fe40118272149c046808902e211a40088db509c61364191838709fa0d8a008c0070272059428485010332186478782b90021066600385270112191c042850106c60e1c284829d053e05c40b5815d02ca11a431681990bb60acc0ca821d1396126c007830f008604020ccc62d0bc23c7c2dc41398a1e001c09c819b033206bc30c85dd0bb23d6c14f829d0bbe023c2e285270c8e02340da8283010a16e40ef84330242130c18781c507de08344c988e307522622106c20d0302391c1268998841b236c1d68976838b10cc2af8177041a087c0e286390cb2098e1628a36843f1ad41be824d043e0fec589424d874a0eb449341c5849a071453589c514de0fec66f424d843e0ecc48941c5845e09340d381c4849b0eb447d422f99b60dac60d420d82ee25b4106822f122e27645388a0f00e2335a117c2e91c8e1af45a08ab1151229943558a02841b2c7c7238ac283bf0a0c003816508560f342af8527011e02340da80851c7a130c18781df02ee08344b68d37182227ba106c22f041a34dc221827b1846273450381a714d60fec537422f843e08bc13d8a3105822a32117c3b31a6a0fec495421f956e1ad457341df87de34dc4c088dd0766264a0e2c3ad11d906be0038139033606642938647011a02240b8816b02ba0594234842f0c5a143c2ba80271bfa0fe40808709070d05de0bd817902ee245a0ccc1650331066e09c8165074e063c00881998baa112c217418f832a177c15b4011853e0a74042819b010a063c047808d0112143c008418f82f205dc3a940119dba0a7c14e81b5031e004403883ad1836303429f8c3103861f020c7c74d0ea61d243ba87510d521d8a09cc0070a4e191c047829d011a0a7c1418085011205c40b5846906a20d641c18ecf027218b42c585890b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x374140858f00ca049c5f3412f87561e82093ceb700be21c44304075800a01440fd851500e9046e28681fc80d7117400d82dd032a064c3208e150d821ae40ab806b0df103b60768851007e043e0388bea81db0014286800919ea0af43ce80df80e2043205dc2331cd501d63e283ab0f6d01c628a80048013065400285d710660024028c01b03c607f401fc50d000900260ca80050bae07ec41b83ab0a2a20aa002c009000a006c0c4805106ce01c405d87b10f921eb40f5863703f617343e2851d01be1c840bc80750d721aec70c803f0d5e28a438a84a90bd6127409340df8f921ec43e0812f0302391a03ac43f00e902ee03880510012001405d812b1dba037c0fd836705ee006c0c4810f104a21542e681110a3a18cc08d8407087e03b46c481550992131c396872509e61adc35784131c5e21442a4839f08f61b3c1a5411b81220d9c428844502f6181c6fc88011cf200b425586d4821f0d9c087811a824f0bdc2e68e2f056217ac2a384f30ca639e208dc7210d761c5435c86af02f218dc17b801b031220cc46182d10b9a38bc158851d1c3210fc2f5854709e639e426484c70ca5043e39086bb0e2a18dc1b3819d088a172c2e6883710620e7c350844919ed037e00280bb02563b74038801b032621740bc81fb11a2147470c84c5099e2f9c02f8878817701440048345017611cc3d340bb80a2001405d8edd01be2094161890d0fdd037e16482bf046902ee028807100120d1400280bb032e037c41288311066172c0c081e11c8d037e0cb81fb01be13141b9843301da18dc567810e81db006c42a884d0a3a049a06fc5cd032e07ec06f80ed0236054472340ed80362154428884d107e147431980ed099e0b9208dc01b0c6e060408788c310da1afc28e84cf0e163d5206fc19300be2f9a05dc1fb0036064c3c587870f42173428e879d0302076c723407180a2006c0f1811a80a3001405d80710f621f243de81eb0f6e01443a1817d1c1d01c605d8009000a01c4028c1fb00a101c6038877501be224a038c1ab00e2093415f824e849b1d441d6883280e301c442141ab8036078c0fe8345035620ac421875b110a0454444801b00f600fc0be82dd0c6e38b436081570d6e0ecc1d0843710c221f46288527070e37a418683e3110106ae1a2836b0a7e06aa05dc0bb10860934127c753075a2142126c84303f6215408ec3ab10a102ee24284930a2e02ec44981fb0eea037e1d688ca8177001400481fb01760d1429f80df06d606ac76e811d089a38920d5c193045e093460640df832620ac038875b0b9a05f472381ab111102ee3a187b7075a1f02035c5811e4900260028009017601ac46582bf106501ae05d8edd0036078c242849300d610cc06f81fd1cc2047428b81e1057e0aec486880483c320ec21b883081bf07ec28780710882037a038c893057e20aa035c0bb03c207ec2878071057e01aa0f0c0bb03d6006c0f181fd1dba12142498517032e078441d82c9046b24343f541e1857e0aec45f81e1100907ae3e482bf0f59078615f85cf1c6e1ba436186eb05a6208205dcedd090a124c42e882510a20b0c3f780bb03f6243428b4197823a113c73040bb8036078c3a981fd0a1e0eb442140098012001405d885d0f162094428819701db006c0f18433086e11044268843023a143c076419790ba18d42e687b10036078c0c98a8f0e5a1adc71b884d023a11346708cad1cc2070c0fe853f1a9502ee00480bb0f4e232c0c087c90036052403888d10a3a12140c988d109e2386466d81c3194d02ee0048637021e1aec38a80bb025e006c0c981970f3a060422087910a1e1e8428e81db9c3213140d5c46b19bd065e31b810f0d761c5405d8151886605260688148825f006c0f187790f82110416d87b7030a046e28781fc821f06540c982eb1c2a0a0c16b87c0817718dc0048005017617ba086c7a107561e4205dc01b03c6172c2e6883110661e1c08e80bb0a1e113c076ce6103f902ee0c08637105601441d681fb04f101ae41583ad0ea10026002801b031204ac76e806b02360544088810f021a20943d6873b10661c8422286bd0d721a9c33782ef0c0a17242e381ed03d6069c0d581a903c2202434b80ed04de0b4c004847b05061fac0cb85630176093a08dc00502563b74035819302361acc360872d0e421ec441288510b9a38bc31a817b088a17b409781db0fde3d242b0880b07ee21620edc01b03260b4c40581a719b104be2af8195017208d412f87ee823700140958edd00d6046c35786b90e4a1c8441288510b9a18d40ce411b8d6e19cc002812b1dba01ac00d81e3090a124c0c48193025e1cf43d8882510a238bc15884451c6a075c6e0871f023600b404e884d03fa145c42a809106ce0e7c74688470cba0d4432581a919b504be33981950e421aec38a812f106611146e080b90be2157c12f87eb18aa076c645412f8e421aec38a8e2f0562173431b8075088a1f042f58075088a111c4448193025e1fec100856110320fdc463412f8abe05e400d819504b6143c17988c3034e079c70c8819099a0a6c46341278c660b9208dc50f068101d639086bb0e2a18dc391406b8036078c03588cb00e207f446883b11c3e21e2038c1fb0a1e04ba035c8a311960e841cf877503f62342002c195024e0ad415982e70b8a042c08d82fb10ba1f2441088bf0f4e) (ReplayFast.packedGroup 6 0x30626280c1040500de01b859b04de2e041938b7301832f241a38ba30d32090c0f64037806e00a412b80c116e500de1378b8117920c9c0d581c9006d06ae219816f08ce188c23282a1050203ec117403796e62d7c01b81aa84df2dcc311816f086609bc1e98ec3050200a42da82a10183119c2198465063e026c1e98ec304462dac5d18b8f006204d406086650cce1a4434f8683034611d423b84ff17150a461ef830a84df04cc07d833e84b711940e28daf087210dc4c641a19d660f42014c0290946096c6c980fb03420c042198235067e1224274425b8a7e00a2104c4691dd508061968b5e83432ec4014813380fa10cc2328469096a36dc00a820680532e045e4820108662dcc0e18bcf16ca00a409980b904920f640d08ec30411093e47388e1086e238a117ceb307a507860f0898c8393069437b81c916ad07b60188676828f0f7c1ba83e506f63c5420b407d88ca08bc03e814703da143412d824e828f10cc0b08169028d07b603e822f086605840b484651c4609b203ec22f086605840b4807d153e07b40a3826e83db05a46ee407d845e0a9c5248469161601f449682ab08ce08bc58882a7149201f449682af163a160c2328b150b9e0b642348b0b08b6148456182bb02fa0a4c31d860d05d901f62328b150b9e11a45858467162205bc31181fb03ea2c6c50d8ac313de146c03e82bb0c7e0a443568ebd14fe1ae433786af03da325c6cb42af845e11a458582af0557286c0fb82aa855f08bc2348b0b054e29242908ac313de0aec148869b034a069c1fb8a7e855b2c2c155c3a316350a9e219816102d209e475f826e84f3187430a8ec084df08bc232826d163e2c5421f899284db09ac4cc8437132109ae21c84451631096e1cf899508722c5a127c22f08ca11a45848b0b0872263a126c135174908d618a83da845f3ac41b4836f16cd082604e8b8e8403127424f8b7883d715142a381e99772079e7618b8e83cb0cc45d481c316d907864b4897483b7150423741d99286299a0ebc089011a043a0d6ceab044106ae205802b1d1101e60c18e2501a201e2025c04b1ae5061627084dd011505561e183d08287061422a8155028506a60c18deb028106760d28aa3096e030a0cbc08d004d062614c8e548227044c6f48eed1de106061d18ee682f312e472c4007800e19120abc00712390486003812081d7001c0754003800e000a0aac0071c9d05460038f0e829b001c78c412f800e14a2095c0071469049e0038522823b001c38d411b800e396a088c0071cb9032e00380ca821f001c6fe40ed800e3762071c0071ca1037e003872881bb001c6dc40a3800e35f2013c007004d022e003849a810b155c20d83c680f701ec43a886d07fa219a03dc07b08020fec457407b918e0ffc454405182f6014201fc481007d01d604288e880e724a4485407181c63792035c00703c6006c0454065950e0f6a028c6350ddd00fe2448f3880470e4457e401f805e1a4a004c2bb05810016002850d00e201ec002803f00ea007c56380df01220024028812b0036125c0ca8023032601ac6638ccd18f2306c66d81d903ae00bc039865d0d3e1b34051842101da0f1c0328cdd04120d34118823319c231341e78c24814701d400f8051032601ac03880df045e2042035c075003e01c406f805101463034653806b06d62042035c05101463214004819519160ab4155801b03ca079c03a801f194e303403880dd06d622240c0806a8147006c0d4803f00ea001400f8ac701be024400480510256125c0ca80230312064c0df81c3021e108407683c700ca09b46a28cf918620be405181d7005e3a3a087c01b1016207428e82a681db00fc00281950326163c14084571a19037e004801b01be075c03a809100a200fc0958005032a064c24680ed034e333463c8c1b040206b424f84a119c6369c67240ed80e201ee3e2807b0f6d037e03a800900a200fc002801b05ba06540c98cc719e62e1c0d3826b04ca1ec43e28ebd003e147431f86b9158e1be42e787bc80a3014400f80050a2a07ec0ca85d701ba03b415d80df0a4a0434087889d056e2232087c98b11120e7c43e410d810a1a32076c83710560eac41940df8ffe1fec1d587f2803f001c002803f0a2a125c2428493091a340c00f84511cc1037642a811d108501ee1d587c080eb006c0f181fc807f00fc03a885501da214203ac03f00ea065400285d7055e145408682bd106e0eac4154075800a01ec06e80750a1a001440e83ab0a2a204203ac2f301ba006c0d3807481bb01ec40c80dd0036064c60d81a70f810376002801b0326145444487c1034e0dbc1178ce108960c1a03dc005003601ec428879d02f203743b581fb118614743e08e19098a1334463858f1a55037603d80711112001428683af118501ee002807b0a2a065400285d701ba20ac088879081bb0eb406e81110e7e07ec09740dd832a00142eb811a80f7006c06e807b01be1d4c0fd810e81db01c45f440df8036037403d80ed0e7e07ec06f40ed803603b406e8e150d8219cc35c86410326079463c8195199a053422e800500e2049c22183ab02760b4c118850d0ffd049e0c980ed003607940ca8ccd03d200142eb82dd10560ab437c858119a9046e3a881fb075620da06ec0050036078c03a811b08ba06540c9800500360b740fd851517d6060470a86c102ae)) (q (ReplayFast.packedGroup 6 0x3d5a06cc02101ed030e0108554815f008405740bf80422a8a05ec0210e6d029e0108db4814b008406e40a18042029a04fc02101490276010862c813700840ba407d80423c84770407b82a216f2033c02100960c8202bc43504d900ee2448553006b38c4140402b961e24c41d08b1c80432f04010846908ce00ac1938ead035500a6244848109d100860108035179e015c23380290b462e6401d8299008329041fe8a3c807700d45e780290b462e64015859f1792008407d83d708ca119c2cd8e81078e003c00b806113c613b46f78b8103f200ec53c81a7143100ee1fe8a17034e29da014c03500ae05bc30a81610c4600a42de8f0d020500a601a8021005211a4233802b1d5a2ec45e781eb16a6015c23280fb07ae2dac1dc81e9008228fc51e8a3b007628ba020c035005603ec1eb83b903d22dac010802908d2119c7568bb1179e07ac5a9805702de05842328e6715de2be457a8abd007700ec320809d00ae116c388869f041604542e781468053015c30a862315fe036c5204021806a2f3c0f5802b00ae008402c8029176201045e4849d0b3e159c5b184048053019c014403b8ace12845b940298056017c0108035179e013c02b816f02c211a4529893513ee399c06b8b3107ae2dac0c485a30b3e16741dc8bc903d22b347538def013a05f45d88b8105e20bd435e86cb0d1e19ac37f81d4804300d401586150c4611a401485bd0b7200847538bb10056015c234829f00be019c1048adf120500a6015805700522f0c0b7816108ca11a401d8ea71762017c033807b07fa0f7c0848b2d1272035c587810308aa114c14189a11672044c568407b806a2f3c02b80291786119c2328469164e24cc5918a510b46115422980d713362ca41eb83b902262b2a033c02917860dd41f68bb280772f2401a8bcf093a167c0f580570ace1c4c326807b0a6a00ac234805f129100d65b2802917860f245dc83cf16d6027c016806705f2015c0b78161020602fc332866716e61b5c341818b0c9600d45e480c303861bca01ac035178200a45e183c9177200ac2348ea71762194401d809a80cf019c5c5402b97822d7c0158029178605bc0b084d7020100ae19a807d00ae119c5b984a1005611a40508b8081270cfc25a84e680fb01f419a80bd16ca015c0b981610126026414f88fe817b015c0b7846702c2040406b8a3d14820ff4084402b8056070432b40a19c120cfa04dcb8f1d422e0202bc057172a2dca02bc057179e2e8c1228b7280af00a42068bc280730cbc02b402981b200a4311816f007203cc06181a504fe2f245b9809b16d602f43698bc10b4a035c0848227171d026e01c80f301862f245b981c3093e2e7411e8e750d0a026c3348d8d014103ce01c8bc916e610cc06c81cd01e602e436c81e707b103ce06c8b730866119c2328b6b01e608fc11381a1172103ce01c8bc901b2188c01486150b762f3c2d08f0c817b00e401486150c461702050c6ff017a027c1264039826600e45d8404188ce11a40504039805205bc0b081030072362c2448623005218541e685bd006d00e65e0843307a60f44014816f0c4600e413e8ec90c3a05a415c4039808210cc1e983d101b203cc5c083270da637bc5b98bb9171e2d7c3288039039600ac32d86da81e70c9c0798bc105222ee2079c43307a20f4c5e080290c4605bc0d2827f0da62e3c363864f0d961954132865101e606fc5bb40a1896a0c9202bc3df05223a1c739404181b22f0402b832900822f0408b80290c4605bc13f80a11cbe29f409a40a181a2096a02bc1171782010402b8b8316ea06fc050813588ce278a050c0290c4605bc13f86150b7a15dc1e680a0822f00a40b0816f0205041e29f84ec81b300a45cc40a18da62dcc014862302de09fc5d8846717022e3c5dc8265044e0f7c5124041896e036427480a1005210cc0b784670c4611940208de71c6209f408b8eb300660f4a06cc4a502850286014807d82de05840834029805201f42338469032101f6014861d0c561854050819d034a030c23384691c1201f425285b51bee0cfc0fb8e30814300a423384691c1201f419f843301f60f6a03ec13501721a6401480d916e610cc1e88ec300fa02845c8822b175502861198b8e80fb00a406c84b7028613a403e813501f6028423282011e75050e2198481046903660d280d9018501f6285807c826b00a40d28433063a0f6c06cc4a50b6a3082050c0a101b200a409a843313f904d60d2862b0c3a18540ce80c30afa13aa06cc467005210cc315861d0c2a119406c83db063e067400b8299037503662338469005238242198257046a122401b833c8143119c23480291c12185431185770b720a6c6f7833f005218542bb86230b720a6c6f780a10bc610cc1ed80d90402096a060c4b709d10286219846702c205a413c8ba3018202e409a8145014226944d98577136e0ff45e040c181ae2daa050c43308ce1194799825e80f70d1c05040378a7e36ea014cb731782072401b80c11792015c01485b508ce01ec0a1816f08ce058423281011b220f345dc8bb107be2bc457984391309050e03e843308ce119407d84ed063e003c00b80610286142c12d41c9806e03045e48bc100ae06ae1948bb080af119c2348056818300dc060866308ce11a45e08bb106723ab45af40c1805200dc060859b0406070c23389e31781) (q (ReplayFast.packedGroup 6 0x180403484cd0347068c54b82c515b90b261648abf059a25d201ccd61198231f46488039197d08c61188d04841716cc07b820a838733a465c81c31ad10d5e0f8828086ab2a9456482bd13310b2616482c7131908a61148d3480ef247c6bb8a4680d30b3c30084cd12e100be017865f17ea301403b80691ac2070c6734353875e28421a7c34f075a0e4c48a434f8a9e245a169c2d3069e251c1d18b32869f0e7c1db893a843f121c6f3821e869b32e42358cba8697007c65141af835e28c44ae82cb149d082e2f0820a867300fc110425184a200fa154c96d075618020d7c1af15920b344bb41af858e06ba14dc2a905360d2c19c82ce869734c41b58c2c803f304467a801f1859068e4b8897c805f00bc0d143498bee17cc126434783e60d162988f4286830aa414d833997ea070c1b58d6086631cac3248116865f0c3c1a9808a865b0e94597431d87b60c741eb432b88fa3832169c94b169e0e8459b40ad815a0b4a194cc5f193e08c4680432383660062190c11706150c7e084831f137e1334521431f89a22702177c2ef164227c426589f2863b10741e343158366001a189c4a30a722a4c7b7430b8ae21caa117c4fb045d0c0e2248d9882630c0c09843098792081a183cf5d13e20ec44f7430588fe1caa181cdab125e0e84586430186020ebc1ca89028603241c1cb8a5485ff10641d683ab11ed0bd61c882f485fb3bac56f8903073e241217dcead1cf614b408642f981523d0217bc141076e0e7c46b891485cf292c48083b714910ab623e8e9884af16cc173424d85c2095a075cd270b3e34a2018c45901d610bc037824c805f00bc0188c0882630ab4496402d826200b217acad715c101961eb83db00ca0f1c225802485e70b2c5454155889205540034181933e23941d089ae82cf3ba42fc8ee90302059a178c12f07190bbe4ef8ae5099a2b8a176c48f07090bae4cb8627099a17fa116cc8d188e08b465142e78b5a045c09042e587ae097c05a81ad078d000e0028002817b184405e40df89ee037a01dc55b007509ae221826a842715440d6403f891e00fa0d2c5db042502fe0d280be85ab13e416a417b82f61ad216ec31314cd03be2cc80ee81bb13d406e4235922608d456142db91e627ba14dcce706d63072122cd8703663c22121c243048a31820a0c2db05ba0b24165895e819700140658140838b0a6c0e242dd94660b344bc42db93662b641638a6485b3116420e83d685af34941b78c2a85a702c404d4241848225b2109c21305690b464a889eb05962752120cd9f04810b3e16789cd05960af44e942cf92aa25344a742c39892319465582311a0d098e1318a26801300242bc42c183c20b2c158c2bd1539069e4ea8a0d034e29aa120ca8d12ee0b1456441d187a602bc18f4085810a0f6a0e7c95b145e0b2c52341cd88360f5a0c9c241013901461628050829f0b240a7408382a234aa024c431030e01240418da8817b064c30c82330179072e0e781cd195e072c5fc41cd839a07445ef41cf9a3e32640e78bec838f0ac464c8c79038e32ba158c2b1039a06fc6714125824a047e08f811a857f034c036811a817f0cc405f42bb80fe020408741d983b210820efc5cd03bd07166af8c3c82f307140bc898d08722bea15bc12502350ac666881c31a3d0abe6568bf7039e352a155c489024a108c013811f1b7d049609281230bc10aa61678c0e854f097c705822085370dbc1b48c3685130a246aa832b1ad10a2619482a880970a24025429797de0cdc693409f813e02bc1eb425b830e096a149c06d01d60d92147c9df14262adc570816f14e9012e0258109052e0a3a042c08507ad0136346804c852308cc71d428d82d60574081428b81ee044c1eb406380c6111421b89a884fb188430985bc84f312d479b426f82a216e2136c0f71bb509961aa868c80430084191425b809206d212bc233013909362ba8026849313dc2ed808a84830f142ca808a846b0e8456042338b2e164c045422b9b5608aa00dc1e3003614bc29581210c0508be27e809c84570eb449b420b8b5a16cc04e420993b62462100c2010412353c2d18d46841316842d28d488283060c0a0420382a216ea100cd211a3e167c68d41f9897e27ea0f6c1a50662030c13b8117011507ae690824918b907a62b78260814b054405241e784e239fa0edc241196106f605f81bc83ab3aa42df84a702a1074e0548026839301b404d41bb81d610b2016c02d0cd219846f14013802609fc25984e480830104084415382a632920d5c0c30439068630b86250b7906760be819d07361b820cec17d14aa0ec452941918a7a3c8a0c5c8ef074227820b7c28b034e05ba09bc13707dd0106020840107fe29620c4c111004e0f1c075835700dd05f65218a3b073e29020bcc445086e261a0baca4d073a0ecc4fb4173894613c2069c2e101ca026a063c0c701a601aa041c1870106026a0b7c1d31306366a0b4c16902de23bc4f28f6f0e4d05be1d8839b11ea3dbc4fb416993ce280447b83991ede27e20b0c06b03e501260248045013503a671c80e9078d037e06f8024828f048c04d41458c4212f4086832080970a244dc8109051a26f2010c0210095050e0108178826b00840ed41338042164208bc0210a65045601085f4819b0084066411380423c8207bc0211e3d03ce0108e1281bb008453d40db8042) (ReplayFast.packedGroup 6 0x1428285110105014e00c815f006a0014282851101be05442b88d2b012e00a40c880a7022a183c2ea83d101560f1c767816b05e2156201ac0050a0a144406f86430ae214542f18019064e083437386c502ae112c22b8543067e057c02980350149040666c81c117e500d60af800502a2166c14f829d1e2203bc0fe81e306ca36b41a28015002e059c0988301040a028409482a3006a040411a8dab058e0602080ccd917e607046514069803201a2057cc95015d03d61c6808904a9037e00c800501be03be7a9818701320aec08040df803201a400281fd0ab20d9470e8d7b036609cc7158c7f02ad03362ac823306ca38740d98f111c5502ee30984c2815f35e457140ad873e237a04fcbd7017500e64878c5b153500d601a84050dba1b7c34887130072159423a84a103ba321a04bc4a3059d023e19a8333180100fe1b2803e809f013c5734075896a36b425181f11c12014c346837101bd01a61a18dbd067d014e6bd81b90499013e49383af160900fe5f38378807b0ac455f403b80a635fc150402f81ce0fd4308802e807332f460181c119dd00d65ff8ce9038232e2017c6190c42064a00fc3730702081a00cc019003e0a64170800503ea025c04a80fb01ea0a74095802f094e00e42fe847f0e020cac11980348073129c17083f103a2182c0168a66805f034c170809f07ae046c01d812301de0c7200fc01905320b84002801f094e03d414e81fd005e11fc380864904da08cc1ab402f894e141408e8348803f03ec00c81fd053a0a6400f800d06fe0b54066401f81f60f6c00c80fd053a03d4170800500ba0164001801f03f207c40d981150c9204cc1458006803f0f6c1eb82e1005e04cc28885050896007a017c5130a0e112400fc2dd04663acc1404019800a006419380f501fa03ec00f829f1e0a00f404a8055005e0a2400084a70af615bc324803912c6051419840398136015402d8507000e277425e814300720aac1e9401f803203ec07e80f5000a007c0478095054216d42d985ad0ad615c4144800104ae04ac04d8117028612e4092820a8073026c05782b7013900b62b685f30286055a00fc019064e03f407a820507b60b6404a805b00aa0a84001801f0626067200fc327000a180c1448e690e1204ac752845900ea067200cc04f007a02440fa8097012a398c07d80f500be016c02a80030032088c14f8f05005e094c253857b003e258c505828f021a0d047b1401f86ce141c01c83a309e2007c1a581a700d2320200fc01f005a0b4201cc03919460d3455c4039803e0b4455c81c308d62f82017c00504be0f5c17c803f1cee08840a3811a803300f407d809700b60154001805f03ea398c0278283054200bc2af84a70b6a16cc2b881cf007200644b18a0b064204340f28f628033017c04b805b00aa000c2b881cf0ad602540028019000d00e65178a4112b605ec52340198ae215ac253805f02de0f24278805305f63cf400c8629015a08c41618ca902a600e20b7c3d3029608c4116402f840a0f6c5178a23148626fc5208a0902de05f426283ab0c0601d451c402d980a00bc5fa802d08ea11dc24f86970d4a344427f8cfc807b023c07e81fd007a0d9c0d684a70af61cac4b1821f09ee07140b283c9155e37820d6c03d06ce023c07e80fb053e097c17c803f054e0b940d6800d09da35bc12a82fe807b023c0fe80fd01ea03ec1d382530ade0c241b2813103fa001425380ed00790c266bd836f06d900f6002836503e6059401e80870ab20c0e02e802706060c2405b43a783fa097c01f82e51ade0d9409881fd06ca00140038e010ab10bfe1a082fe854f001412f83d707b600fc51682e5054e06b422c81571bba058c6f8408f811e0e9c0fe82e3054216cc19043a781f60b66102808f05cd04ce1ed83d7055a06344d682d908b20cf4013809b077e022474f402581ba0092047c5070a26145407e80f501f60014047845506e204cc1d382a0846308c463143a78b6a07f41c5855907160dbc1668c1102cd04ce00280fb01ea03f428a85130a0e023c1b8820502650e965218a41076e23fa1d1c005056a0acc1558248826707f4066c38b05f9023e1ed8f2f06e60f4c2d985ad024207f41718133019a1094103808f1c3a0c640e843218b5a0c82102c3d7029608121cec18111c60e8c4ce439b8c3218843128192873338746bd836486ff08145c282f786ca1562147c2ef051d0b9e17382c18582179a166c2d305fa0bdc166818086df37bc6bd833c852f11f42438489143e0a420cfc37f0a7e07ec002850f033e0a5c2808509072e1ecc4e483a906dd067e29f80050a0214241cb819f0686271a1cbc2330e710e4e0a083b30593235c47e88da839f0b240e7418b87520e9447a417582ea062a0cfc7b30a6a349c64d849f07262f5c0cf405193de27d44a98051139d0e4e33f864d09aa12b4669438580d6026a1c1c43f16890dfe002837d8a7e14040ea434f83ee250a11ac34f04690dee4f783b311e10b6e16d88f30a6e23d20d1c97103450de647789e10746279a056c0ad04390dde11981b30e71062e0c589e486eb05746ef436f8a0623e2010c4b500410db670e855886cb14c41b2436b93be0da647783ad13c90cde5ff83371ad10d9604781f286b310fc49f42cf896a13a2058c0b1057107ae0f58c9885830ebc1d58904834f0b040d34069859e)))) (q (q (ReplayFast.packedGroup 6 0x40c0ac815d00de009c05b8551000e0614076833d098207ca04fc07b0062143c0fe85130a0e00142b5812101aa03240c280ed01860582047ccad1a12089c68e407b8062143c0fe85130b7e01ec0828a931c3a049203dc0310a2a143c283851303fa00140a8827d1ada16fc26e81850b7a18bc03d814302aa023c1e880d51d66027c11282fc80f70b8c002843306e20e2c09280b9018a112403d80d501920f2c19f816100d615746f380d903fe085c085800905a602b40bb86751006172c5538945073e2ab2062c2e3018a060c067813f029a0e12061c4c1067901ee0808067050e31fa018c031000a01ec2a0850d0a760df405ac00104d901ee018800503fa030c18285f30bee01ec0ab80bf016901ee2fb81fd05c601ea061c0310ae200c40fe84a712c603ba046c53f03a901ee06f80f68063001401885410a121434280853f0406023405e812d00f60422046c0310a82142428685010a7614fc00282030192034403d81090186116404680cd825e038c11d82371989030e1128eab1b0a093409e407b84020b240d783ad028100d609e811d044a0b7c0614031806a001401885050a22190c03d403180620f6c01a800505da35b413e81fd019a047417340cd8b1e0fdc71d80cd143e00cc6e382b880630bb401a80050b7e09f46b6818502e6051c082812d051a017402c8030828f07f400280c901aa01ac0b080cd043e35ec19f40cd8b1e38ec06d81b1143e08540664145804a00220a1c0af1e2104f670b80bc80470e44011409184d6024209dc52f064504e60ca81d2826f061c15f4133832a07b2098c245150104a61308125817a0bf2059c531013f02cc04f408d811a26c44db84371355047605e8e0304490456107823304fe03b414340b38622029a056c181073a0edc0c080ad07390236046844508722d2a058c21d0162086a01ac015016600d2071ccad047e353205ec0bd024a038c0ed8c4481c708ec11c8c4a817b07ac1218ca1048e310a059c00501a2060c0d48df30166017402c8026815f18441cd4035802a038c05e8035044a02bc32482ad04c207f41b282e30a62045438181aa822b0b8c112864904ee02741ed81cd08b102f600a80e3023902be0fe80e3002a0414288850504c20b8c0948225006a14c41b28731017a040c08a81591bba02ba094c015023b098417340e383fa04a406b801502620bb40c6811d1d5611641e880c901aa01ac1e38d391b0e2a04757872f01c5047650f811c826304a400a800505c21414288813104660e5c14881f10ab604541e8409381260d0a094c01501ae0014094822505cd04a606482190252371c0918059021d04c6282851106ee055a097cc331a3904ae12482b88253380c5348ddd05d9049611e8237047e319a08ec22500120804084411b85ba299c0f381d881233cc404841179236236448882bd11cd04066d68e0903e503e60b886290d1903be1c5803481d30c3c296838681bf14c401a40b586ca00d2029c55b016a014a050c0a1074903761c981ce80730e2c4a1803880a7014c097868c819b322401340af9b020f52041cc95010502ae0eb838c814f014c1c640a58762018a050c0a1120e0ecc53040a1876a0ec4482409f804e014c132402d8bee00b2048cb1f087a2d1a047cf4b07b502361c18b50810702bc6ba83af0756248203ac4891d6603a2011c02305ea0eac576403f9d56006201ece2b1afe39fa01cc389070e02347b24035826208ac05540259b9a376a00cc1e1007a0064179401f85be002200dcac10596263a00cc2a3058a078200ac019002a0c9c00d80970271006e00a8019009d005600c800501de0052004c08307de09ec004401583fa005400280190072057c00d803f006a009452b829f06ca0b3200ac005003203bc00c80050072057c00d803f01ba00d401285af094616d426281fd06ca156426e818502aa057c2cd81fd06ca059c0c7801504a2328c04f8d04802b295c1b28167067e0d9417e8bf1000a0a0c14e8f11040a36b419280b9019207cc00a80a10a32186c00f810b02520ad421981ff00ea0e740bb813b0ce21a9c080824a80eb11c403a8209073e0edc48a407585d22f8c36081810ce6370201fc0dd0b6e128c2da80c1067e06144a181b900ce0c34089807507a1006e00c80350072001414f829d01de0d0c0fe801b007e01dc72481ce807f07f401f8d7b03de0e342ac408384f6098c1f740698da6052c1e940679af615347044039800a0064077806900ce00640af8039010607d4714825a810700e46bd806906da07f2033c2f703f9013e0478336809311540a440398032001407780390a0e144c0348005019a07f201cc019000a03bc00c8039006a0ab41768069000a07f4024835d07161562024c29913fa035c17283d7027a3d3201cc049006a01a400c82a101ca364400280ef050611647558433015e32540278abb09de029c01c82c10ac2077a024c01902be00d41568dbb00d2029404881f51c52061c6d881490092019c134808302d1029615082ed1bb607f41ed83d10192035407c806b01a602bc0e2806d084e0952041cbdb17ce020c05281ae81570d4c49a8395126d029e22c8eab055102960a08eab0869020e5ed8be7026e0a52029c089032d00d601a80050a0a144406f81510ae200640af80531ea6020c014819109d209e405381150c1e175475a83d08107) (ReplayFast.packedGroup 6 0x1fe4a184bb071901ee001855880e701fc492401581ae000c00280fb0102005429f853b01a2143c284850103ee013c0e7807306d62f9c1578087128601ec0bc4087800a2f9c71580aa810b27ac4f2800311de05fc4ea89bf05060a844f4814f0ac2278c0bd8ebb01a204644c3408180ea006a03fce1b160501f60c5836880d707c462740378b5600dc0354067849e019c4a08439128d01ae252806b011501ee0578e208053004473d893c80030004014402f800200ba010c001004101c6000819280df000409a406d8002044a035c00101ed01a6726853b03f6006c280850f001a014c021800b0066032c4918d031eed016e28485010c8e14fc002826e80a7000c03940518a120052024c52703f6006c0394019822e25b41d98018802314b4346816b002205740b2810d01d203e40284011809214b4086868d071600440fe40498a5a1a340b5815d02ca043407480f90092014602980f2809314b4346808902ca0e1c18c84bd063612d4260810d01d2012400780fb002a0094065854103323654028834100b63042023ce2b06ca011c037406380c63272033c44506b1019600181fc80c3000c00d405d80ba13a2016c6190c2202fc016405b80b60d54286805f8006006c041405b80b625ac4bb405b85960d6a02cc15d02d6014a02bc0f51d5d01464f182a500a10156001833b1ae1014e0198102802f275c50a8052801f003c00b80608093143400a40318632050a016c275036d009e1df80268053027413a81bc8047009c5ed401f80b20c1a004c0050255000e004805700aa061c068805b0005002603a8005001205ac03f8081021e025407f4009800a01d40c380570012039406981030092035c0fa8267006237ec39c86111d09002603a805700b600140c381fb0012035c081816d01c2039c051801f0ade15f42bd802304420962011c72f1d5613c40e8401f810a097461f8338801301d4002818700122b140738103003e0f346e883f309b618940168dda803f015c0fd807500e2017c004818701ce040c0648005021e019400f8ecf012e16fa00fc04b00f5002602b805f00b601d40388005030e00a407880c9021e007c0118f3f079e0f342b8856b1d16019c00484a7000a07ec0fa8e6300d201ac04b82f1033901ae0e38229137d01a60478179014a01a468c4023803e001403a80710052043c064805701e2017c0c381fb0b7e09f40d08065012e026c036838f0339007e002807500e200a4087805701e2017c0c3804b00d60f3c25381fb09da001416b801f05de0c140118b9b005a15b4178401f8a2a0dcc00f81c880d7012c0fd805f000a01c408780c900f6019609e806b044900a602b805f00b6001403a807d030e040c070807103f6053427c8029061615ac0c4837107a500a62df802900c901f6002805700b601d40c381030146038402f804b03f613b403d82051e7e3a2c67f807d028a17f416b407d817a33fc19481450a2a0baa03dc4ed063e349a03ac1fb0029015e0c380570192035404c8005022101be71581f306ca2b6a035c72f00aa016c09c8195026e01b453482df01b1014e02989d680d301a41428ad480d32a244b2843f1509015e0c3805680cf1cd430f81ba80b30cb47ae40579c660262029ccc3037e33c2024c123023d00de000822e806338c414b8e628057184405d40278122015c4c989b30876269a00fc2e1003e012c5c9401d82660a4200dc01d0036009628780148037007401284a700561434280853f000a009c2b7808b1c020a64129829f1df20a0c1a1833d01fa017402c836f061e000c00d82df1d560acc1d1816503a1006e29f850d0092068c4b6811700620ff401b83a100362c4a013c02b0a7614342a08025003a009c749826c804f00ac00e80250a821434280853b0a7e00140908e01053a3be41a1833d062e03f402e836f061e000c03383d300d2014c16f802680cf000c22c8eab00a70024024cc1105b500ae00a801c804b007400280150a12140429f802b004900c601b82408057035c12f8299067a09442a582e4804b007400a85010a1200142a0853f04de14ec28681f7054239bc08d8ef90049009e75582b302ca01f2012c24d04de3cbc19e828b07ae250c045841b00e900760028025003a143c06b825903d207f406b81050a26009c01880ed06de07ca013c15d02d6031c081401d804a001406b826104b207a42bb857b009207dc280853f03363804082805900ba09842538259025a001419e8943061e0e5c00e814d020605640ae806f004e084414d89c91a463464015896d022e0e841fe8b06803b0d84757801d04250126082805d094e001439582ad1416258c0a6810302ba07f4324821f026607ca01bc96d075a045a018c5130a0e04541078314804b00c428985070a1e00140fe807b004a019c082805d006e0f6c1eb808706e2014c0944037806e3674258828d03e5009628985070a2a3d3c0128049052200240258d1880cf00c4287807b03fa144c283800501aa03240358067006e367425881f280cf019c1e880871e120ddc0a54087844a0a44084804b01d6348a033c0d5019201ac171809307960cf40598059005e019c1a3407b8062143c0fe85130a0e001403d809f020a017402c80ad0ad604840c280ed1ba60dcc19e84c1065e0e5c0f98293016205ac0438302815b041402c805d0a26141c1e48371029a)) (q (ReplayFast.packedGroup 5 0x371c24084890011001e054800100c20014082400380c2003c00c800d0002144c00180c100262a040b1815b02d60084083827d071a01ea001c0190a2a144c283800f000a003400085bf002219240058133000e3c240f88217007a170c03b82010005004600080190a26141c00b400f8032003400084a70022154428a87011ba617a406d800700162a04015804700c9002e0d98064800b00340328005001a007a002c0050016004400c85130a0e00041fb801d001e021c09d8006800b000400c85150a26141c00686490046005c0358005001d008e0068065003f0e6403d400b80023b340068001003e01e400c85150046002c0664023801a006a00fc01906e20034032838b00f50066006805e800b001400c4003800601ca005c0030015007600280668037000c0504017800a0e5a00ac0050521001e0028006801f000c0fe800d80c214ec000850f0a7e0034029801f002e003c00d80150395006e2868069007d005e006852700ae24f2007c289001b018428085090002021c006800f002e00a41ba8f76802f3ab40cf400f8a7e01a42a0853b00c214042848001010e07ec002850f0a1a039c01780af00da009c5a6819b002e0c640ba400d8a8214ec280850f0a120014006802f00e21094018835e801b018428085090002021c0fd8005072e150429d808d0a1e1434000801b016a035c0828259001a003c109836280373b3402580350082348a00cc1b30039004603080050002129400884b509d616c400c8375003614f40cf80370099006e252801100c20b3a00cc4b500aa14fc02e401180c21294008853f018100460308010802b000c02180590719004600084a50022064400c828d071a005200cc003001e12940c880050066029c00ac0030a7e1562008c003000212941ba819f0ab229741c6400180ea006c0128001003d002e0408062800301d4041853f00ea020c280850d00a601440028069002a00340008c110032037475581a504aa0044045400180ea020c286804900a6010c00580fb001a07dc2a0850100a200e4022800106c60a6414e841f1e5d005603a80150105007e00f807c802b14fc00a850f00a5005628785270a8207dc2868069002a000c03e802301ba2f9c01c802d069e01140378057053a107c21280b507a9008e001807d053201145f380191d56116401140158a7e013c28680d7002a00ec06881cf0a7e0f3c02d8be7010900ee00a80050a1e14241e783cb00b600ec1508e2b04e2049c0558052808b06d4022807e810f250c6bd8e2b026235fa00fc1fb003d019e240808680c7019c0bc83b500c5021e2478551052101f61b5807d06f502062ac835106e5) (q (ReplayFast.packedGroup 1 0x145f2400380c2000c00680070002089400d4007801a0194006800700c2007a003c0190006000425385070029000e0308003000e000410e80050432) (ReplayFast.packedGroup 0 0x180610002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20227 : (runProg 6 (evenMask 217) (s20227,get4 s20227 0) p20227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  intro h34 h40 h76 h84 h86 h88 h96 h98 h104 h106 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4414,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,(R (R Z5307 u84 84) u112 112),Z1236,Z1236⟩,⟨Z2259,(R (R Z6845 u34 34) u98 98),Z2259,Z2259⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z331 79),Z4598,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z5623,Z1393,Z1393⟩,⟨(R u113 Z2527 113),(R Z7185 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4817,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1765,(R Z5785 u112 112),Z1765,Z1765⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7575,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3794⟩,⟨⟨(R u15 Z768 15),Z5148,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R (R Z6256 u34 34) u98 98),Z2015,Z2015⟩,Z3018,Z4136⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4466,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1287,(R Z5510 u96 96),Z1287,Z1287⟩,⟨Z2330,(R (R Z6927 u70 70) u108 108),Z2330,Z2330⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5677,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2550 49),(R Z7237 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3557⟩,⟨⟨(R u79 Z657 79),(R Z4864 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z7642 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩,⟨⟨Z888,Z5170,Z888,Z888⟩,⟨(R u40 Z2039 40),(R (R (R Z6495 u34 34) u94 94) u98 98),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3086,Z4178⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4516 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5547 u112 112),Z1304,Z1304⟩,⟨Z2362,(R Z7037 u82 82),Z2362,Z2362⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z484 u42 42),Z4708,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1506,(R Z5717 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2636 113),(R Z7266 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4897,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5859 u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7706 u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3980⟩,⟨⟨Z973,(R Z5232 u84 84),Z973,Z973⟩,⟨(R u106 Z2112 106),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R Z3122 u108 108),(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4554,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5581 u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7117,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4763,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5757 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2687,(R Z7349 u94 94),Z2687,Z2687⟩,Z3730⟩,⟨⟨(R u79 Z746 79),Z5113,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1920,(R (R (R Z6062 u34 34) u70 70) u98 98),Z1920,Z1920⟩,⟨Z2978,(R (R Z7745 u34 34) u98 98),Z2978,Z2978⟩,Z4020⟩,⟨⟨(R Z1048 u22 22),(R Z5269 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2192,(R Z6760 u82 82),Z2192,Z2192⟩,Z3175,(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1259,Z5421,Z1259,Z1259⟩,⟨Z2300,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2300,Z2300⟩,(R u63 Z3240 63)⟩,⟨⟨(R u79 Z341 79),(R Z4606 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R Z5649 u112 112),Z1398,Z1398⟩,⟨(R u113 Z2531 113),(R Z7215 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4824,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1788,Z5791,Z1788,Z1788⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7584 u94 94),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3827⟩,⟨⟨Z811,(R Z5153 u112 112),Z811,Z811⟩,⟨(R Z2025 u104 104),(R (R (R Z6310 u34 34) u85 85) u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3045 127),Z4144⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4476,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1292,Z5522,Z1292,Z1292⟩,⟨Z2342,(R (R Z6960 u70 70) u94 94),Z2342,Z2342⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z440 65),(R Z4678 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1456,(R Z5683 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2596 49),(R (R Z7242 u82 82) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3572⟩,⟨⟨Z669,Z4868,Z669,Z669⟩,⟨(R u40 Z1823 40),Z5827,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2846 127),(R (R Z7651 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3875⟩,⟨⟨Z923,Z5184,Z923,Z923⟩,⟨(R u40 Z2043 40),(R Z6522 u94 94),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3094,Z4188⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4524 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,(R Z5555 u112 112),Z1308,Z1308⟩,⟨(R u106 Z2379 106),(R (R Z7048 u82 82) u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4716 u112 112),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1513,(R Z5724 u96 96),Z1513,Z1513⟩,⟨Z2660,(R (R (R Z7297 u34 34) u85 85) u98 98),Z2660,Z2660⟩,Z3649⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4901,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1891,Z5867,Z1891,Z1891⟩,⟨(R u49 Z2932 49),(R (R Z7726 u94 94) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3994⟩,⟨⟨Z980,(R Z5238 u84 84),Z980,Z980⟩,⟨(R u106 Z2168 106),(R (R Z6560 u34 34) u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3126 63),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4568,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1350,Z5586,Z1350,Z1350⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7128 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R u79 Z550 79),(R Z4771 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),Z5762,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2696 u84 84),(R (R (R Z7357 u34 34) u98 98) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3741⟩,⟨⟨(R u79 Z750 79),Z5128,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1926 40),(R (R Z6130 u34 34) u98 98),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2991 u42 42),(R (R (R Z7760 u34 34) u98 98) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4032⟩,⟨⟨Z1145,(R Z5275 u84 84),Z1145,Z1145⟩,⟨Z2199,Z6775,Z2199,Z2199⟩,(R Z3198 u54 54),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1267,(R Z5463 u96 96),Z1267,Z1267⟩,⟨Z2316,(R (R Z6914 u70 70) u82 82),Z2316,Z2316⟩,(R u127 Z3249 127)⟩,⟨⟨Z353,Z4616,Z353,Z353⟩,⟨Z1405,(R Z5658 u96 96),Z1405,Z1405⟩,⟨(R u113 Z2535 113),(R Z7219 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R u15 Z621 15),Z4848,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,(R Z5803 u112 112),Z1798,Z1798⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z7594 u34 34) u98 98),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5160,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2031 40),Z6448,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u127 Z3056 127),Z4154⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z5533 u96 96),Z1296,Z1296⟩,⟨Z2347,(R (R Z6989 u70 70) u94 94),Z2347,Z2347⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z5704 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩,⟨⟨Z688,Z4874,Z688,Z688⟩,⟨Z1828,(R Z5833 u112 112),Z1828,Z1828⟩,⟨(R u127 Z2852 127),(R (R (R Z7689 u34 34) u94 94) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩,⟨⟨Z960,(R Z5188 u112 112),Z960,Z960⟩,⟨(R u40 Z2047 40),(R (R Z6536 u34 34) u98 98),(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3108,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4538 u96 96) u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1317,Z5560,Z1317,Z1317⟩,⟨Z2384,(R Z7063 u108 108),Z2384,Z2384⟩,Z3325⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4726,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1522 u22 22),(R Z5730 u96 96),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2667,(R Z7332 u94 94),Z2667,Z2667⟩,Z3666⟩,⟨⟨(R u15 Z732 15),(R Z5063 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1899,(R Z5871 u112 112),Z1899,Z1899⟩,⟨(R u113 Z2947 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4002⟩,⟨⟨Z990,(R Z5255 u84 84),Z990,Z990⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6583 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3151 127),(R Z4328 u96 96)⟩⟩,⟨⟨⟨Z262,Z4578,Z262,Z262⟩,⟨Z1369,(R (R Z5604 u96 96) u112 112),Z1369,Z1369⟩,⟨(R u40 Z2472 40),(R (R Z7136 u34 34) u98 98),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3454⟩,⟨⟨(R u76 Z593 76),(R Z4775 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1631 u24 24),Z5774,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2718 49),Z7392,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3762⟩,⟨⟨(R u79 Z754 79),Z5136,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u118 Z1958 118),(R (R (R Z6195 u34 34) u82 82) u98 98),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u106 Z3003 106),Z4040⟩,⟨⟨(R u88 Z1162 88),(R Z5282 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2236 u108 108),Z6826,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3203 u54 54),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4454 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1282,(R Z5469 u112 112),Z1282,Z1282⟩,⟨Z2326,(R Z6920 u70 70),Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4634 u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u76 Z1423 76),(R Z5662 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2539 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3525⟩,⟨⟨(R u79 Z646 79),(R Z4856 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,Z5810,Z1808,Z1808⟩,⟨Z2806,(R (R (R Z7633 u34 34) u94 94) u98 98),Z2806,Z2806⟩,Z3854⟩,⟨⟨Z880,Z5164,Z880,Z880⟩,⟨(R u40 Z2035 40),(R (R Z6456 u34 34) u98 98),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3063 127),Z4170⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1300,Z5542,Z1300,Z1300⟩,⟨Z2352,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2352,Z2352⟩,(R u63 Z3270 63)⟩,⟨⟨Z459,(R Z4696 u112 112),Z459,Z459⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5713 u96 96) u112 112),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7252 u34 34) u82 82) u98 98) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨Z693,Z4881,Z693,Z693⟩,⟨Z1838,Z5837,Z1838,Z1838⟩,⟨(R u118 Z2886 118),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3886⟩,⟨⟨(R Z966 u84 84),(R Z5222 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R (R Z6548 u34 34) u98 98),Z2083,Z2083⟩,(R Z3118 u108 108),(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4546 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5573 u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2398 u112 112),Z7101,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3357⟩,⟨⟨(R u106 Z504 106),Z4756,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5749 u96 96) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R (R (R Z7343 u34 34) u94 94) u98 98),Z2678,Z2678⟩,Z3703⟩,⟨⟨(R u79 Z742 79),(R Z5104 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z5968,Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4012⟩,⟨⟨Z1038,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1038,Z1038⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6728 u70 70),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u127 Z3162 127),Z4336⟩⟩,⟨⟨⟨Z300,Z4586,Z300,Z300⟩,⟨Z1388,(R Z5613 u112 112),Z1388,Z1388⟩,⟨(R u49 Z2518 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3462⟩,⟨⟨(R u76 Z603 76),(R Z4782 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5781,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7441 u85 85) u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3769⟩,⟨⟨(R u15 Z761 15),(R (R Z5144 u96 96) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1981 40),(R Z6232 u82 82),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R u106 Z3008 106),(R Z4122 u84 84)⟩,⟨⟨(R u88 Z1218 88),(R Z5289 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,(R Z6836 u94 94),Z2241,Z2241⟩,Z3215,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4416,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1238,(R (R Z5308 u84 84) u112 112),Z1238,Z1238⟩,⟨(R Z2263 u42 42),(R (R Z6847 u34 34) u98 98),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z334 79),Z4600,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,(R Z5628 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R Z7187 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4818,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1770,Z5786,Z1770,Z1770⟩,⟨(R u118 Z2787 118),Z7577,(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3797⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5149,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2016,Z6260,Z2016,Z2016⟩,(R u63 Z3024 63),Z4138⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4468,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1288,Z5511,Z1288,Z1288⟩,⟨Z2331,(R Z6928 u70 70),Z2331,Z2331⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z426 1),Z4646,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z5678,Z1447,Z1447⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R (R (R Z7238 u34 34) u82 82) u94 94) u98 98),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3559⟩,⟨⟨(R u79 Z658 79),Z4865,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3868⟩,⟨⟨(R Z889 u22 22),(R Z5179 u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3087,Z4180⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4518 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,Z5548,Z1305,Z1305⟩,⟨Z2363,(R Z7041 u82 82),Z2363,Z2363⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4710 u112 112),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1507,(R (R Z5721 u96 96) u112 112),Z1507,Z1507⟩,⟨Z2645,(R Z7287 u82 82),Z2645,Z2645⟩,Z3619⟩,⟨⟨(R Z719 u70 70),(R Z4898 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5863 u112 112),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2912,(R Z7708 u94 94),Z2912,Z2912⟩,(R Z3982 u84 84)⟩,⟨⟨Z974,(R Z5235 u84 84),Z974,Z974⟩,⟨(R u106 Z2115 106),(R (R Z6556 u34 34) u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R Z3123 u108 108),(R (R Z4240 u84 84) u112 112)⟩⟩,⟨⟨⟨Z194,Z4556,Z194,Z194⟩,⟨Z1341,(R Z5582 u112 112),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4764 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5758,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2690,(R Z7350 u94 94),Z2690,Z2690⟩,Z3733⟩,⟨⟨(R u79 Z747 79),Z5114,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1922,(R (R (R Z6063 u34 34) u70 70) u98 98),Z1922,Z1922⟩,⟨Z2983,(R (R (R Z7754 u34 34) u98 98) u108 108),Z2983,Z2983⟩,Z4026⟩,⟨⟨Z1129,(R Z5271 u84 84),Z1129,Z1129⟩,⟨Z2193,(R Z6761 u82 82),Z2193,Z2193⟩,Z3177,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4426 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1260,(R Z5443 u96 96),Z1260,Z1260⟩,⟨Z2303,(R (R Z6901 u70 70) u82 82),Z2303,Z2303⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z343 79),(R Z4608 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R Z5653 u96 96),Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨Z618,Z4825,Z618,Z618⟩,⟨Z1789,(R Z5792 u112 112),Z1789,Z1789⟩,⟨(R u118 Z2793 118),(R Z7585 u94 94),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5154,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),(R (R (R Z6312 u34 34) u85 85) u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3049 127),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4478,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,Z5530,Z1293,Z1293⟩,⟨Z2343,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2343,Z2343⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z441 65),(R Z4680 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z5694 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨Z671,Z4870,Z671,Z671⟩,⟨(R u40 Z1824 40),(R Z5828 u112 112),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2847 127),Z7682,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3877⟩,⟨⟨Z924,Z5185,Z924,Z924⟩,⟨(R u40 Z2044 40),(R Z6532 u94 94),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3099,(R Z4204 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4532 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1309,Z5556,Z1309,Z1309⟩,⟨(R u106 Z2380 106),(R Z7052 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3317⟩,⟨⟨(R u106 Z492 106),(R Z4718 u112 112),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1516,(R Z5726 u96 96),Z1516,Z1516⟩,⟨Z2664,(R Z7299 u85 85),Z2664,Z2664⟩,Z3651⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4902,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1894,Z5868,Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z7727 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3996⟩,⟨⟨Z984,(R Z5245 u84 84),Z984,Z984⟩,⟨(R u106 Z2169 106),(R (R Z6566 u34 34) u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u63 Z3127 63),(R Z4252 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4572,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R Z5598 u96 96),Z1356,Z1356⟩,⟨(R u40 Z2465 40),(R (R Z7131 u34 34) u98 98),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3420⟩,⟨⟨(R u79 Z551 79),(R Z4772 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R Z5764 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2697 u84 84),(R (R Z7358 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3756⟩,⟨⟨(R u79 Z751 79),Z5129,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1928 40),(R (R Z6132 u34 34) u98 98),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u106 Z2994 106),(R (R (R Z7762 u34 34) u98 98) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4034 u112 112)⟩,⟨⟨(R Z1153 u24 24),(R Z5276 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,Z6776,Z2203,Z2203⟩,(R Z3199 u54 54),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1268,Z5464,Z1268,Z1268⟩,⟨Z2318,(R (R Z6916 u70 70) u82 82),Z2318,Z2318⟩,(R u127 Z3250 127)⟩,⟨⟨(R u40 Z366 40),Z4618,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1407,(R (R Z5659 u96 96) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2536 113),(R Z7221 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨(R u15 Z622 15),(R Z4850 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,Z5806,Z1799,Z1799⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R Z7596 u34 34) u98 98),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5161 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2032 40),(R Z6450 u94 94),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u127 Z3057 127),Z4156⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4498 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R (R Z5538 u96 96) u112 112),Z1297,Z1297⟩,⟨Z2348,(R (R Z6991 u70 70) u94 94),Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z450 65),Z4690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5706,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2622 113),(R (R (R Z7248 u34 34) u82 82) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨Z689,Z4877,Z689,Z689⟩,⟨(R u40 Z1835 40),(R Z5834 u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2855,(R (R (R Z7691 u34 34) u94 94) u98 98),Z2855,Z2855⟩,Z3881⟩,⟨⟨Z961,(R Z5189 u112 112),Z961,Z961⟩,⟨(R u40 Z2048 40),(R (R Z6540 u34 34) u98 98),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3110,(R (R Z4212 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4540 u96 96) u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1318,(R Z5562 u112 112),Z1318,Z1318⟩,⟨(R u106 Z2391 106),Z7064,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3326⟩,⟨⟨(R u76 Z499 76),Z4728,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1525 u22 22),(R (R Z5739 u96 96) u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2668,(R (R Z7333 u34 34) u98 98),Z2668,Z2668⟩,Z3668⟩,⟨⟨(R u15 Z734 15),(R Z5064 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1900,(R (R Z5914 u34 34) u98 98),Z1900,Z1900⟩,⟨(R u113 Z2952 113),(R (R Z7735 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4006 u96 96)⟩,⟨⟨(R Z995 u24 24),(R Z5257 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6714 u70 70) u82 82),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u127 Z3152 127),Z4330⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4580,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1375,(R Z5606 u96 96),Z1375,Z1375⟩,⟨Z2477,(R (R Z7173 u82 82) u85 85),Z2477,Z2477⟩,Z3456⟩,⟨⟨(R u76 Z594 76),(R Z4776 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,(R Z5775 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R (R Z7412 u85 85) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩,⟨⟨(R u79 Z755 79),Z5137,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z6196 u34 34) u82 82) u98 98),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,Z3004,Z4044⟩,⟨⟨(R Z1181 u85 85),(R Z5283 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2237 u108 108),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u118 Z3208 118),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4456 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1283,(R Z5477 u112 112),Z1283,Z1283⟩,⟨Z2327,(R (R Z6921 u70 70) u94 94),Z2327,Z2327⟩,(R u127 Z3254 127)⟩,⟨⟨Z406,(R Z4636 u112 112),Z406,Z406⟩,⟨Z1424,(R Z5668 u112 112),Z1424,Z1424⟩,⟨(R u113 Z2540 113),(R (R (R Z7228 u34 34) u82 82) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u79 Z647 79),(R Z4858 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1810,(R Z5811 u112 112),Z1810,Z1810⟩,⟨(R u63 Z2814 63),(R (R Z7638 u94 94) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3858⟩,⟨⟨(R Z885 u22 22),Z5166,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z2036 40),Z6482,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3071,Z4172⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4510,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,Z5543,Z1301,Z1301⟩,⟨Z2356,(R (R (R (R Z6996 u34 34) u70 70) u98 98) u108 108),Z2356,Z2356⟩,(R u63 Z3271 63)⟩,⟨⟨Z476,Z4700,Z476,Z476⟩,⟨Z1501,(R Z5714 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2633 113),(R (R (R Z7253 u34 34) u82 82) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨Z694,Z4882,Z694,Z694⟩,⟨Z1854,(R Z5853 u112 112),Z1854,Z1854⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7697 u94 94),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3927⟩,⟨⟨(R Z967 u84 84),(R Z5223 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2107 u42 42),(R (R (R Z6549 u34 34) u98 98) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3119,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4548 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5575,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2401,(R Z7102 u108 108),Z2401,Z2401⟩,Z3359⟩,⟨⟨(R u106 Z505 106),(R Z4757 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5751 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2679,(R Z7345 u94 94),Z2679,Z2679⟩,Z3706⟩,⟨⟨(R u79 Z743 79),Z5105,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,(R (R Z5990 u34 34) u98 98),Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R (R Z7742 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4014⟩,⟨⟨(R Z1044 u22 22),(R (R Z5266 u84 84) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6748 u82 82),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u127 Z3163 127),Z4338⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4588,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,Z5614,Z1389,Z1389⟩,⟨(R u49 Z2524 49),(R (R (R Z7178 u34 34) u82 82) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u76 Z605 76),(R Z4802 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5782,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7448 u34 34) u85 85) u98 98) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3773⟩,⟨⟨(R u15 Z762 15),(R Z5145 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1983 40),(R Z6252 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u106 Z3010 106),(R Z4124 u84 84)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5299 u84 84) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2247,(R Z6838 u94 94),Z2247,Z2247⟩,(R u118 Z3217 118),(R Z4406 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1256,Z5419,Z1256,Z1256⟩,⟨(R (R Z2268 u12 12) u42 42),Z6878,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z335 79),Z4602,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,(R Z5643 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2529 113),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4822 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1773,Z5787,Z1773,Z1773⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3823⟩,⟨⟨(R u79 Z786 79),Z5151,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,Z6292,Z2019,Z2019⟩,(R u63 Z3025 63),Z4140⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4470 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1289,Z5515,Z1289,Z1289⟩,⟨Z2338,(R Z6929 u70 70),Z2338,Z2338⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z5679,Z1452,Z1452⟩,⟨(R u113 Z2569 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨(R u79 Z659 79),Z4866,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R Z5824 u112 112),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R (R Z7648 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3873⟩,⟨⟨Z917,Z5182,Z917,Z917⟩,⟨(R u40 Z2041 40),(R Z6512 u94 94),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3091,Z4184⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4520 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,Z5549,Z1306,Z1306⟩,⟨Z2364,(R (R Z7042 u82 82) u94 94),Z2364,Z2364⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z486 76),(R Z4712 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1510,(R Z5722 u96 96),Z1510,Z1510⟩,⟨Z2647,(R Z7289 u82 82),Z2647,Z2647⟩,Z3620⟩,⟨⟨(R Z720 u94 94),(R Z4899 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,(R Z5864 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R Z7720 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3990⟩,⟨⟨Z978,(R (R Z5236 u84 84) u96 96),Z978,Z978⟩,⟨(R u106 Z2116 106),(R (R Z6558 u34 34) u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3124,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4560,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,(R Z5583 u112 112),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7123 u94 94) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3412⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4765,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1618,Z5759,Z1618,Z1618⟩,⟨Z2694,(R Z7352 u94 94),Z2694,Z2694⟩,Z3735⟩,⟨⟨(R u79 Z748 79),(R Z5123 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R (R Z6064 u34 34) u70 70) u98 98),Z1923,Z1923⟩,⟨(R Z2986 u42 42),(R (R Z7758 u34 34) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4028⟩,⟨⟨Z1141,(R (R Z5273 u84 84) u112 112),Z1141,Z1141⟩,⟨Z2197,Z6767,Z2197,Z2197⟩,Z3184,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4428 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1262,(R Z5454 u96 96),Z1262,Z1262⟩,⟨Z2304,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2304,Z2304⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),Z4610,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R Z5654 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R (R (R Z7217 u34 34) u82 82) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3506⟩,⟨⟨(R u15 Z619 15),(R Z4838 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1796,Z5793,Z1796,Z1796⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z7587 u94 94),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5156,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),(R (R Z6410 u34 34) u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3050 127),(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4480,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1294,Z5531,Z1294,Z1294⟩,⟨Z2344,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z2344,Z2344⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z446 65),Z4684,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R Z5698 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R (R Z7244 u82 82) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨Z679,(R Z4872 u112 112),Z679,Z679⟩,⟨(R u40 Z1825 40),Z5830,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2849 127),Z7684,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨Z934,Z5186,Z934,Z934⟩,⟨(R u40 Z2045 40),(R (R Z6534 u34 34) u98 98),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z3101,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4534 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z5557,Z1311,Z1311⟩,⟨(R u106 Z2381 106),(R Z7057 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3320⟩,⟨⟨(R u106 Z495 106),(R Z4720 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1519,(R (R Z5728 u96 96) u112 112),Z1519,Z1519⟩,⟨Z2665,(R Z7321 u94 94),Z2665,Z2665⟩,Z3661⟩,⟨⟨(R u15 Z728 15),(R Z5061 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1896,(R Z5869 u112 112),Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R Z7729 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3998⟩,⟨⟨Z985,(R (R Z5247 u84 84) u96 96),Z985,Z985⟩,⟨(R u106 Z2172 106),(R (R Z6567 u34 34) u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3128 63),Z4322⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4574 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R Z5599 u96 96),Z1364,Z1364⟩,⟨Z2466,(R (R (R Z7132 u34 34) u98 98) u108 108),Z2466,Z2466⟩,Z3451⟩,⟨⟨(R u79 Z556 79),(R (R Z4773 u84 84) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,Z5765,Z1629,Z1629⟩,⟨(R Z2698 u84 84),(R (R Z7359 u34 34) u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3758⟩,⟨⟨(R u79 Z752 79),(R Z5134 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,(R (R Z6190 u82 82) u94 94),Z1933,Z1933⟩,⟨(R u106 Z2997 106),(R (R Z7763 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4036 u112 112)⟩,⟨⟨(R Z1154 u24 24),(R Z5277 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,(R Z6818 u94 94),Z2204,Z2204⟩,Z3200,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4448,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1273,Z5465,Z1273,Z1273⟩,⟨Z2319,(R (R Z6917 u70 70) u85 85),Z2319,Z2319⟩,(R u127 Z3251 127)⟩,⟨⟨(R u88 Z385 88),Z4620,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1409,(R Z5660 u96 96),Z1409,Z1409⟩,⟨(R u113 Z2537 113),(R (R Z7222 u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3522⟩,⟨⟨(R u15 Z634 15),(R Z4851 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1800,(R Z5807 u112 112),Z1800,Z1800⟩,⟨(R u118 (R u86 Z2799 86) 118),Z7604,(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5162,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2033 40),(R Z6452 u94 94),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3061 127),Z4166⟩⟩,⟨⟨⟨Z88,(R Z4500 u112 112),Z88,Z88⟩,⟨Z1298,(R Z5540 u96 96),Z1298,Z1298⟩,⟨Z2350,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2350,Z2350⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5707,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2623 113),(R (R (R Z7249 u34 34) u82 82) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3602⟩,⟨⟨Z690,(R Z4879 u112 112),Z690,Z690⟩,⟨(R u40 Z1836 40),Z5835,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2859,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u108 108),Z2859,Z2859⟩,Z3882⟩,⟨⟨(R Z964 u84 84),Z5191,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2049 40),(R (R Z6545 u34 34) u98 98),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3112,(R Z4216 u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4542 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1324,Z5563,Z1324,Z1324⟩,⟨(R u106 Z2392 106),(R (R Z7097 u34 34) u98 98),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3328⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4732,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1553,(R (R Z5743 u96 96) u112 112),Z1553,Z1553⟩,⟨Z2670,Z7339,Z2670,Z2670⟩,Z3670⟩,⟨⟨(R u15 Z738 15),(R Z5072 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1901,(R (R Z5915 u34 34) u98 98),Z1901,Z1901⟩,⟨(R u113 Z2953 113),(R (R (R Z7736 u34 34) u98 98) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4008 u96 96)⟩,⟨⟨(R Z996 u24 24),(R (R Z5258 u84 84) u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6715 u70 70),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u127 Z3153 127),Z4332⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4582,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1376,Z5608,Z1376,Z1376⟩,⟨(R u49 Z2510 49),(R Z7175 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨(R u76 Z599 76),(R (R Z4780 u84 84) u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5777,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R (R Z7434 u34 34) u85 85) u94 94) u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3765⟩,⟨⟨(R u79 Z757 79),(R Z5138 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1978 40),(R Z6200 u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u106 Z3005 106),Z4046⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5284 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2238 u108 108),(R (R Z6834 u94 94) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u118 Z3211 118),Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1285,(R Z5499 u112 112),Z1285,Z1285⟩,⟨Z2328,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2328,Z2328⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z414 1),Z4638,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1430 76),Z5671,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2543 49),(R Z7234 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩,⟨⟨(R u79 Z648 79),Z4859,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1812,(R Z5812 u112 112),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z7639 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3860⟩,⟨⟨(R Z886 u22 22),(R Z5168 u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 Z2037 40),Z6492,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3083,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4512,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1302,Z5545,Z1302,Z1302⟩,⟨Z2357,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2357,Z2357⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4704,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1503,(R Z5715 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R (R (R Z7256 u34 34) u82 82) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨Z695,(R Z4890 u112 112),Z695,Z695⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5857 u112 112),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u88 Z2892 88),(R Z7699 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z3931 u96 96)⟩,⟨⟨Z969,(R (R Z5224 u84 84) u96 96),Z969,Z969⟩,⟨(R Z2108 u42 42),(R (R (R Z6550 u34 34) u98 98) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3120 u108 108),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4550 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1337 u94 94),(R Z5577 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7107 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3372⟩,⟨⟨Z512,Z4759,Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2681,(R Z7347 u94 94),Z2681,Z2681⟩,Z3725⟩,⟨⟨(R u79 Z744 79),Z5106,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,(R (R Z5991 u34 34) u98 98),Z1917,Z1917⟩,⟨Z2961,(R (R (R Z7743 u34 34) u98 98) u108 108),Z2961,Z2961⟩,Z4016⟩,⟨⟨(R Z1045 u22 22),(R (R Z5267 u84 84) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2189,(R Z6752 u82 82),Z2189,Z2189⟩,(R u127 Z3164 127),Z4340⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4590,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z7180 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u76 Z608 76),(R Z4815 u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5783 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R (R (R Z7450 u34 34) u85 85) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩,⟨⟨(R u15 Z766 15),(R Z5146 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R (R Z6254 u34 34) u98 98),Z1989,Z1989⟩,(R u106 Z3011 106),Z4130⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5301 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2248,(R (R Z6839 u34 34) u98 98),Z2248,Z2248⟩,(R u118 Z3220 118),(R Z4408 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4420,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1257,(R Z5420 u96 96),Z1257,Z1257⟩,⟨Z2295,(R Z6885 u70 70),Z2295,Z2295⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z340 79),Z4604,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z5645,Z1396,Z1396⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7192 u34 34) u82 82) u85 85) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4823,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1774,Z5790,Z1774,Z1774⟩,⟨(R u118 (R u86 Z2789 86) 118),(R (R Z7583 u94 94) u108 108),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3826⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5152,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2024 u104 104),(R (R Z6307 u85 85) u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3037 63),Z4142⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4472 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1290,(R Z5521 u96 96),Z1290,Z1290⟩,⟨Z2339,(R Z6931 u70 70),Z2339,Z2339⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1455,Z5682,Z1455,Z1455⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z7240 u82 82) u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3566⟩,⟨⟨(R u79 Z660 79),Z4867,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R (R Z7649 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩,⟨⟨Z922,(R Z5183 u112 112),Z922,Z922⟩,⟨(R u40 Z2042 40),(R Z6519 u94 94),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3093,Z4186⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4522 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,⟨Z2368,(R (R (R Z7043 u34 34) u82 82) u98 98),Z2368,Z2368⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z488 76),(R Z4714 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1512,(R Z5723 u96 96),Z1512,Z1512⟩,⟨Z2654,(R (R Z7296 u85 85) u94 94),Z2654,Z2654⟩,Z3647⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4900 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1885,(R Z5865 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R (R Z7724 u94 94) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3992⟩,⟨⟨Z979,(R Z5237 u84 84),Z979,Z979⟩,⟨Z2135,(R (R Z6559 u34 34) u98 98),Z2135,Z2135⟩,(R u63 Z3125 63),(R Z4248 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4566,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,Z5584,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7127 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4767,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1619,Z5760,Z1619,Z1619⟩,⟨(R Z2695 u84 84),(R (R Z7354 u34 34) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3739⟩,⟨⟨(R u79 Z749 79),(R Z5127 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1924,(R Z6072 u70 70),Z1924,Z1924⟩,⟨(R Z2989 u42 42),(R (R (R Z7759 u34 34) u98 98) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4030⟩,⟨⟨Z1142,(R Z5274 u84 84),Z1142,Z1142⟩,⟨Z2198,(R Z6768 u94 94),Z2198,Z2198⟩,Z3190,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1265,(R (R Z5460 u96 96) u112 112),Z1265,Z1265⟩,⟨Z2312,(R (R (R (R Z6907 u34 34) u70 70) u82 82) u98 98),Z2312,Z2312⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z346 79),Z4612,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,(R Z5657 u96 96),Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R Z7218 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨(R u15 Z620 15),Z4839,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1797,Z5794,Z1797,Z1797⟩,⟨(R u118 (R u86 Z2795 86) 118),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5157,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R Z6412 u34 34) u98 98),Z2029,Z2029⟩,(R u127 Z3051 127),Z4152⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4492,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1295,(R Z5532 u96 96),Z1295,Z1295⟩,⟨Z2345,(R (R Z6988 u70 70) u94 94),Z2345,Z2345⟩,Z3264⟩,⟨⟨(R u65 Z447 65),Z4686,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,Z5699,Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R (R Z7245 u82 82) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨Z685,Z4873,Z685,Z685⟩,⟨Z1826,(R Z5832 u112 112),Z1826,Z1826⟩,⟨(R u127 Z2850 127),(R (R (R Z7688 u34 34) u94 94) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨Z941,(R Z5187 u112 112),Z941,Z941⟩,⟨(R u40 Z2046 40),(R (R Z6535 u34 34) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z3106,(R Z4208 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4536 u96 96),Z141,Z141⟩,⟨Z1314,Z5558,Z1314,Z1314⟩,⟨Z2383,(R (R Z7058 u34 34) u98 98),Z2383,Z2383⟩,Z3324⟩,⟨⟨(R u76 Z496 76),Z4724,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1521 u22 22),(R Z5729 u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2666,Z7324,Z2666,Z2666⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R (R Z5062 u84 84) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1897,(R Z5870 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R Z7731 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4000⟩,⟨⟨Z986,(R Z5249 u84 84),Z986,Z986⟩,⟨(R u106 Z2181 106),(R (R Z6568 u34 34) u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u63 Z3140 63),(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4576 u112 112),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1366,(R Z5602 u96 96),Z1366,Z1366⟩,⟨Z2467,(R (R Z7134 u34 34) u98 98),Z2467,Z2467⟩,Z3452⟩,⟨⟨(R u79 Z557 79),(R Z4774 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),Z5766,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2699 u84 84),(R (R Z7361 u34 34) u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3759⟩,⟨⟨(R u79 Z753 79),Z5135,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1939 40),(R (R (R Z6194 u34 34) u82 82) u98 98),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u106 Z3001 106),Z4038⟩,⟨⟨(R u88 Z1161 88),(R (R Z5281 u84 84) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R (R Z6819 u34 34) u98 98),Z2229,Z2229⟩,(R Z3201 u54 54),(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4450,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1274,Z5467,Z1274,Z1274⟩,⟨Z2321,(R Z6919 u70 70),Z2321,Z2321⟩,(R u127 Z3252 127)⟩,⟨⟨(R u88 Z396 88),Z4628,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1412,(R Z5661 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2538 113),(R Z7226 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨(R u79 Z645 79),(R (R Z4855 u96 96) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1801,Z5808,Z1801,Z1801⟩,⟨(R u118 Z2800 118),Z7622,(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3849⟩,⟨⟨Z878,Z5163,Z878,Z878⟩,⟨(R u40 Z2034 40),(R (R Z6454 u34 34) u98 98),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R u127 Z3062 127),Z4168⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1299,(R Z5541 u96 96),Z1299,Z1299⟩,⟨Z2351,(R (R (R Z6993 u34 34) u70 70) u98 98),Z2351,Z2351⟩,(R u63 Z3268 63)⟩,⟨⟨Z455,(R Z4694 u112 112),Z455,Z455⟩,⟨(R Z1496 u94 94),(R Z5708 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2624 113),(R (R (R Z7251 u34 34) u82 82) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨Z691,Z4880,Z691,Z691⟩,⟨(R u40 Z1837 40),Z5836,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R (R Z7693 u34 34) u94 94) u98 98),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3885⟩,⟨⟨(R Z965 u84 84),Z5192,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2050 40),(R (R Z6546 u34 34) u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z3115,(R Z4218 u84 84)⟩⟩,⟨⟨⟨Z174,(R Z4544 u96 96),Z174,Z174⟩,⟨Z1330,Z5564,Z1330,Z1330⟩,⟨(R u106 Z2393 106),Z7098,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3352⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4754,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5747 u96 96) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2671,Z7340,Z2671,Z2671⟩,Z3697⟩,⟨⟨(R u15 Z741 15),Z5103,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1906,(R Z5964 u82 82),Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R (R Z7738 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4010⟩,⟨⟨Z1037,(R (R Z5259 u84 84) u96 96),Z1037,Z1037⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R (R Z6721 u34 34) u70 70) u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u127 Z3154 127),Z4334⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4584,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1382,Z5611,Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z7176 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3460⟩,⟨⟨(R u76 Z602 76),(R Z4781 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5779 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7440 u85 85) u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3767⟩,⟨⟨(R u15 Z760 15),(R Z5139 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1980 40),(R Z6212 u82 82),(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u106 Z3007 106),Z4048⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5288 u84 84) u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2240 u108 108),(R Z6835 u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u118 Z3214 118),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1286,Z5509,Z1286,Z1286⟩,⟨Z2329,(R Z6924 u70 70),Z2329,Z2329⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z415 1),Z4640,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1436 76),(R Z5676 u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2545 49),(R Z7235 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨(R u79 Z656 79),Z4860,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1813,(R Z5813 u112 112),Z1813,Z1813⟩,⟨(R u63 Z2821 63),(R Z7640 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3861⟩,⟨⟨(R Z887 u22 22),Z5169,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z2038 40),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3085,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4514 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1303,Z5546,Z1303,Z1303⟩,⟨Z2358,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2358,Z2358⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4706,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1504,(R Z5716 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R Z7257 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3617⟩,⟨⟨Z704,(R Z4894 u112 112),Z704,Z704⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5858 u112 112),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z7701 u94 94),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3978⟩,⟨⟨Z972,(R Z5225 u84 84),Z972,Z972⟩,⟨(R u106 Z2110 106),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R Z3121 u108 108),(R Z4236 u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4552 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5579,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7115,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3375⟩,⟨⟨(R u15 Z531 15),Z4760,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5753,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R (R Z7348 u94 94) u108 108),Z2684,Z2684⟩,Z3726⟩,⟨⟨(R u79 Z745 79),(R Z5111 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1918,(R (R Z5992 u34 34) u98 98),Z1918,Z1918⟩,⟨Z2965,(R (R Z7744 u34 34) u98 98),Z2965,Z2965⟩,Z4018⟩,⟨⟨(R Z1046 u22 22),(R Z5268 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2191,(R (R Z6753 u82 82) u94 94),Z2191,Z2191⟩,(R u127 Z3166 127),(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4592,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R Z5621 u112 112),Z1392,Z1392⟩,⟨(R u113 Z2526 113),(R Z7184 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u76 Z612 76),Z4816,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5784 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2782 118),(R Z7567 u94 94),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3793⟩,⟨⟨(R u15 Z767 15),(R Z5147 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,(R (R Z6255 u34 34) u98 98),Z1990,Z1990⟩,Z3013,Z4134⟩,⟨⟨Z1235,(R (R Z5303 u84 84) u112 112),Z1235,Z1235⟩,⟨Z2250,(R (R (R Z6843 u34 34) u98 98) u108 108),Z2250,Z2250⟩,(R Z3226 u94 94),Z4410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20227 ok20227)
