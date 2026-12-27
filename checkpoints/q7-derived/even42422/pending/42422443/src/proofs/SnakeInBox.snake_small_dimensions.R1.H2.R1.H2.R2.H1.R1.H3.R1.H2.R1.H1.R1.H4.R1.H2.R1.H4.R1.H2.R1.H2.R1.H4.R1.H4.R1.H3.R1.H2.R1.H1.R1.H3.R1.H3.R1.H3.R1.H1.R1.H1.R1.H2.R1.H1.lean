import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 51131384569877) (lf 927848737836482614) (lf 51131384569877) (lf 51131384569877)) (node (lf 1423205656265465884) (lf 1135009369000869946) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676901) (lf 8707628904894762926116) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 3244349) (lf 84122371432583) (lf 84122371432583)) (node (lf 352291) (lf 837748699823554576) (lf 352291) (lf 352291)) (node (lf 51132727140427) (lf 14966669354) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135039063399416036) (lf 8117504232420335550502) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44533509398541) (lf 3482023) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049777679) (lf 10469965852) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410819158163) (lf 8560027915313891016712) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 990907372917112880) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 878304192388087836) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1098955282677366796) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 134154512400466) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 121506572181645) (lf 113260637044812) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 981901273039798348) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 8560118002699601379364) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3457353) (lf 10403029131) (lf 10403029131)) (node (lf 56628540153895) (lf 83567179005976) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028331806791) (lf 1062972119954849848) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 7453331375972059414570) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3391869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737416622097) (lf 11677319208) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916693) (lf 990866690986606600) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461525) (lf 129754318340146) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 10939269160) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 12482871354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 9003056020057410568204) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 1319067) (lf 981901280086278228) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 105012487651336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 7674755351953225105444) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887580933094851559428) (lf 3375445) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26940786663433) (lf 138548666662936) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 15571083368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1062947375842476080) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 878301992559493136) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 100059853537320) (lf 16308953267) (lf 16308953267)) (node (lf 16577650887) (lf 111059801817096) (lf 16577650887) (lf 16577650887)) (node (lf 16577650871) (lf 108864268189756) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876937) (lf 13087752250) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 14227767372) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 8117369114535909539860) (lf 843877) (lf 843877)) (lf 2105583))) (node (node (node (lf 13355835527) (lf 3326251) (lf 13355835527) (lf 13355835527)) (node (lf 2214830105) (lf 79169937801232) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 14966489108) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 97867675353126) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 1400875) (lf 837755296490520604) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 76974940848136) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011597586640) (lf 14093533232) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86321931657363) (lf 878304192119652376) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685090981) (lf 113254932774952) (lf 12685090981) (lf 12685090981)) (node (lf 121510733439179) (lf 666609713886167052) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 129755660517446) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 16107462768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 138553095848026) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283)) (lf 1056893)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 85837127663781805736280076) (lf 107214598504502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 116553870311488) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 11006246948) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174032212100) (lf 3375425) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400995) (lf 927820693310636048) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 105015977410608) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817700) (lf 801734195516145706) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82209907356971112272592904) (lf 3228021) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 8855220867485170778140) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 6789149491433807593480) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1098999263142838320) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 11677925422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 7674674273965792755724) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 129757942218856) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (node (lf 8117288054694580748428) (lf 119859854393420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1135026961187029068) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7674692301558441803812) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3342667) (lf 13624270987) (lf 13624270987)) (node (lf 127005875364007) (lf 1134990677302902808) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920481182758551566) (lf 1062972120223285308) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 120957688315946) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155217544) (lf 3408255) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62126769446953) (lf 622632) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 97865662087176) (lf 16443482325) (lf 16443482325)) (node (lf 1135041812513980628) (lf 8707709980683172020280) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428900450345598996) (lf 116561319460904) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944788) (lf 765693303735009300) (lf 138553297944788) (lf 138553297944788)) (lf 9445872513899808129212))) (node (node (node (lf 738671712145571973) (lf 3162407) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1826977) (lf 1135024766928781398) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 1004384090159480844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16108036324) (lf 8707908128071660404772) (lf 16108036324) (lf 16108036324))) (node (node (lf 9887797112474035109892) (lf 3424599) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 57727112241161) (lf 837753097870065688) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 16376389748) (lf 62127843434573) (lf 62127843434573)) (node (lf 111225898279994892218925104) (lf 1044936275599491120) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 100063611633704) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430150809) (lf 127552476479496) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 120958896275516) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458905) (lf 1597504) (lf 12416458905) (lf 12416458905)) (node (lf 33539064422427) (lf 983116) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 7305757411287486660628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056431))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2214797329) (lf 79172890591248) (lf 2214797329) (lf 2214797329)) (node (lf 58829979623499) (lf 1004418175557320724) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 8707691956389057855526) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 3260771) (lf 11745239183) (lf 11745239183)) (node (lf 102816082649227) (lf 85769960357916) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 666607514862911496) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 16375513136) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408787) (lf 107212584878104) (lf 14295408787) (lf 14295408787)) (node (lf 16443187365) (lf 8053686312) (lf 16443187365) (lf 16443187365)) (node (lf 138003542139035) (lf 90169349013516) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 120959835799626) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1597560) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 95662612414510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 8560280123490093989908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034753)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 103914386186381) (lf 107214866939962) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 138546787221568) (lf 516155) (lf 516155)) (node (lf 7986798663) (lf 990882084149395492) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3506497) (lf 1138699) (lf 1138699)) (node (lf 1315106069458231330) (lf 1134986279256686608) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928820162573) (lf 127556167467056) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211047) (lf 936842186350526506) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849055752) (lf 3375481) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 855780147877691534) (lf 85769960554524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 765686706665242632) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681444) (lf 101167015591986) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282175639) (lf 1135014318951071772) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 12214435894) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 111060070252556) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719085) (lf 8117504252211544850506) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 8117414157133615890572) (lf 138549404860492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 8855419056655101018196) (lf 1630403) (lf 1630403)) (node (lf 8121032805) (lf 111061680865316) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155085) (lf 3408207) (lf 1155085) (lf 1155085)) (node (lf 1035923583015338118) (lf 10201071640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858300559) (lf 13557555274) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 7674755355251759988778) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 107212852977692) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333678096) (lf 14630469672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 7674674271766769500168) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 115461069619256) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 138549404860456) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136297) (lf 13825065024) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 846758097833033748) (lf 1827035) (lf 1827035)) (lf 1056887))) (node (node (node (lf 4764803079) (lf 3326247) (lf 4764803079) (lf 4764803079)) (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 7047094343) (lf 1004417075508805644) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 801731996492890150) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3490139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31338833158153) (lf 1134990677303099416) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965263) (lf 1062972122370768988) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347177) (lf 945859281344233520) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944596496389) (lf 107212048367632) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416606357) (lf 1135009369000722472) (lf 12416606357) (lf 12416606357)) (node (lf 14363033752) (lf 8117477194329896861704) (lf 14363033752) (lf 14363033752)) (node (lf 2056315) (lf 8560199080687033729084) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 13826023502) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 13825409102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 8560136008302017871892) (lf 1876163) (lf 1876163)) (lf 2023647))) (node (node (node (lf 1677795335) (lf 3309875) (lf 1677795335) (lf 1677795335)) (node (lf 270353) (lf 102264245534736) (lf 270353) (lf 270353)) (node (lf 99740291233317385788735498) (lf 860288694903832612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630988) (lf 7674692302657953431590) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 3178861) (lf 11745222791) (lf 11745222791)) (node (lf 1053937981793255562) (lf 102265050841116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 990902974870536240) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 10268876933) (lf 10268876933)) (node (lf 16443220117) (lf 116556286296104) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675210) (lf 828739301008605196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019261) (lf 115462680232016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 95665565302830) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 6789149506826970382372) (lf 7047258149) (lf 7047258149)) (lf 17249050865)))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1597573) (lf 1597573)) (node (lf 121506840682645) (lf 131952334995520) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 138546787582016) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 8707664933691781955620) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885902347) (lf 3293511) (lf 2885902347) (lf 2885902347)) (node (lf 15369281669) (lf 702645109854011416) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939109294114947084) (lf 14966734898) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 6936777505910978658346) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 1080949679992700956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287651155091538) (lf 828737101985349640) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 13724936103172250566740) (lf 114361155321906) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 1597480) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 131953610063926) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556749) (lf 127552744914956) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224522429) (lf 9003056054142271029322) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 9298239996915272777818) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 127554355527716) (lf 7584161833) (lf 7584161833))) (node (node (lf 15944059559941) (lf 3162451) (lf 15944059559941) (lf 15944059559941)) (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 14765514844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695761) (lf 11945787440) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 878285499884830736) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 837765192095219752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1540295949585793046) (lf 8117414143935113560072) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577880279) (lf 134152767569976) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393367) (lf 13087653934) (lf 12416393367) (lf 12416393367)) (node (lf 66524816023577) (lf 16107044928) (lf 66524816023577) (lf 66524816023577)) (node (lf 193520221159456) (lf 990873288056373268) (lf 193520221159456) (lf 193520221159456)) (lf 974959))) (node (node (node (lf 10134560903) (lf 3195179) (lf 10134560903) (lf 10134560903)) (node (lf 1564815) (lf 684626312492679184) (lf 1564815) (lf 1564815)) (node (lf 180325276237832) (lf 122605479002132) (lf 180325276237832) (lf 180325276237832)) (node (lf 16846266603) (lf 936839987327270950) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771370446980) (lf 3408225) (lf 85771370446980) (lf 85771370446980)) (node (lf 57728186064937) (lf 954846691940007960) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965261) (lf 5460866824533992112136) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837160) (lf 1098981670956531760) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046451145187346) (lf 13087473688) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443220147) (lf 117653516058664) (lf 16443220147) (lf 16443220147)) (node (lf 51133398278219) (lf 9002947931467330224136) (lf 51133398278219) (lf 51133398278219)) (node (lf 114248065300118170422165562) (lf 111063962566726) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107127827) (lf 14362894422) (lf 6107127827) (lf 6107127827)) (node (lf 103916399583387) (lf 138552693194836) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 115458653700116) (lf 1892547) (lf 1892547)) (lf 9445859000902036996286))) (node (node (node (lf 1677860873) (lf 3522871) (lf 1677860873) (lf 1677860873)) (node (lf 10805780625) (lf 117657408552976) (lf 10805780625) (lf 10805780625)) (node (lf 981897982089117834) (lf 14966636582) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429788191944845590604) (lf 129753513033766) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 26941189349415) (lf 116558702215196) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 6936714436824497684488) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 990906273405468720) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 1135014318682636312) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675520901268) (lf 102266258800686) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9224371956382669815962) (lf 936825693676109836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 134154378182736) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025429) (lf 878304194132918326) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 927841584031563830) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3195139))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 51131384569869) (lf 963877534855512118) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107357) (lf 1080966173204283450) (lf 12685107357) (lf 12685107357)) (node (lf 16443547813) (lf 801730896981262372) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (node (lf 417827) (lf 79169937997840) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 105015306240048) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399416036) (lf 8560226090190170095654) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26940249612297) (lf 3506545) (lf 26940249612297) (lf 26940249612297)) (node (lf 91276186993368266130636814) (lf 138548935098396) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 133605361377491) (lf 8707601867903835865096) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1062964968028782640) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 89620667170844) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 97865930522636) (lf 6241869853) (lf 6241869853)) (node (lf 114852565098911132447113276) (lf 127558113624156) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 121508719730837) (lf 113262784528460) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 116556286296140) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 8707691955289546227748) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3490121) (lf 11476770955) (lf 11476770955)) (node (lf 88859811120685952419553314) (lf 83567984312344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 12819333180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 108863060230186) (lf 16175194287) (lf 16175194287))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62126769446959) (lf 12214255656) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206611) (lf 1044909887320358920) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 134152364916786) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 13086752808) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 113262180548666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 738671705970737172) (lf 121510733455517) (lf 121510733455517)) (lf 9445872513900345131228))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 1319063) (lf 1080980471888609364) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 860288693024784392) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582820) (lf 8117504231320823922724) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81000833945388945089052676) (lf 3424597) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 819738699360550936) (lf 57727649128487) (lf 57727649128487)) (node (lf 1712209) (lf 15839256684) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 846777889042399280) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161207443) (lf 89619861864464) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 100060658843688) (lf 12550824083) (lf 12550824083)) (node (lf 14430036119) (lf 114358336749576) (lf 14430036119) (lf 14430036119)) (node (lf 1112522164304265398) (lf 111063291478076) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416393365) (lf 524323) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 14362001484) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 101165002326036) (lf 876645) (lf 876645)) (lf 2105567))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (node (lf 2214830097) (lf 927820693310341136) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 1004411578487455764) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 101166210285606) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3539297) (lf 5301985295) (lf 5301985295)) (node (lf 10994736881380318601250) (lf 85766202261532) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132505178595473) (lf 8117197971152999383048) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 14764703792) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 89620398735384) (lf 10268876947) (lf 10268876947)) (node (lf 12685090965) (lf 116553870311464) (lf 12685090965) (lf 12685090965)) (node (lf 138003542139091) (lf 81373255860236) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 134153707094086) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 16107044931) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 16107110512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 8560226080294565445652) (lf 1990851) (lf 1990851)) (lf 8658067521)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 119852807848000) (lf 138551150198940) (lf 138551150198940)) (node (lf 7986815079) (lf 909817289648767012) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 3408193) (lf 83572078723204) (lf 83572078723204)) (node (lf 1466531) (lf 954842291477512208) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 1564720) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168868) (lf 828755793683021866) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429028706310520840) (lf 3277173) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971431) (lf 837755300651417628) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 7674593206973476683784) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 1062977062656868400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84023517546404981246148614) (lf 981891931620196380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 103363488743436) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 134155988795496) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 8117414157133615939732) (lf 131954482479180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 131949449314380) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 8560136017098110894116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3391821) (lf 11476885643) (lf 11476885643)) (node (lf 127005875298439) (lf 95667712540696) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322920481182758518798) (lf 1099000917242314812) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040911023) (lf 127554758180906) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 13825065000) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832803989) (lf 7674647250169005228040) (lf 14832803989) (lf 14832803989)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 119859854393384) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 12483231802) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510666338460) (lf 93468420816916) (lf 121510666338460) (lf 121510666338460)) (lf 9335178535360133824700))) (node (node (node (lf 1105927) (lf 3211559) (lf 1105927) (lf 1105927)) (node (lf 1269911) (lf 1080983770423492698) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 9395757068) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 9003056033251550101540) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461060) (lf 3359067) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 31339370061861) (lf 83567984508952) (lf 31339370061861) (lf 31339370061861)) (node (lf 663631) (lf 1099000917913403462) (lf 663631) (lf 663631)) (node (lf 132507192107241) (lf 1062950674377408560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 963877532305375248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 1135007169977434152) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1753300) (lf 129751499767816) (lf 1753300) (lf 1753300)) (node (lf 13872496543863466164280) (lf 127555966140476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393353) (lf 1335372) (lf 12416393353) (lf 12416393353)) (node (lf 32439015923739) (lf 16912449612) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 7453331363877431509012) (lf 1892581) (lf 1892581)) (lf 2056415))) (node (node (node (lf 1122313) (lf 3195187) (lf 1122313) (lf 1122313)) (node (lf 4362346521) (lf 1134986279256391696) (lf 4362346521) (lf 4362346521)) (node (lf 50032947060747) (lf 1004423673115541524) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722712141) (lf 103365233573926) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892722831) (lf 3309923) (lf 13892722831) (lf 13892722831)) (node (lf 129205167055019) (lf 1134992876326158364) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422773392) (lf 6936642379230459625480) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 1062958370958917680) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657349) (lf 927848735823216664) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187349) (lf 138546787221544) (lf 16443187349) (lf 16443187349)) (node (lf 138003407855819) (lf 747674507178983436) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 127556905664586) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 927837185985052718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 8707854076080038838292) (lf 1876069) (lf 1876069)) (lf 1056881)))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1138821) (lf 1138821)) (node (lf 121506572230797) (lf 1135014320964337722) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 116556286296128) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1044925280483147812) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3522881) (lf 2885787659) (lf 2885787659)) (node (lf 10773348921001831055364) (lf 85772107743256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625468941) (lf 134153237332016) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 945849385739485226) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 927827290380402716) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 6567806576947399835656) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681428) (lf 103366038880306) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429659287) (lf 327715) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 113261912113206) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 114358605185036) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719069) (lf 8560226109981379395658) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 270359) (lf 138551552344140) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 981901275053113428) (lf 1663171) (lf 1663171)) (node (lf 7047258153) (lf 114360215797796) (lf 7047258153) (lf 7047258153))) (node (node (lf 15944059559947) (lf 3440975) (lf 15944059559947) (lf 15944059559947)) (node (lf 1035927981061849222) (lf 10201169944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 14966931530) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946225) (lf 8117504234619358806058) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5570207763) (lf 1335363) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 16107044904) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 8560117987306438590472) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 120958627840056) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893333) (lf 138551552344104) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 14227767360) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 9932505108) (lf 1827031) (lf 1827031)) (lf 1056879))) (node (node (node (lf 4764852231) (lf 3424553) (lf 4764852231) (lf 4764852231)) (node (lf 1237135) (lf 131954482544752) (lf 1237135) (lf 1237135)) (node (lf 5436399625) (lf 1004393986301149204) (lf 5436399625) (lf 5436399625)) (node (lf 8255266891) (lf 828753594659766310) (lf 8255266891) (lf 8255266891))) (node (node (lf 702640716170477700) (lf 3539291) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 57728185999397) (lf 981868287690899480) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465169) (lf 1099000919389798492) (lf 5436465169) (lf 5436465169)) (node (lf 132507057856721) (lf 990895278289027120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187379) (lf 5100797992) (lf 16443187379) (lf 16443187379)) (node (lf 1753240) (lf 9002920909869565952008) (lf 1753240) (lf 1753240)) (node (lf 8389615707) (lf 8560280145480326545468) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 14228414548) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124557991190806554) (lf 138552290541646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 108861583835156) (lf 1876131) (lf 1876131)) (lf 2023615))) (node (node (node (lf 1677795333) (lf 3326259) (lf 1677795333) (lf 1677795333)) (node (lf 532513) (lf 9664200720) (lf 532513) (lf 532513)) (node (lf 129207314800843) (lf 12819136548) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 114360350015526) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706439) (lf 3244397) (lf 13892706439) (lf 13892706439)) (node (lf 1053944578863022218) (lf 10469507100) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 6125057697579801018376) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 1044946171204288560) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108257235077) (lf 1080971123154092056) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443023509) (lf 1135023662652096552) (lf 16443023509) (lf 16443023509)) (node (lf 8191345281055680184474) (lf 846753699786522636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492541) (lf 120960238452816) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698373275) (lf 107214061273134) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 100060658925622) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 6936723459416915230756) (lf 7852630117) (lf 7852630117)) (lf 17249042672)))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1138823) (lf 1138823)) (node (lf 103914654638221) (lf 10939727936) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 981897974504865868) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 6936804524210208047140) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033385995) (lf 3342663) (lf 5033385995) (lf 5033385995)) (node (lf 125355399856260) (lf 9297861658262689251352) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285802504204) (lf 12819300408) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7449731119) (lf 97867943788586) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622121) (lf 8043735265026314502172) (lf 35737416622121) (lf 35737416622121)) (node (lf 1531287651155091476) (lf 846751500763267080) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139104664576213) (lf 115460666966066) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 95668450738216) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 12214796342) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995575837) (lf 129751768203276) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 8560235120479169036368) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 6912860231) (lf 1135026961187274842) (lf 6912860231) (lf 6912860231)) (node (lf 8121032745) (lf 129753378816036) (lf 8121032745) (lf 8121032745))) (node (node (lf 42332338626565) (lf 3277139) (lf 42332338626565) (lf 42332338626565)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 14967079004) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 936846584397054000) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 734172510832263184) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 95661806960680) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 8560136001704948105224) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 8560226100085774745656) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 12215148598) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 983104) (lf 66524279021593) (lf 66524279021593)) (node (lf 193522637176864) (lf 1044916484390125588) (lf 193522637176864) (lf 193522637176864)) (lf 14093889000144529899582))) (node (node (node (lf 11208302727) (lf 3244331) (lf 11208302727) (lf 11208302727)) (node (lf 1826959) (lf 85771570872336) (lf 1826959) (lf 1826959)) (node (lf 180326886850568) (lf 1004400583371014164) (lf 180326886850568) (lf 180326886850568)) (node (lf 15906726091) (lf 1044926379994775590) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798148) (lf 3440993) (lf 85771571798148) (lf 85771571798148)) (node (lf 57727649128457) (lf 1080947481506611224) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448785) (lf 630578717843881992) (lf 5436448785) (lf 5436448785)) (node (lf 1085498367919587536) (lf 13288128560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981044251920580612) (lf 878297595049787416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12013838485) (lf 131948912050216) (lf 12013838485) (lf 12013838485)) (node (lf 67626072694859) (lf 8560280116893024223240) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 114362497499206) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644171) (lf 14631067738) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393259) (lf 131955757547606) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 120956211920916) (lf 1892515) (lf 1892515)) (lf 2105473))) (node (node (node (lf 2751602697) (lf 3359035) (lf 2751602697) (lf 2751602697)) (node (lf 88521156264080) (lf 131951059927056) (lf 88521156264080) (lf 88521156264080)) (node (lf 1053955576127045770) (lf 1099000915765919782) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314358860) (lf 134151559610406) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189316623) (lf 117658213859356) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605092925651) (lf 90169080578056) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 1044949469739221040) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 10940022812) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476094877844) (lf 11677466670) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1810525) (lf 990868890009862156) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 120960372670546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537319477269) (lf 100066497396790) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423172670715281436) (lf 954863182198439990) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16443580645) (lf 8707610890496253411364) (lf 16443580645) (lf 16443580645)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 85837127537679366701088780) (lf 981891933365026870) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 1135009369001230394) (lf 16980091067) (lf 16980091067)) (node (lf 1099008067021611172) (lf 828752495148138532) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 684626317392527492) (lf 3309885) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351843) (lf 981863889644290064) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 105015708942384) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957302051044) (lf 8707800042780114944038) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44533509398537) (lf 3539313) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122137102) (lf 6862972507520915324956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 9002749773083725561864) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16309182643) (lf 1044956066809086000) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 107212853313564) (lf 3691192343) (lf 3691192343)) (node (lf 30239992635415) (lf 119858445107246) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294605) (lf 101164465455116) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792886373586534460) (lf 129757136912476) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335435) (lf 3326229) (lf 1335435) (lf 1335435)) (node (lf 121508719730829) (lf 116561319460940) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288176160) (lf 1135023662652096588) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 9002839860469435924516) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3162443) (lf 13624254603) (lf 13624254603)) (node (lf 88859811084653856798556166) (lf 954846689523728408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 14966816828) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 111062083518506) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 62125695688721) (lf 12482723880) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785941) (lf 1062924286098276360) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 8560280139982768406578) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619751945) (lf 13086851112) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 747678905225494548) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131196))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 12818907144) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638249700) (lf 8560226089090658467876) (lf 15638249700) (lf 15638249700))) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31338833174537) (lf 819738703118647320) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 15839518828) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991998988336) (lf 12348489776) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 89619861962768) (lf 12013756563) (lf 12013756563)) (node (lf 16308986035) (lf 954863182198259752) (lf 16308986035) (lf 16308986035)) (node (lf 16577650839) (lf 115457848393736) (lf 16577650839) (lf 16577650839)) (node (lf 66528306077753) (lf 114361826410556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715631349897) (lf 1335360) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064487963) (lf 14630469708) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 8560117993903508357140) (lf 942181) (lf 942181)) (lf 2105535))) (node (node (node (lf 13355901063) (lf 3211569) (lf 13355901063) (lf 13355901063)) (node (lf 4362346525) (lf 954842291477217296) (lf 4362346525) (lf 4362346525)) (node (lf 58829174317131) (lf 1004413777510744084) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250155) (lf 7674674288259443916838) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 10994736874783047434250) (lf 85767007567900) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16107839694) (lf 8559919828922833928200) (lf 16107839694) (lf 16107839694)) (node (lf 7986913395) (lf 15570108464) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235091) (lf 107212584779800) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443220153) (lf 119852807847976) (lf 16443220153) (lf 16443220153)) (node (lf 138003542139083) (lf 8559955859918876213260) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 114362765934666) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 16107724912) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 138554572243056) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 8707800032884510294036) (lf 1990819) (lf 1990819)) (lf 8658034801)))) (node (node (node (node (lf 548875) (lf 3211529) (lf 548875) (lf 548875)) (node (lf 86322065875085) (lf 1135014320695902262) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 131948912148544) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 936838887815643172) (lf 7047274567) (lf 7047274567))) (node (node (lf 83572548509830) (lf 3440961) (lf 83572548509830) (lf 83572548509830)) (node (lf 1351717) (lf 1080943082922934288) (lf 1351717) (lf 1351717)) (node (lf 59929625501773) (lf 1826864) (lf 59929625501773) (lf 59929625501773)) (node (lf 1957999) (lf 846770192460939306) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 3309941) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403384971407) (lf 85767007764508) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 8560036922513145774088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 1099005860212703280) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 107212853674012) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 8560136003903971360780) (lf 6241820749) (lf 6241820749)) (node (lf 139105067180221) (lf 134156257230956) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8117414157133615939724) (lf 13087211596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 1135039055815114828) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 8707709969688055742500) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3457357) (lf 13624369291) (lf 13624369291)) (node (lf 819750800901554310) (lf 100065759117336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858300615) (lf 13289119814) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 129753781469226) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 14227767336) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443416725) (lf 8117369107938839773192) (lf 16443416725) (lf 16443416725)) (node (lf 8121147507) (lf 111063023042616) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450345598984) (lf 131952334995496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 801722100888240148) (lf 138553297944732) (lf 138553297944732)) (lf 9445872510601273245884))) (node (node (node (lf 1006706695) (lf 3227943) (lf 1006706695) (lf 1006706695)) (node (lf 1269903) (lf 119859854639194) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 12818939916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 765703199339659302) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 26940786647049) (lf 1080947480969347096) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965263) (lf 1004418179181199434) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 12616958000) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 981891930814890000) (lf 1220629) (lf 1220629)) (node (lf 12685090995) (lf 102258876825640) (lf 12685090995) (lf 12685090995)) (node (lf 14363033752) (lf 134149546344456) (lf 14363033752) (lf 14363033752)) (node (lf 13872528070710259417144) (lf 129754989428796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6789122479188201341064) (lf 1597516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 116562057658446) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 7748479269057321205780) (lf 1925349) (lf 1925349)) (lf 2056383))) (node (node (node (lf 13745036271623) (lf 3227955) (lf 13745036271623) (lf 13745036271623)) (node (lf 270361) (lf 95667175669776) (lf 270361) (lf 270361)) (node (lf 58829979607051) (lf 1062972117538930708) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930637) (lf 7305757421183091310630) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3342691) (lf 11745222795) (lf 11745222795)) (node (lf 837765199679471754) (lf 95667980976156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131955422773392) (lf 81372987424776) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896979) (lf 936859778536783920) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537345173) (lf 963859940656201752) (lf 10537345173) (lf 10537345173)) (node (lf 12684927125) (lf 954876376337989672) (lf 12684927125) (lf 12684927125)) (node (lf 120410684874907) (lf 91268860657676) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 129755928952906) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 16912449603) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 954858784151928878) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 8707908119275567382548) (lf 7315726437) (lf 7315726437)) (lf 8657969217)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 121508719730843) (lf 10939367488) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 131949449314368) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1098968476816900132) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 10773348921001831055364) (lf 6862891440528599253016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124504285802504266) (lf 134155384815664) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584210991) (lf 990885382684278826) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3449251) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 954848888547278876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 93467615510536) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 108863597101106) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 1335336) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 116560447045686) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 115458116829196) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653533) (lf 9002947967751213940810) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 9298140914424935563348) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 115459727441956) (lf 8121098345) (lf 8121098345))) (node (node (lf 42332338626571) (lf 3457359) (lf 42332338626571) (lf 42332338626571)) (node (lf 8486322024707295297670) (lf 113259898847256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 14966980688) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 828760191729549360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422773267) (lf 107214597963811) (lf 3422773267) (lf 3422773267)) (node (lf 32439284424723) (lf 983080) (lf 32439284424723) (lf 32439284424723)) (node (lf 47834326425623) (lf 8707691939896383438856) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 127555697705016) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715094462601) (lf 11678277678) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 14362001472) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 891794094777827348) (lf 1827023) (lf 1827023)) (lf 1007735))) (node (node (node (lf 4765048839) (lf 3506473) (lf 4765048839) (lf 4765048839)) (node (lf 1564823) (lf 138551552344184) (lf 1564823) (lf 1564823)) (node (lf 7047012361) (lf 1004396185324437524) (lf 7047012361) (lf 7047012361)) (node (lf 7181262891) (lf 846767993437683750) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3318163) (lf 79174300680324) (lf 79174300680324)) (node (lf 57727112224777) (lf 83570937397272) (lf 57727112224777) (lf 57727112224777)) (node (lf 663629) (lf 1099005865245966440) (lf 663629) (lf 663629)) (node (lf 141303419347153) (lf 1044938474622779440) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46731190509573) (lf 89620398538776) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685041829) (lf 113254932676648) (lf 12685041829) (lf 12685041829)) (node (lf 1736856) (lf 8560226073697495678984) (lf 1736856) (lf 1736856)) (node (lf 8389615675) (lf 8707908141265799938108) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 14228676692) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 117661971955796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 111060607123476) (lf 1925351) (lf 1925351)) (lf 1958111))) (node (node (node (lf 2751537157) (lf 3359031) (lf 2751537157) (lf 2751537157)) (node (lf 10805813401) (lf 9664299024) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 14966620196) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429734148749317144652) (lf 115459861659686) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892968591) (lf 3260781) (lf 13892968591) (lf 13892968591)) (node (lf 8633913991695749628042) (lf 10469605404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 738665108900970504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1062960569982206000) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295441557) (lf 89620399194136) (lf 14295441557) (lf 14295441557)) (node (lf 846777896962130068) (lf 131949449314344) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9224371956933029675162) (lf 9395634188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 127557308317776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 100063611715638) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 91270471270436) (lf 7315693605) (lf 7315693605)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 121506840682637) (lf 13087211584) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222010417) (lf 1080977167783411788) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 101166076067876) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3375433) (lf 5033517067) (lf 5033517067)) (node (lf 1368103) (lf 10200875032) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 14966784056) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 7674674290458467172394) (lf 16175194347) (lf 16175194347))) (node (node (lf 114909770817677) (lf 3219847) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941189333009) (lf 9298140883638609985564) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804051) (lf 9127198728) (lf 14832804051) (lf 14832804051)) (node (lf 16980549875) (lf 120958225186866) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 100066497314856) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 134149814779916) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 9003074078436385194076) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (node (lf 516119) (lf 1080977173353726030) (lf 516119) (lf 516119)) (node (lf 5302181895) (lf 1135039055815180400) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 134151425392676) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42333143965709) (lf 3293523) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112241189) (lf 131951596797976) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 15570108479) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722499121) (lf 945853783786012720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 95662612267048) (lf 12550856883) (lf 12550856883)) (node (lf 16577650899) (lf 8707709954294892953608) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 8560235107285029503032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 13087719478) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 16912449600) (lf 12416639129) (lf 12416639129)) (node (lf 1585337443753263136) (lf 1062930883168043028) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 2105595))) (node (node (node (lf 13355786375) (lf 3260715) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140627507527822) (lf 702640711002193936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857751449608) (lf 846758098034458644) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906726059) (lf 1098969576328527910) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973575) (lf 3473761) (lf 1140973575) (lf 1140973575)) (node (lf 57728185999369) (lf 10469310492) (lf 57728185999369) (lf 57728185999369)) (node (lf 925777) (lf 6789032397843495747592) (lf 925777) (lf 925777)) (node (lf 1153054011731837136) (lf 13556596784) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046450943836164) (lf 819744752580083736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443138213) (lf 8053588008) (lf 16443138213) (lf 16443138213)) (node (lf 12765696388745191374874) (lf 9003056017858387312648) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599019) (lf 115462009143366) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127819) (lf 14631329882) (lf 6107127819) (lf 6107127819)) (node (lf 138001394393243) (lf 138552827412566) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 127553281785876) (lf 1990891) (lf 1990891)) (lf 8658067577))) (node (node (node (lf 2751668233) (lf 3522875) (lf 2751668233) (lf 2751668233)) (node (lf 303139) (lf 9664659472) (lf 303139) (lf 303139)) (node (lf 1053962173196812426) (lf 860288695306485802) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 7674755353052736733222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175837705) (lf 3441009) (lf 26939175837705) (lf 26939175837705)) (node (lf 25841409253391) (lf 119857237147676) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211795902611) (lf 7674584199774221926408) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 1062963868517138480) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098981675118133396) (lf 11677564974) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6241869909) (lf 1044912086343614476) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419804) (lf 127557442535506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 107214598045750) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423205656265465914) (lf 100063611813942) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638241445) (lf 9002758795676143108132) (lf 15638241445) (lf 15638241445)) (lf 3260675))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 85837127663781805736280084) (lf 1080971125167358006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 113254932774976) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 846766893926055972) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3350935) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368227) (lf 1080943082922835984) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 122607894986800) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168874) (lf 9003056034351061729318) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 82208726765350394861289480) (lf 3178869) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 91277957943849737030778894) (lf 783712101364776988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 747672308155727880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9224480056519836713138) (lf 1062970465587003440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 7305739392490930634764) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 134155183489116) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3277079) (lf 1597579) (lf 1597579)) (node (lf 6936696433977169445004) (lf 117660831105100) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268019740704) (lf 1080983764853276748) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 103365099356196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3293515) (lf 11476787339) (lf 11476787339)) (node (lf 100617059360903) (lf 83570937102360) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322785372643846045710) (lf 1004423675799896124) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943791) (lf 115460130095146) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 3383707) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737416572945) (lf 524328) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319253) (lf 1098953083654111240) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 8560136028093227171896) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 116559171977256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 117660227125306) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 91269397528596) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345000124))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 1564833) (lf 117660831383638) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 14966390792) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108036326) (lf 8707800041680603316260) (lf 16108036326) (lf 16108036326))) (node (node (lf 9887797112474236461066) (lf 3408215) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 57728185999399) (lf 9297978751853001097240) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436465229) (lf 16376127604) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 936849882931986480) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 107212048007184) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 963870381587218472) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 120955406614536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 115461338054716) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780617) (lf 548928) (lf 10805780617) (lf 10805780617)) (node (lf 67624059232307) (lf 16107044940) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 103364025614356) (lf 942183) (lf 942183)) (lf 2056439))) (node (node (node (lf 13356032135) (lf 3244337) (lf 13356032135) (lf 13356032135)) (node (lf 270365) (lf 1080943082922639376) (lf 270365) (lf 270365)) (node (lf 43435877294091) (lf 1004417076045676564) (lf 43435877294091) (lf 43435877294091)) (node (lf 15772246187) (lf 8560118003799113007142) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3228003) (lf 9731956871) (lf 9731956871)) (node (lf 10994736881380117200906) (lf 1080949679992406044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027440272) (lf 9002641686692668473352) (lf 14027440272) (lf 14027440272)) (node (lf 8255348851) (lf 15838576688) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312403) (lf 89620398833688) (lf 10537312403) (lf 10537312403)) (node (lf 12416491669) (lf 131948912148520) (lf 12416491669) (lf 12416491669)) (node (lf 121510733373595) (lf 738667307924226060) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 115462277578826) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1335416) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 16912449656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1597603) (lf 8117513229723985657876) (lf 1597603) (lf 1597603)) (lf 1056889)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572230805) (lf 981891933633462330) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 8053686336) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 945846087204601892) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572548509828) (lf 3473729) (lf 83572548509828) (lf 83572548509828)) (node (lf 1315073083908046852) (lf 79172890886160) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132727140365) (lf 122610311200816) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211051) (lf 11408900138) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 1080949679992602652) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9002758780282980319240) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1099008059235991600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 1134996726765027356) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 12214337590) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 108861046964236) (lf 8389369941) (lf 8389369941)) (node (lf 139105067049149) (lf 7674755370644922777670) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (node (lf 8117414155484147122316) (lf 138546787221539) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 138546787582028) (lf 680003) (lf 680003)) (node (lf 8121032807) (lf 108862657576996) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 1035927981531652258) (lf 102264782405656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405666967755) (lf 14966898758) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 134151828045866) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795094032) (lf 14362001448) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269653364884) (lf 101164197019656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 114361557975096) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345582600) (lf 13087211560) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 622656) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553297895580) (lf 828743699055116308) (lf 138553297895580) (lf 138553297895580)) (lf 1056891))) (node (node (node (lf 2617319431) (lf 3309863) (lf 2617319431) (lf 2617319431)) (node (lf 1564827) (lf 1135026963804553306) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 14966423564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 6936741474914936373286) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 3473755) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727649128485) (lf 83570937298968) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465169) (lf 1062972121565462608) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074449) (lf 909830483788398640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46731190509587) (lf 1080953530431176720) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416606373) (lf 102259682132008) (lf 12416606373) (lf 12416606373)) (node (lf 14363033752) (lf 8560181037701221892104) (lf 14363033752) (lf 14363033752)) (node (lf 13872528070710125199416) (lf 134153036005436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 131955220676686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 8117414150532183326740) (lf 1990885) (lf 1990885)) (lf 2023663))) (node (node (node (lf 1140924423) (lf 3277107) (lf 1140924423) (lf 1140924423)) (node (lf 4362346513) (lf 100065222246416) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 1099000914557960212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792429645) (lf 7453331373773036159014) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706443) (lf 3211625) (lf 13892706443) (lf 13892706443)) (node (lf 1053944579064422562) (lf 100066027552796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16107839632) (lf 8117233999950018412552) (lf 16107839632) (lf 16107839632)) (node (lf 7986896947) (lf 945866977925742640) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525703317) (lf 963877532842246168) (lf 117108525703317) (lf 117108525703317)) (node (lf 16443220133) (lf 1080980466318344232) (lf 16443220133) (lf 16443220133)) (node (lf 138003407855771) (lf 93467883945996) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 134153975529546) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1080959575597350958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 747687701318516772) (lf 7852597349) (lf 7852597349)) (lf 1056833)))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 88521223348365) (lf 117658683621440) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 1135039055815114816) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 97867541135396) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3162439) (lf 5033287691) (lf 5033287691)) (node (lf 1315106069256880132) (lf 702645109048705048) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12249052440094493458444) (lf 12819251250) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449960495) (lf 1062942977795948586) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697059465) (lf 3506553) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 981870486714155036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 801715503818473480) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 111062620389426) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642899) (lf 548904) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 119858981978166) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 120955675049996) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653501) (lf 8560280153176907939914) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1409392645) (lf 1409392645)) (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1080980466855444564) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 120957285662756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143932939) (lf 3490127) (lf 42333143932939) (lf 42333143932939)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813078204559) (lf 14966997074) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 846774590507466800) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 13087211555) (lf 5570453523) (lf 5570453523)) (node (lf 11289668611578869858322) (lf 16912449576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1540295949585891350) (lf 103363220307976) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 11677491246) (lf 10268893321) (lf 10268893321)) (node (lf 66524816023593) (lf 14630469696) (lf 66524816023593) (lf 66524816023593)) (node (lf 193522637176912) (lf 936830091722620948) (lf 193522637176912) (lf 193522637176912)) (lf 1007727))) (node (node (node (lf 9597689991) (lf 3162411) (lf 9597689991) (lf 9597689991)) (node (lf 1826967) (lf 83572547584016) (lf 1826967) (lf 1826967)) (node (lf 7047094281) (lf 105013292957716) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 11140464678) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798154) (lf 3375457) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339370061833) (lf 1134990677303197720) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436448785) (lf 1099008066416705644) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314385) (lf 1062952873400696880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182728842672787832836) (lf 10939990040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 116553870213160) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 8707800026287440527368) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9003074060844199149628) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 14362632278) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 131955623329876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 114359142055956) (lf 1990887) (lf 1990887)) (lf 1958079))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 22541666230281) (lf 22541666230281)) (node (lf 10805813393) (lf 116557896908816) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 12819152934) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408012) (lf 127554489745446) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 113260167282716) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 6789140484234552836104) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 945870276460675120) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 107212585238552) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675520901284) (lf 100067235512366) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9224371956933029609626) (lf 909804095509233676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 129756331606096) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 981891932828155950) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1135007169977516086) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 7674593222366639472676) (lf 7852564517) (lf 7852564517)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 121508719763613) (lf 138549404860480) (lf 121508719763613) (lf 121508719763613)) (node (lf 96716463925156082222497824) (lf 1135020364117164108) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911015) (lf 7674674287159932289060) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3424585) (lf 9597722763) (lf 9597722763)) (node (lf 30239724216359) (lf 819738698689347608) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 1004423675531460664) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 103365502009386) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817673) (lf 3244411) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695688745) (lf 1134992876326813724) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416787) (lf 936823494652854280) (lf 16443416787) (lf 16443416787)) (node (lf 16443662549) (lf 127555295051826) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 107214597963816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 12482773050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 8560280119092047478796) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 9003074085033454960744) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 10551816850932691550222) (lf 113262784872526) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 47834057990151) (lf 860277697908342792) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582820) (lf 8560181053094384680996) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42333143932933) (lf 3342675) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339370061863) (lf 10201530392) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125265038) (lf 15570821224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454063665) (lf 990889780730806320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1080959575597105192) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 108860778528776) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 9003056044246666379320) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 12483584058) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416630936) (lf 13825065036) (lf 12416630936) (lf 12416630936)) (node (lf 193522637078560) (lf 97866467393556) (lf 193522637078560) (lf 193522637078560)) (lf 2105591))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 9664004112) (lf 1318945) (lf 1318945)) (node (lf 180326886932488) (lf 12819005460) (lf 180326886932488) (lf 180326886932488)) (node (lf 16040943819) (lf 6936777503711955402790) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 89464347826474012186542088) (lf 783712100156768284) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 663569) (lf 6936606350433440595976) (lf 663569) (lf 663569)) (node (lf 1153054011731804368) (lf 13959299120) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981046451145187332) (lf 878301993096364056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443138197) (lf 138546787123240) (lf 16443138197) (lf 16443138197)) (node (lf 12765696388745191309338) (lf 9003074032256896827400) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599003) (lf 127556637229126) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 16107044899) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 131956025983066) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 129752305074196) (lf 1925315) (lf 1925315)) (lf 8658067569))) (node (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 319523) (lf 138548129792016) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 12819185706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 8560199068592405823526) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 8117306057544056471560) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 1098992666072973360) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1237015) (lf 1237015)) (node (lf 1098981675520786580) (lf 113261375242286) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6241869901) (lf 1062926485121531916) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 129756465823826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 107214598144054) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 102262634971194) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16443613413) (lf 765702099828031524) (lf 16443613413) (lf 16443613413)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p33726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180481d507d886a41f2833c28920cd179e2f3908a89d31064274467b850e19ea862c1310672411c0ae50c3824e430602f82b0a17f06a485ec8db105724544154315855a0acc30f831490a724544294877922a21da85dc6a30db142e613c8126a16f079c11350b590462432859c67d0cfe17a2187c7d9061e0972858c0670c4a113a857c28b0ec21d6c1a550ad81e203b401650ab8032174406d4db98fde16ea6bdcdb91da607f46bd50a98fde16440a98aa12066427a848c3f32121429e3af85a50f4d42462c89090a14b106c0748fdca1470a14020907f0b96036a850c2850c36410400882b2a13f09941f981d5040d3dee28a8f7aa13b14547be509983e2039412e48c78fce426427988cb119a249c49188d7118e16ec1198536a13717e4322509184e6424284cc1df0eae13cc2ae509784f2073284ac76107d134ee2d9854a99e3186c3224cef8d3e1a742f44ce5883206441ce4ce38fce16ec5a0c7471587236c489c91512252a8613385910b752a7e5618b4115420eb454f4b4187720ecc5a04ac387760ec41db8ac299bf34ec67281fd19e1336666f8ce30402080c66c4ce399de07f46714ceb8c36190266fcceb19be07fc69c50938f7e1f1c3d14aa7959e2a9a846d08d160142463f785bb20361092847c4330cce17a2846cbbb07e62eaa845c5d900420aca1f5c41707d54226120824b03992fd6020805b01092d2632880930b920b944768861910e2182567cacf076a0eac5a44acf96ba0ebc5fa4ac58492095c0e64aa7958a2a9c1d48acea10f41e413a824b0455421609f850aa10741ec83f50818b66153a174c34b005a0ba40f783eca0ff016c159507d8b6216cc282507b8c46187c3ec433985060ce283cc275039941de3b083eaa02b1fc480a4509886a1422407c8d5101d41d601f81c1011541ce1d1819120e30664045506f88621864225506d850e186c157430581be0c121f6c41707d941ae20b876107d941a60f3822ca0cf199c05782f2862f106c18b50658626418e35586a70bd14186140809305cd417e6cb8d9b090e364266ec48f090a3da2082c1051a3203fc6b841058202041466e4c2d984e16046164803885a1954401905aa0bb12247c2505b8502027417348bb9fd6056a411c8d510450a562fb827d117622e447d891b1086241c14a83bb0e2920964438824a0b317542eb876ca0af17342e7876c90171894405505581d20492829c7e3084541463f584e10b79413e2f980351ff541362f987770cf1412e2fa86510502024c14b82e52093215c41e504782522072434c09d05c904a648d8868824704a41228122a08b41142fb85f51f19411671d85f31c79410e0a4850c8713104c1c450418bfa036a80cc40f203140fe1c6880aa07b17f481dc04501b540e60528478a06f16cc0cb802d03c60972431c92710c540d62de820520672364418c923106140c63ae875b0bd140be57a902d8b062f1268fc0e9024d0a6e7068e590576347a06dc2850535035e06b801301b50ac614382b0a057029423d480b850e202a813cf77204e3d92814c1d70abd409e2458d92897b16d407a84bca04b029423e50238ec613fc2ba50219eee124c6c9501f84e6406480ec5bd2037224446fc8e111bd40661398426a02f010c7ea802ca02b1a743ec42318b62105c3b587d8845f08bc12082309fff17247ff8678a02717c414a480d907e247440650118d461b72807c11b01a540363b087d8a01723cc4205009918a249c41450078f421a1a802c2cf0525400e2e885cb089540062e48fff91e2246c472429784fa00e414b4ffd8c9e19d27fdc27d052d3fe6068820d042e09727fbc3d904b923ce48788f29feb1ddc38b44e98e8206741d041bb8d6213a20d8c1bb036209727f9c6d10d961f627f8c515026605727f7c5f7052d3fb60ae8feb9086208647d8820914b229448d88109fd3061c3978fe7835a3f963a68fe3905a238448b4fe18d421b727efc24504860c5c3e783a29fbb1a8c18b4fd988260614398838b0e9a21d44938910811f1d7c2ba408d811e004404646e188663f6233dc61b0726018c15946778cf6170c33b46db8db61f043704fdb8c9e121c33c4fd98cce02bc23d4fd78ed20fa27eac13b027209727e9c8691236241a25ec6ad09793f4620d86ad062d3f3e20d83148f5b16d435684c08f571eac3de87ac9f9b064444cc3bd039921462da84bc900f201c428489791aa2262437c91b11491fde3fb8896800b0014001886e915b240445648579236215a7e5c4871dc53f260c9825c91df19443278ea48fff1ffc45d47fb8ff623ba437c3c30dd60cea435c7ff10dd212e425891d10d5200e237880310bd3f1e33c8fc5914a246c4784fc3923a212a453c5fd0c023e22188c41b0621200e40188a69093246c4244fc190da216e487885a9f7f09b426d80770b7a044440cc8dd0d17240440c4197832e066c01646878d1617343434fbd833206540164fbb831e06340164fb98ebe07a42ba4fb781be0c840874fb58dba17e436f480b80ce0aca212c40f0849202634a84d90fd6037c13885bd11ae237440588091196206447f855f021a122c3624fb3850e0c241764fb18486092c1164faf9e6612247964fad83ca07a423e4fab9e5a122c79b4fa9848a0934116429384fa0a4a7d3c4dd09aa137c5464fa58f8a1f0c7d1c05f00c609727d0c2730845) (ReplayFast.packedGroup 6 0xfaa8bcc8cd11b145de212820922eb20cc448517381c204328b8c8c511ae16fa8b7c2a7068e00b28b6c05b005945ae2fe8644a06f033c81b51698306060419c886b0ff90f460ea83d0a2cf078c0f2802ca2cb07ac12e43d187ee0f428b1c185035922c646688b0a2c3079c83550bd8b7e42f40d7515f8f7e1f1c3d4515d902e23e28adc7390fb1456623191578d3612a28aac76507d6454e37f87d8a2a33b8c2448edca29f1fd441e8ffaa29b07541f98208a2970fe43f18424a293236c8a3c89f08b9451613191410d330fdc34c514381be0c8408651418b2e1f842de43d18eaa0f4289fc65d05dd44f613987ef0b7d3f262d98fc8a27710943c0913991f6222a89bc6292175228645088dca26b05ac0b0802ca267168c2a55131919214e2897c8df0b6d44b61388079225716fc85e81aca2530c4418b86a705e5449e40c85bea24b094c0e651238eae118c2af51219f7a0e8a88fc0e3095544763b58578a237054c0d451198af215dc88bc4f90b5d1cd621c8737031214e234cc75503aa10442cb87e104ce235c46c887b106223ec1e883cf040e08243c0877f1f42024c32886eb026202f433a88f110ae04a441c82e506721cd434c88e4a22b09e4090511383220e82888c04301a5041e15d8106a21f06441d1510d80b60ac2885c61b056144260e5808ca20f1a8407586df1f6a426425f510583d215da881c69309514406312844ca1ff075c2c590fd8ea6157a87dc27502de08a23d9c1f30ed615da364c3d105c23f3a361c6c90f661b0a87cd0ef21ef224446f85bea1eb206c44850f38b6613e47dc50f181d23f3a877c7ef084943b639087a2a1d740cc10450e981d24332873c7ef203a109286bd0d70d8d43962fd8644a1c700f4870c0a501b1437e10490330b7943763af8576a1b71a4c21c84aa920b224c48250d9876a0c9c20f50d7a19e16fa86ac1b704b9434e21c845ca1a340d404450cf91be240a866c6a31f9d432e3568fcea19303a404450c78c3641fa84cc6190c89420e3a9855ca0e723ec46c50658592384a82ec89111be36e2829c861106d40d602b805904b940864008834a03f17e43205015847e23a2809c6a1097d401600d80849ff317e46754fef8ea640a27efc7e11fb3165c2dd4fb78d460c4a43ec87d11c5215646f88549f431dfc2f9878085d30a2c174430f88360c3a5a4c0431ff12a9e1408b48901315fc4044315850e0c52463c72f118d2a7e20c9072925f106c832492d850e420a495c267206924a63f385ba924f17dc7fa4925881e407a491c3b31fb124868108f72923f16c484c491d891641723aec75d2029200e04e8802860b1054182491b953e2a9a48ac40f20a521a632a8868921f091c7ef490b80763fba480c5f71ff5238613e901291ab17c4802433785060cda147c27d051d109e207842685c70a0417142e785020b9a172c28105c911c6216847091a309bc7db438b88260e2a151c27f05450a9613f82a486071054181446f885a11ba1c3c413070d0c1e20a8306852309f4148433b85060cea44ac40f1f41108e20784228843103c210441f881e107a27ac42f09e911062158440905f22544174893912a224a43ec89510f921e644a8878847f238411f483391c220ca45bc8e1116d228e47088d09037238440d488791c2228a416c8e11059003e443800e908f221c4234817910e205a439c88710e5200646a8800902b235440a48bd91aa22f247fc90111fd22d648088b49143240445048c3922a230a464c9151191227e48a889e91f7248c49048cd92462332455c9231155239649388e4900b249c40248cb924e232a462c927118922be49388ae90f7249c43d4875924e21d20f0c8fb03c1062e47d818a91db23ec485488391f6220a3acc90f0eb12206487888090cf243c4334813921e204a432c91d10c920e648d88388feb246c3fa48b9923622e23ddc92f0f7523ae49487ba91d324b43dd48e792561eea472c9250f751d6648f87588b9323a42e4483b91ce172241cc8e50b9120de47685c8906b23ac2e4423f907208fa417c83b047d209e41b823e900b20d411f41e1905e07820c5c8270315003e402800e9003200400747fd8ffa003a3fcc7f9001d1fd63fa800e87a710441e943cf88220f3a1e8c41107a113de21784f69b7309cc6dc5095882e4252047c5b1011d41fe143907ea11f0a248475077882e41da842c435210940fe312903ea0a309c482850198fde406282dc65520b540e62199038a0871c1482150258866409214bc5f5052d400e02e9002a05710cc81550238b62408a7eec41b1fb93f5e20b8fd69f7316947dc431388360c4a18cc41b063113062da84c085db0a2417642f185120bc2177c28905dd15c62d8857088ff10cc23f4479886611e223bc43308ed12ee2da84ba897316d425c44bf8b6a12fa1cfc419073d0e8e20c83a2874b10641d24505886a14121f7c41707dd0fa620b83e887cf105c1f342b3850e0aca157c287055d0ad614382b485e70a241794fb3814e3eca286c4350a19141e21a8506855b0a1c156444d886211322a3c5b30a8d0e7620c839c874310641d0434b85160d2a17ac28905e9113e218844e889710c422544478862111a224c431089111ee219847a88fb10cc23e450b886a142a2bcc5b10af115d62d885748ae716c42b945778b6215da7d6c4331f5942c621890b0a117)) (q (ReplayFast.packedGroup 6 0x325c63b838319361dc41508365198d0a869128c7f0dd6145c65c82250a2e32e42fb8c7704fe105c20d840b0f42330c328890b136e20f441c82a116411dc663b8c4d0ddf489493e440d989a103420d8b80881b489463f927b18ed07ee01d85f703f60a4a1c2d14b100a222219bc26522ed07ee20b88451086208c476815d245e1c5a09ac1370de613da04ccca3189a31cc9418c5f0076325c1ba837d160a2ce466185f51ff620f442288431082215c094882311e6026463f928724b9026644183a7026231dc20683c30ca207ec19d833705c60b9c3b987710dde0e1414f82f905fe0bf404c88e9251e08fc13081349673402c63f83c3191631dc20b841b056e0be459c4b0598be31dc20b8247049e106c3b787232546330c805879b18fe32e411583c3040249ec58252a3807617d47fd883d1086210442b8129110623cc0fd8c7f24ba192c2ea8c8b0ce61aec358863f197d07ee0988c77081a0f0c32882e305ce0cec1fe83ff066e19cc17f82fd01321bbc37887ed03f60e1480a52a180160cea1fdc65b0d1104d61e1888307f609ac3f184271122222411f88e5026a02643a981e0a51f105c9478156a53f224c48c48f591da23d294ec33b10e620da94dc12910fd4a1e2e685dd0e51171e15185c706714a0e943928318e54a663fa881ca5070d3c64d8355189a328c912928318fd4a5e3bb841d17794a56011801501a94a4e00d80d4a49700f49255291802a008c069528f87f22d32945c5cf25154a3601180d8a517175c32252738bf249ca943d28718994a2615b8c8aa50f4a1c6454ff58a2a1ba47fa528798ee0adc20d922518fe4a1617c8b20a50731dc20d8c8b05f210745bd525d882e106c92e47158e8a1c52940c1cb010d49fe00a801d011549f663f927b85f2322a805c4170836197492e42918522402c33a5229878648a293cc6f90a1132b63ba8fda98ef31dc20c841b20da32b293bc5290aa949d640781a100fd49ce369863ea0a71954829905a816f02dc3fa527187660ee45c7526f8022036a927c4170832106c177924f05d949b620d926b96420c8459352698baa1a02656ccad18ed499e2e585d50d0949967f181a8a4c7196c81552618bfe1e6c394525f8baa1a22656ccad197d497605182f4a4b7004406a4cad995a483c6224cada4a6115465652598cce02bc17a48e1806a238292bc5d508f520260ef8757101106ee07c81baa4ab200442252538832106c928c62500ce0ad2927c5d500360ad2926c65b20493f6e2fa8ffb20163f6a925c0872493006c0695175a2ea081a923c16d0aa9491625686e0a487017483a52418ac2409291fc53b247b0174226523b8d7619ca91cc5290b5d48be0fb922ea46f102457952358df21ca2919c417083248c60a48705069548be3b7840aa45b23cc339522b90260312914c00100060b9c7e0833aa44f138c0935225882e106c90a522387622c9a910c417083644fa90fc77717c948763758131243a0ce443881291046241c0ad83b90e2948761d683ab02b642d438a521b8bda486635d8674a42f0f0c830c65120c1204e4098840a42b028c17652138076056c7f58292a4231bcc09b84f4a41f106420d920d80b60ab2809c4e32025482e208875511c9482643a8888a40f0a241438312a2a71c0c8a947818eaa1e02147c03b051d202619288088e8f1cbc3a3520595861d3a901c65d0d01455e07191568fff1ffc2e452018f7e1f3c36c51ff8e5e061c29c51a384e203848d185bea3fb07cc3b58574a3371f848cd51fb81ca039c01651f983ca078c8fbc083010200b287ad0f5084d0f3e0ea8755079d47d639f83a4a3e715fc23184c71f2147c63f791eca3df1f047d28316a2e709c42699172a3db09c426f85bea3d71cdc0c4838aa3d30fdc5d451e78b2e08228f2c18723c71cbc29b4d3d9c5a34f41668ed68533036414c903aa3c30b4470951dfa3be478471082cd1d91478616d82d51c09477e68c8d33059e33da43cc5bf23b221e447151dd9f7a00b419f83a0a02f028c1449016a3b7028c06c50eba1d616ea8e7c3b3239d47661d981850e620e2a8ebc63b124547560ce8546a3a709b40d651d18e5e1d228e7c185237547360f18226a397417c48e8f68a393051c0a1825ca38f18e422e502f89f2154a58ed02f0b2616542bf8b1c95372b043368abc95332a6c2c9859715312a6e56b85951535471626084e4a38705e411351c1845a41a40f282f2a37f004c04551bd8026006c04551bb8fce44ae136912aa3730c548dbc011003603628dac1e70806089a8d9c41703ce09728d8c1e707d91da63de87650ed23ed42f4516380f2458a8d7c6ad01ea12fa8c7c189231d46b605191ab8cba0bc28d4c4d5179145862039160a1df09cc877464989aa137c54746478c8e172c324410d903204320b9c0f1054e0c5a0b2c16502e600b2893c271224e043a8d3c03d01a1464e3569192a34b19941794195832a0e728d1c4a9234322d446e519f830e08fa8cec58f04da466e2dd90730efd1eee43c87baa33314342975197a15a0c5a8cac435086615ca8c9c0f5062d46460f3822aa31f1cdc1c4518d897a419c8655189a31206b2898d1311165462e0f6825ca31320ac4135187809e183c8105185849a15da8c1c2530745432e07a90caa303200442f5155882e45528bfd0730b7545f61268126a1cf09cc873517b83e6) (q (ReplayFast.packedGroup 6 0x2b5e2c08ad698f322e427a4c6f8b6a4bc25b6cb6d09a22dba636c603207521a613e890b209221a2635c455188d31a63018c5a98cb16cc562854e98c716cc2da8c7898b7010406d4c53807a028c8074c498bba173c3444c3b85020be44344c3981460bc2616c13f18c119c611085b1037714ac2d5413f837604fc11085b10ce216aa517c25b0492049a338c52b037504fe09f8c4e83771f2c3e181bb0ce24b7433881bb145e0dcc6168cd719a61dec6554c2d985a1dd43bc836d195130b6668877706da329a517c67103761f543e186d9198216c41b98367185a28bc64a8c870e8a30ec2bf8c2e945f28bc35d8cd719421d145f34a2f985a16c45178c38985b33446478cd3193e1aec3a28c3c945f15fc6164671837604fc66087cb0f8616cc2d885b51892314c6368c6b0bda318c63787a30eea40e4632842d0c9e121c5178a3318521564634904318b61bac41d88f30ce1318e0dd813f189231ac63685b50b6240e463284870f961f0c1b787a9256906ee09f81bb211631220ddc37306da1f2c3e187a70c021a2432e81ba98ab05e406b46758a3e41f21afc1370de64a720ddc36d04a21f2c1f68cc10f86320465d8ca506e60d6c1b38cc90f4e326464e877907861d14602413f98c64af4630867518ea33046628c6318f606ec09f835f196d06ee09f85ed0a6a16c42da8c81260232dc14080930ca214ac2178c55200220444788cb525f216a42d58c470ede07dc01886730376030263dc53519020a0466085ed0a6a4b946678c7b196e32ec217849318aa23c491d8c8c98f73304307860d06e631ea667c651050217b465b9301197610bc24987750dd23ffa206c2f9081919d633a8c8c98ab194441c835f8de61ba464c835f199119d663192bd19824c2c42088f30be2318c29a87d50f8616d436c8ccf18aa31b4328867518cf13946334ccf9982333c985884111e617c42d885b508ee192c6629219092632ea91dccc51902194490c4ccf8faa1f0c36c8cc10a564c2c42088f3108a205401c85f10b6216d423c85ab0b5211dc04881f70ede192c06080f9020213ac91d8ccea61700e446a530989ca32d2983c52b25f1318e6318c610a5634ea982c7a10b594c0e09b833a99570db465552ff83ee16aa316c62d10714bee307804f05920a9297bc73111c94ba632e82f2827f149409f505d84e61fbc82e8426a163070c9744c598b66072c2a946718ce21aec62c4c63a5ee3182629c5b30b6a183c3068c532162318a97bccbb25ee4bea893c4d301c2449a97dccc10b6632cc66492ff0e8a4bec64e53018b6616d4307860d18f331e48588caea5ff33249728cb70a2215642d985b1186605d42a952fd807e06fc665c05b011531ee2d985b518f642c466552fb8386154a97bd2f7197632cc244907d0b6232dc2ac8bc4a5f316cc0e0854ca19f433c36252f78a5a318297ac5b10b6a40e2979c6e9216a3fc2978c11b09cd4bbe13687e70b764bb6561874ca5d71c5c0fb84a480a7014c3fa52e98a564202973c18704da1f8485f85baa5cb148409f52e38b9a0bca970c04f0fe94b7e2d985b5256d497e2e5925ea573092412885b10b564ae411352dd86da1ea280ac3730f4914d62d885b50a6702bc333847e894b1dbc2d644a38a6a14cc25284a320294b6e29487a4a5b310243d252d792261d3296ac5b30b624afa969c5b30aa54b460ad90b5a16a1c5a967c7a906ca1e8a966c4090f4d4b2e845837ea5934afc29752c78e9e2b0c2db52c5a19e1b1a961c2330b7d44e689c877ea5830be4152413f8b6616c409f507d8df241f209fc13f0a0d4afe21a9042a57b16c42da92bb8cb611da95cc5b10f4216a295bc05d08914ad65e5858117894ace3b581f307d92b261fc83f7159144ee3f18753227545468a88d748de31bc43aa833aa55f164c957510180ce4402958c58f0e1e4abe4948ac30e914ab62029076a01b1fc480652ab82621bac0ad9047a08e0cea954c61b16093fb67f68296826b04d445ec8bd10e140068008674a54f07f47f852a58ebe15c2951c65d0d114a3e32e840505e54a2632e8684a4fb196c23d527b8baa0ac235cc66708f919d624886b90ce9497616d8e1481ff124407f80caa45f1ac42775177812a122c06241c9839206e412e500b8b5207a42d74ff581f2139a7e3c7bb0715238616a88e0998f18ac3884cb98ede1c5a237c0950c9e11ba62fc27d117e211c4854b399fea07f448688231fe12c161c682b2900f201c41b47f99f861fe2237c48b08dd26de298854a909b22ec14b484b8e461e923b9c74123a91dc62e685cb095a112c00d847a8ddf0254327848b1f8e11ba2e3c039006a33822e0c137067617047fd45c380760f0c09882e710ba215c435883d067617147fd440d854a0cbc433884c8547158484242a191ca07ee488874c813302642878c73250631dc64b8c4d18be0a841c18c9b054604c463b8365198e1bac94481fa8547325c63b8c5f054204c401d8ca305463fec2e185c50bea330c8058c7f07860a3c19d829f10da216c17142a39946325c62f81310076143c422882302ba080465c852906f90a8663b9289007604c463b86ef05450266639928318ee026464b8c4d18be489401d813118fe0a84206927b05451706094883c881b4a2463b42a3881a20f414985c50b820ce442582a2881b212409485c6854331cc2068c4d2506) (ReplayFast.packedGroup 6 0x4d9e1338f26a6cb028c1885363a17e16fa9b0c4390a714d7e9af832306522c829afcb27063e2dea9abc2731c494d561db8bb8a683386c69a8be2a43f094c0904f3f88aa3d82713cdb920362252712c7ef21ee225270dc6351bfb2eec1948b349a070cb453e4cf986c20ba24f1c9e3064a0c8c53949e396f60cb453648a7844a035a174c7c113c6229c17487c91bfa340c5dc8cf9083a38842fd87a5243e389267cce2b0bf62ccc70d8bb905ae0ed467c8abd1c0307041bf4d038f820ba43e48e011c4e17ec3d28d03177a107470e4f27a5da16fa681c5fb0cda1ddc6818e249c4f38043e082e90f92388420e8e2710962ef2713ce21083a4d02700c7c10f9238ac2fd87a526a937f63e087c90c0617f43d2935517722f945f18dfd083a1ddc79f4dfd8bfa3c9c1db8b329a0710745d742e985d217ec3018e3885d31f243e087a51a060ba471340cb8e621d32063c0cb0002031a174d35517ca4cd43bb8bb9166617442e787d70f921f541fc832706362bfc53d8b872362079c13b80e91c0209741f58dfd071e05041a882c1044e3414067903505d14d569aa9356a6bb0d441134e279a06389a9adc05d20dd4d6635684e4a6af2cdc1948bbca6ab19b49a95351a6a229cc1948a5ea6a72ebc1948b28a6a30cac1968b269a071f243e087a51a054d2e56185be9a0717f43e493471e964d2c1948be5266a0fe46818afea69f079c1f5534d966e19b45944e879d0e0b046ae534797722ef49a0c66d175d3ca625984e49cd309dc27281269c5b03a418848a793c6229c3238e489c47237447f86c093c7278c35d8be30d7634d631d8b3293c7278c69a8e2d1c460b6420e8b269a6b1f0430187c90f4a3ca49a08d351cd245b65998635166939a616182d91cd134d630187c11e521f243d285d11c020fb40f781eb26920b6416d8d35008245b29a0d3351eae18dc1948bba9eaf2c9c59b83f516493ca67ab8f290e8a0b6459a533381d24cbe13b8126a65b38c42458d68a533028c06a4bf5a53205725d5c241049a04824f1c9e317561aec59982c305b617347138bf50b9a1c8c9998df497eb1f243ea87c10f4a2f9499a87771bfa341499793309757278c5fa8bab1c592fd63e487c110962fd270cc11b007a03525fac9e31c5a1f2459b9349268e2c941f5835313c618a43024aa784ee089a4f1c7c90f82180c3d289e30d7e4d3459982c305b62f1c5fa8be5154e4cd25fac5cd0b9612442418d371cd6362c9a78f4293c71f243e086030f4a4d3435d89e326962f9499a82c3154f1ddc9a08e7a93c74d3435d8b3305860b6c73589e31c024d0499686030bd6172c7a28f4f1d3e3c4c69b86eb1c3244345fa8f4105ee362c3068aa697eb1f243ea87c117e94d3e88686ad2055340e0f38d02a69b1f243e086030f4a3d349a582c3269a4cd49a08e78a69b1f243e086030f4a3d3431c934b8f922cdc9a38b251a064d2659b9347164a079c99d534787ea2c9a9a2c05d089537ee3aa87ba97570b0c16d8bab1bf54d0e375813106754d062e6834f26614cce99a83532661386625990029c0317342e593329a070d3c1f54bab8b9a172c681805b221a2c1418593311c3238041e18ba90c6e2eaa99fc27702414cf60988338a6772cdc56e83f9164d4ce61938bb897eb24b408d83bd17e94cde47289110e914cd65f28ba907ea2ee2999c30b0562006c17853318f920fa41f5830b01560bc2997c38d125947a657f91e917c94cb62e785cb071a2c1400e834a901b00d4406435f885e0d7a979c51525e50a462fa82908b831bcc2e04fed80723fb2426c0391099414e2169052a17b09b485e47698f921da28b7c28b22dd1c562f78714a5631f749584b398be62ce207fc03101fd468e26991a2a3cf099c8f3519d8fc246728b1c26922c544b626f912c925b483c4965323a64624f24b7c26712dd0436138810c994f160c653532b80720a4a806c41720194a9e01b92a6a3df03c48f7515981c64562891c1df2245450e1379142a1b7133486d50d984d24362669c74119a50f3e1fb83cea29709948a5514184ce4502485c27d121522563f78894a6530104820413f829a04fa809c0eb20253ee62d88fb8a64f09041268124a64b132c4e75323863a2652990c9c50636265298fc017003233ba98ec6bb1665321e28a8c86a637477c16582d91a014c662698b60a62f024c32882e4a62b158423e5313a2520bb2988c5fb19e14c3e30a86170fb14bc62d192f087131cc41c4530d8146027c7e752f98b7a468425552f189f24b72972c023002a047410e80d2a5bb07a42ba523b80fa0ebc8e952198f9e1f243838ceea3c317642e8863ea3ab0194224518b8c3a112a8b8c06104b9453626a84df09962a2283ec2d7201f0b748f04f5b84ee039c12e4d3f9a7e3d6c22a900e9eb734fc6a184511a9134fe69f900f08ae3d6a807d00f1ee9410e30782a4a01f115c2298f5e901b0aec40650018b6a03ac12e4cd7850e10c4312903099a7147c8ea496f8b0616ea4b6c96d12de17a2352c6a50bd1043619280df09c2043482849258fde2492668c0ad0ace11f2406c293101a01fa667c0a305e532ae3e087c90f4532a613c891f23ee16c48c546c9839e09343644ca783ae327a650c267040d327e1338208992b09948a64c8f8fce474260ec483093e3072643c03b25e50ce6375833898f71f9c136917123c9)))) (q (q (ReplayFast.packedGroup 6 0x74c07486ad19f21b040a148fd8e8a46ea360c6691762133459386390b964d1403585d30d1a37f43f286c111fa227c711937304f2082c9c1845c9c4718e4266826d1c454f7e1d680caa7bb061c9e453db867a4ab2495c23712554f6671c93d7859a35229eac33d27a64ab26aacd5505b60b3c67e53d384960e929e8c333067a2c8c9dec185071133e60e986ad277a4ce40a185f90b9633e49ac81231a7e4d9406c801108954f3e1998388a79b0fcc56e4d559c8a0b346aa53bd8b964edc0e986ad277a050a9e5c63504e6388a80ec7ef203a225243cc7e710f14f2621c872f0a714ef62fc93bca78f222444a487984da21e29e2c7eb0b7d4f0e3f585b6a78321dc1c553bf847612aa9dec4e51a7d074e0e9935f17720c6c5c34e2f88aa38ba9ddcab115560c8c55e53878c6a388a9c0ce1b04b94df62659356a6773f540cf533587be0972963c73107661d32711c7eb1c4616fa5eccbd90b262f028dfc4d909a246fc9c341438ba6050a902c7ef2255479e0a2825ca37f1ab45df4fe78e6206147f3512f9fc606b27d5cfab1b0940be8178554a22f07cc0f5850aa1db06b47f18748994f06741d14c9f8e1e1d3a2bbd22d10810ba613885bf0213206408441d190ea0e2a0a1c14326720ba40e88bb916660c6c16582cf059a2e1c35680e90aee240a264c26507f224520e8c1d106520ba416682cf2672050c9af86ad01d22ec49a984c9024a4d649af44c98992097c13b8af30b2a1fac2de890f91b6227c22f490389ca048a0e8d33902864d7c07486ad03a2240c13c84e50249240e1d3935326be1ab459584c901d2173454e937d26da13940918125204e243c23d805b237d07469af86ad16562c9c07484e5024a09e413b8a9d273a0fc40e845778fde09cc5e784cb0aee2af413c80812316082c9c08bda8aef132c3f782730b9a1f3c895939d02fe06141f88b99194e4cd419e93310749082e2e885cf0fae1f543e781931952151c2a491c90a15074e9af8b3283a306bc99d414385d2050c16782cb2672074c5dc831b04e61fbc5c386ad179e082c65383f103a215da105cbb9056e0b2c10541d3859e02c4194935f0d5a1fac5d884d112060fc40e98c9f03a303a42e885cb0fae1f5413b80cd019e0844203825d27760742481c329059e0b2c48181d28aef108c57f889111be15dc3e487c10af616443d1872117ad329e3e487c10f4a1ea4384857b17c648144944c9f95e6099c9a985950b7a23644188c9f03aa10145cf4903a6be1ab45d884d10fd61f243e087a50f521c242bd92c71bf9082e18d8b870d5a2f3c3f7827317ca17441058aff07f2165c211889111be15de2de843f898e2f1a105c31b170e1ab45e780e90fde09cc5f287d504ee033406793bb178e2e6426385930b7a236c4718877112647ac44a8bdb266a065c8d941d3977a4d7c3568bb109a21fac34693530cda164c360912f1205050e99c82e916664d7c3568b2b164e1fb405882730286074c56e90ed277a23644188c95164a10140d741d3a6be03a42e885cb0fae1f5413b80cd019e4eec0d78211080e09740e8d3ab2251050e9af86ad1656134459382730fda265c058828d04fa17ac3e4868d166e050c56e933b0b2e450410588d711b200ec45788310526329c8f3883d166208e40e781d103a64be425487f508c210fc2bc8577222e2cba0a1d35f0d5a2cac2688b2704e603a43f680b10ba2173c2e687d70f921f543468277019a033c9a9902b0cda164c2de88d911ba22ac47f84990d82118c3148b310c0a07a42bc825d0aee050c29181970a1143b63e487c10af6164487653bd89a216f49de85910e422cb29dec4d10b7a45042bd8cab166d239e3a988e6a7771f5c3ea8fbd2366097489481e3054e00b2425c333231d06be3e487c1109506ae0d7823303554d4611b8206a06702f4594420b8b2e4504819820a93c7278c5998a7b063a2e1a99cd35116664ce453d53b9889603c418853b7a742019c9dac6ad23154ece2988552a76315542a9851d0a8d4ebe1ea837aa75b0b6415f8df8a757018c15953a985ae0afc67953a7814a03529d2c55519a6154a9d1c1f307dd4e8603382b0a72333cc1618d00a6ff018c9c84fe58e623f948b1536581da4d92904c7e904d648229aac731256139a68d085be9c3709349bf83109bdb01942a1844c9bcb1aec7bb4de39bc61afc35e8dec9bc7379435d8de299f303a43568e6885d333e470d82e916662f8c9aa8be31666191c31d8e20a73f19ec12e539d84d6132c712539b80b601641d253998fce4e5e13685bea493004492442e98c8e0ba41b28cf90c094e56263936aa7270614895539187260aca9c7c07900fa297a876d0ed16594e36259806708954e2e050821101b140160099004a28f451c4595389833a154a9c3cbaf270b0c8c5be5209a3b248242115383a6f20ca45d8843917694de69bc8b2aa703434c450c8a10b7d4df61d583af164d39265dd91cf171d386e67c86471c3639249af86ad26f94dfe1ec80ab22514df635e84e51c894dee1ec82f2a6f310e4597537580fa2c9a9a0c7e71e4d33e667c934126ea0ba29bbc42325af4b5c44653758bfa0d845998be326aa3cd267cccf926820ba42fe87cf06aa37f479a936f26e6444c9b683b1075a2c9a9b9ca9d26e30ca4558536f87720eec593536d971e0ca4591536b84d638929b4c2731e4d) (ReplayFast.packedGroup 6 0x8cc133887515e60e2c8d981e5053a44a298dc73703261a8c99c87cf246f4c6c3b9870523d70ef4889518f964e09cc3f686ad165646fc48787370d46053c99c87b10d1a37f469a93c511b6235c4648913115e232c9ef936d03224c6c8f5918f26f24f8459751eb84e62cb48f5854a921f1a8c99c87b10d4e1aac0a792370bd20ca44e447378d46053c99c87b10e6e279455e8bb9121e418a9b7c03d0115243e3518b33076a01f43568bcf0f9e132c3f7912b02fe06140c38b9917b64c6c2a386f927c91cde9b991bf0e6e18e403e826d121e4f1239bd1bf26e61a8c39b8b34a3d71a9c0ce931b0ee647ac38283f109d20e9c712531b8d4e1aac35687cf276e112c71683a500360d241794737964e09ac9e288db12261f243e0868d1a6a4dbc266936b0e9619a43bb931a8a6f1cdc0c487c90f9e232443b8536a6630d04889531b87e21c243d28b36a4d709b49f687bb11b542fe1368153217e2a828f5c7cf033a1dcc27887050a060e9459893310afa2c943ab81df0ab907ee39788c503f5463e3b9843509f6418a69ac6351a691ec614482871c5914de29b918f09e20ccc383474f8b7e236c43b891323d60b0c065474b8e9e1ec43a55237932a26648314a6d8e5e1d323dad31b05ae477a0c5c31b170105560f4850a829f503c0a186a127f21f9c3da81430d46172c3e7814f24d629b413c863b02aa0c6c1db82731e4e1cc43978b77170606441de8ca7221a0ac40e680110036017c0b680d9024105560a781430d461a843da863b0fce06843e487c10d1a2dec5d889c3138e10540718155177a19fc39181af246e1e8c1f8840504ce15ec5cf85bf25f2075446d88d711b210f421c8805122622bc4189157194208240968095006e1ff40c583b1019505560a186a117621a8c5bd814f0f6a1f9c34681551766327c2db88d7115e447c21c942b8a922ed264fc593175d32560f4822882ab18ec3f3858f0b6e236c44f8913193e0b5ca01414f82861ed45938273081e1a843f381a10d461f243e0868d0f9e2c844c989971656038c2df88db11ae236446188af1062455c88f843726f210f421c81930a8e15242788b2d28562cdc33f8723035e1e8c1f88405081215ec9ab8b2515ba0eb464a81d5213e053c04a880502aa062c3fe542b8e1e163c28c542987ea1d54387877ea84f4fc436d5349a692132c18d8bb0a84b2cac5949423a2b22cc2a10c58d0b222bd29b3c7e726cd50762c6858f179546ee2658af68f6b1ed40a186a323754fde05382f08f6b050c35187b50cfe1a843e487c1284617ec3d287a328160fc42bd936f1c4e2ec426593f702861a8ca1187b50cfe1f243e085fb0f4a0fc43d1857b28164dbc71386a128425072a11d3f702861ed433f86a10d461f243e086db0986155439087a50f460fc42bd94218b42502c9b78e27283f2ec45d78bb704da4fb48d09158a83b2ecc9ba826d0b72236c41581ab02a648da9fbc1430f6a19fc35086a316422dec1da8b7f27ee4e723dac1430d461ed460f4bdd97962f4c2628bdc983f2e2c59b831b17792f8626a84cb183d2f765ee85549163448c458915897bb1f2434687cf17962f9c5e987e704da16fc46d88d7119222bc9ee9159223e455c5ee8be1086e118427c85790496151a91dc1852475506e136818527d550660719131831244c2a0bc011003609dc06c5415898e4be28bfd17f0f01504e2658b60a6d70ee49b5513188721cdc89854118aa65006a008554a81f050c351940aa37746ec55847b582861a8c3da940aa81b30e417880a70241502e59a8bbb06362e22a03c2cf056e34329ffc7e122554ff63b7859325694fe626a9406a0132ec42628bae8f6b050c35086a320121ed2741d3fd1d0540268dd900927a3501418d9349a7fe2df28ddca9d06362aaa804c2730ede1f249b793ed26d6236c1f883f510ee4fe418d8b2526924f441f547b582861a843ee8b2715622ec41dd826d26ea402431d84cb176a16fc8e791bb1e4e236c46b8b8f046e1ed444f89131196117464f843717661dcc27884f9176e16042ae540980fa500aa03c4cb177d50162658b2aa80718ec22f540189f21dca741ce45056e3a0a861d10d21854ffe2638b7ea7fb0b3c1618df6a7f70b6c16082cd1bf1467613692b10e1e1ed48ce53f996f60ee49b583f107ea0fe45bc8aed03ce0fac199833d277a2dda9fbc3f1035d4fd62d29104a7e72ebc1908b7ca4cb49943a453f18d42139a9f7c4e70db54fb63f385bea7d742fc2dc53e9a4d64fa4536ca73063629b29f4ca5f24d749ac193831d16f54f8e19e84e8a6cb06741d2531989b64c6267cd36522511eee0c2882b122606b416d80ca899b13749c3420b88261cdc3dd91ea82874f8c2e58cf903a61ab49a28143267203a4266806b0ba62ccc5e78abd04e61fbc265827904162f6c21c85bf11b6227c22e863b17c54f9e3f0858f0b75050e0e986ad099a33e40a185ff0b964d149f186ad00d62ccc5e793e5876a09ac0d087ef09964e74902817f046e06140c38b9917b61dcc27885bf11ae232c46d891307e21f243e087cf17c615549d8863b0e9e13e43d38f2717be2f943da87790ab94f8e2668bb8a26344c425553e189561cbc11d9360a013061c9ee900903594f2e5f28aff1c47165c1fc8e268d83169c3d344cd8d82074c3568329165613340a186690d1a4f2c6fe46c1a672)) (q (ReplayFast.packedGroup 6 0x164455887c90d1a1f3c7119429074e0eb45578345155a0e7c1d0829d04960c1c17083ee83f31cdc0fc940a89ff169c38d92cc83f314dc3e487c103f210242aa83898e4a1b0217dd29b07fd07e6136853728aa4d7c39b814f09fe2b3c29282fb0d4222dc0fc838915de2bdc57a8185098e50bc9f691bb15f50e2637187250a1e1a843f3826d0ede1cdc3e487c111ce0fc41f987a70af616842dd88db11ae20ac43b8913115e2e340c28731019606a41c487490bde04c419d8fd30e2d2e365bb8b9317222e5c578c4c722b107e634f86a10d3a103c62d945d030a2bc467789b512f64c9407181f895e3103c4dc897d139a038c26381f8916f1a8420787e704da1f243e088b70e3a2f341f887a70af616ec2d588db11c621dc5c38b8d15e22bbc5768af7030a0e2407183c5105d2e361f98b8d28962e925c3c34522f522de34f869d116e51740c290bf12fa25ec67742fb881e1f9c136935f0e6e053c5c38aff173251340c2872528660fc4202889524122ea444482fb03aa2012292c7e704da2ee4579945128a6236c5d785950b7513fe9af8737029e1f243e087cf28e613fc57e86a1174e1c945ea83410e0e51a41f887a70f4a1494366837d18f740ec06d804102452f5634f86a10d3a0ee42078c5b19de10d421889b912fa27343b980e3098e27640c381f8974f1f9c13687c90f821f3c5e683f128ce31ec38e83410f4e1c1c2bd84f10b7616ac46d8503119247945ea8ba721522bea63dc69f0d3a22dc677897d215227025e6c6a10772389ca108bcd272a2f025eec69f0d3a22dc6778aa112f92bf639b81d289ff1f9c3e487cf16f62ee44e48af319de1c741a0870709e213fc5d98afd15420e9c46d84e9119247945da44ff8d422ec427f84cb283d2bf657987c90f822ecc0a990bf0b22061c9a88bb507e2140c2d587a691cf517c9b54537a6be053c3e4826d0aaa14dc1dc927117722ef4a35943d288914de2aa945526be1cdc63d853704ee05e46fd946f0d422f7439b827702f237ec0a7935f15fa1f9c34693c711ce26f496e89c0a78f1f9c4dd89bf25bb1cc41fa93c691cf4d7c39b827702f237eca3786a1029e2bf467788e707ea2e349fc818504da50bc9f68ba723774f3c46d4dfb83ce50da57ec7e704da2ee45de9453193e516a473c7c919de389c9fe857b25b914de63d855526be1cdc0a793cb0d4214dc5ce8bbd16062e2c5e98413030a038c8dd45378fce1a34a38840f1c462bbc4be897b030a1cc4677853706660d141c48dfb15e114de4bd897d19de1c7c34691bf24322bec27f853711ce2bf2a38c7e704da2bcca29859728b531ee2aa935f0e6e1f2463d943d28de307c39b94730f9250f43f3826d029e1a34a229471086a10c44e0877307ea276444a872f24162222a39d321136951c63e4943d0e6e053c3e78cef06821c7c38384ff27fa0fd45bc831b16494ff69fe8e26a88b1f9c34689c51392327c5cf8cef0b760d0446b91bf288951be5dc8be517520fd47138593178d2f765ee8b8aa8db0e841cf8199056131ee2aa935f0e6e4f2c63d8c1ea3774fe40fc4c7b8d42053c3e487cf28d6388c4be897b19de0d0438f91bf0e0e2bec27891bb18f551ae3f3826d0f921f3c4e289c915e633bc2cb83410e3e16ec8df870711b62ed427888c923c94f2e9e58bb8a8d34fe49b553c7a4164f1aa27c1e70806513a57ccaf925621cc45c78e2315dd5116a228bb48317062c5d94af99766388c57c54678d3a1f2419e9465a89e0fa4a31c1ef05e138fe5598595098e16f446b88af22b2455c55d84610b4238faa30c253024d517e35093f8a8bb26f44dd8ceea8b7236c2dd545984a60492a2bc9eb13de17a2a2ac73727d14f3e43b93cf237d07e63f3826d27da4d5c9b188d703f22012a29c877138a27245c78cef030a4c6c1c48bb5066646faa28cbb328962e3aa27c69d0f920fac1f6828b068a0bc40138ceea89b2f5c5cc944b830a42faa24c1930a95511e0a68204a6bf1cdc9af54458e5e482aa21c5df0d5d0d7e141835ea86f1f2420191b1286e089aa20c26d256150fe32b8682a87b079c201943b867a0faaa1cc28705160e7aa1bc66118712b0e561874aa8671f243e09432a6a309842dd88db11b220ac41892d9a6a206a2475c7c90f824b62466c8cd11d550d61aa87a4a8671e94a18c6570d091a9635486a4a85f09cc3f783ad0b7e4c6c46d542d868a0faaa07caff07f22f929f2c7dd0e1e1d229f0c019004e036296ec4ff25b94e0e20487a8831306249b0537383ce4ab20fdc1fb27b94c6e48985370e12474291bc3690f4946fe3e487cf09f61c7c383518f886a10c44ec8773137938fe27f8570959f49c45674d4f851610d438285e893d3255c4ac85e893cf279c4f485e898b7273c4e885e8916f274c4ea85e88e6f1a8c0a793390e6e22dc5dc86a30d5a2f3c34684cb0fde09cc62d8bdb087216fc46d88d7119222bc255823b26c21cbc5f14c5b84e61fbc35686a3179e132c3d889e520c62ccc3e7819317c634d41db8f270e6248dc5cc490f8426036245bd18f06522eec356918f06522ec431c91bf0d46053c3558643121e111c5da9383116e0b2c16b8e3f18b6353a86dc341074122de39787eb1e4e1d3411a8917116e436a487d18f06521fac31c91bf121e1a8c99c873704f203a43eb87d503263f2498d936d07621cc40658f271222) (q (ReplayFast.packedGroup 6 0x2f3a9c0d3811dbd4b3e3e487c1259d4f3e2c18c20a79751240e643ed880a0fb29e3cf2f08a23caa9dfc3f3174130166028afe943b4f1431a92c48d8f18d43634915922a2872650c1d70b063282961c7ed084d36066be87451b01245696183b912294e5603981ac8d8b1fb4362538d8f4e14ac1bf438988121f243e08388a7033b942288edaa6ef17e434250f7a1ee406209ec13d02f913365dd91e5099a2ee29b4d0cf0b714d8613990f98fde43e2602c3f317512c7e84a946320ed13f62aa84fd0aa52286450834a893316f424c88ab11b1287650e897696172c7c1fa83f916152c7e58f83f318094d2e3f3934b191d4d7e32f84af08ed472e2d087a295ef09c457b505f8e1e163c8cd491da0be472c48e84931ed92bde05e8af6a3a3362407e8d30a25f061c89791d0a6bb14ac2aa4fd982f208ba43ec3cf10fa1f747ec53518cda1e029a7c27127d94d261dc9394a66f09cc2df5331914200b2084c1090b794c962d1855491cf1f9c473531b8292142a255c4cb0fce12aa98cc73122594c0e0b6907897270cf45c983eaa5e31cc41d69208a5db0fc40a6837e810f00f4043444584e21112896c7e926d111163f384df1e4d01a6222806885d31f9c03c84df225a08ec174486985f221a296ec3f9170d4b663759302a59b132c26a8a22860f038c18352c3922a0eb44af4a1d943a0eac504529b8b4e1552938c1490ee545fe2cb917ea447079c9ae83eaa3cf17fc34048a18fae1f540a091e688bb228422e5131886244c27cec66d1f39487e30e844ea26310cc898921981d612ea904c7e926ed4796139826704da2a5a8f1c61d088d46ee121921ea343039c0cc80688d5f172c357517d84865182357c5cd0d5d45ee3908caaa2631764a2150df8cbe11ea85fc0eb09c912ae3978439095622cc45788c911ae4b0c9b04ff78fae1f5471fc0a1013e0972531d31914c50c363eb87d506160c349c04acf8fae1f5456793f71fed298e2658a629bf7018422545398e5e10e49df8538921f02844874d0b8cc20bc262dc12101d2074a5eec0ab04b914967dd852500592f561aa83ee979b05c40b680d8975b083406c4ba7848245f25cbc33d255a2e4e12583a0971b1f742c985ba970f0ee42ca8e269707090ca2c44ff877213fa57ec59127d52bee0bf83a495f310d48fe8a5095ef165486f4acf8cc20bba557c6a328612a86351935892cb100c4b249fd8c52032a4b2c345269d24564b283b313f9239e9f6872f25d922663e7819d0d4e1dcc2189063050e0a2c1d246a78d4e1aac3e784351a9e418c14383a49067342c1668df68e6f18749c64341899610e41a085be8dc71854321418b8e6e062ca054341a342447a0fcc01f0895062e57e86a10e6e1b8c0c588990681062e0c5854903f11b8e9a4940486831cdc419869f0d421a740a7868d06821b8ca1788e6913307e43e787370d3e4fa444c80830396443454f489983f2064439b818b27d209e40ba889890672ed4597831b17051c7e07184cb2261140e9f98a7486832dec5d88bb528322e3a0c5c18b0e6e502a0c5c1f915fa062c39b814f0a060d041d687370f9e20cc46688e68a4b058c0e64341829e1cdc0fc8afd0316140c1a085250e3e053c39b944f04e6103c3f386a10f921f0434688e70e624ac460f84090e3a429c3d393d10af616dc46b88af11ca245418d9424922b2de43ab8b848e3f20cc57e45258d3e1a7439b814f0f9e23343714341829e1cdc28182730fce0d0457c852510661c7c550831b15ba24545924aa195da2de448ac59107e6389a473cb7706362c8a419c69f0d3a1cdc0a786e38dc651cc2f446e393720c6c4cc45258d3e1a74a2b8b030b22389c1f883f30a4a2eb21a0c737029e1f3c0c89473077a23341d08bdd19de0cf4471897d0682224c1f988948a071a7c34e87cf138a27242f488cd171e488c3e789c50d3e1a744e485e9119a2e3c3988b7b082a1a845d887e70f921f043468503289e2e7c4198bbd08121c7485387a7176e15ec3718bae90671c3c41945038f9e271434f869d139217a44668b8f0e622dec3508bb101c610543f3868d15e6099c2c88aa115f2236c46b8bbd2636239438f8bb5173e064c3ab8bb70a06151c21b84cb25f123361de9330916f2bb418d8af283171cdc0c548338fba2dec5cf8b8f082a1d5439893368e3f101429246e3a2461d5c46646c1864226e229bcbb1175e118c5db418b83162cb2292c69d0f920d14a3244ff82a609ac1fc859d122a2234448882b10664b621a0c9bf138233ba0fcd35f0e6e053c3e487c10d1a07e455e8aab12ae256455f8ab10d4233bc1398ab50a4a0d0454984ff0fce105456084cb0b7e235c457911f086e10e455c84fb25e21dcc55d8aad0ea64bda1a0c6a1156a2ac413987e712ae256467787c9068238fc5604341956209cc3f3895712b233bc3e785971c4616ec1d383ad11b61c7c55688c90682436c8df86c08a4b1a8455a8ab104e62afc55587c9156e149429b8ac115661634263892911ae22bc8ab915908c24fd455d4537956209cc3f3858f1252236447d9429289e2aba292cab70d422ad407187e712ae25646778ab10f9e2a4c550859111b623242928ac10e3a14dc71383a7075a2ab41a090db09d21b0690c817f157213c48f145378e3a2a4c3e487c107e20fcc3d38aaf170e16aa292c7e71542236447d88d710c6) (ReplayFast.packedGroup 6 0xa2c1c48e1b086a1c14654850b0a924afa1c4c4b323150c3e3e487d50f821f3c8de927f123615542a98b97194e06741c4861f276e4434187854709f207d244ccb9502860dc435586570f9e41c40e08d332252226434f86a10cfe4d146a78e1ba8521c94297489982860dc45ca9071036e09e432b87d711324c9c092900101d250ba44cc14306e21aac8138b9520e207048948081010606dc13c818b0fae1f543e781131fee09749989065086a10c489894291c361c9444c512986ea1e741bd5071a04e062c3e7891b0aa6329c832c61f276e4e02813c6cb289922862e7872306fe0dec20288a0972b050c5ca4d338f421e6c1bf4b9583163b1215ec2bd1ca52b661da83b715b12b2e813941f0922120c6c846af9a662b2c3578c0e95970edc1dd8aca95ab3cdc79784911b0922663e487c127191abe1da8ad48287050c1b886a3237e1f3c357872311311b8e08d86da8d5f0dc43e487c10dc61e940e581430d461aba44cc71d263e072c8329071077d1b8e0a186cd06e21b2c34f86a1268a062c9c046a789023b720a1c371039651540a186a70f921f043d286ad0d5f0dc48df87cf259d1a9e1b881cb0d4e0dc439281430aa21c7439183bf033a22648df93c28d4f1a9c35781d30dc60dc4a0993fa8d4f03a43e487c102861e941b887d70faa1a9c13c81b5077a09744968e1a8d4f0dc43e487c102861e9420280e9246e46f4894864727a20dc41a686a697032e5414f8b80a77f2ebc9df8af4a83f366c2428f6ca833005c00f808aa82701748c54bef8fde2d720a1c1430e4650c2355c0411209133618d8bee82871aac32b86690d0a050ca0987c90f821e9c1c483710af6072c1d3868d20ba1332a09c3710396155225ac61d096a4d128dfc05b28b51aae3e783710396504c32b86850b96443496746a78d561ab49a281cb0f921f543e0892d26fe51242aa8553237e1a9aa09c6570d0a050c1b886ab0d5a4d14a2693fb89ca4e02967d4190aa51bbe3778ee2a0ab14546ca4f29a0aa516a779ce331ce60af47ba4eeba86e36ca482c60101b51bbe6d985171dd10dc64828f290dde5144a0f83710d421a7c3eb87d503164fec5d591bb1dd609e412e8dfb28653bae2bd87cf0aaa4ec42a985a1276e329c9af891b1d9234647758fab28263bca482c6ef0d4624141de90151e52507c967857b246e0e9ca28818b024637e42619460920b3ca4377890528a31b3c091541f8d9a048a482c3a70dde3ca49fd84c30d9a46ec96792370af6507c6fc8904a83f1a7c3e793b727614fce40b88f90ced4f0e3e487c10f9e41941d2834d0f492d161d68b44a6d3099436250d7869e0e92867c7eb219e4f0a832d473077d405630f82aea01f1fac9b44df99bf24192779cfab28bd1b1636292c29dd70b2472946efa8a21bbc91b9435202a3ca43e7818b2376425c1d08d7d92363b12377cd7d0dde191c0c5900e9afb3ca409184c30d1a062c5938b33166a1fb431a827321ad0dc63e487c10f521e8c392837127e524160c594608ddf3bac9fd818b0c8e2414a2892cf074e3ca43b784c30af6507c31c8e131afa13942fa849d095e1bbc7794eeba7f6130c0c59451259e15ec1d39460920b4feca288f290c8e062c6928f0b08aa2414775547386a60e92a38d469221e51be593946b966a0eb45914b4396d22d4c1d68b42a81b09e409080e9281951a65938a9d28cf0ee459a54358f921f041ae9434a46f1f243e08361246d51965918a9d239e2cd2a31c18515fb099c0a98afca8c32494593545f924a2d4aa2cc27304ce2b8aa03d357164d30de31d8639186d241625989028d8b24143624c05980a2ee29fdcf2902454e467dd90969bf34feca039390935f26bc1df4d3395462da41dc8b529a030edc1d88b8e86ef0b44683413d86fe04f41bb4cf386fe26be1c6837c9347268c4d78d0119e60b1c67b49af935e0b4c15c8d0c935f516469949a393460b7416282d11bf1268e4d18df1059238824d1c2d50576399a4cfc9af133e0eb44d1545d8be217d47c4545b8c3e0ac2a2cc2bd1a11515e79c85151e614fae6768d4d0a2a3512832d0651a464fac67a5065a8ae41946f7545785aa0aec72d500fa3be403ca29cd2305a633d2a1bcee90a2a3b82946c01525194fae16a82bd1a0d4ed637487169e53062c7944edb9dbe34742298eda9e534ed479486cf0d424faaa12cee71dbe151c5e78b2915ea2ebc5e18bc904ca1cbc1db9208a76b191c794c18b1e514d660f992ac9e53514c79494330d4250948c58409236d3ca679493b526b2074a9dacf290fae34fc30e943704ee4ed2a2ac7250aa94ed60e991b727693ca6a218f292865514e3eb94510d3e1a8436586cd1a7e50dca0b918aa8a35134a18814328a21394a215451a89a50c40a19451096650caa28c1432885513e1de8191212d513630a901ea8971474a24c3bf288b1dcc2a954439dbe3b9422b8d1ca86f45f45d38127200237ea406c04f101950ce68e8ee508aa3b6aa17c6af0d0950a62aa854b0326151aa12c6a10862462c00f81aea8431c8ca1041af8f921f043d281af28431c74677541f924a2ee2a0cc3bf069a4d92a05c40503e94ff669b8f4b08ae3d12998c28b26614fce2aa827927954fb61a987a4a6371c1498d50158f921f041b6901493f328444fc83ad12494fae9fc8edea7a31c8c3024bcf89063b7221fc4dd087e))))) (q (q (q (ReplayFast.packedGroup 6 0x394a2b1c3250d2a1faca1284e1258914162b185049b63515c6e14cef853e475a661d25f0c8925a698d877292cf25a44b3802c891b123c2468d9a997f38cc2428e3099633e242488f74980f1f3c8df83a297f3196c23e4beb97f2301c5f58b6119470c6c6d84c0da67609725f4c5e10ba61a225b3cd851e5e121479644cd899a2d4c5f4831f181913369c284cd16cd204e01c8ffb1026030264dc3b5182919062ed85d30c81325e2ef85d10d0131fe2ea85cd0c7d31ce7dd91f904b9313614493a0988b2d0c5f94ba1a2ce089a47cccef0db11fe63fc82a4818b03f406240c9806e07f4064429191f24132063cc771916031c64d82bf188a330c20d829117423c9c5904ba1882e419c9128cb109163132148cc8b018e326c63b82bf1651031e20b8c8b188a330c63f9067244a3134658848b192e2e840638ca306360c8c20d82ef0c960d841488c729743325c63b8419171e0a7c59340c786460c845d083f307ea031a64bcc45198631fc9128c4d082e419c658848b08362df263fcc45191631fc7938c9719460d8c64b8ca319860d84639904b0131325e20d841716f22dec3e687c507e20fd41e18b8b27da325a622c41b191648847938c77197e31141608b20997f322c9108f2718ee106c65f932918e60adc5904cbf991631dc65f82c324423c9c20d8b209e4f31dc17c8c7e84670ef488741d18fce18ec1d8829f01963c9c488823303a136c61d4829f1ca535ce32886789ac336c46b082011ae552be36e8fa6a95b16cc2da94a2a8ff1364a3f54ab82661454a54c6e909ed07b60f6814aa94f2d0c07a9460a94b165c133919aa1d7099c87554a38c32111aa4ac1f129295286054847aa93f14ec8fe549d8fe21ca245dc7270bd10a3e147803b026222eaa4dc1f30ed60faaa4cc6192479525e2fd8728a90f10cc2ff9486a92b07b40164fe587663f92997d32f0bd1524e25c84bb0f9e094c2a354918ebe15e28c2c4b909761f248c2511d83e644723b1c7630ece17a2a47c6a110a1523607584bea91702b423e54898a7614742b093150bba1412a43c65b0bd15216020808aa90708848885481813e0294428547f8fd616f2a3ec7770be619ca80ec273203951ee020805b01111ae605786b8a8f3064c65490b8a8ef138c0748fdd28c3019ca30547588121eaaa39c14f1f693e8e7d182b4a8e33a8c75584551a2938be67d8e2f1c715186312844aa09341247fd54358d463f74a1a8312a8bf17542e68644a73f4e7c7ee40ed803603b41598fdca86f1b84a1b847a8dfb1c0437e87d8a8a31ce43ec87010a8d51362888e34a34b0f6c8d254498eba0bcaa1bc0ed1f9d50d607682f28def186c15946f58dee1bd43ec43398dd604dc19c88bd09e950be0b38177215932861fc8ca08d8f1b1c3dc874ca2ef13bc8c650f584de43d2452d177114a11ba87ad0f5021d408e811847ca84b1fac13884e10b7d507e1dc9018a47f09dc27180eb247e0492063c67722ba031a9fdc277154e1e84114532f804a11f291fd32f09c603ac80986a110a21fc436e86df249a186491f8fb8a65f138c075932ea7eb08a405880989e53100c8d842bd9e520af29e8c44723c64f1e31087d8a7874c3c31f416ba2020c5c35691e282c305ac0b0841b215a09740f29134a77b481c01690ad00b60c5a9dbcf8b213a3772733c2b70596399a9d0c28706314e368338318884b09bc21246c78fca1b1a998c19103994cae01d82931fd73fac0ab41f98bb607e298fc5d71bf549a62e59268a5af022402b805d097d0af676482bd1c094b3e226806110a14abe02e808896df2dc431a8b6ea53b4b5c21352378cc611da909c6590d0545a62d387aaa2631f243de86d8943b1f9426e8a1ca2531fa487bc27321ed057e3e487bd0db9056609992128007057c0018158994f18643214ae7859a329a56fcadf15ce0c8c571511f826604c478d4ae187ea2b8286dd00b154e16ba6d8c1ff040636c25a6cae316be0fdc5a64c178fd61f8460b46c38c721b0a855cfbb195141c69e38f34990f17dc6434b39806e2ce2463c57d118d0fb63b083eca0cb1cec86d4ff787664ef26a7c69b223d329e2fa932a919b1cec46649658eca25925fec75f27e92fce3a08ca6968718949d04aa185064a72450c7dd255d187e0c2916886e31f243e08615204e2e543d2430f96860dc41878c0e86e30ea41db8bfc861f0ec45f941438f921f04187861f0c2a2e543d2840506e24ca40a18d4f04f2070445086470d421a8c3678125031603945504b958e461912550d3290f9e46fc8879413038206dc1bd87c90f821e941f888eb0c2a18a43e786450b9e0d2c0a490df284922861b882790c2a050c3e781130c8e1a8c8df910f1142191230fcb9506e2353c0db8143061e1f3c30f943507421f243e087d5125a062c5508e1ba0ca3b9230fcd4f06e206dc0e08b951c36050c30f818b15423ca68328e5b0572384a550c7cf28e1187e1b8808104f2187c8868aa11e51386e1b88081010609e43eb87d502263fdc12e8e1b050a42ac01691f9251941961638e569c370dc408d81130102020c13c814303164e04218933127160dd26a7c14303160c3c3e487c10f9e51542aa85530f461474762891b194e1dcc44cc61f276d12ce54f83a3007a2e0a187cb9502860dc435587d70faa1f3c44c8117023e0c3c0db81c1010209746999129028a) (ReplayFast.packedGroup 6 0x3347de535f8cae19748785317964e2b747118b36a4f7464c86f927aa61707a43b652a1915e353a93dc6e10625379637c850a9937517471d85ed1c711afe64d86bf1bc9326e7ba86bd1f112dd664d8b749a072eec6818be285cb464c370400785f21944821800705c92b9e32e8ae69beb49ec6fa82c31c7149ee16782b71ced49d607580e508f5471e375833a9c43399c6f882c31c41452636d818b0d12447e3f886dea1ab2ca4825cbaf064e29d2733c2cf1ccd3f4698680d89f871efc3e786de967f0f0c95082e695cf4ba417780a7062d26de350921e913703a418b486581d61a84271885090bf1974667485989ba45249e2483f89ba471a3fdc191275518f60c586d888e711cc52f807d14ad11ce03d8079153906363a09364816f12b48ea404b89163c5c2488f19009602a405680c71932063405b8472831b063478a848b1e2e012c05480ad09223c640638c9900a211ce694847304ba06dc8de4473823e071c802418d89223c642458f17009602a4056801b018e326425684f109ce1124730818d0a86013c12e811f1a510cbe2788f14816f02dc0c681ed88aa3c520c6c4911e32122c78b804b015e3a6c05b84f11cc211cc75c40558c06036a025c1ed1cc202dc2488f1909163c5c75c804b1a52013c22a84731e2a491474d404b9d7207b473080b700aa4c2c0258e1680ab02dc30784911e32031c64c84931e3a122c78b883d10ae1fdc97d8e9b0cce1b849228cd1093a12c478a8055088214c42a981c721a9012e05b81ed1cc23ae416186bb09163c5c21984911e320a14020804b005a0224045818d065d012e75c8e6109163c5c025805708e63a6c33388650dc111ce16192fb05f221647e19042865f3ae421980c7022e32a435c8479109a3a6c256901305f22cfa0f6c0b70bda122c78b843309223c6406384931e3a0a1c2788f151d721aec22a8d2900b609fc0f68e17008251ec665832f022e32a20f6ceb926160b3c0f6432f850e3eec665429584ba0e8408f81c5011909fe23e884d24f507b675c84f11e2a1834420883f10ce1fec31e827f03da12c408b84e684ff016c88481cb01f2154c2aa832f0a3a0bdc3b982ac83db016c0638f110e8a3c8c294854b0aaa13a40e382ad1f92159c42640b789163c5c2488f1904fe398478f84730c363ae405b801b015e0ac40c58fce816f3c7c2458f1709223c640f68295016d0a8e331856508f90a56a2f864709c611ea0f6cf1f054609fc730848b1e2e124478c84f109263c74239861b050e10cc0638c9901620ac4159884d0ac215942b382950ee6217c33d81ed04ba00b408f8049112f17f4678485f9d72031c64c885f023e09741cd818b0fb2218636b864690bf46ec84b855289e312b4a3040b789e209fc730804b09163c5c2498f1d1e3e0a8c30d8dbf055e21342b08f1b0c8a17f498b8e170a2a02da426c6b9219611e2278c48b1e2e3c7c14a945f08f90a562458f1709263c742488f191e3e0a8c13f8e610c3636fc01b80c71932155c2b08565223e3c6c27384af09de1b5c3ec83951e2219142fe93171c2e145437494a9052a2132239c4b109ce017c30d80e9056109fe1518dbf006e124478c84931e3a122c78b827f09e202a4258847508f61b842b085d51d36447c78d8dfb012610bc78a80551002217c23944f1853a21842788e9b09163c5c33380af10cb3f4417844f189223c642458f1710c212bc24e84f11e2a0154309842b04fe0a8c6df80371e3e031c64c84931e3a024c43286d71d724bec42f889710021104095911f0a62158437e850c90c313c44308f1490cb191c78f486189163c5c3708e9b01260154215827f054636fc01b8f1f09263c7475c92fb10be200488f856128be11da278cf1f09223c642458f17095a186443242a39e3e2b9c1514475815212c423c4473a5f63ae2151c4931e3a122c78b8e61054615842b2938509223c640638c9909e24c3c432849d095a12c423984751e2a184c02a89b70882226c43086471cc23f7475c92fb05e23a6a432c4911e32122c78b86e109ca139c74d86b101f23ae417c92fb10b2219419782b70c8a17f470b44f18f7e1b5c9d084e485474e142488f1909263c742458f1720961efc36b84e5095a13c478d82a30c7f175c2e7863e89e313c4a14504b89163c5c35c8e9b09263c749c285ab044616a42488f1926be031c64c927520961f6491b93a1895a50a2825c6690f8e1e941b98eb91c2e0be482552758dfa0a8a573cf1f09163c5c2498f1d1932031c9d08d290c364e1401884911e32122c78b86450bfa1dc470b8f151d72014407e82cd15ce211493a8554a7db0acc836805f1f9d4e8630d8645036217346685385892614ac78e41b180b600fc8868ccb011203a40d853518022004c92b844a816f04cc217803704fa242c7f680b710794c5e2fd8f22841307541fb8208a5f70be498b515b85f24bea761c5dd0a153ad62d9915a919f454c1a546818b9e1a0245ac5ff0d0908d6231875703be448c8bc88cf046a22d425443d787ae0d2a745ce8b1d6a0f0c761488f8812044613b822a8217042c11a81108d8f1f94446888f122623fc363482f88260614417533b84960faa19bc7e303ae162c19b52c58afe118c8bcc5bd22f2157a8ebc76528592bde26d8af68fbf1f7c9a84f27a02a41b436f4bdd85da029c5ee4e3185720aec68c437786ee)) (q (ReplayFast.packedGroup 6 0x1c8404680e90d7e202c10a903f13424dbca3090cb113205ac045803f237a0d2415192df16521c9c256827f20ce4c9c11893db0fe51c9e04690cb24fe46f425e891d023e49dc0748858842b07e4390808d01d205ac02e86bf101606744d0946121962264045803f237a4dbc1a482a308364b7c9f182f325d246348338665023e1f64800872719e62ca448e82150f32102a393c1f90e420234074816b00ba1afc405841b28c24f8c865889925be26848de82f30cca20fa390c05d086207e43909193050e03d4880880b1342432c38d83bd27c645da390c1f900ba518435f80e926711c6e20d827901063f240e580ab285a444a1a4c05d00824abc07483490d7f464c8c583168693106c02e804101164abc074816b04f23f24142843128c2202c86589a1077a02ac8ee432b8f2a1e2c3ec42a3942a518419581f921961894a53828708620d242aa82a30d7e19741e9871b23cd1afe046805d26de155429491bd03f2432c35f84ad0cce1c8499390228e431c9c84746bf8aaa14a4194891d175d0f4e2ff938485472854a30832b011a01742aa91010a76022c01f927f237a202c4d08899294e07e420d92df0a5e0f4c390885104fe0a8c2d086be8e4344042749461033a2684865841b25be047c12e933519e6106c39043d380ba0cac045803f142a518404683490aaa440429d852f24fe46f40fc90cb1016268444c94a725be40fc1e98859833a106c12e855506fa2164390c21503ea16842b486bf8fe61f621e9c11f06fa401c35f4349942a440429d946106560174045803f237a202c4d081f92196226431294a7050e106c96f84310aaa0f4c1758859048222741a483e10bd21f643f987210a5e1e54302489d85d6106c95687f30fb246943b288bb06f921660ce841b04ba4cd41ec83e506fa20fe3ec94550fe50f4e50a910106560174045803f101606744d081f900d620fc1d083a707a6300c56d826d182a21641f883f506fa515461e48599c4a135461543d3a8c210dc1e984c323190f4e3f383d2907f2854405838d065620fc56d8b751e6a0b3c70e483f942a51840fc918d0656130c3f3806b086e0f4e733826d04e62b32195c1f9142a518486582e12202202c0ce89a1294e0a1c20d92df00d610dc21881cb038e444c12e8333266a051405591f71a062a1c0e78329065618dc5408859107e099c44e8a5d10f607a41e9875715092a1e3f38d4f150e0edc31d8f349a9f09c426f8e66942b07e402e919323160c5c0748a15011933be256927c83f307e49f44c7d8b5a2472639c6fd0a152fc636e86df17d7186484d4b3b93420e8a586c33d074912ce27186da83f307e42598b43086e062c5869425153a09b459d86db0db2130c27187db0b7e235c4578b211a9e2caa59dcb0d03f246f48d58beb1676106463b891b077e4a1463e4beb83f22d0ca128b0d031601749b784b309c62fb45c186df04ee1f6c3df87f119de0e8c5b0c3a7262d2cee0fc8b43284a2c340c5805d011600fc25992df00d610dc95b844b0b9617543108b3b09861b543ec945d24be1e2c3c38b558a7614ba59dd14928492c3602e81f9011601042598b431be926863108741247922ce3c6925e83a31cc40e841f9968607e4a124459a28e353a0fccb6100d610dc4d084c309c607e459d8b551a9e116445941f980ba2684271844b0baa4adc0c981f90236045c26189ad16c2020c13c84b3168601ac21b843117d61b643ed87c50fe23f24654916708ee16b448e8c0f161a099c7334beb8d5628560e58e20934326b45b0827909662d0c21886db0dbe1f145f580eb10ca0494052924d211621f450a89a109aa3bca5f5c4b316c22d0c02e844b0bae172c95b89ad0dbe1fc40e58549293a2fac5ae8b5f16ae2d5438784cb1ef12fae36d86ab1c412d865f58c73099a12cc0358437135a1b7c26184e304e61fbc5b0831b1cce2fc25b0cb61167a39a46a7500387ea1e02639c06b086e1fbc6394e678c7611725f5cb4317d65092639c4d504e6515c2df4b1b8afe16542c68b1a97d709e42598c7317d607e45f6c0eb09c604925f5c4b318e61fc43e287db010609e402e84311cce1b6c261811709c64adc225900303263f242ea8ca922ce11dc2d6891d04e6017422585d7256e2d0c21b90750396152429d85bf17e62fac39488d7061e22bc6d88d4f17d9399e2598c730fe209e402e86d5024a03ac92f844a98e71fc43e2808304f24b7c21881130dc6399c0668be918e5399e371908b02261fc43e2808304f24b7c02e84311cce21940fc92b70896064c7e485cb0bae38fc0168fd5028a072c2a4872906f5399e04190e090fb020c85544b39686017421886470c324d6ca2f89ad247a1914075886509c6174c7da87db0f7e1f143f884b326de51e481244b381d6049412f827704f2307c67784b3031a0e9c199833d262e399c5dd8af310fa2e7a677cc1f12364c5c7338bbb15622dec6778b8e9ccf0c6c7118aec88ff02b423f4e219cce4eb4710545d953a2ca41368b2d0b1a16e4a2bc8db08b3227c22c456b8ad614ba4d6c6a12825266e4d6899b0646268232bc6570cb21f62a12d42503a5474e0c283b323a55056071869b282950b60a2802ca84b4ce490fc18b1135460e8c98bf3243e113c18b862123054e86351911ea2cb0c248b292e8a70b418c2f4865d1f9d4cd61cb9334a6cb459c13b825d024a) (q (ReplayFast.packedGroup 6 0x420c2cc911d0b46260409b897f24161d347fb882f23b20c043048131009a0b24152815d1046213a2ccc431086a281496384551eb9108e2f792f2826b1c2409a897914aa09b43f384230a52166452886f10b7615fc51946f191b6244c3784423826a29544bc8709132214a421189c88de31bc41dd89b28de31f9c21884350de1108e3f3826d086210d41dc84230de31d2464787311419108e48b891911be224c4b7842315f20fcc50941358e1204d429489c904e61bc43be8953026e0ee445089848efb10cc21a83f91c46165c6e483b90ea21d4c2b889708de310cc21a898d07f2165c6e487510ea615c452644a3886210d44f8877313e904de21884350e5e1cc450a4135826a1c242948599094616640a687e10bc6174401385df0bb2006421889e913ba09b43a985bb233623641f888fb045e1df452e80d5139a2794809827713a208ac23184c7039e45e209ac529026a16640bc8136894716042c98a28826f27742c08dda826b1c2428784350a5a128c1f8835906ca317444e8de71b8204dc6e48753026a1bc26e4d4a5233609b44a94c5d8fc210c42198435232a15c412587c70ea2151c1d094a5131225fc4a9898d030e1cbc1d9826d24c9128e3f08431086610d47348dcb1b9231746e68dcf0b2e21644a991950ae209b40e7824b049a1f1c3a887c90a8e13044c484a3130d39a6734889d1bb539a62198435223a39a41fa89c89cd326041fc89c89a071bcc6814e3b886210cc27284ef1c6b03ac2604e25a2ea109270bc4631fdd37d615d82b71a2d1dfe3a987e30efd353e12887d89a0704dc19dc3c306763f0482d409782664caa029c09700a5325613e8039012a453a61ec6b1093a13b21cfc33d073e0e743e3933a93e71a5434989f30e0e288a615c36f06e608ba524c7c70f492836506877314910af671082bc981f050c26048b18afe22c2601c433086a52425bac7250f552b6e21884330d7d227642c889d13212b3634588dd0b792a1e1ca82b2950b44744e0494b92821dcc4a54a838fce16da540c7e70fd6294a52ec66d139928564bf8773131122762c18a5090cf10cc21a92a490b3165c2c0898a90ab02f4104485389ce1b7a3d6c1790a5d1e062bf82348e370fdc3c047078d5a10c421980f509811b26125824304551b0621884330d42130235fc6a1097116660f49194899316642c28a5086931b0449f43398afe2892151c0f50f59097e13a816d045508560f18167045507e626c866d201d06c60fc8349036208544d683390d7e481c02e843104be03a4852947728c2202c5f882a30e361fc45f6827708b751a498b425f83f20d2404681c704bd0d2631089a1268a0cc6405919284bf01740448013036207e410a89ad0672106c96f825f201a512212fca5f25be26b402e8089007e00f404686bf166e2c9c19c91f106620934a5380f51656097c1d3918328dd0cc6471889311ae21ec0c9841b1fba3f244058331164a4cd48d983a115ba0e9c264433187ea1d5436442dfa75e0dfa12fd37d1c460fc41138adc838b4f8c8c641b183f208544d686bf08364b7c035843703621c1ca30880b134207143ec87db06921b5c8c693e303f21afc0d88707042a26b4a3082a305be106c96f880b134207143ec843700d61f6c16783490dae33c42f594a7033a1fc444e918d10a64c9c02e8431240e0ce438d808b005e2fb412f82cb0d620bdc81f83eb07e23fec42088670662108c446889f08b5214e165808d107e29fc5398e2314b520fe13a91b28693227425986db14fa130c42c8a7285bf08544d68707294e518441f81f908364b7c40589a1038a1f6436b8851231a517c31487f10fb61afc19c920706920a8c14e806b086e21545f6825f142a16ec46d885305be0e9c9f14a158af6527c23e485580d6227442a8a7f0b26412a44ec3271a9e2eea42ac62900d629f453983b71b72215416f41c5901626844d683390cca071241fc1f9042a26b43839461054606c4035843709661b6c85d947b098613c43ed88b5107e227245ad32d1c751c1e0d881f9042a464c852935b27dd07164d683390d7e481c20d92df0862071219ccfb7052b529c7e741c5a94e1894405819d06920bcc3b483e107ca0a520d8c1f9042a26b496f81b10baa18843129435201a497a0d8c6ab03f21afc10a89ad240e106c96f93452136464c07a90cb101619741c089a1033a0d2417988b507aa0f641d0825d038a0d9419c81b11c710ce61678e3d1c2e14c429d85551c6a143c19c42a3a326202c4d090cb01ea1afc903805d08624dbc01e82a283630b2c10a92df135a07e49a2919310162684865865d0d7e03d4903834905e60674358841b05ee017421888b507e20f541ec83db074209740d881c5011a022c07c802f06ca14ec2aa87070a5e17a42bd85eb1ff621044338e27066122d60fc9345219619748c9880b13421afc07a8215135a481c1a482f3116a22ee32e93e305e522d69a29193207e26b4903805d0862072c884936f28ee4c9c3b483ea913b2a3c54187e910b309cc733483f864e09c47338c0e8e4f09d464a472187ea417a35fd10123264ada10ac64704290d2602e8431002646f4151c71b255d085602e81f90e42023407486bf1016085481f89a128c2432c44c8625011600fc8de834925be10c4151865d25d21c9c1ec88b519e51c9ea0c91bd113a1552151c05d03f2) (ReplayFast.packedGroup 6 0x1a4c34a81ad0e0e128a086ca81082207740108431086a08f40868a25145627cc5148947118e15f43ab90510602289a086c1dd004210c4219843503120a940868a431496231c52284ef292504360c482a50e0e2a0408687570e0e2a0420881dd086210cc2bf84d90b6e237c0bf88e90d1a13bc25c417f8e5e1cc4251880902fd04360108431086629044fb894d0b1a13642db80df064a158c34a8271021a2374807868b0916043c22a8f5883132724540802103be08d45208a4b129a163426385b704e60cb48d188dd201e1a2c0c4423d950210440ee8021086210d44e4823d144a28ac4f98a29118e09cc2be8757144e24a4180c77311ae4bdc4ff423d939208f41528a8103be277411ac57f098e08d20efc7b70d26292c13984c703be4b12152ca81082207740108a35147a28e451188c709b215f43ab81ad0b6e1cc446d88df11d2244c4e483ad27be1ad4492423d804210c421a838b0f9e50a20c4c48b22e5008601081dc817f050c36c4021817e00842a489d8809b062c4294021817e01343b7850f086210d42a987730042130c4ac8189137a4e6446d891310ee1f9c218843507661cc49638ff70e9218c422a86eb0e2e3d7448388b92421062621884350aa61dcc01089590986473c4de402b8c760ec422240218ba2176432280210ba2177c21891492701008621884350aa61dcc026843323c20a94a4983010fce0d040158021004e00640c493990b6e25c42bf896683131f9c1a08431086610d446d88d7105634fc035818912e2257c11e897312d6104c31a86931f363e4c2ad88e483130d0421991d3140a281c500818913fd0f3e1369362854b013427781431c75062626c939911ae22bc8f98463220614a47c9823b11fa3e5205fc189017e137c26a8946817f062449f87e7031201341a091ed11ba1a2c15285a713ba27344be80bf017a274438389b922862722152c04d276610d439281750a5d062621884330312130c15243018996137451e4189a76601343f38341060205d40a189c904e64cdc46d88d7119222bc1c583d103120f3c4c38463279210e411d84a683130e2c3f382790e5e28e421c8189140a3f340358e6713550f461c587e704f21cbc5118439031227fc7e6806b1cce26921e7c1d70fce4cdc46b88af11b6232413983cf258a1edc29c43cf828627441c5c431086638d21a0c5a110cd0c062d384350e4a1eb2152d219259908f62f185d10bbe176421884350e5e1cc44b6877312bd08261368b8c83f30cf41ba404d809a27ba09bc69b0681013609b8999009a07762f185d10bbe17644f3404d809a17442ec863b0c8a07741db89c883bb07dc2a481750342143c21889c903ba0ef40fc81cb098634fa0fcc273225a239c3988a0283bb09cc218843520e23cf46e284c30266000c89688e7103a1cb463c413792fa178c2e885df0bb2279c09b899883b7132c8694137939204d61db8e22817f10c4219849d08c610e42738f8e80f3100c8c8404d886610d409a89ef009a07dc03c89cd017e44742d6852f029a04dc52692dd139102fe4e6807913de01342cb87e104ce16ec46c88fb1062235c43d81f70a1e27241fc8e23170e28443aa8209079e427c6e48fa1017e48720ecc33d06f106b6218843514021dcc51b417f886210d44a541378fc2165c13385bb11b220c465089c880f327bc026813500560084013801912ee259c2cb87e104ce16ec46c883103ee10cc21a80791272215405e8961223a25c42d681d7288e14ba03cc267086210cc03c896b0e0e404c90c895b12e6130c34a866d270d01e62cb87e104ce16ec46c88fb1062235c46588af10f610cc21a84c71c2e25c488e896107ee08241e8871b0fbe0b84245897322ae43a44ad404d8bc617442ef85d913d227bc3f08135086210cc21a826d009a26340bc852f0af6168c2dd8a2d149a236c46b8753105621dc45793b3148e1dcc5048079147e04dc36084c114a61a340c581f8826f10c421a8773141203ac4a8891522c501e626a923b030a24dc1368429258a4564231823903b2077425384a9139210ec21e87b907560e2c9ca87f8809b09b44f787e1026a10c42198435009a20a441588c511b64e642dd84c30af614bc0bc813710b244748ca8571230a260412587c7130e482c2a384a123fe2622026c9ef026a10c421a9445122a09b43f0850f085210c421a80790a5e15ec2dd88db11ae244c02688cb23a606b44bf893502fe08dc11e81870302168c50189ff140a151c3a990fd21061cac472846903b61d243a6860909ea1c343ff4079829a05e40d4818512fd013613687e1085210d443b804d03b601e40c287311fee4b1c8ec81a90e920a0c09885ef0592183c027814d00663fc4297881d0af6212409488390b76410c15288d70d2e482a03cc7e1009a076c464850f086a25fc0bc852f0af6168c4ff8a0500f204cc019815d103a22e427a91ff08aa29b20edc6ed0e161d2203cc26d0fc216ec46b88cb086210cc21a81a925ce05fc11b8a0321fa151c23187cf140201e426080eb1281013643b826d086a01340d4818512fe05e46ec404d84da1f842878429086a0534019852f0af616ec46b88e3009a04bc0ae881d0252076c2cc81df03ba0a9449a80710fe90a963988ff7238e1d220edc429086610d488e85a3130224c44bf81db25c24762026c8cb0af600cc2878433086a)))) (q (q (ReplayFast.packedGroup 6 0xc0e2e8893d09a60c7406f82ff050a0a1c80c888d1122222443b881b10c60c0c1828925228613242bd80b100d60e1c6fc823f1f62001414582870da6457c1d289ba870f24f4269831d0b321742182c4df12790c0e18e80df053e0c0c18283c30f720e1a21ec29f08410f365ca87aa85ff19044ca801f050a0a1c00b82bd250237e217ec4d306360c7c50c423f8b820a2c1448005212a134c14385df137e25ec0ea82670ab6158c72a83cd05fe0bf421e89bb047e271221ec43d09a5156e1458289000a42542ad89c4847f134c20a828b050e1fbc8778891111208fc2c488e48bc7160c81445dfa642134a2ecc0bd139517061458289000a425426989c5264217022e8c28b0512001484a89be8b83156c74645bba4aa2382212c7e3084a452c49d456389a60a2c14382891d323adc17c8e5e800b00144e2442185160a1c1448e4d07863942002c4d3132a0c6c00285e505160a142e985e1050e176c14489eb137e158c3f18e551c0e3a3414f82ff057226ec210818d1112275c905872f13cd158e2b189c48b37121c6a345898e562bea2afc27502de08aa132c3b5075205b44ae400589a60a2c14481f307d20f9c2cd8751039e079c1328a1f1362282c527898f06360ea400285bb0abe162451845bb91a6224c80c400584ca26c42cd8a0b0782134c14f8a1f06360a2c14282870512328c72a8def1c9a394482d8655013a170c42e88571b4a21ac41e836b000a3972132c28b05120f9c0f3826512f50016002890084cb09941fc89c48b6f1bcc91485c084cb134c2db8265087b0a7c4ca4265850e0a146f9828b0512393c1f381e707d21d440f983c109a64c844e2899513b625ec1d4858b04ca0cdc21e913b007217dc82490608b6f26ec2cdc28b050e0a241f483e70f8e4f4a269c9b5050e0a2471684d28af32554672899c8a7333944ba44d389a626d429c857909d5134e26989948b330a2c1448ebb07863a422bcc28705123eda269c9b5050e0a247db84d289c3102412f44d3936a14e43d8857909c2253c2698a3a8af3174c2ed8285050e190c77944e1936a14e427085788b0b05b41ba457989a225222b1c3f5137d156e4bd83f3137d14e607a86ad1899146e2c5877e89eb1504226443382ea0dea0f9c1f3086513ce3f490f489931fbc19390f489531e143d7878282ff05fc8f840cb8fce032a253c53b2201128e1f583e70cca30e2250c0eb244d103602886130582103224bc6cd0daa1bd224ac9a1221d11a63518c06888b242c01d8fea887b1f8c89c842088733b7c3538ee2886b35846bd443385160a243b583ee88630994131894287a3099c2ca84db017a04221d8c5790ae61d7c2d74385833a1d049d843419a6e11547a5433988aa3caa196c69b0e3d0a963f790f6847b1b4ca1941df8b2608f20eece3106ed06263e487a682ff2064468410d8b7e235c4578af0804f103c0eb8384803300644e640218e62077a00cc01902fe130c56d92cc80330a942c68019054a04340ee80210bc617442198435004e1ca40c485a9223a284c3878f6e804f04340bf8019004e0ce43f881dd13822a0c3b088d90f4a22ac3348494831310cc7b44027803210cc7b487090ede0064152810d03ba10cc21a879f1ece3d0c0138d911506236c461851b026607f401b83ff110a208c0ab81a10311009e00c81dd0162125c45688dd1505006600c810d086a10cc542401982fe0cb4218901300420d042d485d1004e177c00c84330d12035448e434182fe1b041268707004e177c1a082f107d90cb619689d087171cc41d68748865b118c4ee4189804215520bfc9e5054a04342e885df071605fc19683b110ce283c2c28188876305fc1c5857b021a0084218843509b227244fc87730a9505fe1c581dd004210cc21a911d02fe0ec41e8843d0b564dcc4e48353087110f61e883b1086a10cc88e82a503ba008477585ab26e627241a88439875a3b121e8c3b1086a10cc88e80210b510ec615285d10bbe16340c4c68507a105fe1c585d10bbe05fc0c48685086a10cc88e82a503ba00841d88ee90872144427983d114a228142d587612879062621a8433223a0a9401085e30ba21ca40c48761087213cc502943d131616ac2cd83d0887310d477043d1886610a20bfc17f07a110a67838fcb1de10f461c581dd139209cc50e43b18e1e19b4787438b93920ca44cc43498f8e1e9a1a0c10d13810ce620289c0865b077415280210bc6174421984350e52325c196911d099216a44f7870f1f390cb62f185d100421ca40ee82a5021a284c387866d1f190c967c18d9909123daa180c1430db90a9601089d4821b008408689d4847b400c8398db8821b077408681ad139108d67c68f6f091636720efc3b3288106b63aa82730e4104364f7810d086a3ee40ef93e1035a300c1268241004217442ec8431024a04842aa94290a9619140e587bf0f9e1dcc71d85e70db21aac15e41df821a10d47dc8027003203640d6810d1806093412088670042178c2e885d9086210d409281210aaa50a42a581cb03821efc3e787731352191471d899f0db249846d841ad821a10d47dc897d139a07743f389c907e6043460181cf15ee24fa0c4c5d10bbe1a12086c9dd021a06244e4402b8e6200aa0c4c021031210cc6dc88d71196273489189d10e0e21944ea81dd118e0d2482e83ad231d06262be833882ff) (ReplayFast.packedGroup 6 0x16449e7441f962e15f458a43cb8bba173c34243778d0e15ec12482510f3a08ac19ac335027e160c57a4335827e16c45e241f3827e16c42da8c1b0b062c4a09fc1f3027e16d46598481261107ce95e81f284c7013c0288c62827f04fc2da85b104c611dc659413f8902121c09f8cb50da6331209fc4890902098c2bd87d50f861b6466085b5189e32d4273811b188e0cd463a813f0c020944344888f0b6616d48db844906ed0cd6646811b188e0cd464091ad28ee0dde22a8cae866b00d446a8455107a0cd4631431d881208aa131c31d04c6120465a426384c6196c659433780224a4a18ec2630cb632cc244831d189d0cd6424915a863b098c3698cc10baa16cc2da844709ce32bc08d8c6a853f1ba43758cb725aa3262131c1f3198a121c65941f38b6216d481c8cc50926313a0ebc5650ad5041e5648a9507ea2a5a068c3f51c4d02e60e58ec4810b430ca0b82b0804f164c80e402584d61fa47f3401f8dd617cc3bb86510e2e241c42b8129167d005e00b899509a624f418e80df004a133c24e800507e20a2c144893313d626fc0f9840312f6098c4e283370b16075c3f18425004e02f405980b91c4a224444588a311f643fc841851b100614543748e8906424aaa00bc025000a0f0400b81f70815005e4e28995127a005c269831d00d601dc00f829f0b11007e002828b050a0a1c7288def06ee16641b180d10b11005e00280250782102c4ca84d3127a0c74145801f050a0a1c00b81071ca237bc6838085034205b42c48da519460cd42cc84451cb9041e4ca84d3127a0c7400f8285002e0a7c1e58cf5020e02121e5c99509a60a7c49e826f063a00141f8828b003e0a2400b82b9083e224408380851a22345c1e58884820f06842c440d19cba369419a8444804b0094002840912f50096218893d10fa206c01281f7002e03444ca842109a60a1414380df0bb2041a442c4d301be10541458287053e16244dd818d233e275a083cd67020e35aa43ec9950842224449e800507e2271486c841f07521622131c26f04c6260a43dc4931dcd219e2268d3e90b3136c2c990e690ab11bc7e28ffc8af30a2c143857889af0a2c14389bb19ca255a267c85510b2133c26b8a2090b3252442a84c5128907ce4df81f313b52156210800507e24d844e24853849e091c9fa484f80ca45c2417c0af0cce0bc2414c1e7080e0442404d24d08fa198c3d447ff84ea422411347f981e600b212fc40903d2169412f47dfa36e04823ddc3ef04ba0c2486047b784ea092c11387af819a033c2f2455f8b4607a42af41d9880607623d6cb43097a51823cfc0430f051e163af87a4860f1a6c183478381422eb230ec61d278d1dfe3f3826d00fa399a00cc01910f91df600c93848ed300649b243d380320f4a3b1c019232d1d5e00c87628eab006447c4751803252523a4c01917411c8600c93bc8e3f006481b471b8032459a386c019285d058600c81608e170064890470780324e42379c019284106be00c81ae8a4b006429246a580321a92378c01919511bb600c91f68d8300648fc46b5803247ea353c01923b91a5e00c913482cb00640b246938032405a346c01920c5198600c87688cab00648b7461f803242ca304c019125d17a600c90308bcf00647de45e580323eea0cbc019032d00b600c802c8ba300642f445c1850a0a1c6fc82bd03960a1414394191bf116661b280048b1317942e985e10bb626ec4f4828b050e0ef4672458582621bac55045638f921b7a2adc24f1a9d14e62e985db0c890ece13383b2870f1f9c1c3451b87f2146a293c7e320050bf617e899a866f0fe419b4505856e38c2186c75f23950bfe18682fe89931c0428243d7828a0f5a21ec7ef182d108699184d28793006417b84d321590f161d787ba821309c408443b38fc245fa1c3c3b324d50c86141861e860b100c91142ff8cc22b3a132c28120a508fe3f493de805307746f78e05058a33d2002c02904ca08fc00284d305fe48fc4e5893d04e2136c4e2832121f10bfe002823f0bc2009423d8bfd04ca134c14382891396273c4ed84631d4239bc17c8ece80530bfc11f89e1070e09944e290ef1122237c13980050ba6178434289cb28fe16342bf89d313b643cc11f80050bca00a47dc85a503d214243d58527022109964e5823f000a0c1413284d9098e278491f89ce870f0f14269430585160a240029095137e134c1c38265050a0f2421e83c3060a046c4e28323084234446ff82bb13290c1600c828b0512001484a89bf087a0f0c4e585e10ba60e1c3588685047e099413b85e50bb60c142d2932f1ade3ab42458ea4887b272c2f085d3070e1ac4342828b087a3c84025c04b1b0510f61e4838705160a240029095137e09942698285023627141918e03084237d44ca43c985160a240029095137e0e1c2698599078b0c8c4e2438784ca08fc1458289000a425426980250bc226fc4f0923f139e11ec4e58bfd1162276a182c22d1f5a2472181c0eb10a109964ca893d0ba2134c18e8265060610f44fd4303860a0a2c143818d077a099450b830309a624f406f85d1082a007c00b8963010a09a403b818723120a2c14483c9078a344a182c265060624f4269831d0ba20a2c1448e8a860708fc1458285074e0c0c2c2896286070eec50d426585160a1c18183a7076a0edc29c83a7047e0a2c142826506e9)) (q (ReplayFast.packedGroup 6 0x7ac01648a38ad646da450cd751dbe121476e489da702504ca21488f9dbe2f3c773488b89ba44f2444c4df05492216122912490fb10640c88248909f1cac3df91372681211e9cc901b283d20fe959931a906f1f9c138807b1ccd206e0b181710791200e13c80e904911f66a4692d68fab0ef498147d18a920e123aec5f9194d1676146875d059a0b3c6ae44a98e1e167425447cb80c6017c12447c387be092214ac899052a2d0a3ddcddb1bb214446f047b58fce4b1c7f191d28ed302ac124475d9c2a3c3416a8d268e2b0474236403980721eea37ec039109d187601c861c892f00e424b46f58072459232bc0390cad1a4e01c8c728ceb00e441f432b80720caa338c0390ed1176601c8c0c839300e40e445bb80722f722dbc039119d16d601c94508b6700e49e14161807205822d8c039273d16a601c8e3e8b3300e437e458b80721bd22c4c03927a1160e01c8fa28afb00e4868456b80723d6a2b2c039261d13de01c900c89c300e48a9449f807246ca236c0390d2510c601c91c8884700e48aa4421807240d219ac03916910c7601c875c853f00e483d425d807224b212dc0391fe5095e01c8fd484a300e43ec4249807209720acc3a720fa1ed4a29413f876e4172080c05b221500e60ac87d50f8616d4080803918ea139409f93290db104fe0808257189e092463080370862332409f8cbb2572147465b8251121a208c9538ff1194a07dc27042518202092409f8cbb04ae4ae428781590b6a13943698cc10862332414f871518b23272124c159027e4c1c65d4039820216d4273810104ae313c01c8431199217dc128829f027e32ec2d880f91ff6204c42181f711da16ac2d6850f1971040618e8cb3196a0cd4627848502b24b7c657849f04b609242da8125191a04045444335866a32d40ac813f197616d46468c59193a402420e857d19490cd63ea87c30dba32d466283350d7a323219accb50b6a056496f8caf063a32cc60e8cc4863b4bd495e8cb50faa096c3e18249024a52ba14bc297007248aa131c6131071095e637815884a30254049831c82b305641d3813f1976095c2d9824904a214ac0e6855284a316cc2a68159074e04fc65d82570b624c0c2d54159884631d464e81590b0631820accc47006a09f40ac8423027e32ec2d885b504a24aec6278cb3085a025419a85290a3a332465b85f70266108466082630b7510862da85b1257632cc21694ad195e014464a433582b20534211856b04a304fc65d85b104a2143c294851d189e33146649045196e0a5c14f813310863fb447692ea84a3053409f8cbb049209442d885a90b5610241134159988e0cd465a8423193a0cd42b281591982098c98085b30b12162c2108c6118ea09f42f888e1107a211442388b90a9a10b409f8cbb0a1e14a428e8cc9196e0a7c09984f7106e11b4400458b827e19c465d45899982098c64e84230b6a06840e1842118ea0b544708845101e3fd403f415998ea160c09f8cbb0b6616d46308cb509ca4b4c2a58c8d0da6068428785290a3a0b348228159196d160e09f90b11975159697a8cb2866b130c3ea87c30aca0cd436f8fa6866b130ca568335195d15f611284e08acb130c517442388464b4a1c1c6eb07064cf47e9871488471594211813f197614ac5624565827e32ec2d985b10afa15942a6457d884631922b2c16d0b55108e2118565185a33041b387cb0f860d841b48421198a32943d28cc90bda1ddc09f8cbb0b6216b42d481f70a3a4bcc65b44238aca30b41b383612116108a2b5c13f257232ea211c24904a2089c6608421189e32940fe813f197616c495c85ad0a5214743b78cc9084632da2b2c5fd2076092412d812125a60ef464687d504b6428418b93e88a37016c954428181260a04027851a8a6b008c179451ba3024bea270c13f197616c4982444580220ac2218c13f197614a469d442198c200cc6234377878616da19accb508a6311a18eccb30a6a32020f9c6350c722ba209fc33503e604fc2d88377063a10842be83b50a350c760f9857b0492094418e437783e615ec124825106ee0c76218831c86ef04fc2bd824904a216c42da837702f208ac2be83f10aca4d5a0f9c13f0af609442d88335088a0cd42bd824904a205bc11581f309c20fc409f85b10afa15ac9ab457d98161604608456b827e16c42da90090acb2f842c0937d1835146e5b5858116c9134601e80d5099f006c04441f3827e15ec12885b103e61116270842483e70e9c0f9813f0af6095c124825102de43ec0e68c6f074e1f5412b87c30fa20c3c36f8fb519e20e8a0f9c1f3027e16c48164377827e16c421241f386ee07cc0b681f306ee10c60bc9080884b10942c7857d1851109661285811841108656b8ad286ef04fc57a41f3827e15ec124825106ee08a457a857b04a209241bb82290b6204fc0f98425084216d40ff84e518a110862bd825104920ddc11484ce86ef0ddc21884450842133e09f85b10b6a07cc2128c66888b1f2c3e1857b270510862bd8377084210c43e587c30cea1e8a210c377084215ec3e587c308621c943d14431827e16c495a4421884216c409f8431196d10862d885b5207204fc666851317810dde2bd87cb0f861a1c1bb87a708121082218c5590a263082210c42106ee15ec94685b10b660f2c8cc442589a22c642c18c26884304fc2d8841f883e) (q (ReplayFast.packedGroup 6 0x120624784811b21095e12b817c962b0f7420581e920ad2c4e19e91ea883f2c6c20f4afb82b2477a57cc73d0c4d2bde35191be958b020c562834695d3383472c82b91d8d113e2fc8cc280cb2fcc1d1870b00ca0294432844e95b7435c1df4ad79e5e2b4e69784571e692b3e86b83a295930e142a94a8799962a1a562c0810d822a8e456840a88ff1efca1c87c5153e332c886819110fa1bc42ea847e9543172c2eb8728952f200c8614a95a6660212548c21328e92a2e205834d14092a262108249036a4dba543d1bd0bce134a542c05d26dd24ee01e893a950319941774a6d80a2013c7364a5d88f62b2a52cc66504a1295680c929f0195294e9b08b5294a31d040ce83a3069e0632527c77126a2036a526c48b1e85292e2238449148f172c9374a458f0a16ba520c47708f2173400980da8b6b064420c87410ee616d412881471481290e20c819d0e8209241f282508f8710640ce87c309d1290612585490a8e15bc2854a3f95462da44238b52947b4c0c5004a3b86aa0d841d04a39833a1d045864a378c2e1d0a51aca3506fe0df41ef85b0946b287c1ea85b106f528ce05582f305e207ac351872094631fc43d24947a62a3baa2c1cba7053a31dc13b93330b051c7e08981192026219491e871f21c10bb64a382ec945f19f433f85e913d10c063f88300945b1fc40a186de9457143c2aa48bd8a623ba475c853b117a3b82514c3a114521efc3e78fb494531cec1d04a278e76444a512c5f90d11288e5ea840a9443094c33d8316943f02ac9bd4a1d85e650d430d80ec94371f9c5a091ec84ab091c12a81cc941b28342054a1981560bca50bccf123e923e62fc945f0c8a23e4344474d8fca1d3250ac0a50981160e30d85829427195c3424a118f3e27ba507c33d081522f696c88bd242126a63b283ee92a717944a949898226046401e86c1019a26a22ddc9890b751ce63f8873904a128361a683ee8e3f03345f4871e8d07195c3414a0b88621432504c0cd0e3d281e918852e940b1dac9d14a038fe21b62500c5a901b127fe2a0855289eb13d432b47398c3a113439c861e817f1fc405f49fb848e096409045638f7a158a4fcc53d046127de37e844c93eb1f2c15649f393de16a40fa49f184ee08a24dcc18b0fe609423c7c78f137127be08e81150491206e122881b1f9927ae33e87f10cfe1e344f4c73b04a1279e20d83131f9e017c4ec49e580be0aca4a7c01b129d25ee37e844892a3033c4a844d387460d341d242f785ee134c10880cf12f527863a0855293bb0eac5a549d9853e0aca4ebc251053e1cec15949d59b1e366422a8ce093a70e5412849d184f60efc1c98248939b19643b285d0929f00444a749c99d6a1cf42e849c18aaa14bc29e855289f7270427c84fb0ed927161368a589383129c29e8d3f0daa09424dfc0451fa126762ea899c937b011494c49bb886214224dcc79904a1087e10f827a936b0f64108840a9367187422549b19bba33b422a8dd293571804944473b8e7e1cec2e849a98bca09224d2c2f30bba0d2a4cfc66304a126762ee87429337173466749998a2e3e124c8c74304a1263e5738312931b19742e8498b87b202ac974498987b209224c3c78d0f2e09424c2c5cd2075255608e8954829f010406d814f0ec60c5c00e90c893073d1469b84531e812606300897fa6be1a224bec6a3120a004c355908b0c024d7c34490f1175641dc974497b883617944014979848a094c40d81cc92ef091c12c812692eb2fcc2a9497384ea089a3ebc7c50fae1b624b8d0b502b925be7c48f3f1a951d6e344875b0ba125b60d981bd04910d061a08f4092d72144a308d3e92cf195c195868892c72eac55349618dc22b2a4afc60124052576351829d18ee001433e93a10fe224fc1bc84e10ba2188c15484f70b6d256e3118a868c7b1fc431e4959800a1fc40d786d892af0a7463b84e10732195c2e84955808a03a414e8c772076172c2e6814f261a43c406c82f312a2018c24f49378c0224da4a9c1eb04912546159871b0bce09224a7c01d0e412536a2f82f292970934122822a929315041284783843a084c1244423800a03a43be86a321d22e9c211885e8cab04743c1419f81d2106c06781e726e6127c32a87cb032e17940cf433581460cd488849478d464c3401e87210836001442f86f503d6179c0a090c707d61ef436f49458b1613841be4943951e2a2c3878a9092834e84344478380861c543c187ca866b028c19a821700c611b249fc5ff122a1a2249ec2751f91245633f87f1092e1e1c48a493b81d2046402d936f20fe1c840f5887c92731e442c54937a6be1a1249ac5cb0baa4522499c62309ed24c692f82b4925f4dfc158849f236d24b613c812485db00f402d82ec925340141a3c1b7038e0922176cc39014617541a382ec923316a406a4915853e17421a3c005005a0ad40f583470945242e38d82488ce310641d18253033245f45c1803d0ce124063ba877b1db123f62d4802c91f31e342b248e9848e096409248e18f7e1f3c36e4869807617d47fd884111e621a47598cad1d6121a62fa8d730eea3e4474088691df1230e0fa8248833f05040cf48b191620adc46148d58286102a469ce1f1d8e0adc73248d1857e0b2c6fb48cfa21e185c32248c587ca0bca461ce851ce21dec74048b19c8e390c3bd8e28852f025414b48ad83de) (ReplayFast.packedGroup 6 0x1114809847b159604d2222c3d511c20f145c184d3264e0e8c1d28351154e479436e87db1806057c049945f237a01ac3148437036252649ad886508fa14ec2ba857b12fa11721eac44f01270f141ea8c4d050e13e4271946101261b646018445023a17ac9d2881320760114a1985cb12aa0ac460f8fa5121e0d044b7877b0eee3e1a409c41923be0e341c98b1b13dd17ae601920109c60f1420c83f117a218ec2a985551592067466989ef286625bc4da8a3b21d238bc60f82cd0b3a1dd46ad4445a8c20f148dd84450bd6154c2aa941115921dcc5208521123a258c09acbc9175e2f2c09a8af48bd7480451d83c4888b300ca3083c523be0e3422285530aaa1dcc669852106f911165d59131078a0fc41b18ac913e22e743708a0c812713e42718c4d050e0f541e2841901f21b5492f844502b2477c1c683950cae094449f86890726024c4f78b151635024e14384190daa05648ef83950cae24fc1c6946101260df42a9855509f714843b944459302111448240939806518420c83f117a218ec2a9855515921d043b9943313aa195c128852109f61a244d883db0bd61804a388e2f01260b3440981ff1ab513e61ea8d3f07aa28ac60191df189a0f141c6812301621b7c3ed8ba70ac6518431291010f5a2d0c8c69481152a21341f583f1143a13e48fe857b16d32fdc713823715622ef45d78b8d09aa4ffa50ecb69143931361ea83c51bf22f56528855294571b6c84581229187327c5de43d5878a0f54271811b237a230c6659461008200fc5158bd5221a175423d8b9d07e2154c2aa8cd319e52f561ea88c314564804271946102360f1487486e1173a0fc42aa8ac918c6247457a8baf07f22f2a5cecc03159224745ea4a2ba37a045c08f83c50daa497c88690e926be0bcc521855291870f5426183c51806230c39f8627086e06c41528ab10efe2eea461c3d5145649fc8de81170236047c27183c508324d142a9855528222b240c6819d1fb20cf44614b87a83246f402085e715b62a7a515c3c5145648049c484d294570f1435582bd0aa60d340c643d58db6497c1ea4a1d9c4e2e1a1eac6db0ac60f148de83d51412443466590e926be00f41799327287528268de8c030db61aac2b18ef30aa64fe44329013150a2fe40d8853b048215d42bd897d89aa41745d743d5878a3f0c2e08a87007a2e0c269910d0db64d7c87491bd05e60f54514836507820fc4601897d20264fe45e8863b1ee925f60d89101145622f24aec277000a24d408a8fa8926b048412480cf0e3522369fc829a878b0f145588b8f17762e3431d87b48dc7066c50443c5989a0f1444684c3126a1b4ca2f8c4f06361b8c87490a5143a33c43b085fb14620fc49ab4935911a130c1df83c50fe23134152831b0c7a1b8c87490a5126a477c4828013251e241400a867f214a25f41ad895c926b46f412e876125d122361df83c50fe231344468629126a0c6ca398cf1214a2e245bb8aab00fa009249ac3c5077e1fc46268ec7220e4fe2446c7f127423c9c44a46e3989a1fbc62c43c5989a1b8c614888d0986479462785bf26ae236c6138be7078a2e4457792dd173922361df86e3189a223463390a5126a1bdc8638c6ba36e048a49ad0a5126a1b6a633c31b18cd223637191e518520efc6268ec7084e223482e49359302477c49a907e98cf307c5c4813515d931961fc935698c30b3c9eb49538dbe062c4a94c5d96fa328c5c8489598c21b6a371cc29077e22541f88277189a1b8c2618c4f03160c6c62c90e901d2429462e855501da33c4a3b80e92402318c99f903b23bd318e13b811b129e41d48e1822f04964ec2076c5cb0b9a03b49d5849f05e51b8e13b8a85185231349fc8c4f0636316407490a52666317409285830dc5318615e860118f5317692f8c5098b32ddc555807d2725314613b90e901d2429407693ab093e4ba2627cc4d0549160e8638582950b2fb48098a850941225644a8c4d876a0ea45564895912a4d5c713888d911a20ac26a8c3924762e42623cc391566135480e4c3f867a2c7a5f3cb0107f22f9a55dc761146104365558ab3156a2aec3f7827302191ea63e487a898732b042c98ab2985b059c0bb802c98531fa43f18be6984f2b041fc8a92957309cc3f78ab9155604dc55a4bd197764df45e84c258a2a3d1a610c17102c600b260ec4310a15306e9b08bae83d707ac3764c178f0e1a22608cb9b17890aee63b82bb058a0ae461f4c0d90fa02b43764b9b9a022eec1d48b9a9683105c5a042bb98ee310c15d8c7096772d0c59d4c0b8e82152a601cc0317760ed455f4c03876e0eec5584bf79c4e43ac5794aa38e362a8a0efcb2716522c943f081de97d31b041a34be1853a0abc5eecc77053d2f665658d43237a437a5eacab3175e4e745df4bcf831a2d0c3b94bc5854a2e3c5dd8b2703a22dea5d6c5d508992e8682e8b8da6ea2ac25c3cbbb15622ef48ce8bb296d350745ec4b659ee633746cb4b5f9cc60b246974b4b8c323b6a4f9c11d251a27ca5a4c6df12a71a8444e44238da217e436990a50c36108a3a8c03d26de254c01641f180b644349068ccb0bae0a7c43e81f10ea200b40f5876c9683022c45683468bb31c6c2ec4b1b8f3e0df258cc5ff0e510f8e1f181450695075e0eb924c83e307c40f7876c962f1d44a4549a7997e35a2247c5c1134d0ebe5af83af17ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43a40748a3310f904d61e285f7241e0a1c049808301021b840c8813521d203a440180ab0de22d0436081f525d2051490083a0826b024c0e086e1032209e404080830bee483c2ba9013078a0a1c88685d50df2046c08b925f158a1bc40f8847f0e9231f409a46f98dc217dc14383c5221a175404985cb144e064413c80810106483c37c887d125a051447e46f9a21a1cfc14380e50d4d1b862fb8093036e1b822bad4610c4a15d2370d20f0126020c04082b3055a17548748a33100517de2119329078a17dc20c8c771736189e64282b718e117de21193290bee2e6c2e345f7812606dc0e084230a724ca446783a30bf617e44708117158a0dfa2e3cec51c3a0adc7314065812614e4852808304f2404c5f681b12932150430c92430a7601948728eeb0a922e6c5c08e5288474294049808301020f1444a82bd0236045c14286ab01b61f5c90085cd221e2e6c2118fab162e0d1a2bacbed0e3e12ca27cd3f90331108e62e8bae878b072c049419991a6234457440938126050c2118093078a106427c8575023a0664369945f19e2186c2fd82ab056243a466789e109ed0aae00887cb121e4e2c3d54199884615d408a811d09f20a1c0cc80930fe20f1420c86d90cfe422c33e8a2f0e7605648ef829f055613dc1c9875f126a27ca2bac4f90846138c04987f1078a15d431486d319e217ec2e345eb8f960ac22e3d4610832300c4f082510ebe48dc2278bc915662efc5d787e703f64df45e183f1070a1eaa2bac1992376108c27184f928c20a1c26180930fe20f1420c86d90cfe19f4517873b12ce0a7c15482ab09ee1d7c3c6923712ba300c2229151068211ec2b4908d08c615fc31d8f9689f3108c0cc80930fe20f1420c84f90ade1b4c2a98741033a094427b89ef0ebe27cca2a8a908adf1b648458df889f30f140cc842309c646ec2b7881328be14e43698629214a130c04987f10ede106460189e1088a094456788b5123a13e43c485550b8e479411a850f0bee3fec42188ed0e2e1c6439693408adf066404987f1078a1b646fc867f0cfa0a1439d8adb0745108e049814301261fc4883819902460f1420c86df0dba3ed422e903d0a72517c84d926319e2108c39d856518060cac3af93f90536111423d91f30ad1066604981430332046c01e80930fe20f1420c86df0dba3ed49948bf10cfa404c81591bd24fe506466593f90e42036439d870b17fa0cac1d38445087211ec2b484631cfa0adc7204569976e0c6c5c2447b97620c6c5bf445d8fe21b7c47c86dc8333024c0a18199078a024c8de87f108ba11ec36c945f020243a44f084d389ee0bca23dcccb007e0104a0c87f1083228bc33e893f053e1e34679445d8332138c2618c03078a024ca0c91bd214a11141ea86d326b6517c2f543d58fe2106436c867f145e19f493e873b0c4e0cac0d891508333300c1e28093283246f43f88419220e050c36f86dd1f6a4ca4a2f8cf10e764fe423d90a5065611144d3843902330adc73940938126066436781190d42062c1e283d50e6e50ca1eacdf914a2292ca1941998232024c0c5819911323b6a0ccc1190126062ca218123207a1a844464119980646f41e280930d4626b4350869d0232130c366811b0bd6111208cc0930d4646f468583c50f9e46fc5c386a103161a7420c8199007a0464089936f153e2a249cd8a0906a60d44365902b27f2243c4478efd1c1a36dc4348efe8333024c35183c50f9e46fc03586a117064c9c23483a509a60d445048aa70d964fe45ec8134820f1be41be40938126041ca2f928b0dae0f1420c83d5022a40f408e845d19e217ec0cc90e9054e333c38a8a348333024c08383c50dae4a2ca2f83d5207a117467885fb0832442c008819911461e7c9c58cf288bb10642a985550e8206345f9819d04a22c341a9835113de1db42b785690a5d0f56049810728be1b4c27183d5078a11740749477286e4cfc227813488bb041c2618c03088a0f548dd80930a72517c36984e30c520f1427c86e10aea204c7d5844f123a278456d84370af622d458691e5180622c484687e708ba0b345d048b1980634f45e88a4d0fce2da2409d45f08f611dc00d906f28211b86a2f910b28c2006c2f5c47b089d15d64f084d289f32eac8dd841904ee15ac49a906f24ea113a083c09328be289436e87db07aa048c81e83c5020e42949998cf11fa217ec02184f907e233ca27ccc03024602c450e8b690af62a6429784a7202601f49fc8d42820f300c049945f144a1b743ed88e107aa048c29c917d078a10645d388a3207a02c488583a3074a2c341a9833f0a3604d427c8575183e2da408384d500fa355c3bb8d588aeb25f414d451b819a033c01644f98b2a164c58143d581260f1420c83d5020243a427c84e30dae1b4c08d94770dc246f4a2f8ccb13c2113c179803f04a204d41f283db154d13e604983d5020203a4874805b09f2300c8de945f19e24dbc17985fb024a0f0413b85550aa604d456a851b0a1e2b2c3709013036222f227cc5f912fd0f5604983c5214a0f5426184e30da6046c9ad91bd28be11ec2278bc915660eec222444f95922472222cbc9175e2df418d912887ab0f544709419237a42940499329078a1064222803d02324dbc06c8a87150a108410993f91dbe22c460f444587aa2384049945f237a0f145c193270746134c1d28351154e) (ReplayFast.packedGroup 6 0x2cdc71183f515ba2c9413b849f07260efa050c3f1060e455c57882e108c22cc49598b2507ea0fcc59b8bfd15b900e6086803904f2078414e8c77053e186c33d910b08fe0ae487486a3264e0284a2f893b199d0a7e086803904f2078415d87f127420a7a15dc10d00721b6c13c829d18ee0aec87480e9217224b417689b515110aee086803904f207841de82ac83c30a7463b805b174e1f2a01cc10d050e019401c8b3703c20efc30d8143026907863f8810d053a31dc36f93a1237e078201cc065164e2a74086829d18ee0a1c1d38e2315ba09dc5428b2b273a0fd459281e70f960aec30d867b2552198401c42bb8ac650f41df429f853a31dc861910b0ac60a7a086c2bb021a4294032832d0986138c1eac76f074e0ef45918b211326265c5938b3516562ca420987310fde1a6c9be912d227a18bc31888db11ae244c45788e50716455c8ac86530dce2cc441d825f079f4f343ac43b390ca2fb4250923f21c50cb615d87f1021a0e9c03283bd145a2c8c5938b350c521cc459491071656131489642bb821a429403282bb09c6038e1d383bd16462c8459b8b27166a2cac13980e30d3612ac9aa8b2f0a922cb215dc10d057618a41d38065077a2c8c5938b35060b1cc4896830189aa2ca215dc5630db6019459b8065021a2c9c3348279214a0e9c7118add03be3ca48d68304839f01942618027165104d620c87f1145e1b72086c10d214a073c0a187f10c520e9c0328b21153a2c9c1df8419166a04d426184e316562ca49cc912d11ae1cac457825122b21d7c598413580ca2654a2f928b164e2cd43f484191642050c3f88301220e117430f8b2b187e2ca42b2869b164a131409a41cf874e0efc0328a9d164e09ac59b8b350fba4294590931704ee2a14595939d026e0fd40e78b2e83ab2ab45589319157d04361df81d5021907863f88123174e45f42b186df0d42228c4d98d3e83ab1fc420c90a500ca28b405f81430986138c59a867f0cfa2c844ca8b2b16521f9c39d869b27aa094459281358ebe1e04598410d826a043413b84a1077e42941d38065166a2c9c5908a9d166e2cac3ee826b1652164ca0a80d126f2073e51c8b248183130c271807080e710dca0a40719642264c4cb8a9d16462cdc5958b29082a06143f0826d272e038c34d832d0b264ffc1e788d711b22cbca0a807100e622bc40288ab08762bc48ab81cf025e2cc4230809b08ca20043fa87fd102203040fb81d522321dac59240c183c20304905849b0e6619bc41a41f187ee0eca09ac06516c104665588c27188d043685283bf021a130c27181190236138c0328995165246f40a183d4823301945908a9d166e2ca459587e101c61a6c9cb826d0b26235c97c88af086e2bc4a088b30821b28b41df8065166e1b6c3348563074e2c9c71181df287a2b72076c4c70549024e0868ab080cb024c13c806503e2046409a82bb08f6186c076933108fe1e7c5d5447f8ff609e43e58803056111ee0328119012607c409a82bb04f212840d0844517360e0426b819107464cc45f987bf0f8e16248d0854b02ca03942d49114888b07747028cf7058237c208cc1f100ca024c13c8119053a186c33d8c7701da0e54678928b28be426c2fd82b90dae1b3c128844521d203a42d8940d01462312222c29d18ee186c13c910b01ce1f2c88a892f236e0aac98542b9853a31dc13c8ba7152d03b60f88065012609e437b906d0022006c07390e9222a03640768cf08233024c1de90a5074e07c43148065023240f409184c3057104660f88119098642941d3862905730ae41ad831b18210d6e5c4931916ed0ae65c78b7b03a22eea08cc1f1012609e403284a12172039c83793f91db6046471941f180ca024c13c82b9088a2bec0f8847b24020644998835b0741111615c8093088a0ef423dc065012609e423f90e90d4603a488a903b261a011423d447f855e291c156444581260ef415c80651016111223dc0ed01b111167178c612865097635190e904ba497c499885e8573024c0328df9057207c4900910f17360f165af8f34857301946fc809304f20d9c7e680651bf228ac15c818b074e130c8528bc4857301941e282b90f8a15bc4fd43c580ca37e41b3944f01250ae60328df906ce0e9c51584c3214a024c13c84a1078a1b643f8844506c20ae408a903b008a173481581b90392280448781e9178a11ec60f85690b0e118c7cb82db1aa10ae60328df91456429404982790942258c15c8a4b149e152486d891c878b01946fc8367074e28ac26190a5012609e425086d52116241430083611756004c4b9927d088a0ae452585410a7615244b383b122a215a423d84631a820b6c1608e7e85732754a198341136207f445b41f1a11607c212ec2b318a246da09ad03d208246ec09a41dd83ba141416682cb1a1107c68dd8905026b011c84b4065812609e4040808304ba07c412e932900ca106463b8b9b078a189a032c135028609740498081078a517c29c90a5265204d43f8808300ca1b74261811b022e0d1c58b847f05722f241db8bae857322d416582b91cad11fe7d5844480cb09741e2806526521b4c27c442386f610141a5425d826a1fc4049847f08460a1c9078af70dbe1b6433f867d127e0f1412e82510f1a380212ec2870f8e1cec12e447f8d5602fa09ac0930106020413c85f7026a07c6080945f0dee)) (q (ReplayFast.packedGroup 6 0x1d7ca118b20810b01940388b37007200640a180250fe2265409a8a2d1f6a186c4674071807201944ca802504f2006420c8191166a01c426184e316562ca42c98a8311ae232c04280a1a66205c40b186b5147a4452042c99504f20204041811704921bc438d8b3115ba1d4c23185e280e3019401c8b2700322cd401281910832265413c807128be28a419f833d164a06b45968175039a020c37686b50b5224b2038c0650072006401286db1f8619a4889833d03bd00660328b2728d600643148065164e2cd43f480710fe2021426184e30d9e1b4c5958b2904e64df489e934107e2236c39587b9122613dc3a58b250e121e043c28b30810b01c43f8803900ca2c9c00c802504f20ecc5958b350c5209cc2658ec7268251cc3988cf1119e2c8a038c065166e2cd401c8b27003218a413980ed11ce4d5c1828b2f07ea2c8c9f18b248033009401c8065132a2c9c59a87e90032130c2718b2b16524d5c1398071225216fc3f8818b0c7a235c33f867d10c622bc042841903221cec51780a1074502160328b27166a1fa413985bf11b6244c464867d11ae1fc49ab8b29132a009413c8b230e621cd41c580cb165e17bc3178193010a2c8420d90e9214a200c12e80ab281a1bd437640858e1222bc3b783f1081e265c4c9869b22b2455c4728b3108ca1b9c85383cf107500660328995004a1b6c00c80850fe219fc33e86df22922272042c065004a265400c8b2b0db6158c5938279166e254c3e2937d1c460fc41fa8add164a05b43db91b103ce46d440191ac80331b6c13c80eb10ca1a842508bed0cb61b7ca4090250f8a0062038c065164e26540128b37039e0fc41fa83f9164a2b7420b81e702da25cc3db89ee804b0194a3480850c5201c401c8065164e2a7459a87e9004a2c8c06084c309c61b4c595807303f64d5c59783f117e60e1430d83cc818301940128b23166a00e459387e9153a021431480710fe2441c0398b2b03f62cbc3a08bf3033a13a43b98cf1276240bc98d85f922f63ed2012c065153a2cd401c8b2704d602143148071030a009411f92f100d6245c48883f1105a21d40d48ff7029a0ccc1bc83750e4a40f4596896322362b72042c06528d2021420c80710fe200e40328995164e2a7459a80c10986138c5958b2926fa44f415288db11ae062c31e88c910c622bc51793dd165e2fcc050c29d0552028459040c1807201943f886df03161a84a028ec6812719fc3f8861f0bd23ad2042c07100ca2c9c54e8b35164609ac0c28731145a130c27180931656481414e93412732115485288d725422c82038c06528d201c407490e900720194042862901822c9c54e8b37166a2ca498b859304ee03449778b250e5e0432060c071214a0a7403280c100e2021485290c700ca4ccc98b408580e203a4874803900ca02145938a9d166e2cd4594931701da0824013827711b60fd454288c9164a2cac9ee810d8f862cba042c071214a0a7403280850183130c049ca9d166a21e4591408580e2429401c808528c241c2042c071214a202c8094073a8c218645f9844680e30194038808505760304039826d28ce2eec5de8b7b175e2ec43f393990b26235ca0a88af086e455ca08853680e72ac45558ab318722ad40498c2904e601ca060c03900e21064086901309c61864060917d02462e9c4518c45089902160428137021a01945938b37262e442c0e783f504ee039c031849f164904de038803912e90216038810d0072154c5f9861b0202021409140c182022fcca4c407180ca03e448d80c1021a01c430d81d480e3246c03280f9026e4fe403841378072043431481371236219441782e100d60a7c7638e651d3a0ae417c835a853f46a43da829e85c301942508277262d0a7e26a8b9083ab04042c18c6b056904de48d82e103a90436032810d053e130c2719461026e44c41768093164e2cdc59a8b2b16520ee49a4931707ea50f459242ed853e138c261806501f2246c038413780720a7c26184e3021a518417680930cd201945938b3716422cac614826b03be04dc9f18b2e85db043492f82ae81272ac4049940115710aee17091a907720aea170c4d515650aee26a8bae853f1b6c086829f0246497c042429f8db6043492f910c821b0a7c36d84c30966043215cce4915610a7e14f84c309c6043214fcfc30ac619a401c8065132a2c9c54e8b37166a09ac1dc931704ee19c45919355165a05e40ef8f29235a46d20f0c11f022e0922086c065165600e45938b370fc62a741358b2101f204dc5978bf316460eac03840ed80ca0c02071c9c904a100e6076827900ca00e427184c3021a0a7463b83a7164e09cc07183d521d21a8c07481e10b621b4c0558b3528be213c26941e180ca00e426184e301da038c1ea86a30fe2043414e8c77050e42ec14f935f21d203b4086825d03965032071c065164e03b401c84e3021a0a7463b8287074e2cdc0e783f507f20fc45928add01c6079c0b687b7100503b608680ed0c3600e4369862900ca2a7413684e31656518426183a7164e07849ce83bf07e22e5459a87ab11ce0e1459740ed80ca00e454e8b2909c62cac261810d053a31dc14383a7164e03b49ce913d0316235c43188af01422c840f087f10db20efc14fc2a9145d0786032810d053a00e426184e316562ca45938a9d074e4e7489e88d710c622bc0508b2101d2) (q (ReplayFast.packedGroup 6 0x2ffc1fb8c188d030a945dc467b84023592338d0af0f4d123606091e90c6e2c2a244c921091a3e142488d9685db0bb42448b648cdf24945d9466394ca2dcc42c8b568487090c6cb82011ac519865858b108487080c0fe8dda811f092c1214025811a0064012936f00ba046c04780190cbf191c9c046538032487c0e94635843608441244195883205040ca414592d2153a0a0c141028918be00c86868adf006430486868ad31c941bf42b9a6723f749f4406580ca1eec28b82b8895f07a42b4411f895e047a2b4c5a313e1141e6b18ddf0916375226bc3f926c1132e265847c89a735d443d8ee286630cc476e44cf89a63772265c65f133d131e0c590f103a512d62b085068913364c2448f64890b0b641658e44889f1a346034303a56e48f435483028413082470f414fa51206a2047c1d30316253a045c08f029e022c6bf414f8922120c6bb408f9af23bb42458efc8117121477a40859f5e3612012c49b004a0104665808b2832053a012c49b004a022c0d891bd011a133c035808503a6191c18286351e6a38747d584c3059e2134a089464810b062c8de808d284a074c665935f21e200fc342862f05e5009601280410ade022a012c08f011606c48de808d099e126c0128635284a0efc0e9838d09ca113c2da935910990096012849b03a6022a012c08f011606c404684cf0936106c1df8085031618d4a1290f1072a0e4c15481e1036246f44dc8569004a113a042c08d077e126c04591bd0836062ca1290f125fa0e5404289b8811f1aac04744af8c76135c60a408f811a126c04591bd011e0efa08fc4d716b5023e0c581d3284a023c4a790f126be4bf450f84ca811f062c0e9868721e24d7c9ed82f2811712d404784cf0936131c32983311d8a3b74020808b00ba023408f927f237a31a425746538d56131e25a808f237a133c26383311d8a3b7432985550aa61984669891a8cc346f4329808d023e49fc24d84af923619bc257891a898f126c25a808d011e045c8de86870286131c8e28bf9282235f2263c4b5011e46f4267805d19de022c8a8803f1a6500963318024896b126c25a806b0cc20d941b585550aa649dc6698fd9086a131c5498aef0f6a2c02330c661099e0cc476e84b5011e49fc8de808d09360efc08f84af0cdf106427285550aa62b24a08819d16ea51d4a059000895f1064272855328221fcc2578741133e11f2330d1bd0cc22fe425a9411077d198625a808d011e045c24d86870286471225ac08f237a133c25a83311dba194e2569257268912d604791bd19de0174045803f290a023c1c4808d099e126c8a88687200e1e6c3ca878b06fa0efc1c783910832156c0f0408f8c4e46f426788a1053e2fe41df9411011a23a48de84cf11420a7c99383bf17f2126c4d084b50d0e0cac817808e8c7b10644f446358316074c31890f087530ed41d48ac68c6346bc4b0462f8bfe0b7a313c3051d89187e93d85368bef526c35c43318bee3b9a18fc331235d0c6e18d831f06522b7a304c143065517de2458d748bc7169411744cb8d0e10644ad84ca821b043409a45b5a196419c15145b1957a0ed45994589969e2d4c1fa8b6a8b0f1cfc886458386fe283c1bd40858cca469404282f2829f053c0e9457580ba5212038c1e700e114de35c949b24b1133e26785368adf126c66594248ad3173439182f307ca26e229ccbc91566211c5d745378936191c2508ee486370c6c58745059c363b1217ec40f05f9091e123822689fb17e432185d526ed07c656e8b3703e22c9227cc6a5097d138e346831689af18e431a8b5c86372b7c18d8b08863f2b7c18f8b0689a73e2c28b8f82899f126c25544cb99e617fc3c88a12898f08bc21a81f383e62bfa262d20f00b6483407483148967177434044aba6a62f1a250cbc7165218dc5e4449b80320232240c01927d1090e1218226866b493c19a447f803224da029c42b00a511ee207877c87a7103c1e94465800a1d220b0c27502c10bb626182ec85ef033417b446389be20da1c5c7e90715117600287b6888f481c3b141a9881e18220a6c1a9029902fe3b280be8877099c7ef44158836200a209c1910fa90f8e38183e2881f1ec400b43d78cfe19f400c80170ba10f5614e8bdc879f1f9c73343cd8032240a1d9d4390d4d06be00281ae875f147c91a4385864e0a921adcbb3165a0c9c53b433394ee0c9c5d9432d97ce2eea183c0f704910c16601946882ff137c0bf4301807a0bd406942f986f60f5c1bf42f58026133a176c48116c90b8650b8644857723d433942b98a263e0214fcd751dbe124477342979a620b3470f425d96e22d5c1dc8aa484130b3c79d41fb9a723b4c16d8f5283ab154c27e8772839f50e438541cd96e22d145ab4145828a09220d4cc77058a0afc620414d98ee32141608c42826f4d5c5a940d1800a1ad2060c0d1018104d61d78ad0821b277455440ed975641da068cb4d07f20fcc5a840c195d62b8457140bf868a0fa2050ca0706f902161f0837c80e7122c14b407181560bd2032cf871ef61eea01cc4310d2500968de94190eae11f200cc06500e22cdc3f88039164e26540128279003210640c88143119a021426184e316562ca489e88db11ae227c45780c1017e18a403980a10986064420c827900d6045c86982490b6a2cba060c4190fe2265433f867d0c3e1cec1d182510552) (ReplayFast.packedGroup 6 0xa1c48a46918516255a140c031050102e605c94328d1f029440444b38966484c3f989908cf71a3c348883883ff336416d81ff0cf63632457c317131e093483b48ab854a2dea451d269096611ea450c22b03c607a4286489d8f96526c2da4899a52a035c8b0834a85cb0b9441744998b1a126237fc7bf0dfd22561f6834a911b2bec675802887d30fa46a3439188320e4432b47f9990e3bda25ec80b05461fe2079c4bd168603ca43dcce91b7611546da431183520c4412689a88a431484a2244bf81de12fa25dc50f0975029e05580a690c7072c012483f8a86154a3d9d00112f501a6034855280ff00d403f4449907e3de20b5d0cb0f6503c60b580f101ea11223d9c86328c2172c9dc42b785820adc67e45b3822a47122cec7870f2216ca101c59d1c96497468241ff83fe080c6e846e185860b6c68741fb83f6336421a82db0dc1028605087b30ec90b3e16d82cf19fd21d64318b428bb305dc2ec486985b60b3c67d48659dc23ba42888ee28f97432c35c82a28b3f3b8c2898ee085ab382477282d51a3912ee1be859f1dd512e686583cc81e712ec25c80f328b50c1e3e58393060d218e865946103524c7c1884227849a091411343c987923f3a427ce111e0a0b54690483f9a9a115c7c547f996860ab480a805f098103be07787f89027017c25f47d3897e03bc5fc44fb968613ec67941898f8206223d8c1410b6d1d96964837c86931efc1a4474588862be2381ccd1102508662d7900b038625ca107c219041e0922370cde903fa367a363c6c70dc11b163628e368e031a549b446c5a89a38f21f4cd450a2235321f3d2b326360fa41f38701222d1a3613586950d8902fe00280bf07ce1a34381471f854a2d5a05ec0bd02151bfe3e387cf0fa6038a332c3bd0049167e41f9230820f4c6c083850a82c30a9c0c8816120f114d65e98bb107ea2e8a281c21712310c666a68f6308aa3e2a114c66507c214d42db4163802a008c97180da829b0a945d740b7816e05343d8840902da421c3ff81630cfe40ec6994163829a02dc204816312b102de3d8814d02da05343d880b704ea4cc43a440b78f62053412a8275211222147e48163067227dc92f85d515ae41e48ea818f136e02dc56980190b3e421c114876500f20fc466783190a06306a2cfc7b1029a09d40b18ad720f2095484488851f920ce44fb925f016e2b4c2cf87ff1f560fc41e281368b3f1ec40a6827502c6095484488851f920ce49e5852913ee172c112903b06fd13d66b184d7a0aa36720a6c019002e1ec40a684d70cfe19f412d871f02c613d43d0859e89eb006400b87b1029a135c33f867d04b61c7c0b184f50b3f213c273919327d23b14a19830f095a454227ac019002e1ec40a684d70cfe19f412d87f102c61e6c3c5884f0d9a139c8c993e91d8a50cc7668ee51dd21d14846841709ee2c7c07186fe89af05340b180190fe220b20a6c84f02c600642cf84e70daa464c9f4943309ae497c4d1814d0c022414344801109e9167e0b187b110c648042cf4863878a4c5a427c1630f623f0c56b859fa21e1d2226bc4d709aa167a26bcb5316d6298457284df09ad167e56e8b370b3e2b7459b8b2707f2439a423c6510c9e3a8237fc6ff0e2505c62fe837a82c705c43d8817502c61d240e6cbf30a9505c600c87b1039a130c0b1884702e1213669b80fd1b15211e2fe844682e3221401482b902e21bf61f8877c888f233c3a4417186fe1d242fd88ce82c71ec400c86fd02c605c422393e91d891bf63d88019110a0ae476240a78dfa0924053802c835f1fc40d786dc839b07342fe87b10d4e221400c82b91696191212dc73b221d07363d881cd02c605c4223816d005200649f480d704b507363d888850052006415c81cd04b7096c36586d117e23b6a12dc29f165107363d88255110a422400c80d7252a4c0c209893d031e073436585f90da2211c2c58a370cae305c12d484786fe0dec20185b6839b00643d88885057200a4470910f1d8a3b6c30c844d21ca152429d8eeb03990d5e2058357140920de2f290788ed3029c3b4483583161b72416d4270db1204e258824887572ebc1d58b9090230a945de474387c21d0a401c2a5164d1f8e76c8ed70eea3b4a034c19b00d11f5e8a68ede8f631ec42a98bf312351f5604f8a148f77135453a461f815e187a034c0f300d11ee63bd8a6a8f6f489452c8cce8f6b137c52f47b1803211cc69747a7854a29ca19ccf35067234ba3c0caf3017a29ca3b2c7651e6d1df69b08b268ed714ac294837e8847108c1bf47659e66121c79647638b52034a249cf371e66124c6c2425d84ba2b6455b83bb18250b2e16582d719f9111e35184468eb333c44674577a59e528a149c57705251d5e02389048e932e6ca3743a98c722f8a09ad34d1665043609a83a902191d0e332876c8e7f0f542f547378032139a39ad3db16491a6635682a301ea4e32222c993132e297c56e8b37164a10ee34c843a83bb03cc8854029805211140ee93a8820b04148e88ec68e6715942e847218d5a0c6238cc44d00361c6238fc01901ad0c6607a83188e33006492d844c8e2b186c9f6471384a218743a1470ba8da41b2381c24d06311be60a0834a8deb0f7c0fa45c58e32171438946e184d64b0a353c04701b51a6e07493f68cc31a9425c448d8b5a282c29743f7818247a424686370cc2)))) (q (q (ReplayFast.packedGroup 6 0x5bc2a480a1050a1ebc38380db06c20da42e7834f1142084c28e814b0d6a0596063878282c714740a540a180e624dc06680cf02de063c49b80b100e605bc04c82790a9200640dc864702c62e9c0504163926e01cc058816f013206e408a8783003213940b1855f0c8e0e9c2a483bd0eca0d4c39280cb01723b8c4058df90b01058e00c8647037224dc058807302de026413c8549042227bc050c7b31a7d01ce13c801900e6028420c81910b52059404080830226046c3238195050a00b43a8814102c6072c1d088090495065603981650226020c04080a1032209e420c85a903960654143928d005906561c082790342065415e85790dd905960ba816483df1efc3e392db22bd0596a2780a18032191c03980a10226020c0408165000a09e40f880a30ea217940f741f180e6028426286530236020c2a493810236438418141ef85164c4a0dfc1bf1f1617cc7c441bf8bda17bc7c6415b9c1234744068e568197006432981d310162272050c1750142425c8be807302ca00140ba80a1236e4a348448255110a152413c8019082e032c0228c6d01b614941bc85cf01460d2c95983ed0919032e00c864709861dac57d8b75087a51641d4874901962cd2050c279014224b400c90b9037e3b7a050c0a1018e01cc02281b904f22802050c549074e006432384c300e607bc4058115016205d404c81c9037209e42d481650a1e068405085290a3e0d4c39284b3193638bc4d894330076062c0e983a91ff63f3c422857110462c740ad81311e4907be00c8653126902860588099022a0df405091b703de062c1c4943283df130c00c86f521e20c540e98934837f03ac21f416582ea05920dacd2908ae3c7a0c7c019212e1c1c2ed864105fa37b4a19416582ca01cc0588019031e020404181130236152432381b52146036c32985cb089a4e020dac0990106020400c8549068e191c0da907f089a194c9c041b58bae176c17c87251545063e0b2807304f2006444290972112063c0da8285008a149405180a5037e036c2e58ded0b6642e20dfc7c90286288a0dac165110a15241f890b90032191c2618afb0e9214020b2c07302ca0454089825904a6093413c80190a921ecc3238d3e82cb01cc058827902ca06fc0da808306c20264500416582ea01cc05882790a920d8404c83a707e200640dc81c90c8e049c26185011bf244040b282ff07b2419c2d9416584f2152400c8647024e130c1f885011bf201cc0588099237101ce039825312a207bc00280e701ca059484b80eb0a924adc08b80e90032074c32f407380324454323808303de00140408b41038225440398669120a0dfc2ff872524d2228c88682bd03e101ce00c91150c8e06dc0e0808303de00144a882790b761064378807318d20de419f892f07523b940c583c903a501ce0f789510b76006488a8647010600140408b41038203e43b5837512660ea448e80728b77006488a808303de00140408b41036e07042a4895104f2049414584c3284a16ec63480db06f2173c1a58c8b028116eea128647057a1d2447c441789660dfc1bc8601082d12ce2ff87250965092e1ce83a10c46430a0f7c93703de09e42a481b7082a00640e98647018e07843d9938083df4c9c125827902ea152400c8bab03de0dbc127824d050a1bc4041808109ca036c127824d0b9617342e7923d162e303c246445996422cac9bc8458875345b469a83a883df2eac125824f049a00641f882790c8e4c9c26185c10de207ac27289510a92020c04085bb15462354865872503a610cc0f7877d0f321e3c15e83990f6107be0ba8549086607bc29745c185fa17043be4951839624da039d3bf00e507465768add1602074457745678ada159c2b8493f9f1236644528f6a92770bf4a1949359bf223e237ac14107be1bd449a87b0814314bc3b2856d014124de13c8120926b16843f94121803204840914933867e22da497c41910fa050437a47678b8226522ddc24f049a16ec50f86b9175a0a8a18dc31b0b2a13321bbc65106ed1bd605586f48ae347f483382f30ece15c2090d0bf02412256a2c9357112924b600c8d1f03a5247e00c8c5a91f35164152889596b22d7408f88e68a0314043f38bee8a0351649ab811f01962d7220bc68707964a2444a43f7882e32241fb8c9083df48cc0f7428ba41a41fc26284150baa28620f7c28b257e09e4280891f0dd907ae0f781ea80e73d447aa8e2b00e63632259d43f24d212ca1d2c27311f1032e2df88e711b62d1c48980ca83ff07947d6899d099507ee0ff81fa860f005c2f38307074916065988581166d230e9ab88c2924324847a5486990d24f62490cf8b1e3e3aac00f8f888b37352c2cd8d40922b352c6a0848b19c1240e70485f11dc923f606b821d123123e613889c48a07035c0218502804f2c9c0138b3691eb43344f2831291a729c45398a7f035a29f2450c8a10a5d22f60ba816d0b5d16b654585ac890b4d5c5d942cb88563d6214bc2cb052d082645e8485041122f677d8e0d05a63b1a404c7cf1f9d1d163988273256107fe0ff8d6089f302a427c457f8afe164c61a44e3883222f2161c67d1011001e1618006881f103c27146a98d521d122bac1cb0ae92346144898c919309dc4a84751882e1d42462c287127d19569278654833f03340cf48bd8fe228ba45bc279181922c62568a4e9013) (ReplayFast.packedGroup 6 0x14ba08cc18d09de139c36686d503a218041a789050022256c32b82510d12335c44e811883a3029c0c684e706fa33cc81f84bd096250cc9f490cb0b6a0f7c0e483be831b130c1d3818d07e20d846fc9406831b029c277824b031a08bc26183a709ce464c11681fb04320ef40e8421997aa0efa0c6c9050022180436686d5074e005c273896723261f1c9f4818d04f6086413c854a84f715241f480b8831b06344ff944a84f31aa4049424b874e37e4125422d898608b2125c4c309ce08b68c981c3a7d2200a0c6c3bf14a215420bbc2af11662f820b4c395055d029e27786cd014e070c1b3835106c615542a9816902f60f241df84fb0319029e0e18351002e15542a9817902d205ec0bb8521031a09ec053417783860efa053c1630a86029a08cd3e92865009e0138b28818303040bb896302ee00140608277019e045406681190bce27bc24f871b037201a400c81d3041f2d0ca1941b9854e33e20bbc0c104ee0d842048073077e05dc48f83f109860e9c00c933f01d206e20bbc0cf022a033431a83930bce37e44ca40c18182006411640c182ee03040a18119041e0e9c125834f098609e43d5857b028643c45d592ad20ce006407c84e50752127417c893f00ea245213cc073164e2cd454e8add26d60fcc5928bab2559092e0a18cf31135083e44d8fd1008a33ca08cc073077d03060608177069e0e9c00c84e5041e0464458889d045b074c17f411980e6006422d83a9023201f448a8cdf15e9083e2618019023a083c08f8ee4818305dc03980c1077d083e00c818b03a626fc48f40c180320df4679833d1bf2194c06083a91da905de03983bf06c20d341f884c3074e00640bb818d1bf222520bbc07302ee0efc202814306c20fc41d383950f1e1814261807300321394116824b20ce38d41078554849721d4a19422d8032074c1d485b5099e083c242417786c200643f983f1081605dc1ed801900e60efc11684c3074e139412581b884ab039c3ef424ba3261ab44e9422d8316274ca12417780e607ac54585ad163a213c22d40d184ee08b40b3817701a1088e26a8222836b06d478c422389ba2f1a107c4a70a5d0786202814310be43c20dcc8ab18361a0434a88110cda230c867415b854a2eea0a4d40f177101a6039801900d213920a0c53f137504963bc89011e1d045e78387771e110396270874304a1032e03980192775026619585ab0a7a0ec2041c07300322af45f1936b1771020652285aa80e7031c00c86470132032c039811313120014108834680e7032c0e080cb013209e48da8117170602040418465024a03a4072807306b2092c145838880e7039413c81171706006406580990106049407481d303c21ad48da807302820dec19f814905163bac15e8b2c8283032c00c8279022e049407481d301d61aac14f843f04a9045e065811701ca02640f08be881cb072c065c279019624b4a2140cb882a039404c80cf00aa032c209880b0342006407c94251206056a065c0e5013205b4209814106ca0d4ca198019019613920a0c41501320334067801912761c1a072c20f00e6105408a8099019a033c00c81b903860724072878303c6058c3298140841f01cc20a8099019a033c00c816d26061c1c22e82fd091e089437740e580e6105408a809904f206e40e181c90cea18d43c18413041e0df407281eb2865083e00c903b0b9a333c0f583d881a3088c068820e882f1f043e487a4882b026400c90bf267d0fde82e8bb2856f0adc41943ed873a161c88943e98c3a11321f2c8b5059a2452168c3e905a21b1216ac86905a9047e152811e87b3191c0a0c6ef02823b920f0c28707b1050661b8b6e8133006404c864703c206dc0e580730a9605041c443d9850a0af44ca4141810609e4143814101d21ad4a53920d24e2092a0a0d20f050e020437881410566202c2eb862307b2151a0a0d20f050e01cc13c84e90706050445b87ac87b301cc13c86f11839078600c864703c107ae00c84c683c302640e581e1241e0e220f0c09900320ea4039854b036e072c1c481e1022e01cc14381eb0de20a2c2d5841f070606c4782438980320ea403981cd0ca61d24764438392d213a204cc099126e09e41c1812712ee45f4442804314010e0e04c89370032191c08a827900320ea41c1818b0ca6074c7e7865526621d2479a438380320bfa04cc279013200644968647288509fe00c8646813306e449b82790032191c04c804506c2422c636903b077a172c8db8a0105661f143e686530f4a0fda04cc0190c8e24dc08a81b903860e9c0588279013216a44f783bd236e130c00c84e504fe194c18acdf9100509fe25e83150ace09fa181c339068250cc18c929712dd0bfe1d48ee485f32ebc9df8e2685ef156c1f287b684b32fec61183ad181106565b6871e82c70a1c033802c829717b42f98f8a81cb02ac0a083df1349028637f854680e7039405880a1010201cc0b781b70296001436089890a3604449418162829700640508647036e039408980b1029601cc0b7850f044a0bdc31a8c7710a64a0c0e9836f1906315c6428c910706324a072c07302de09e400c84af032a4c9c4748125170643ec20a900101ca169c21f84790d0e2b2c12ac647099a128477d41f181e21f2a0cac0190c8e1d9c050811700e61b040c7c0c7068d052e0e580a180e624dc06680cf04f2)) (q (ReplayFast.packedGroup 6 0x9405580990cba0bc400d882f235a01cc9bb928924ce180415a81230986074c8a88df9147d026604c80ab8cba0bc405593db227d067e37f855281330264039855281331e8426d8073013214ac9448601077e0dfa04cd2210cba0bc441780710c1202ac3e7809880e301cc32e828904ee1a1c910819f235a01c4178913f27ee4fec12480130036101c9b990690a5615bc19e854504ad067e34384dd081203a4343827709b6197414491c10312217c0cf831689bb01cc94d868689b717fc94444d98d96488484d83ef0c361d844c78a8084f301cc13c44cda32618948d74475a48215842ee84750a164b9421844c7895a070a262c88508f512ce020818b004a10fc258c94f011112be02d8088829f08b40a7808c810f00f49d34059810e492c02b80590f0506361ea818c856f08bc15b44a184f61654816449f89d21a445f94499845e09ea092c49701ad045e3f18125022d125e0b683c8891f172c158448d9e723ccc2888f308367031c021816d036505f6039852b02f90a6e2ff829b0b3903464b18bab23760342242c0e9024d11e6022837e88cb3dfc7c685151bbd106603983bf08324dfc50889ae84af176412b4461915a41aa22ec77707d110fe03993e8886b1fa41db83272539109e100905c883f1e6c2948c4924c1105e3e992ba882b19643ad43ef8da217e42b28644837b0b0c30d8028836701cc0de81b30ec50e6e3238cf1016d0cd6332907e846b016c101c03d0111058e2b086b8823317f484c40ad815a24a2071c65327d101d62248ee90632080c142833516865184312880b09e244040ce816b00ea197430085d101c60464832407586320cd4880880b0e82019c929844900ea028c02283b302c60d9c060929480eb0c6419a9461093a1124278823507363e7c6ae8f991b4201ec03a88a487370b6c31986391abe354c42a8ce6866b1b8474342318fe24ce20ebc65300e600945928b2703d619746678fb302464cfc261827b07e60c149ab41d1939a234434883ee809b062c36c801927d24c340e892e9219601320e8c0190316297c93693e90db2006436f80d703ce4c3406a80431c32297c593826f165202c433484c303861fbc86580f52326197411888c508e6075c49e8b2d03a2118424c404d80320132118c6df0db2197400c80f5232623146708ccf252a0cd40eb8b2d27d6166428489f90d25075e36c801901ae079c19b919301ea297c20a81d103e2075c2d1823113b20e541cd90791381105649e8a9d060a0ba459a440f8bf614a41dc949687d3485c1e1885d11060ffa1eec4ef111d0f6e42b887e87b3105c50143d795864e621e4c1790aa90eee3df8a48849f4f6c1df4247849e091a1dcc7930f12162c39943b182be28c21c8c01919e2023405b438983820092149c5f505250e166ef8ddb090e37521a6c03d023615f21a2c2a30e421ab44a49100827304e44f74311800a1b8c7d842c3804a2bea15bc43504f50a6e3f885fb0f0e19f436589390e65053e03984ee817f0adc14d4047817e18043538047029e428430d90270c864394368869106f1053e02380bf0c02036c009814f0d5634fa0a7c16b01e222ec40540bf808e18040bb81190d56432ca308cf11a7d011e3008047155e263a023c601120a0104023836106aa101405b895f0621011e4828041069a02dc99c908b008e180416180bf086a08bc1cf891b0c8e07cc76440bf817e0d140a740bf817e0de43cd9202869b18041a78119017d0b0e442908923ae103a13dc27b15e62b741618a9300e6296c1c283b716010d1e03b83bb27fd0c5646d889f28050bfe375813112e10b0e1618a5b04f62bcc56e83b507090b0e13d801915fe1fac9cb88e3112609b45798add055f0ca41da842685170ee4363427b95ea136426d8aff0032296a13cc0250245049e0398025024d092e32882e6845b01cc01242299eee3d942438f72843f1f043d4410b9032042a10dc019284d086600c8a5e842300649f841fb8036004c044c02500e602220eac70f15864f9a071d22125461e343cb92890cba0a2435080e303a246ac9fb801b0e7213020e8c0f10545070e39b84e4823319744d58601069e106c00c811912821a8c67888af144906369288813056905de0638119823205a636984fc826f005400e80888233442402440f78ce20df2053c05701ed01260538337009217fc1b484c309de139c36a849702321c9416183d70d52152a08cc3a724be1a2446886572196256c0bb40a7809217fc1b58365002e0464392879b0f221e1c2a580a70d9a19f40714119809213bc24b86d50bfe0da41a9836509860e9c92f868909ce23447eb8657219605a46fc80279eae009a053c22f267210d40f98d2315ba01ec52d40498092035c05383a709ce04641f888a706c2086c20484030422497c42f90cb0bd613bc2618df927d204dca1986ef0cc62d5438c41198092029c27786d509860e9c08c908b06fa33cc19e83911bf250d40e141198092029c27786cd0daa139c261908b074e0df44a28337023246b411489d923250466865811902ef4fa418a4119866e432c44c8930809313bc36686d5031a029c00b84e702320d8402481d102ee0ef44f5839528220754624865704a21db407783dd080627420bbc4e7097a05dc25890cb0b6a262c20181c913a1074688094a7094e0a54405854313160ef41248555043e) (q (ReplayFast.packedGroup 6 0x17cc3288d7311e204e642b81290dd62cfa097c36106d201941b380970cd21eac6f08777070a2f2a032c36906ce378404b87770cd20d841a7812b0276019409c87ab025e1bbc81d85fd0db6378c5f24139827226149204263808a438209cc34f06c204ac032813b06d20d9c6f080970eee36ac328801f07863bac6ec8de10be6375c96c86bd245a21b2032c36906ce378409d834f06c204ac04b812f06ce0da41b0809702720d3c095813b00ca37842f980c71b5619441e184c708ea374c6ec835f0c0e18348b593b680cb37843bb86690f5604bc03283e71bb636ac1e1858d180104ee1b3834f1b7d04e61a7836102560da41b38de1012e36fc287812f803e36aa096c5f305761c5a095c6670bee333a081c05d0111032e2158262812f0d9c1b08dc680ff3eac48a81a70a0d018e167842480b3175c46682b2805f007400a80888017129c1a040098bea0dda001cf6b0916366406585f5051a00240178043007a37740018f8b1ff6210c476800b00e6033c16a827b153a054c1928b2c8017002401780cb0bea3dac2418f751ff6210447980031f16193c0058f4b245e51f2005c8a70675000e0658009007a0a3416a8f6b00163df4065833b0012010c6ee803d1a92120c7ba802f0bea3fec327852900b2000c2d7876f245e0a4a001c845104607dc0018139012d002e7b580cb067600240218ddd007a35242418f75002a00bc2fa8ffb0c9e00440058529107a1fdc13e842d24f214c429d8f5f00a21fd423384410c0e184c0e18e7705460ac2005c83d10de002c0998f7d0a4637942ab813b08e1016619d8529019600240218ddd051a00f416a80cf04f601cc54e82d502a62cb2004cf6b0196120c7ba80631f160cec00485f500b2046c06b8ee51d56027406385f50c9e08841128ddd1e9600ec2e188fd252a3fec78f883d0df6215c1258c3b078239dc1cb834a80b3046c00b80c70146314ca4181f7042608746ee8421007600b47fd812b108a208c0ab81a100b1002600480cb0bea3dac6a480351ff62104479883d10de018c7c584831eea0cec294807f0a5203ee039855480ff034c04883cc8013032c2fa8f6b1a9200d47fd80630676121c1108ddd1dca3e2c6a48035108a208c00181f7059a21144078cbd02724cac04b8009025a04bc28c807f1182040c07d88048273143c0d08554800707dc0ae80030262069c78f83531e69018e7b584831eea32f419d80cb0c9e04e46ee836d1a92018c1ed81f7044a3d2c8278777108a210c420882311da220c4798003124e1714200947d034e1b9c37287e505161acc47289110e990f6e06c80d7014607ac772432581960cec2fa851d1efa0c949da855709490f3632785af0b561dbc2ab8673187a11c2031c28d00c6035c07c82d503c2054c13d4063a13a031c109821d044a00147a583cd022a03344f78ee508620ae4031802c879b427428780c725320f34755870502963c7a1b6cf75018e046c02c81b711f904e67b584831eea031c09c833b9ed6121c7c140cb9ed6121c0658f8282fb04c437592d081973dac24584831c7236640638f75008a032c6ee81398442049409c817c81973dac2458d9909063dd41b68f4b019626f4755833b080e180c1ed876f06ba3c7c6818f7d0a4648d21edcf35137a3aac772841d07b60f0c1ae8f1e87b7416c1ed83fc8837169c2d2931a880f3dac2458d9909063dd41b68f4b1f161ddc065833b1e6a19a4772841d177a0f64277433b86d23d2c4de8eab1f16052c1a78f1e829704c4375833a8197122c6cc84831eea046c6a4803300e60db47a58045050a031c48789ef019607dc066819718da3e2c0a5877725e63df428e854e81973b940c5811b1a92011433480d904f63f4405180cb034e101c1b48f34880f046c6a48153034e24841a78f3486db011411288a701b2046c08a80a31dca35240c58fcf06da377406581a706c23cd209dc49d038504e609d81392521050610e81410f050f3606a88fd013e0502192cc5f29550c2e039801915350be624290c285e3001423042af84d60aba177c0c70a050b3e2c6857e8573194c15c42cb818e11b215ac0712531095e21682ca80e300640384255850e2322127c6190aed078654e807314bd075e36f81770db107361cc81cc827b0bbc1798a210ed1048e13d903314bd02ae2da81c2813311f427c847680e30264055807104f6062c09184c309b601cc32e847f26ee04f40b983bf12360b0c54e8b291646501c2ca92ed283504f6343822d013211fc32e937724ce04f45d580e90156062c18b80730566078416193db03ad078632e937724ce02640c5841b00e20e9c4ad8b050656261c83b906721ba128417c8325059e075a09ec09901d202ac0c5831702461a1c116807109b6047412a926704ad048e343822d00e62e9c091885f049e1a1c116812310be026407480ab09b6062c18b80711ff204f44b58d3f0d72129c2d091fc827b01cc84581e106fe010c09e40ab80e60094055411f823e3b22055c0ab0d0e0ad4178809906162eac20d80711ff20f349448407080a261c2da84198a8203c2203c30b083650cc3b880f110161d049ed832b22a24efc76642f18132464c1e682b581561a1c04c807109b6047408d825524ce095c8c981c284af422c42f811d01d201cc18582b30aa61f0c5218797083102ae11692890bf2510a04cc68700e6) (ReplayFast.packedGroup 6 0x1eac3dc8f8680eb13547bc406f801e218c1b4844900ea091c917806e848f218c1b4807500324c741b488630892004c1b38cd504c501be10c8a6680970064149400f82560da407e8d9d008a410407c89bd0016000c0958033000e04c4141886306d201bc18c84491d5e131c7b7842d052202748c0400b86d20d847a7812b0006001c098886300260d841a7836906ce002c058804b018e003c4c18f41068210ac2fe8cf104c63b34735884d05020b0474f8a610c3e2932007c3610006001c095800b0026091c02586eb006604c41418437059e3d1408c8f4b098e070c7a1849d085a193c04a846f230e22a40078e6a84af2184040404b80260d847a6400b86c2004c7a683610006001c375800b0256012c08c81f71b1617f42f9803302620a0c17d8cf10c8e181c5368019008a0b340698091014a211c12b902085f745ac005c36110c6012c0fb834105f64ff41b086510be6002a17dcd8b059a3a7a025c86306c20c949fe82fb0ca217cc02543258be60bec328886306c2012c1a0800b8016131c7a1400b86c2218c1a08f4b000e1bac001812b006604c4141842d013a0c94735800b2202003c7a38531117e14549084325885a02748c3404b800e1bac095828306c217f4766916b19e2181c30c8e6b1e8210ac403804a85f7000c0958033000e04c417d815d103a04a49a183c106c2362c0da8e9e85f7000c1b0850f0a2e14547a480c71b163a7c7a3903b137a0b342e685cf065d0b3e095836108ae3d0408c8f4a8257218c1b0812b1a6d098e00c8647018104ae17d8003000e218c1b48367025635343bb8d15003e0f0c0a5850f0a2e4fac15d8d410062351a095c2fb10c60d841b4836704c63534167812b09310b3e0fb82cd19b1098e43183691a9a0bec00388630026000c1b483670dd617cc3bb82cf120e1c5c28793eb018e058c1928263036a40ec4de89650b9a0cbe34d8140864b3504670891501910b3e17d800710c6004c001812926860f040da8ce116720b3c6a242fb90c6004c6a542cf82c624540648d4084c70b3468a814b04c63502146c3c3057504ae3bb85f3000e218c009800306c20d3c6a38517003e345481e812b0b360a32166c04523b507b601b81fd05fd06d64cd903a800f218c1a78d29000e0d3c0da845302323c520dac0070bfa0d3c78c81c30c8e33c400c8eb9025f464c097404b80a2184c16092c0800f0d3c0098f21069e3c7c1a788631a520d3c1b48f23059e1ddc2f982cd036a218c009800306c20d9c06380c11d721aec17d8f1b0a3a001c6c1804b01fa2a344ac8942800f147435d80c7137a11d474d88ef0ce623c442b8849000e398425381ec85f71ddc28a86e9167204b46c18651137a3a6a167c34f06c23c4a166c34f06c23c4c0da834f0026218c1b48f231e3e0b341b08d291e423c74243804b1e2e04ac75c8e9b0d761944a3e88f110ae21240038e6108aa0cba166c34f1e3a0d3c1b48f2306c2004c3d58779185e18ec5b541b5869e218c0da40238a3a12d4011948885770bec9a140c98c9e0254826915d01910a4e16d931c85230f0c04e824a81871ddc3758717121223cc33b400f82620a0c439800f267a01441c0880b1e8101b676e8d1d1aea10b404a864f0522209440b8157001e01b4061428d85fe1bac01987171a9635046a489090c9e23cc90d8d1c85171bac862426589ea07f46128f4e848f17cc7a641f39ec23a8c22e8d8e83c7078c2b68ec31f5904ee0fe803702621bac1e1904702b9011e00f814b1ed9004e35580130c020d8463d8047027618040098c7b06c2011c0f9811927d23b6a0f9c4812885004e0bb801300060d841b3908b0d5609f44b18cdb1a3607f413d401386ce0d8430081f321162414009828b0022089c1328177048e1a1c92f948f0519091e1b383610c0207cc845890500260a2c008822704ca05dc123943124ce2144146c44b0519091e0f9836106ce422c11787950f161804482801305160044123822704ca05dca4789b3051b01ac023812f1db50a2e32d8bf90bc61a22132d08b03e601ac1b0836712c507ce145908b06c2000c27e826504fa3b346ba81fd03e63b92145c01902ee01ac1b08047025e510c08c8eda84cb05dc1b0806b008e04ee4f180c5a8861d7476d400386ce000c6ef80c506ce099400c813b04fb01c40f5426590c605dc0628361008e4fa4a21413b875236ea097c43f08e503160018367018a191c3698dde818b0d9c43181191bae374c2298cec812f251c37740658d62191a018c56125fd000e01883670006358a018c36700ca37740188dd708a2374c2ba845719d900c61b380651bba00c44318ced08aa131c6e9406580620d841a783670bfa218c08c8ced1ba6191c6d986b119e203f46d3861f081a36aa018c36906ce37841a780310dd636fa018c3671baa0d9c33480030a0e0da46f080970eee17cc1a7842d0c9e19e447888f7102a358c6df8db3012a0a0c0188fff19da181c0d883351ba6032c6d3403180620312001d03d00ca01141b483671bc2025c3bb85f3069e04bc0018dbf05061bac09d80a3137a40ec06c80190b9a07dc66783c126e60ffc59b89ed17ca21fc335862c82771bac3bb85f31baa36ac47783c3027209944788907198e51f2097c12f06d20d9c6f080970eee0d3c13e8dab027636fa13ec045069e40ec4878bcb0b9a4ab4667413b8eee))))) (q (q (q (ReplayFast.packedGroup 6 0x5060638fc88277031c2b54139818e1592098c0c709c104be0638420825b031c18e412b818e0942094c0c70491046606389d681ff031c3f8875f0ac903f607e80b700320cdc33482c301fe497c1598ec5009a2cdc3df87bd1726077a07fc2c30fe2013476240fd81fa09f476240fda6723b1206dd28b292d028e06380730146035401e83370512035c34b827526622a8406d82b3016e42244428fc909de219a06dd4970bba259466740cba03a2c9a064c327065229fc00c8be481871abc119830e814b34940d38dbc813b0c4c3f884f715ce42ea04dc7cb03850256063827512150246255801921a901d600784c080df012c0208051009600940398e1b255e02e2027c04f00a21412036c4d300cb031c1988703053d014e063891880a3012c01281cb1c4212cc025404f90c6012e0278df900a20b64025405180a2013c6fc8d0d057e012a028c04f1bf20b5c025404f9bf2013c02582dd058a396a027cdf91a0e348c163804b80060f12000c3c30bea1dec32883ff10fe220c42b884305ce00047fd404786fa000c1bc4033956601f459440318d42093c35f40238c7610d200fd1092885004e2fa85f11e15003e10884ee801b1e243c983d48017186c3854007885e04cc5fa4003800e004c001800d1dce031c2fe812b10c60da41b38cf10386098c09740078006003409580131eee114c08c8f6080070034032800f0016001c0018651027201d2001c003000e04ac00785f300161ddc019800d0c521bac09883a7003e008c0fe81ed0576143c20883c70aaa06840ab881d103e208c094888111e6243499e84010ce61c443f4864d0e620a82011c00d06ce0da400180070016003c09585f30eee40f408c80c70066011c09883a71b2e312c6c7803100a207dc17f850f09ea008c6c8864f0096055c0d281a3009e23c4339404f88561bac098828302521fd4029883901964cf404d88270c224f02025c5f30dd60a0c40e812901964cf46b68381214100c6006903d0016003c3bb85f3000e1bac001812b006604c4141801306c20d3c1b48367023200c4287851d03da1c5c0618d951b1e241c217805111721fd4a54855708d61ae46c840318be6095c01880c3159618c429b40318eee1454018826509ae3dc407f849127e500c60b18acb0b56526c9df401f818e000c003812b0066002c00780470eee17cc754801f1ade2ce406481ed1d4e3a9428785610b56008e00685fd06c20d3c1b3808f044e078c0e482e1077d007e81e800d800e003c375800b000604ac019801f004617cc3bb80470062003402582ff0e2e07dc48382cd11723aa4027812d0c9623bc81280a5262a155ca558ea6809f1aec747400d8eee17cc37583c30ca24d0c09c886d11e2241c42d86730e22092c315800d0b09012e0278003025600c4025815303ee007c06b8073153a0b6c747404b809e000c007812b000e002c0118033008e01b4754827b009e000c00785150256008c0188ea70a1e031c00f804500de094c47e804b1d1d01be00f80c7008a05042e780da80db1ddc146404f8006003c28a850f0256008c01880c7003e0d841a78367059a26f40da903b003209dc0f3937312ca128c2e5813500f203a4164878302824dfc73a40478eee17cc28b820105fd00c6005800f0046007c003800300623b949a1886d11e6220442d87770be60aec0fb82cd07fa3aac328867306460b8a018c01f0016001c1e083c3036a3aaa011c01306d206fc00f8007001e1bac141800306ce3e24036934310e221ac018899908ca011c02780a500464c547b0864b0c1a10ac2e4404f800604ac019800702620a0c0098f6d085a200402780511cf2129c7b0404786ce0da40098465001e000c4cc850f0256024414c82131e7e004c1b0834f004614ec7b684c9013a0fac02340318006003c003801f00da4d0c0948013001600c4095406d8016001c00983c10786011e0da8eac806301140198131103a05740fb82cd1d5a4384023401f8026007c431812b06d23e246cd836712de115c7bb80310a1e119429d854a8063000c00581fd001e04ac019800702620a0c009813b051605747568381104249144058f6d1cf210b404a804f0ff9007e005800f0eee004c1b481bf000e000c1b3801f1b3207f40f683e9019242742678eab02c63daa00fc00b001e1ddc0098369037e001c095800306ce01b40378d6f01fa007c1e18d910a1e145c27a82bb0062365a07ec14b1add01be3bb81fd167207b41f485171d4e3aa40378ea50193122c064406f804611540f940238a76008a036c00b001e1ddc003800300de07f415d83c120ce004c037800b001e001c00181fd025600cc098828310c603f4198806c81fb1aec07e82db04322cca03ac8f128f901be005800f00260da40df80070dd6000c095828306ce0e9c037851709ea365c0b18d91085a193c03a883b11e651f435d8d7480eb18343078d8f094e35b2037c7770dd600cc098828305fe05f438b82430346241c4848c4b025223cc99e9343078e01bc6ca81631b2210b4327947d10721adc33d860b0c1e3f1a037c8b90dd60a0c21794a92422155c35c8d910c9e51f441c86b70cf6183c105400f801e004c1b48f8c801f003c1b48ee8801f01bc13f806f0bfa18a4007800b0256004c1b08369074e33c403a82c11cf501d65308a690e96245c46f80750986091c2bd8a82848f) (ReplayFast.packedGroup 6 0x6bc26181c300d24fa415c903f0b6901a6775866e80c3010c2048015045e000c002878b02ee0a343f88409008e08bc20d80050ede07dc36f818b0d42453407340438812011c00a822f0836000c002876f03ee4ce47d384ef01cd0056204800500d200f40218045008e0dfc00a806128ea106c00293391dd615ec8b483a707ed01be277801e80c34ce40bb80c4802b018403480150812010c02390af008a0dfc00287f1146205dc14680cb169101a60308409000a01a4037804701de087407b80c702ee0ad444c8281066e0efc2eb82c12516064c43340c78fe2102400288eb07762aec1ec8131025a031c44c40f7881201bc07785a700d2000c1d38061000a15ec94c93391f4e12ec33740ef881201bc023806900060184002947501de0ad41e5889881df1fc494a80f681cf38346db87f91dfd01be034806102da0efa034c49700c21024002804706fe422ca3a916911d626f410985a5043a106c8b0806904aa3f3c15087f1036a278c2ee863f00de3bac81283dd16c501a6204837f211651d40028253050101862048005002e01a4126824504a6039c03080ef050208aa077c09f08120884616834900be073a030c0e700d2027c122824d0812001400b80610442059c1a8870d069203bc1324061877a039c034809f048a09342048005002e011c115833f0b4a169c01680610289039e0348245049a102401e804308264a6c11540698812039c034804308f101a6002801700d2039c38d80950222067408985a70a9d044e0ce84090d9205e42a64111881205940949475042e4b2a04ac1910129039e1de83c9077a000c2048005008e33cc1c782b902ca51d40bb80e71f4e3b7a073c1890fe2429c3478bf10d7e10e49fc853880d30cdc002c27701ce03a408d80cf0242102410a8113022207a4002812700d24b2c3d54069898601cc00c87230e4a3794034805504ba223438f412782421024039855504fa2dd2034c59f1b650016090840904ee0854089811103d220a407480050a36039c08a8073077e06e4034872506a637945e7854e80d303a40738121022610240028277042a146c0398003023626bc034411381d21024073820d03da09dc0908115050605e4089412181ce03a411285a7019e0014066811502ca065c089c0730a9903a613b8073004a0482073c279024e03a4067818703561ad4073921506864dca073c127030e044c073820520de07ac76d4205824e039c0c38019040a112c31285d524ce013c93a8b2903d6223a102c127022634fa093c277024d06ae2f08005205608945fe89db139647cc4e7418784ee03ac09340ed812214e2065c18b267208c40eb407d874e062c076826700fa2bf40c38a790e8229cc8548c6514e229fc27b933880fb0064133815304c206840fb83a715fa16442dc823711b62364471882b1062224c0d5820700fa10f4196845b02920abc16d81d5177901f613383a7003203b457e823704c216440a985b911b220c410383f103a6194c154839503d601c417187ab0af600640768267034219940a9826103ee0e9c57e85b9046e236c46c882b106206ac10280b117564f6c602807d01950b8e0e982fd02a607dc1d3818b0e120dac38e87230ba217a4175812b211a30143c983d70b221aec6f5426781da099c170c07300322af4558832903c1099e1de8a5681db0e9c0c580ed05c2099c2c882e314de4ce45398c650fde03242de87f111b6075c48989fd14f90b8e00c807326e22af2170c3a701da2bf40c28a6f00322e641948b8e81db0784a318b22819707dc1d38665164e116c0f0865301960fcc0a982dd071a0fc459280b101d90b763f5892b15f90b3e3ea81c28487090c20542ab82ca49220abc5fb02ae174214cc61921c90a161559269203d093e039945484231e6c2948b18837b17ec36b81390c8905660c78024815b010425740a9815202b209dca3707c604aa068d45f25160014a4b85fb06e20a62025c7490f4e200c455815b00f6037c279802b171d00a613b8073074e009416480d1019e03340148285207a31b4845903b0bce012c2e582f9022a07cc121821100ce0c0a014c0d1019a033c0398025074e0b2413b8159037a00a414382f90bce04540f6824321ca1e7c1bf40d1859201cc0128277074e46ec5d580d1267e04ec074824f02b2442c014424f94760d543df87c7049e0e72164c0731235026e2d0809a858f113425b814080a700f402942c580763fac7fd42c1807a084c0a5402384de008a15fcbb3165a00645eb87ed00e62adc157889111be222a15dc91d01210aae3ce8005053504f6133827a80eb070c6688074818f031c09e4263818e098a150c0c70df10a6e063829a81a3031c06840ad818e02b214cc0c707710a4e063834c8523031c207428d818e0fba144c0c706890a0e06383108093031c02440c1818e0302072c0c701c90a0606388fc83ff031c0ff4265818e0c1a12bc0c713d5095606387b084a3031c381424f818e1cfa125c0c70e25092606384ca848f031c3414243818e18d201cc0c70071024e06380928433031c4c34211818e0aaa105c0c70f1d08060638a0083fb031c4e841f3818e09520f6c0c713dd078e063896c8393031c39c41bf818e27620dac0c713e9069e06388c4834b031c32b41a3818e0caa0bec0c70391058e06385b682bb031c2d44157818e162a0a5c0c70af9)) (q (ReplayFast.packedGroup 6 0x2e613d83050076130c0298c6514fd014e193845a806f0c1401d84c308e6014c5938a5f132e264c59a8a9d185207dc90290bd05d206040c1803717ea02d4048405388e60c141ad803b0986022c04c87dd017229cc02983150b7d02e63ee863b0076130c1938a5704d63f9c537817926ae0f5c38480a787e20fd4023833d14e102660648bbc811729f41938bba807700ec03cc4d5012101be18288cd0e9100ee045933927d200ec808909b00f2497a01dc06f014e1ef4118809900de4ce41d2808b0da208c43ed80a7077e0e044318003074e18a405f838d00760c9c0648a5714fa31940ea935707ae09ec19983f10e1205e44d7403b874a2eec5de89c714e62ac40ea834700ee0f5c11d8cfd1aae34ac85e86eb0eea042401d828b01660c82037c0a7074e022c314933900de20d411880b901b62eec5de8a7304e2239c0ea80d11769036e19380c914fa09cc47381d514f203462a483328173297c593826f166a029c1d3808b0c524ce49f480b9280e44f42a483f111b60d6c48981d50e962cdc3848079076102661d38b37164e319413d8b35153a02641df40b9964e297c59a8b2f04de239a053c08b27d2062c05c80a70362253c8d7945f05ea080c063ca5d0121029e0639339017220d4118815f11c2022c31486b1052e2c9c59a913d11b6244c11f8b23014e2c4c2098444818f022c99485fd073502e604593390bbe062c2fc86d1012201bc01280b9052e02dc81e90410c36004420a81190cb60c145b340b9811601bc05c800101ae048c1828d888173297c593826f26721b442fc862927d2177c0c58a2524be31240d2865d08f61cac0d488f5049a0c1459a81d11eae4822045d33927d2158c9d086db01160c1401280b91e7634c416d940714be0fc4082908b01f902e60128003077e3554053cb27166a2a7422d8099a6d650f47ab408ba6721b6c037d33927d201bc9d080798cfe1364678928b035101be0378c4924be02449f480790116000c3ab86010989022e99c93e903161b7c3ed8fc30cd235545938a5f166e2cd413785930b7a236447d8527164a2c4c3a48b2318ca4d5413d8b2d04ea079c2a491ef10cd01e6624925f26724fa40c585f911a211ec40d88f480df497c84d933903161b7c3ed93e9036246bc355806b24be0244334807914be2cac03780e107a205b413d40799d060cd4104406f94be2cac59b80e107a2164c084827b03be02c413a91b480ab10fc154818b002e0cf4589933906f61efc90085ff07a609340e8405384de09a45584043837a05c4678403d863e0ab201cc10b269d00d626082a303b900c602b84c0805b112c6fd819b0555007e00c800101ad007600c84d0802b0054296850f2622218c2fd8391034200741ac836f003e218c2fd83912622111a00fce1d0b8e3c441478dc2803b4a2c2fd801d002a218c1c8851f21ca152498888cf003204dc296852926520dd41a591fd10c60dd41c881c7119e185c34f945f2516007c36b813b01ca0a4c7db8034803f218c4678019026e0dd41a586190d3e007c0d484cd09620f84299803d051a0aec15b401f90c6233c00c813706ea0d2c17a8017003e00f4016818f014e0264018403581c60ada016c24d07be010c15b401f80d6006431487d9229a066422c401d8e4a005600c90e5026e036c30b861901fe3794a144013a21e0092004c3d5056100161cc8623056600740b14001818e022c00a87250e3a102402a800504ea05b400083750012004c0168899253200f49e5401382da09d4204915f0d92252c03c908702ba0a8401e83b300b60e8a004c40902da000413a808b002a00143cd86c900a6421a000c16d011600542048005002e0d4c9b980010f3605dc42f894b0536010c00f4001802a0d4c9b983bd074e097c0b682750342022c392840900aa00143b781f700121fc43c982310d92252c10a815d020e00048338ccf2626175463f880b097a41fc68e80350026368c7088e0b1c26144c2ac8195186618dc6184013802602e443d40359c1e3c0c7808eef006a3f6a004c01506a64dcc12f816d04ea068404587250812015400281f700de087c8af894b00721edc0218001801203447078ed11e063af40008e9281a303bc0688da31c0e37fc0738e0281df36f476b8ec11d2e039e28983c3174903462fa80b91b5a371c0008da8817304cc16240099c223c047838e951da6002475f406f802a0d4c9b983bd011600143c4821302fa027c037818b27d2032c4a689e680df001420480150e4a0344416806e8117005439287230e3a102402a8005002e031c13a816d04be25cc85b822f044e07942bd879b0f261e2407783a7077a03dc07380b90f9e1a94379824909d6022a07bc043129a032a05cc12b045e089c4b980f70a82034405c40f78256005c51b824b03fe1d54260806881df05b413a90b7011e47343ff83750696113c0e6812a81cf2ca45e4813f175d015600a8c6906e60da4636805508121c941ae87ff1856089c008854f0f261e2427481bf12360ae476240c7a8aa0052034cfa709d63b7a021d339219a4fa2016d331032200f41404015808600542048005002e01a40b6827512e608bc02387ff06fe47340f285a708360104355802d07760174a14406987920054204929b045d01860b687ff26520dfa021c497074e00542048005045e089c023857b0b4e106c02180611576) (q (ReplayFast.packedGroup 6 0xada02cc0590e510346068802100321ed400781c309821bf411340878032013c046804b07f6172c2ff8019010e196c17a847d24fa02340db81c7038203440f48727025e0b1c98a913304a23f0c2a340d1966a008400c80cb824602a66c08d70809702a493e82e5009502a600c80a9016d012e0108019002e196c33f825b0d421c8488f84c30095026604c84df0f75032604887bf0fe22d4c5298589054a0c3c5898a3e8183024460d40bf81220fc460d40498032012205cc4ef1dbd02ce0108d188157122404840a789863e9c35f914c813b2ee400c8a7281372f1c00c8a7481330064111405d80423b7a018c05d0061024e00a8646801b0034550408b8a1e1bbc84288648107174c342407f8a8214ec29787250bfe1fcc123407d80fa0b24037407d8286068c03989e080f341c49a28ad680df00847624055a0b204e2029c021100501460a38154809b1a8496b404980021a1a021c979062d00ee86682b0806f00846d74027886e118a010c0790042006401d81d30ca600dc15480430106012417c8647004d012600c824104ee05249ed8c04808700ec01b8021003201cc1828043164e501c0268647004e090413b8048809b2c9c010801900e600940e99333174e012613d845b07e61cd2021c03b1bfa09b49e288db113e502401dc02100e600645588a9d06522af201bc0210032194c14e80371bfa21e49b6403796662e641c38be2804f009c010801903a6062c0398025123e4c3405884c3060a194c0f5830901f205cc17082a9059607cc13d82cd058600dc59982bf02a6164416e4037804201cc18282c3280e116c1f88568804f008400c81d3031601cc012891f261a130c32981eb061209f407c83bf02e60aa41c98395059607cc09480c104f60bdc03e87f30e4a0afa010c18b0bbe4fa499c803b004208c4013945f006e055c0de861b0ec250d201bc03b004e00dc99c86d3004208c49f481c32326432c25e86b920ce10143c2403780764ce401386d3004208c400093e90bbe062c01b82a928be33c40ab85fd0092013406b81c3008601443af830d181604aa028d0cb012216ac0dd81f10d7201fc2a483e51539013699c803b0042009c36980370316177c11893e928be0aa40ab80010f461d7c04880d70386247425687ca80934a2c0b986d30362009483a813710c601242a4874107061d7c09540498a960c3404d919880870084000818b27d205cc01b802712b64ce427b92a90076517c0e190cb01ea28648f581fc806f4fa48c981c30075009e010823126724fa42ef818b0db219f433f802709c60aa439d809c804f00840658749267208c40c586d90122007c00093e90bbe009c04980f1006e41fc19c403781e2464c0288036804f08c40c586d90cfa007c000802723260274028873d0c4200de9bc81231b0d009e40583d50ec21e2c2da9437010900860108bbd006e2eec539827127ce236c44f8b270076130c01382d905ae117a013ca7304e22c9c31d81d4804300dc614804314be2cd459b826f0e1e01540268025060a2a74029912f165e2cdc387803b09864ce401083d7004e2c8c31493e3287a0124898404d8e1e297c1379339035a163c9f38b2511b6236448988fb07162c8c589872b0f8e4ac4671943d083a18a413d804d095101560218b37006e4e3c54e8b350e1e297c137850f035a4f9c59288db12260e2c5918c0b16250136334920080870c9c04580370132010c02a872f14f230a43878a57009a13fc13d83b70076130c99c818b11a60f5ca1e93e30c521ef40eb4055876e00ec26193e5122e221c2399402809b0c9c52b826b004a022c1db9339077e02e405b81850e620a7487682db1245010e04583b7013200dc02187450171010e04583b7064e026401b827311a64ac43958b12806f02cc0538037076e022a01bc35b006e02fc0c880a7074e05d4037818b27d205cc01d8b37008609ec13a90790362080c8da80aa8087264c4cb8a5f02ea062c9f4803b09864ce435881f7228a2c949f1833d162633943df87c7008603c436c8055009a1aac09189d4814f02fc059803706b600ec26180a7166a2cdc0648c6504f503262a48b2f14be09bc01d84c302de4d2c0138709077a0762053c037017e02cc1ad808b01320c9c053854914f1029e193803b098609cc632934b04f64d5c3848179014d02fe0598c290076130c3a480b9017e0324045832714f209cc3a740c9817e02cc05c8749185200dc1ad803b0986297c59a8b37165e09bc064827b02de4d2c2df93570e12236c1f888771096011a064c03b0986319205fc0370a920d6a05ccb23064e29ba059c03706b62eec5de87dd016629cc138816f164e00ec26193e900f618ec1e7802b086e2e3c2df88db113e244c2a48bb511ce1d1c0ed83a70e122ec40ec85b4816700ec261827b177a450446d8913027a2eec3ee8a731386271c593803706b64ce4358863b00562e3c0598191074e01bc0ba843b173e0cf458980b9073a1caca3d8a1b0e12160a05ccb130f8e0cf40ba8bbb164e18ec01d933927d2177c05b881b0a920aa48668bb505d61d1c2e8870900860b7c30092008167239ca15403786b60094182803704f604f405c8bbd15622c9c539807717761f744e189c70076130c99c86b10c763f947f48b8f176a4d9c3bf912b217a0ba48a285970e5a10dc0a880b3173e1f44190833d1a59) (ReplayFast.packedGroup 6 0x476582a5268d000e0438003045a0b5202cc27b16a601641fc8b6a80eb130c029407185a21232032cc2100160b7a02fcd7f016a02a202ac07306162aca016c52f1781005676280850926196c93a80710032005425c933f06363cca00ac0090925002e13f801506ca002c3234015802a00b42774015802a439430a85db28be175c148802d050a3e9c76f80d7015500b603c800a802b439430a85db28be175c14882990bf6005401680010d9208bc1d78aa10142154c2af8675204a191c049839b00aa029c05a86d7010500b62969246802b439430a85db28be175c14882531f520bbc4a5400ba1ca186c00a4005800a186c84d805e800b001400587f10dba2fc400480648017002c00c800101760064884800b000a00b4032c0211db500b6365869f21ca32ac3508019005a478a00ac015016d002e00580b500bf008400287f100323f843eb400b801619fc004839a801700143f886dd0d3a23847f08019016e0bd4063829f01863b12002c0050016005403c80b68017007c00280190d9e000436987f1010e02dc17a8137011a071c00587850f560eec55d808103ea08cc0a58163008210ca005c019016e02340e381b7071204dca2f928b0da6130c1f880212652108c11990930386019406040058032000406b802119e217f430d90e50d9e000436984c30fe2031405e871500160014095875f00be1eac26980be80bf082c0dd8cf2801733c42fe86d3017a0a5404380210c364394a2f801906f6032c885800b1d8a017c849830500ea078a05ec6d30c36439405e80c5880a2aea05ec02100021b4c261906706624efc06040bb860202da05ac0bb00423b7c05a8176817702d403c8fa6816b006405a802100e6009400c80c4816b02d405d816900e201cc26183a70cd238b402780bd166502d602480b4817b008454e8b270d1a2c8205dcff9045a01c401084b9041d02d603884c3074e19a48db926709fa001c13d80b5004238b40278b210e022c9a05ac0cb056102c62e685dd0cb61982047c0212701020e76f8229012101e604580210032218c2398d1c80ef3e9c05c404d89863e9c0268a62804701cc4ff8077004601e426187cf00e6154c39e9273038638d432d8083033e180416180528107006404140798f9e01dc0118073291a154c39e909b00f101de3929092804701cc011855280c302649b04051869201f41dd40238e820b22003cbb9000e16c401080990549001e5dc807314f6001c5ed8be30e5e008c5994027959a02f2003c021000e01845eb805104f616440478bb9004e0e9c5f1807721222e645cb8ba8811f16443a08b9917c62ee403bc3ad004d0146000800780a22af45f280070b1e15245eb400797ca001c13d87e100a22af40398a7b04e200847d385bf11c6224c8a58bb880c301442a48abc800f001c1d380271771001e0288abd02da01cc53d8193004241e40358be31f4e00e40588b330056001c5cc405197722ccc01083b504460a92013c02120b9001e010800707e210245dc8be510b22f1a003c22f0af62ccc01080f903ee277c138802717ae169c2d18be51f4e2f1c3438bdf0fc216f43a988d711ba232c3458051157a01dc7df810f017602d411c80dd22f2157424580071bbd01462d38687178e03e47d3802108260ef40358be30a5200e403084ef075232c2013c08f044e2ccc28780db04ea233443e867517c607a40288ba917be231c5ed80270ee5036e117857b1666008455e8bb9076a417206ac5d50ff5027e1b18262812b0084a19408b80420ef41d380730342022c04a809f111229f452a8a6e813f29cc5c7802b1775025601080730342022c31d864902b5022e02984df03c1018e00c80d7000600843138019008a035404f8017066e1c6c06d80e104ea050403185d70e320b3a031c0450032005c19b80d5013e025413a871b028240f4845913125323ca494a800300424e9c092834b1d8a31b40008047044a4414045850d0a5e018c214825881c72de45c583f516f5038681e908b0db5036e845903d043503462fe80030735021e32380210986218c1d380871a39032e86581c2810f008400c87a700f6014a034c7ab022e134c5e540058f7e001202cc09114a500f6010877c80270a1c0b0400990c600847628749004a218c00485f90eb1002602c800124be009403984d1036e218c01e82f503821aac004837b067a4ba400981c32196443459d82bd010e0342009c0211dbe3f0c9fc8013231a443202cc025036e218c01e84690d5600240e08073002e160c12b837e807b009443186ab001200840e0807305ea1a1c00091a7007a499c886837f080a4ba48658068807b000401280730d56008415e80cb1669002600480db0d0d002600c80250396005401e8009083e1344043804f05da2ca201ec0090bfe0094049803d029e1b340e581c30062012c1fd403d840608b4049802503960024035804f029e008420f8087038645448c98a61167a05fc5a94009804a01cc01e80090daa13ba004c5ff004a016c01e80e3039603840048659034e484a004c2870bfe0f54004948711a20a240e1403d8042016c2ff8025039603840db81c100e608d4071821100b215248808edf229a008402d91af007a0fb41ac82b681c30a1c2eb80e10565038e010805b20ea08d43ce879b056d03862ee86fb144d036e11680210f3a1e6c04684d10382)))) (q (q (ReplayFast.packedGroup 5 0x644000930280070064010800304463b7a000c00100ba135435884df0135000624d8019000229f4358809d0986068400683b703c1003601082a48003130c006874909360004003806b221e2fcc24a80150a960084011817f26c21fbc1f8912703de14d434c80e2804709c45dd87e700464d3a006c49b04e20004035802102b60a9400687e7269e125400a8023a24e23745d8868b0d32043c06f8b7a801b056c1528b8f0056008a000c49b0002016c0b68275003a46d4056803d07e20dfc4b9822f044e1dac0069287143200ea01ec27502da00748da803d00320174004914d231a040201ec01905ea02b413a816d003a46d4261803d0202517c17990cb008900f601e80211d8a38241698ee4808f02b424d80070012480402784c3221e1d240294045a7f2070c02e40298362023a011d129164d0056201839e80131b6c003c019002e001c00484c327f202c40118a250029008e00484c3000e4fe43508019014e105c00b80b1016a19fc3f8875f00460a34095804b033d008e00391af0032005c05886a10cfe1d7c31e818c802b001c047400980120084003823d1dbd001e05a800700122fac05a8015168602da00ac6a1002a006405a8669083205ac07891930cba150c29d844310160e8401186d5098e04ac24f80e507c218042ff8a190f6e008457d8573166a017c09180132649008e05a81c4802b006400b80b50cfe00543508009016e019c66b81c8802b02d4003d461001202da001c007049e008400180290045000e0018015045a027a014c0730609008e00c86470986047a00ac007028602d403e8219004603ea001c0730006001c05a87ab045a4d741314003802a001c11680730032191c2a98555000601f43ab807f060a0ce2001c00700a200543d580730aaa154c01481c3000608b401084c300e646ec9d888b1066203b2001c0eb000e000c08e903b059a46dc02290cb0b9e0bc42478bf3054100561bf80070286000c039855526ba05ec0e18015023a080406c883f0fa900560108073060a130c00a814c80531eac2958046800f0084001827b000e2cdc5de80731582130c1da89250b2a2f2a003c021000609ec261914111c6224c8a58b27175e09ec261914111ba23fc00c80070cda1b0a001c029074e000c03a402980e601bc00080030c5e2654074804900aa00a40108c391e0d00a60378073000218bc0748055000626540248029021a0eac2c98f848053033406780010c5e08b42f381ed0f3e00a202ac0190002000c09a4049819a033c08a8019000e01cc00081650bce043402480550cda0eaa024c0010c5e0084773402980420292001c003004200a426180190092) (ReplayFast.packedGroup 4 0x4f4035802104f600f42ca80268033218c000801d007e0064048801f061e2ebc03083f103f24efa00fc00104f6218c00e803f006e2ebc048842700c1000e59a80030072011a00ec08900b6007402780210022000c6ba401d8016517c044802f0042009402b81fb0096040c02286a10062014c23e8011000e07040e38159012e01b403a856d0059004600e8010800300940458000802301e40084013860a00343a440118086007c02a9089002200a401540118086007c02a88850a920084351930d1fba03c4024801128661bdc009802a8093017c02440438042189a00fc555003e06cc8448029016e019400f80b716860252014c00d04ea06d405b401f8d464c3400f804312f24334051807700c60dfc16f802901aa0bca03bc6a3261a2f3200ac8bd002a48e42c1407599a20944a50812880e700640684067800e42ea02fc16d00bd01968db910a802f005c03240038006048a02fc017106d003e001800e80ab000c62a4053802e12fa028c0030f01013600184728097005c2f240498006034a023c00314bd01060018a72807b000c53e403b80062a3a015c00301ad005e00180168053007c1214019800600640464023800601da00cd3290396011c99480ad009e4ca400c80ad0006278c8c984ed005100660208003009a02e200ac3bd001b)) (q (ReplayFast.packedGroup 3 0x11400184bd001a130c0058005112e15242538059178216bc0384011800e0244762400780060044003802106610026001800901e60112004c001016d000e000801d016e011400184ad0031000e001801d00421d24762400380120014022800b003a00040088007004201cc762801700360a9c1cd882f0b9a11f40018013002a160c1ab8068802f186c15890cb0b6a02bc00b80028013000404a8045095a002200ec045003a026402e84ad00420004a19401d810e006604c805c80070c1402680b28003218c03780190002000c03584d500422eec02080510071000e000801900d6135400e83b70042000a00ec4d50fde) (q (ReplayFast.packedGroup 1 0xc0008007016e01140078091000a00d4a194005800e00cc0028001016e2d0c0088baf0012130c03380c900f60edc01d40058002001c05b91010012) (ReplayFast.packedGroup 0 0x8401180790002001c0488d1d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33726 : (runProg 6 (evenMask 217) (s33726,get4 s33726 0) p33726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h48 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z690,Z4440,Z690,Z690⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5679 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2574 113),Z7200,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z172,Z3601,Z172,Z172⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4838 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1926,(R (R Z6312 u34 34) u98 98),Z1926,Z1926⟩,⟨(R Z2800 u102 102),Z7379,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z369,Z3830,Z369,Z369⟩,⟨Z1148,(R (R (R Z5086 u22 22) u86 86) u124 124),Z1148,Z1148⟩,⟨Z2116,Z6761,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R Z7553 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4144,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R (R Z5320 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u48 Z2351 48),(R Z6958 u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3201,(R (R Z7758 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z715,(R Z4590 u102 102),Z715,Z715⟩,⟨Z1628,(R Z5797 u102 102),Z1628,Z1628⟩,⟨(R u113 Z2634 113),Z7235,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z926,(R (R Z4926 u84 84) u96 96),Z926,Z926⟩,⟨Z1983,Z6488,Z1983,Z1983⟩,⟨(R u127 Z2840 127),Z7436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3874,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1190,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1190,Z1190⟩,⟨(R u108 Z2166 108),(R Z6802 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3008,(R (R Z7595 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z565,(R (R Z4210 u84 84) u96 96),Z565,Z565⟩,⟨Z1390,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1390,Z1390⟩,⟨Z2380,Z7035,Z2380,Z2380⟩,Z3223⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z742 79),Z4656,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R Z5974 u88 88),Z1791,Z1791⟩,⟨(R (R Z2695 u84 84) u124 124),Z7265,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R Z268 u22 22),Z3707,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z976,(R (R Z4951 u22 22) u86 86),Z976,Z976⟩,⟨Z2029,(R (R Z6560 u34 34) u98 98),Z2029,Z2029⟩,⟨Z2880,(R Z7499 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1265 90),(R (R Z5236 u84 84) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2223 108),(R (R Z6840 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3063 127),(R (R Z7688 u34 34) u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4268 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1447,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z7103,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z759 15),(R (R Z4775 u84 84) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R (R Z6132 u34 34) u98 98),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨(R u48 Z2050 48),(R (R Z6721 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2911 u88 88),(R (R (R Z7525 u34 34) u88 88) u98 98),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z486,Z4076,Z486,Z486⟩,⟨(R u90 Z1325 90),(R (R Z5277 u84 84) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2326,(R Z6887 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R (R Z7739 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,(R (R Z4302 u22 22) u86 86),Z643,Z643⟩,⟨Z1491,(R (R Z5411 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3335,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z695,(R Z4464 u124 124),Z695,Z695⟩,⟨(R u90 Z1545 90),(R (R Z5718 u96 96) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2595 49),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3614,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4868 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,(R Z6358 u88 88),Z1933,Z1933⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7398 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z375,Z3845,Z375,Z375⟩,⟨Z1167,Z5099,Z1167,Z1167⟩,⟨Z2133,Z6767,Z2133,Z2133⟩,⟨Z2965,(R Z7563 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1364,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1364,Z1364⟩,⟨Z2357,Z6975,Z2357,Z2357⟩,⟨Z3209,(R (R Z7766 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z719,(R Z4604 u102 102),Z719,Z719⟩,⟨Z1659,(R Z5810 u102 102),Z1659,Z1659⟩,⟨Z2647,Z7241,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3670,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z961,(R Z4936 u84 84),Z961,Z961⟩,⟨(R Z2001 u47 47),Z6528,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2849 127),(R (R Z7449 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3882,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1200,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1200,Z1200⟩,⟨(R u108 Z2174 108),(R (R Z6808 u34 34) u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3012 u124 124),Z7641,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4228 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1399,(R (R Z5360 u22 22) u86 86),Z1399,Z1399⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7068 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3227⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3498,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z746 79),Z4692,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z6032,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z7290,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3719,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z980,(R Z4991 u96 96),Z980,Z980⟩,⟨Z2033,(R (R Z6568 u34 34) u98 98),Z2033,Z2033⟩,⟨Z2885,(R Z7509 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,(R (R Z5245 u84 84) u124 124),Z1274,Z1274⟩,⟨(R u108 Z2272 108),(R (R Z6845 u34 34) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3094 u44 44),(R (R Z7693 u34 34) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1455,(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124),Z1455,Z1455⟩,⟨(R u49 Z2524 49),Z7119,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨Z139,Z3553,Z139,Z139⟩,⟨(R u15 Z763 15),(R (R Z4782 u84 84) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1879,Z6148,Z1879,Z1879⟩,⟨Z2753,Z7341,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z334 79),Z3771,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1063,(R (R Z5071 u84 84) u124 124),Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6734 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4088 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1329 90),(R (R (R Z5283 u84 84) u102 102) u124 124),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2331,(R (R Z6907 u34 34) u98 98),Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R (R Z7744 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R (R Z5455 u96 96) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z7167,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z705,(R Z4508 u124 124),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5724 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2608 49),(R Z7211 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z194,Z3618,Z194,Z194⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4875 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1940,(R Z6390 u88 88),Z1940,Z1940⟩,⟨(R u63 Z2811 63),(R Z7404 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z379,Z3858,Z379,Z379⟩,⟨(R Z1176 u88 88),(R (R Z5146 u96 96) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,(R Z6779 u88 88),Z2142,Z2142⟩,⟨(R Z2987 u26 26),(R (R Z7568 u34 34) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),Z4188,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1371,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1371,Z1371⟩,⟨(R u48 Z2361 48),(R (R Z6993 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3214,Z7799,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z723,(R Z4618 u102 102),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2661 36),(R (R Z7249 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z247,Z3682,Z247,Z247⟩,⟨(R Z966 u84 84),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2007,(R (R Z6538 u34 34) u98 98),Z2007,Z2007⟩,⟨Z2859,Z7461,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3902,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1206 u22 22),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2189,Z6822,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R Z7646 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z593,(R Z4250 u84 84),Z593,Z593⟩,⟨Z1403,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7084 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1824 36),Z6076,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),(R Z7307 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3739,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z984,(R Z5011 u96 96),Z984,Z984⟩,⟨(R u48 Z2038 48),Z6696,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2896,(R Z7516 u88 88),Z2896,Z2896⟩⟩,⟨⟨Z470,(R Z4044 u124 124),Z470,Z470⟩,⟨(R u90 Z1317 90),(R Z5257 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6859,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨Z3124,Z7709,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4284 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z7125,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3560,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4787 u22 22) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1897,Z6186,Z1897,Z1897⟩,⟨Z2774,Z7346,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1072 u86 86),(R (R Z5076 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨(R u49 Z2930 49),(R Z7542 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4104,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1333 90),(R (R Z5296 u84 84) u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2342,(R Z6947 u88 88),Z2342,Z2342⟩,⟨Z3186,(R (R Z7748 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5479 u102 102) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z7176,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z710,(R Z4542 u96 96),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5752 u96 96) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z7225,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3649,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z910 90),(R Z4912 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1948,(R (R Z6412 u34 34) u98 98),Z1948,Z1948⟩,⟨(R u63 Z2824 63),Z7412,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨Z1181,(R Z5162 u102 102),Z1181,Z1181⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z6794 u88 88),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z2991 u26 26),(R (R Z7590 u34 34) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R (R Z5349 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2365,(R (R Z6998 u34 34) u98 98),Z2365,Z2365⟩,⟨Z3219,Z7816,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),Z5867,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),(R (R Z7254 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z258,Z3697,Z258,Z258⟩,⟨Z972,(R (R Z4946 u22 22) u86 86),Z972,Z972⟩,⟨Z2024,(R (R Z6554 u34 34) u98 98),Z2024,Z2024⟩,⟨Z2871,(R (R (R Z7491 u34 34) u88 88) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5210 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6835,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3056 127),(R (R Z7651 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4256 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1413,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1413,Z1413⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z7091 u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z754 79),(R Z4740 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z6116 u88 88),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u113 Z2731 113),(R Z7313 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3759,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z988,(R Z5040 u124 124),Z988,Z988⟩,⟨(R u48 Z2044 48),Z6713,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2907 u88 88),(R Z7521 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4060 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1321 90),(R (R Z5262 u84 84) u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2300,Z6868,Z2300,Z2300⟩,⟨Z3149,(R (R Z7733 u34 34) u98 98),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4292 u22 22) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1481,(R (R Z5402 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3579,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u79 Z789 79),(R (R Z4793 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1919 u102 102),(R (R Z6256 u34 34) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2778 u22 22),(R (R Z7360 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1130,(R (R Z5081 u22 22) u86 86),Z1130,Z1130⟩,⟨Z2110,Z6753,Z2110,Z2110⟩,⟨(R u113 Z2946 113),(R Z7548 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4120,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1337 90),(R (R Z5315 u22 22) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2347,(R Z6952 u88 88),Z2347,Z2347⟩,⟨Z3196,(R (R Z7753 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z677,Z4424,Z677,Z677⟩,⟨Z1516,(R Z5617 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z7185,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z691,Z4448,Z691,Z691⟩,⟨(R u90 Z1532 90),(R Z5705 u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2576 113),(R Z7202 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z178,Z3602,Z178,Z178⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4850 u96 96) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1927,(R Z6350 u88 88),Z1927,Z1927⟩,⟨(R Z2801 u86 86),Z7380,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z370,Z3831,Z370,Z370⟩,⟨Z1150,(R (R Z5087 u22 22) u86 86),Z1150,Z1150⟩,⟨Z2121,Z6762,Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z7555 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4146 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1343,(R (R Z5321 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u48 Z2352 48),(R (R Z6961 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3202,(R (R Z7763 u34 34) u98 98),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z716,(R Z4592 u102 102),Z716,Z716⟩,⟨Z1629,(R (R Z5800 u102 102) u124 124),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z7236,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3658,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z939,(R (R Z4928 u84 84) u102 102),Z939,Z939⟩,⟨Z1989,(R (R Z6494 u34 34) u98 98),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R (R Z7444 u34 34) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3875,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1191,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1191,Z1191⟩,⟨Z2168,(R Z6803 u88 88),Z2168,Z2168⟩,⟨(R u90 Z3009 90),(R (R Z7596 u34 34) u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z567,(R (R Z4212 u84 84) u96 96),Z567,Z567⟩,⟨Z1392,(R (R Z5355 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2381,(R Z7039 u88 88),Z2381,Z2381⟩,Z3224⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z743 79),Z4664,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z5982,Z1808,Z1808⟩,⟨(R (R Z2696 u84 84) u100 100),Z7274,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z269,Z3710,Z269,Z269⟩,⟨Z977,(R Z4980 u96 96),Z977,Z977⟩,⟨Z2030,(R (R Z6562 u34 34) u98 98),Z2030,Z2030⟩,⟨Z2882,(R Z7501 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1267 90),(R (R Z5238 u84 84) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2224 108),(R (R Z6841 u34 34) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3068 u124 124),(R (R Z7689 u34 34) u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1452,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z760 15),(R Z4776 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,Z6136,Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R (R Z7333 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1045 u22 22),(R (R Z5062 u84 84) u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2066,Z6727,Z2066,Z2066⟩,⟨Z2912,(R (R (R Z7527 u34 34) u88 88) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z488 90),(R Z4078 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1326 90),(R (R Z5278 u84 84) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2327,(R (R Z6891 u34 34) u98 98),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z7740 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4303 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z7155,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3341,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z697,Z4466,Z697,Z697⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5720 u96 96) u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2596 49),(R Z7207 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3615,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R (R (R Z6362 u34 34) u88 88) u98 98),Z1934,Z1934⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7399 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z376,Z3847,Z376,Z376⟩,⟨Z1168,(R Z5136 u124 124),Z1168,Z1168⟩,⟨Z2134,Z6772,Z2134,Z2134⟩,⟨Z2966,(R Z7564 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z536,Z4172,Z536,Z536⟩,⟨Z1366,(R (R Z5326 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2358,(R (R Z6982 u34 34) u98 98),Z2358,Z2358⟩,⟨Z3211,(R (R Z7767 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z720,(R Z4612 u102 102),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5814 u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z7245,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z963,(R (R Z4937 u22 22) u86 86),Z963,Z963⟩,⟨(R Z2002 u47 47),Z6532,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2850 127),(R (R Z7450 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1201,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1201,Z1201⟩,⟨(R u108 Z2175 108),Z6811,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3018,(R (R Z7643 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z589 u44 44),(R Z4236 u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1400,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1400,Z1400⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7072 u34 34) u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3228⟩⟩,⟨⟨⟨Z88,Z3500,Z88,Z88⟩,⟨(R u79 Z747 79),Z4700,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R (R Z6061 u34 34) u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z7291,Z2700,Z2700⟩⟩,⟨⟨(R Z273 u22 22),Z3733,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z981,(R (R Z5003 u96 96) u102 102),Z981,Z981⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6600,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z2886,(R Z7510 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,⟨Z1287,(R Z5246 u84 84),Z1287,Z1287⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R Z6846 u34 34) u98 98),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,⟨(R Z3095 u44 44),(R (R Z7694 u34 34) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1464,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z7120,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z141,Z3555,Z141,Z141⟩,⟨(R u15 Z764 15),(R Z4783 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1880,Z6156,Z1880,Z1880⟩,⟨Z2756,(R (R Z7343 u34 34) u98 98),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z335 79),Z3773,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1064,(R Z5072 u84 84),Z1064,Z1064⟩,⟨(R (R Z2080 u102 102) u112 112),Z6737,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R Z7537 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,⟨(R u90 Z1330 90),(R (R Z5284 u84 84) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2338,(R Z6918 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R (R Z7745 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4310 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z5473 u102 102),Z1496,Z1496⟩,⟨Z2541,Z7168,Z2541,Z2541⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z706,Z4512,Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5736 u96 96) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7212 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3619,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z887 u22 22),(R (R Z4905 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1944,(R Z6398 u88 88),Z1944,Z1944⟩,⟨(R u63 Z2814 63),(R Z7405 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨(R Z1177 u88 88),(R Z5157 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,Z6780,Z2143,Z2143⟩,⟨(R Z2988 u26 26),(R (R Z7578 u34 34) u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1375,(R (R Z5344 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u48 Z2362 48),(R (R Z6994 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3215,Z7800,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z727 15),(R Z4620 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5845 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2663 36),(R (R Z7250 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z249,Z3683,Z249,Z249⟩,⟨(R Z967 u84 84),(R (R (R Z4943 u22 22) u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2009,(R (R Z6540 u34 34) u98 98),Z2009,Z2009⟩,⟨Z2863,Z7470,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3911 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1235,Z1235⟩,⟨Z2203,Z6826,Z2203,Z2203⟩,⟨(R u63 Z3031 63),(R (R Z7648 u34 34) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4252 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1404,(R (R (R Z5366 u22 22) u86 86) u96 96),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z751 79),(R Z4724 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1825 36),Z6108,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2717 49),(R Z7308 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3741,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z985,(R Z5024 u102 102),Z985,Z985⟩,⟨(R u48 Z2039 48),Z6700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2897,(R Z7518 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,⟨(R u90 Z1318 90),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z6862,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,⟨(R u63 Z3127 63),Z7727,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4286 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1473,(R (R Z5396 u22 22) u86 86),Z1473,Z1473⟩,⟨(R u113 Z2529 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3561,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1911,(R (R Z6194 u34 34) u98 98),Z1911,Z1911⟩,⟨(R Z2775 u22 22),(R (R Z7355 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1074 u86 86),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6748,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z7543 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,⟨(R u90 Z1334 90),(R Z5297 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2343,(R Z6948 u88 88),Z2343,Z2343⟩,⟨Z3192,(R (R Z7750 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z660 79),(R Z4336 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5599 u96 96) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z7177,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z711,(R (R Z4546 u96 96) u124 124),Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z7227,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3651,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4920,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1950 u34 34),(R (R Z6454 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u63 Z2826 63),(R (R Z7413 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨Z1187,Z5173,Z1187,Z1187⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6795 u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z2997,(R (R Z7591 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),(R Z4194 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1387,Z1387⟩,⟨Z2366,(R (R Z6999 u34 34) u98 98),Z2366,Z2366⟩,⟨Z3220,Z7820,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1771 36),(R Z5868 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2667 36),(R (R Z7255 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z260,Z3703,Z260,Z260⟩,⟨Z973,(R (R Z4947 u22 22) u86 86),Z973,Z973⟩,⟨Z2025,(R (R Z6556 u34 34) u98 98),Z2025,Z2025⟩,⟨Z2872,(R Z7494 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),Z3978,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R (R Z5211 u84 84) u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),Z6836,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),Z7670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z602,(R (R Z4262 u22 22) u86 86),Z602,Z602⟩,⟨Z1414,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1414,Z1414⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z7092 u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z755 79),(R (R Z4752 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z6120,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,⟨(R u113 Z2732 113),(R Z7317 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3760,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z989,(R Z5054 u124 124),Z989,Z989⟩,⟨(R u48 Z2045 48),(R Z6717 u88 88),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2908 u88 88),(R (R (R Z7522 u34 34) u88 88) u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z4064,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5265 u84 84) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2312,Z6878,Z2312,Z2312⟩,⟨(R u127 Z3151 127),(R (R Z7734 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4294 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1482,(R (R Z5405 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3589,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z4796 u22 22) u86 86),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1920 u102 102),Z6292,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2779 u22 22),(R (R Z7361 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,⟨Z1135,(R (R Z5082 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2112,(R (R Z6754 u34 34) u98 98),Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R Z7549 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4126 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1338 90),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2348,(R Z6955 u88 88),Z2348,Z2348⟩,⟨Z3197,(R (R Z7755 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z683,(R Z4426 u96 96),Z683,Z683⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5618 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),Z7186,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z693,Z4452,Z693,Z693⟩,⟨(R u90 Z1533 90),(R Z5707 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2593 u98 98),(R Z7203 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z188 u84 84),Z3603,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4854 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1928,(R Z6354 u88 88),Z1928,Z1928⟩,⟨(R (R Z2802 u86 86) u102 102),Z7381,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z372,Z3832,Z372,Z372⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨Z2130,Z6763,Z2130,Z2130⟩,⟨(R u113 Z2958 113),(R Z7561 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4156 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,(R (R Z5322 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2353,(R (R Z6972 u34 34) u98 98),Z2353,Z2353⟩,⟨Z3203,(R (R Z7764 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z717,(R Z4596 u102 102),Z717,Z717⟩,⟨Z1630,(R Z5801 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2636 113),Z7237,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z940,(R Z4930 u84 84),Z940,Z940⟩,⟨Z1990,(R (R Z6496 u34 34) u98 98),Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R (R Z7445 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1192,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1192,Z1192⟩,⟨Z2169,(R Z6804 u88 88),Z2169,Z2169⟩,⟨(R u90 Z3010 90),Z7627,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z576,(R (R Z4220 u84 84) u102 102),Z576,Z576⟩,⟨Z1393,(R (R Z5356 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2384,(R Z7054 u88 88),Z2384,Z2384⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,(R (R Z5990 u34 34) u98 98),Z1809,Z1809⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z7275,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z270 u22 22),Z3716,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z978,(R Z4989 u124 124),Z978,Z978⟩,⟨(R u36 Z2031 36),(R (R Z6564 u34 34) u98 98),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2883,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z449 65),(R Z4014 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1268 90),(R Z5240 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2225 108),(R (R Z6842 u34 34) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3086,(R (R Z7690 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z608,(R (R (R Z4270 u22 22) u86 86) u96 96),Z608,Z608⟩,⟨Z1453,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1453,Z1453⟩,⟨(R u49 Z2511 49),Z7115,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z761 15),(R Z4777 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1874,Z6140,Z1874,Z1874⟩,⟨(R u113 Z2744 113),Z7336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1046 u22 22),(R (R Z5064 u84 84) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6728,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2914 49),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z489,(R Z4080 u96 96),Z489,Z489⟩,⟨(R u90 Z1327 90),(R (R Z5280 u84 84) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2329,Z6898,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R (R Z7741 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4304 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5416 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z7156,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z702,Z4468,Z702,Z702⟩,⟨Z1553,(R (R Z5722 u96 96) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z7208 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3616,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z864,(R Z4873 u102 102),Z864,Z864⟩,⟨Z1938,(R (R (R Z6364 u34 34) u88 88) u98 98),Z1938,Z1938⟩,⟨Z2806,(R Z7400 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z377,Z3848,Z377,Z377⟩,⟨Z1171,(R (R Z5139 u96 96) u102 102),Z1171,Z1171⟩,⟨Z2135,Z6776,Z2135,Z2135⟩,⟨Z2976,(R Z7565 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z539 79),(R Z4184 u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,(R (R Z5340 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u48 Z2359 48),Z6989,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3212,(R (R Z7768 u34 34) u98 98),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z721,(R (R Z4616 u102 102) u124 124),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5815 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z7246,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z238 65),Z3675,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z964 u84 84),(R (R Z4939 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2004,(R (R Z6534 u34 34) u98 98),Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R (R Z7451 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1202,(R (R (R Z5201 u22 22) u84 84) u86 86),Z1202,Z1202⟩,⟨(R u108 Z2178 108),Z6814,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3019 63),(R (R Z7644 u34 34) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4242 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1401,(R (R Z5362 u22 22) u86 86),Z1401,Z1401⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7082 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z748 79),(R Z4704 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R (R Z6062 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2701 49),(R Z7293 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨Z982,(R Z5009 u96 96),Z982,Z982⟩,⟨(R u36 Z2036 36),Z6608,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2888,(R (R (R Z7512 u34 34) u88 88) u98 98),Z2888,Z2888⟩⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,⟨(R u90 Z1315 90),(R (R Z5247 u84 84) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z6847 u34 34) u98 98),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R Z3096 u44 44),(R (R Z7695 u34 34) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z612,(R (R (R Z4280 u22 22) u86 86) u102 102),Z612,Z612⟩,⟨Z1465,(R (R Z5390 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z7122,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨Z146,Z3557,Z146,Z146⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z4784 u22 22) u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1891,Z6164,Z1891,Z1891⟩,⟨Z2767,Z7344,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z340 79),Z3774,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1070 u86 86),(R (R Z5073 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6738 u34 34) u98 98),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2926 49),(R Z7539 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z497 90),Z4098,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1331 90),(R Z5285 u84 84),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2339,(R (R Z6922 u34 34) u98 98),Z2339,Z2339⟩,⟨Z3175,(R (R Z7746 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4311 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R Z5474 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z7170,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z707,(R (R Z4518 u96 96) u102 102),Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5750 u96 96) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7214 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z888 u26 26),Z4909,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1945 u34 34),(R Z6400 u88 88),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u63 Z2815 63),(R Z7407 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3861,Z383,Z383⟩,⟨(R Z1179 u88 88),(R Z5158 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R (R Z6783 u34 34) u98 98),Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R (R Z7588 u34 34) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R (R Z5345 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2363 48),(R (R Z6995 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3217,Z7802,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),(R (R Z7251 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z251,Z3684,Z251,Z251⟩,⟨Z969,(R (R Z4944 u22 22) u86 86),Z969,Z969⟩,⟨Z2015,(R (R Z6544 u34 34) u98 98),Z2015,Z2015⟩,⟨Z2866,(R Z7489 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z423 1),Z3922,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1247,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1247,Z1247⟩,⟨Z2204,Z6827,Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R (R Z7649 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z599,(R (R Z4254 u22 22) u86 86),Z599,Z599⟩,⟨Z1411,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7086 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3514,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z752 79),(R Z4732 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1828 36),Z6112,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2719 49),(R Z7309 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3756,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z986,(R (R Z5027 u102 102) u124 124),Z986,Z986⟩,⟨(R u48 (R u36 Z2041 36) 48),Z6706,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,⟨Z2899,(R Z7519 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z477,(R Z4054 u84 84),Z477,Z477⟩,⟨(R u90 Z1319 90),(R (R Z5260 u84 84) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z6866,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,⟨(R u63 Z3128 63),Z7730,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4288 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5397 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3572,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u79 Z785 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,(R (R Z6196 u34 34) u98 98),Z1912,Z1912⟩,⟨(R Z2776 u22 22),(R (R Z7356 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3814,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1075,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1075,Z1075⟩,⟨Z2107,(R Z6750 u88 88),Z2107,Z2107⟩,⟨(R u113 Z2940 113),(R Z7544 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4114 u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1335 90),(R (R Z5310 u84 84) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2344,(R (R (R Z6949 u34 34) u88 88) u98 98),Z2344,Z2344⟩,⟨Z3194,(R (R Z7751 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z669,Z4348,Z669,Z669⟩,⟨Z1504,(R (R Z5606 u96 96) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2548 49),(R (R Z7178 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z712,(R (R Z4548 u96 96) u124 124),Z712,Z712⟩,⟨Z1617,(R Z5793 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2632 113),(R (R Z7228 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3652,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z917,(R (R (R Z4921 u22 22) u84 84) u86 86),Z917,Z917⟩,⟨Z1977,(R (R Z6456 u34 34) u98 98),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z7427,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z394,Z3868,Z394,Z394⟩,⟨Z1188,Z5186,Z1188,Z1188⟩,⟨(R u108 Z2163 108),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z2998 90),(R (R Z7593 u34 34) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4202 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R (R Z5351 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2367,(R (R Z7000 u34 34) u98 98),Z2367,Z2367⟩,⟨Z3221,Z7851,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z736 15),Z4640,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u36 Z1772 36),(R Z5872 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2669,(R (R Z7256 u34 34) u98 98),Z2669,Z2669⟩⟩,⟨⟨Z262,Z3704,Z262,Z262⟩,⟨Z974,(R (R Z4949 u22 22) u86 86),Z974,Z974⟩,⟨Z2027,(R (R Z6557 u34 34) u98 98),Z2027,Z2027⟩,⟨Z2875,(R Z7495 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3986 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1262 90),(R (R Z5213 u84 84) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2218 108),Z6837,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3061 127),Z7675,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4264 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u90 Z1423 90),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7093 u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z757 79),(R Z4757 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6125,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2733 113),(R Z7319 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z990,(R (R (R Z5057 u22 22) u84 84) u86 86),Z990,Z990⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6719,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R Z2909 u88 88),(R (R (R Z7523 u34 34) u88 88) u98 98),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),Z4070,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1323 90),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2318 u47 47),Z6882,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7735 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4296 u22 22) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1483,(R (R Z5407 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3596,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1922 u102 102),Z6302,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,Z7370,Z2781,Z2781⟩⟩,⟨⟨Z365,Z3828,Z365,Z365⟩,⟨Z1141,(R (R Z5083 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2113,Z6757,Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R Z7550 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z507,(R (R Z4128 u22 22) u86 86),Z507,Z507⟩,⟨(R u90 Z1339 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u48 Z2349 48),(R Z6956 u88 88),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3198,(R (R Z7756 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z688,(R Z4428 u96 96),Z688,Z688⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5623 u102 102) u124 124),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2571 113),Z7187,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z694,Z4460,Z694,Z694⟩,⟨Z1536,(R (R Z5717 u96 96) u102 102),Z1536,Z1536⟩,⟨Z2594,(R Z7204 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R Z189 u100 100),Z3613,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4856 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R Z6356 u88 88),Z1932,Z1932⟩,⟨(R (R Z2803 u86 86) u102 102),Z7396,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z374,Z3842,Z374,Z374⟩,⟨Z1155,(R Z5091 u96 96),Z1155,Z1155⟩,⟨Z2131,(R Z6765 u88 88),Z2131,Z2131⟩,⟨Z2961,(R Z7562 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4160,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1363,(R (R Z5324 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2356,Z6973,Z2356,Z2356⟩,⟨Z3208,(R (R Z7765 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z718,(R Z4600 u102 102),Z718,Z718⟩,⟨Z1631,(R Z5808 u102 102),Z1631,Z1631⟩,⟨Z2645,(R (R Z7238 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3668,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z960,(R (R Z4935 u84 84) u124 124),Z960,Z960⟩,⟨(R Z1999 u47 47),Z6520,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z2847 127),(R (R Z7447 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1199,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1199,Z1199⟩,⟨Z2172,(R Z6805 u88 88),Z2172,Z2172⟩,⟨(R u90 Z3011 90),Z7640,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z579,(R Z4226 u84 84),Z579,Z579⟩,⟨Z1394,(R (R Z5357 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2393,(R (R Z7058 u34 34) u98 98),Z2393,Z2393⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z745 79),(R Z4688 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R (R Z5992 u34 34) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z7276,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z271 u22 22),Z3718,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z979,Z4990,Z979,Z979⟩,⟨(R u48 Z2032 48),(R (R Z6566 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2884,(R Z7505 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),(R Z4016 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,(R Z5241 u84 84),Z1273,Z1273⟩,⟨Z2241,(R (R Z6844 u34 34) u98 98),Z2241,Z2241⟩,⟨(R Z3092 u44 44),(R (R Z7691 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1454,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1454,Z1454⟩,⟨(R u49 Z2515 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4781 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1875,Z6144,Z1875,Z1875⟩,⟨(R u113 Z2745 113),Z7340,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3769,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1048 u22 22),(R Z5070 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6730,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2917 49),(R (R (R Z7529 u34 34) u88 88) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4086 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1328 90),(R (R Z5282 u84 84) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2330,(R Z6903 u88 88),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z7742 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2539 113),Z7159,(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z704,Z4496,Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5723 u96 96) u102 102) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7209 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3617,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4874 u102 102) u124 124),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1939,(R Z6388 u88 88),Z1939,Z1939⟩,⟨(R u63 Z2808 63),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨Z1174,(R Z5145 u96 96),Z1174,Z1174⟩,⟨Z2136,Z6778,Z2136,Z2136⟩,⟨Z2977,(R Z7566 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z543 79),Z4186,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1370,Z1370⟩,⟨(R u48 Z2360 48),(R (R Z6992 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3213,Z7769,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z35,Z3446,Z35,Z35⟩,⟨Z722,(R Z4617 u102 102),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5816 u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2655 36),(R (R Z7248 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z965 u84 84),(R (R Z4940 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2006,(R (R Z6536 u34 34) u98 98),Z2006,Z2006⟩,⟨Z2855,(R (R Z7452 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1205 u22 22),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2187 u98 98),(R (R Z6819 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3024 63),(R (R Z7645 u34 34) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4248 u84 84) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1402,(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),Z1402,Z1402⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7083 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z749 79),Z4706,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R Z6064 u34 34) u98 98),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z7296,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z3738,Z284,Z284⟩,⟨Z983,(R (R Z5010 u96 96) u124 124),Z983,Z983⟩,⟨(R u36 Z2037 36),Z6648,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2891,(R Z7514 u88 88),Z2891,Z2891⟩⟩,⟨⟨Z466,Z4038,Z466,Z466⟩,⟨(R u90 Z1316 90),(R (R Z5249 u84 84) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6853,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨(R Z3097 u44 44),(R (R Z7696 u34 34) u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u86 86),Z618,Z618⟩,⟨Z1470,(R (R Z5394 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z7124,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3559,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u15 Z766 15),(R (R Z4786 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,Z6168,Z1894,Z1894⟩,⟨Z2770,Z7345,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1071 u86 86),(R (R Z5075 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6744,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2927 49),(R Z7540 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z498,Z4100,Z498,Z498⟩,⟨(R u90 Z1332 90),(R Z5295 u84 84),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2340,(R (R Z6936 u34 34) u98 98),Z2340,Z2340⟩,⟨Z3177,(R (R Z7747 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4312 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5478 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R Z7174 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z708,(R Z4530 u96 96),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3642,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4910 u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1946 u34 34),(R (R Z6410 u34 34) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u63 Z2821 63),(R Z7409 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨(R Z1180 u88 88),(R Z5160 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,(R Z6793 u88 88),Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R (R Z7589 u34 34) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R Z5347 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u48 Z2364 48),(R (R Z6997 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3218,Z7812,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5850 u124 124),Z1765,Z1765⟩,⟨Z2665,(R (R Z7253 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z256,Z3686,Z256,Z256⟩,⟨Z971,(R (R Z4945 u22 22) u86 86),Z971,Z971⟩,⟨Z2016,(R (R Z6548 u34 34) u98 98),Z2016,Z2016⟩,⟨Z2870,(R Z7490 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),(R Z3966 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1256 u26 26),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6829 u34 34) u98 98),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z7650 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4255 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1412,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1412,Z1412⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R Z7088 u88 88),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z753 79),(R (R Z4735 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1837 36),(R Z6114 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z7310 u34 34) u88 88) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3758,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z987,(R Z5028 u102 102),Z987,Z987⟩,⟨(R u36 Z2043 36),Z6712,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2902,(R Z7520 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4058 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1320 90),(R (R Z5261 u84 84) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,Z6867,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7732,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4290 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R (R Z5400 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R (R Z7130 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨Z158,Z3575,Z158,Z158⟩,⟨(R u79 Z786 79),(R (R Z4792 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),(R (R Z6254 u34 34) u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2777 u22 22),(R (R Z7359 u34 34) u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z349,Z3816,Z349,Z349⟩,⟨Z1129,(R (R Z5080 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2108,Z6752,Z2108,Z2108⟩,⟨(R u113 Z2943 113),(R Z7546 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4116 u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1336 90),(R (R Z5314 u22 22) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2345,(R Z6951 u88 88),Z2345,Z2345⟩,⟨Z3195,(R (R Z7752 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4352,Z671,Z671⟩,⟨Z1510,(R Z5607 u96 96),Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z7181,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z713,(R Z4550 u96 96),Z713,Z713⟩,⟨Z1627,(R Z5795 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2633 113),Z7231,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z922,(R Z4924 u84 84),Z922,Z922⟩,⟨Z1978,Z6480,Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R (R Z7434 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z397,Z3869,Z397,Z397⟩,⟨Z1189,(R Z5192 u124 124),Z1189,Z1189⟩,⟨(R u108 Z2165 108),(R Z6799 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3001 90),(R (R Z7594 u34 34) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z562,(R Z4204 u84 84),Z562,Z562⟩,⟨Z1389,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1389,Z1389⟩,⟨Z2368,Z7031,Z2368,Z2368⟩,⟨Z3222,Z7852,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4644 u124 124),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1783,Z5962,Z1783,Z1783⟩,⟨(R (R Z2694 u100 100) u124 124),Z7262,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z265,Z3706,Z265,Z265⟩,⟨Z975,(R (R (R Z4950 u22 22) u86 86) u124 124),Z975,Z975⟩,⟨Z2028,(R (R Z6558 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2878,(R Z7497 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3988 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1264 90),(R Z5219 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2219 108),(R (R Z6839 u34 34) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3062 127),Z7686,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z605,(R (R Z4266 u22 22) u86 86),Z605,Z605⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5382 u22 22) u86 86) u102 102),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R (R Z7097 u34 34) u98 98),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z758,(R (R (R Z4768 u22 22) u84 84) u86 86),Z758,Z758⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R Z6130 u34 34) u98 98),(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨(R u113 Z2738 113),Z7321,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z994,(R Z5058 u84 84),Z994,Z994⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6720,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R Z2910 u88 88),(R (R (R Z7524 u34 34) u88 88) u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z485 u26 26),Z4072,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1324 90),(R (R Z5267 u84 84) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2319 u47 47),Z6883,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7738 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4301 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5409 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z162,Z3598,Z162,Z162⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4798 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R Z6310 u34 34) u98 98),Z1923,Z1923⟩,⟨Z2790,Z7374,Z2790,Z2790⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨Z1142,(R (R Z5085 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2115,Z6760,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R Z7551 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨(R u90 Z1340 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u48 Z2350 48),(R Z6957 u88 88),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3200,(R (R Z7757 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z689,(R Z4436 u102 102),Z689,Z689⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5661 u96 96) u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2572 113),(R Z7188 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3324⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33726 ok33726)
