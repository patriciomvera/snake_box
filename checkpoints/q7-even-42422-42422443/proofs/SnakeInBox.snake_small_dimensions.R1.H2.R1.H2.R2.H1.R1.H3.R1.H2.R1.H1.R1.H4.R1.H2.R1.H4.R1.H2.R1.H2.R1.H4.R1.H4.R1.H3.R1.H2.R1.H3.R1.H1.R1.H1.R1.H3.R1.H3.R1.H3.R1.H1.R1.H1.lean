import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s24512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85766202294300) (lf 90117) (lf 90117)) (node (lf 64324987412501) (lf 1004421474092253204) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 107764085309452) (lf 5973401673) (lf 5973401673)) (node (lf 2056439) (lf 846777890384609336) (lf 2056439) (lf 2056439))) (node (node (lf 9887797112474035109892) (lf 113254932676648) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953443865) (lf 118760409915480) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214564942040) (lf 8117369114535909539860) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277113) (lf 1062968272469459032) (lf 3277113) (lf 3277113))) (node (node (lf 12550627475) (lf 7600959377255090946100) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1062924286097981448) (lf 1614019) (lf 1614019)) (node (lf 138554371817676) (lf 7305739405685070168100) (lf 138554371817676) (lf 138554371817676)) (lf 13086752792)) (node (node (lf 98967120789636) (lf 1008923978100293710) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388921869) (lf 9002857859474782650376) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443449529) (lf 972868784883367974) (lf 16443449529) (lf 16443449529)) (lf 85769423388696))) (node (node (node (lf 1335435) (lf 918820090991345692) (lf 1335435) (lf 1335435)) (node (lf 103915996995749) (lf 1004418176631062564) (lf 103915996995749) (lf 103915996995749)) (node (lf 138003542139091) (lf 111063828348940) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 945857082321141816) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 138553498501160) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 111057050402890) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 8117414150532183326740) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 8707836091368343273546) (lf 3227975) (lf 3227975))) (node (node (lf 121508719730843) (lf 7896134305132256542774) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023060679) (lf 6272631650169745866760) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657386792662171728) (lf 972885282658123812) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 10939269164)) (node (node (lf 10994736881380184383522) (lf 1004392885984198664) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 129757137707204) (lf 9002920909869565952008) (lf 129757137707204) (lf 129757137707204)) (node (lf 16846250203) (lf 9002839863767970807850) (lf 16846250203) (lf 16846250203)) (lf 112155286667288))) (node (node (node (lf 13221666949) (lf 1008923974744850460) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 1004418177570586674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398229021) (lf 1062968266563715084) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408153) (lf 990899682778251324) (lf 3408153) (lf 3408153))) (node (node (lf 98966046916740) (lf 102262098051116) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860061) (lf 134148203995216) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892551) (lf 990873288056635412) (lf 1892551) (lf 1892551)) (lf 3539291)) (node (node (lf 778263) (lf 109958679560256) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 8707610875103090622472) (lf 14564270279) (lf 14564270279)) (node (lf 16846315699) (lf 8117540260117842952228) (lf 16846315699) (lf 16846315699)) (lf 112163272884288)) (node (node (lf 59927477723149) (lf 122607894986764) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 846758097832804364) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067245757) (lf 8117540263416377835562) (lf 139105067245757) (lf 139105067245757)) (lf 1135009369000722456))) (node (node (node (lf 40134926082057) (lf 819754091852234792) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617327796375) (lf 1004411581171810364) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053652125) (lf 882796796362145812) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326247) (lf 9002983988851651575868) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 113257214492716) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916332548252) (lf 1062972122370768988) (lf 103916332548252) (lf 103916332548252)) (node (lf 15906726059) (lf 6789167521225479897124) (lf 15906726059) (lf 15906726059)) (lf 3539313)) (node (node (lf 319523) (lf 1008923977697640520) (lf 319523) (lf 319523)) (node (lf 129206509478091) (lf 6936804508817045258248) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023607) (lf 7969822193439333613606) (lf 2023607) (lf 2023607)) (lf 123158994116684)) (node (node (lf 133602945163411) (lf 1004393986301149204) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852498965) (lf 1098968476816801804) (lf 7852498965) (lf 7852498965)) (node (lf 9445872513899808129212) (lf 1062957276145221682) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 981902372551442456)))) (node (node (node (node (lf 155659) (lf 123155771654172) (lf 155659) (lf 155659)) (node (lf 31339638464533) (lf 1098959680724262932) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 909828284765110284) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023647) (lf 9002857885863061717048) (lf 2023647) (lf 2023647))) (node (node (lf 9887797121271134789636) (lf 927851479636181032) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12416630964) (lf 129755526299743) (lf 12416630964) (lf 12416630964)) (node (lf 1153045214564909216) (lf 7305739396888977145876) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506491) (lf 1099008064604766316) (lf 3506491) (lf 3506491))) (node (node (lf 14698373275) (lf 7896125296833490157620) (lf 14698373275) (lf 14698373275)) (node (lf 112713432342661) (lf 6567707497755597504520) (lf 112713432342661) (lf 112713432342661)) (node (lf 16913375436) (lf 8117396144929766834212) (lf 16913375436) (lf 16913375436)) (lf 15033720856)) (node (node (lf 10847144904496058220550) (lf 1135030265225117774) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132727140365) (lf 945863683014803464) (lf 51132727140365) (lf 51132727140365)) (node (lf 1777849) (lf 8117540261217354580006) (lf 1777849) (lf 1777849)) (lf 100059182333976))) (node (node (node (lf 7158066364012550996100) (lf 7600959364060951412764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 1098968476817285156) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 129755526299660) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227913) (lf 1098979471933440056) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 98960341893164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486385306) (lf 1004421477716131914) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1990851) (lf 909834886801080340) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 1062968266563715152) (lf 3195211) (lf 3195211))) (node (node (lf 121508719730837) (lf 1135030263614505014) (lf 121508719730837) (lf 121508719730837)) (node (lf 7896134315035445444742) (lf 7305649318299359805448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990771) (lf 891802891542118436) (lf 1990771) (lf 1990771)) (lf 113262784528428)) (node (node (lf 15772115115) (lf 891787499385962504) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998051014) (lf 1098953083654373384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2072701) (lf 8117414162626811232298) (lf 2072701) (lf 2072701)) (lf 98960341893144))) (node (node (node (lf 4764803079) (lf 1135030261869674524) (lf 4764803079) (lf 4764803079)) (node (lf 9002857885867424645268) (lf 1099000916571226162) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369885) (lf 6567779561946705330196) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 8707755018878469062716) (lf 3391773) (lf 3391773))) (node (node (lf 3691192343) (lf 117653516058668) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 990907373118521426) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 8707836061681529323540) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 1269911) (lf 123159127375936) (lf 1269911) (lf 1269911)) (node (lf 119310502109321) (lf 7305676339897124077576) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389566579) (lf 9003074047650059616292) (lf 8389566579) (lf 8389566579)) (lf 119859854393408)) (node (node (lf 1958055) (lf 6375997452) (lf 1958055) (lf 1958055)) (node (lf 1089988771729391762) (lf 1062930883167813644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141304224719085) (lf 6936804531906789441586) (lf 141304224719085) (lf 141304224719085)) (lf 15032909848))) (node (node (node (lf 79791760605869319544422404) (lf 927840484519739432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107986675685179542) (lf 1004423675799896124) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135028616763637916) (lf 9002758786880050085908) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195179) (lf 972888583340490826) (lf 3195179) (lf 3195179))) (node (node (lf 84628054144109948558278664) (lf 119854284357676) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138551150149788) (lf 1099008066416705644) (lf 138551150149788) (lf 138551150149788)) (node (lf 16846250155) (lf 765702101975515172) (lf 16846250155) (lf 16846250155)) (lf 3309941)) (node (node (lf 1368227) (lf 981894677446475848) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 7969822176946659196936) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577781943) (lf 846767994779959334) (lf 16577781943) (lf 16577781943)) (lf 123159664943190)) (node (node (lf 8929061900174174208146) (lf 1004406080929234964) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 891803990382395404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056879) (lf 909824986633027634) (lf 1056879) (lf 1056879)) (lf 123159932780568)))) (node (node (node (node (lf 1204357) (lf 810733699129049116) (lf 1204357) (lf 1204357)) (node (lf 64325524299813) (lf 1004403882979688484) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 1062950674377408524) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658067569) (lf 972885284000301112) (lf 8658067569) (lf 8658067569))) (node (node (lf 3422724115) (lf 1135019264605519912) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 108858027147334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 8117396136133673811988) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 1098987168514834502) (lf 3408193) (lf 3408193))) (node (node (lf 51131384569877) (lf 9298122882434240004148) (lf 51131384569877) (lf 51131384569877)) (node (lf 112163408068740) (lf 7305577260705321746440) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584211023) (lf 846766895268331556) (lf 7584211023) (lf 7584211023)) (lf 89620667170844)) (node (node (lf 31338833174565) (lf 123159664525398) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 1098986070345678856) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389615675) (lf 882803394908405802) (lf 8389615675) (lf 8389615675)) (lf 117653515862040))) (node (node (node (lf 2483101701) (lf 900805694897848348) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 1099000915765919782) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 111056043720716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178765) (lf 9002983986652628320312) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 98963563118636) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738222026797) (lf 1099000918181838922) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 990899680093896724) (lf 7852630117) (lf 7852630117)) (node (lf 3244369) (lf 1099008059235991632) (lf 3244369) (lf 3244369))) (node (node (lf 990895282853224602) (lf 1008916280176607290) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646665) (lf 8707601867903835865096) (lf 1646665) (lf 1646665)) (node (lf 7718199347) (lf 9002902910864219226148) (lf 7718199347) (lf 7718199347)) (lf 900827139937992756)) (node (node (lf 24741897609229) (lf 972852292678778888) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 9002983960264349253640) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329366077) (lf 972885283060777002) (lf 68727329366077) (lf 68727329366077)) (lf 98963563118616))) (node (node (node (lf 13355786375) (lf 4295327784) (lf 13355786375) (lf 13355786375)) (node (lf 93694038668630720082395158) (lf 1004418177973239864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218715) (lf 738671708118220820) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178789) (lf 972880879511273532) (lf 3178789) (lf 3178789))) (node (node (lf 14429642899) (lf 918844280247222316) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 1099000918718709842) (lf 68723570810925) (lf 68723570810925)) (node (lf 1884360) (lf 6272640672762163413028) (lf 1884360) (lf 1884360)) (lf 3244397)) (node (node (lf 1318945) (lf 15033303104) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 8707628889501600137224) (lf 1663051) (lf 1663051)) (node (lf 16443662517) (lf 7969759143044550311974) (lf 16443662517) (lf 16443662517)) (lf 138551552344128)) (node (node (lf 92487031301390908245950482) (lf 122610042732556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852466259) (lf 828752495148040204) (lf 7852466259) (lf 7852466259)) (node (lf 141304224522429) (lf 9002839868166017318962) (lf 141304224522429) (lf 141304224522429)) (lf 963882476215304216))) (node (node (node (lf 2885787659) (lf 918834384642424872) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813353) (lf 122608835657798) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 765693305882492948) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 118760409858128) (lf 3391789) (lf 3391789))) (node (node (lf 84628054252200188107194376) (lf 819754092523339828) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806208975238779568160) (lf 765686706262343688) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129722712109) (lf 9002776810074652622884) (lf 62129722712109) (lf 62129722712109)) (lf 3219847)) (node (node (lf 29140078370853) (lf 7896134317226884448332) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456770) (lf 882808890184925192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2023641) (lf 107763280248870) (lf 2023641) (lf 2023641)) (lf 15033983088)) (node (node (lf 31339638579237) (lf 1004411578487455764) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 828755793682972684) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007711) (lf 990889780731052082) (lf 1007711) (lf 1007711)) (lf 837755296490520604)))) (node (node (node (node (lf 1204359) (lf 837755296893321244) (lf 1204359) (lf 1204359)) (node (lf 103916265447603) (lf 122608701177892) (lf 103916265447603) (lf 103916265447603)) (node (lf 104575551798932480008470554) (lf 972880879511109644) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249050849) (lf 891813886658396216) (lf 17249050849) (lf 17249050849))) (node (node (lf 10403094675) (lf 117655261069352) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 990900776048754758) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 7305757411287486660628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 990902974870585418) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663780156267462668) (lf 1008908583326662710) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 7969660047360073564168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 9002857874867945439268) (lf 1958119) (lf 1958119)) (lf 109964249595944)) (node (node (lf 1333096278779019300) (lf 1135030266030424154) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 120960038027460) (lf 9002902895471056437256) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980599003) (lf 828755795293700138) (lf 16980599003) (lf 16980599003)) (lf 98959536521240))) (node (node (node (lf 10000343173) (lf 7896134290838605381660) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460773) (lf 1004423674591936554) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869901) (lf 120952453726220) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 909834889485434940) (lf 3326221) (lf 3326221))) (node (node (lf 83417800140907063963435012) (lf 123157516566572) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504349) (lf 122610042732624) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986798631) (lf 909808493958610964) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 270359) (lf 1008923976758116410) (lf 270359) (lf 270359)) (node (lf 48933703852041) (lf 882796795556839432) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662515) (lf 972867685371740196) (lf 16443662515) (lf 16443662515)) (lf 107214866481210)) (node (node (lf 59926403964941) (lf 1098953083654496264) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252525640) (lf 747678904554258444) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 114852675792889672658419772) (lf 972870983906623530) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 123157516566552))) (node (node (node (lf 891803995751907463) (lf 117653515894824) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 101717107957911) (lf 1062972119954849848) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 9002749779680795328532) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309861) (lf 7969939299124273365052) (lf 3309861) (lf 3309861))) (node (node (lf 963870385950048390) (lf 963882476215304236) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399665309) (lf 1062972122102333528) (lf 103916399665309) (lf 103916399665309)) (node (lf 7181262891) (lf 747687703466000420) (lf 7181262891) (lf 7181262891)) (lf 3375473)) (node (node (lf 1319069) (lf 918844282663174216) (lf 1319069) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 801715505831755784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986667575) (lf 9002812839971183280166) (lf 7986667575) (lf 7986667575)) (lf 109962102440008)) (node (node (lf 133602945179827) (lf 134148203995148) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852417045) (lf 90165322481676) (lf 7852417045) (lf 7852417045)) (node (lf 139104127525053) (lf 909834888814346290) (lf 139104127525053) (lf 139104127525053)) (lf 1135019264605519896))) (node (node (node (lf 13624369291) (lf 123157785034792) (lf 13624369291) (lf 13624369291)) (node (lf 31339772715033) (lf 13154115664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827031) (lf 6936777493816350752788) (lf 1827031) (lf 1827031)) (node (lf 3326259) (lf 972892981387001938) (lf 3326259) (lf 3326259))) (node (node (lf 10537361555) (lf 900818886352961588) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 891787497707765768) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129722466349) (lf 801730898994544676) (lf 62129722466349) (lf 62129722466349)) (lf 3539325)) (node (node (lf 88255274414891845003001860) (lf 9298122895628379537484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 7748479262460251439112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248985305) (lf 1062957275339915302) (lf 17248985305) (lf 17248985305)) (lf 85766202163224)) (node (node (lf 33538661834773) (lf 122605479264276) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 93463857414156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 9003001997752602951730) (lf 2105595) (lf 2105595)) (lf 85769423487004))))) (node (node (node (node (node (lf 155653) (lf 900805692213264412) (lf 155653) (lf 155653)) (node (lf 33538930286629) (lf 990873288258060308) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401625) (lf 1098976173398310924) (lf 5973401625) (lf 5973401625)) (node (lf 2056431) (lf 7969840217733447778360) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270128132100) (lf 15032909864) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511025036863824265240) (lf 122610043617368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1013431976714764448) (lf 9002812830075578630164) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309881) (lf 1098997069488488536) (lf 3309881) (lf 3309881))) (node (node (lf 14698111123) (lf 1008916279773954100) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1098953083653816328) (lf 1630403) (lf 1630403)) (node (lf 16913375466) (lf 828752496758816804) (lf 16913375466) (lf 16913375466)) (lf 109964249595928)) (node (node (lf 98967120789636) (lf 9298122896727891165262) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132458688525) (lf 891820487486259208) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105561) (lf 990883183661285414) (lf 2105561) (lf 2105561)) (lf 1134992876326060056))) (node (node (node (lf 1597579) (lf 123155771818012) (lf 1597579) (lf 1597579)) (node (lf 103915996995733) (lf 1004421475165995044) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510733439131) (lf 13153992716) (lf 121510733439131) (lf 121510733439131)) (node (lf 3350935) (lf 972878680488017976) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 138546787516456) (lf 12013756563) (lf 12013756563)) (node (lf 846779546229620890) (lf 122609103142986) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990891) (lf 8707709960891962720276) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 972892974139195472) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638229) (lf 1008919578443104310) (lf 103914654638229) (lf 103914654638229)) (node (lf 118210990497927) (lf 6789140484234552836104) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323242064) (lf 990899681167638564) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13086752812)) (node (node (lf 10994736873683535806474) (lf 1004393985495842824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 972852292208951304) (lf 1695823) (lf 1695823)) (node (lf 16846250171) (lf 882808892466626602) (lf 16846250171) (lf 16846250171)) (lf 15032746008))) (node (node (node (lf 13221798021) (lf 963856089681149980) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 972875382422962226) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605853) (lf 1098997064119549964) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 1098986073835339836) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 1135009369000722476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977645) (lf 134155384815696) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892519) (lf 1062930883168305172) (lf 1892519) (lf 1892519)) (lf 3277149)) (node (node (lf 1319067) (lf 1135017065582231616) (lf 1319067) (lf 1319067)) (node (lf 119310502125705) (lf 6789167505832317108232) (lf 119310502125705) (lf 119310502125705)) (node (lf 16309182643) (lf 8707836070477622345764) (lf 16309182643) (lf 16309182643)) (lf 113262784528448)) (node (node (lf 11068532865973856059428) (lf 13154115596) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120410953375891) (lf 107762071797772) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105067180253) (lf 8707836073776157229098) (lf 139105067180253) (lf 139105067180253)) (lf 109955995140120))) (node (node (node (lf 9740061028098481635332) (lf 98960341893160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828762948696850582) (lf 103360469008444) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232520908) (lf 747678907372978196) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3424553) (lf 108864805142598) (lf 3424553) (lf 3424553))) (node (node (lf 48932092911641) (lf 123159664312364) (lf 48932092911641) (lf 48932092911641)) (node (lf 138551150198964) (lf 1098999263142862940) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819)) (lf 3178869)) (node (node (lf 352291) (lf 963880278936961096) (lf 352291) (lf 352291)) (node (lf 113813212455051) (lf 882806691161636872) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880279) (lf 8707691956389057855526) (lf 16577880279) (lf 16577880279)) (lf 112161125695564)) (node (node (lf 6863008549520194945170) (lf 1004400583371014164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531287651155116114) (lf 765703198936973324) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 9335178535360133824700) (lf 1098986073164251186) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 123159664312344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769423519772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864357) (lf 1099000914557960212) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272279) (lf 101160438923276) (lf 15101272279) (lf 15101272279)) (node (lf 1958111) (lf 909834889216999480) (lf 1958111) (lf 1958111))) (node (node (lf 1319049) (lf 123158724673576) (lf 1319049) (lf 1319049)) (node (lf 1531963) (lf 129757338959980) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 7453313349478921994260) (lf 843877) (lf 843877)) (node (lf 3277117) (lf 972886377069412422) (lf 3277117) (lf 3277117))) (node (node (lf 1286173) (lf 1008918478797242420) (lf 1286173) (lf 1286173)) (node (lf 112163609419970) (lf 6789068426640514777096) (lf 112163609419970) (lf 112163609419970)) (node (lf 1957999) (lf 8707691955289546227748) (lf 1957999) (lf 1957999)) (lf 15033983000)) (node (node (lf 88859811120682653817520134) (lf 1008926177660452950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162573) (lf 972885280779075592) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153056760913395896) (lf 8707836071577133973542) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 4295295000))) (node (node (node (lf 1089541) (lf 7896107269240841109532) (lf 1089541) (lf 1089541)) (node (lf 103916265447589) (lf 1099000915631702052) (lf 103916265447589) (lf 103916265447589)) (node (lf 138003407855771) (lf 134153572876300) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260681) (lf 8117513249515194957880) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 900818886352863276) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 990902975072010314) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 107762072289300) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 1098997064119550032) (lf 3244363) (lf 3244363))) (node (node (lf 846764701413228692) (lf 963872580610555962) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8486430125394151096454) (lf 738665111048454152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986913395) (lf 7969885242734605287460) (lf 7986913395) (lf 7986913395)) (lf 15033720876)) (node (node (lf 15771984011) (lf 74773166686216) (lf 15771984011) (lf 15771984011)) (node (lf 122059683872966) (lf 8117513223126915891208) (lf 122059683872966) (lf 122059683872966)) (node (lf 68727732084845) (lf 8707709972986590625834) (lf 68727732084845) (lf 68727732084845)) (lf 900818886352863256))) (node (node (node (lf 4765048839) (lf 98959536521256) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 1004406083345154104) (lf 1499191) (lf 1499191)) (node (lf 68725718491165) (lf 6789140490831622602772) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440925) (lf 909830484191166524) (lf 3440925) (lf 3440925))) (node (node (lf 5838675991) (lf 15032909868) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 1004423677276291154) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 9002983966861419020308) (lf 16577781927) (lf 16577781927)) (lf 3228003)) (node (node (lf 1826971) (lf 981902372551442496) (lf 1826971) (lf 1826971)) (node (lf 13490495625) (lf 765686708812726280) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 6789167522324991524902) (lf 8389566517) (lf 8389566517)) (lf 15033720896)) (node (node (lf 15973302438) (lf 14965932044) (lf 15973302438) (lf 15973302438)) (node (lf 1089990970752647314) (lf 1098959680723648524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141304224719037) (lf 882806693980209202) (lf 141304224719037) (lf 141304224719037)) (lf 963880277192015896))) (node (node (node (lf 13490004103) (lf 123157382332456) (lf 13490004103) (lf 13490004103)) (node (lf 1107986125593821334) (lf 1062952873400983612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1135030266232406172) (lf 6789167512429386874900) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3244331) (lf 1062960575888064586) (lf 3244331) (lf 3244331))) (node (node (lf 84628054252200188107210772) (lf 15033303084) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 666607512983797768) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 7969759141945038684196) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 1400995) (lf 123158725001288) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 8117396129536604045320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577650871) (lf 7969840207837843128358) (lf 16577650871) (lf 16577650871)) (lf 123159665205334)) (node (node (lf 8929061901273685835922) (lf 107762072412180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 972868784883023884) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 9002920932959310135346) (lf 1056863) (lf 1056863)) (lf 15033303064)))) (node (node (node (node (lf 1335429) (lf 7379508363183486566428) (lf 1335429) (lf 1335429)) (node (lf 64325524299797) (lf 846766896274964516) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 1098979471933243404) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 990899682509815864) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570207763) (lf 123159127375912) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 1004418178912763974) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 8707691946493453205524) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 8117540278809540624454) (lf 3440961) (lf 3440961))) (node (node (lf 51131384569869) (lf 1008926175378751540) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 7453151213295266594824) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 7969840206738331500580) (lf 16040943823) (lf 16040943823)) (lf 107212853215260)) (node (node (lf 22542605918217) (lf 1135030265761988694) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629963) (lf 891787498379329544) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255135803) (lf 9002812842170206535722) (lf 8255135803) (lf 8255135803)) (lf 15032713240))) (node (node (node (lf 1409392645) (lf 7896125283639350624284) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 122608701227050) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029609626) (lf 972888576092618764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195149) (lf 8707854095871248138296) (lf 3195149) (lf 3195149))) (node (node (lf 1946361877) (lf 1135006070465789996) (lf 1946361877) (lf 1946361877)) (node (lf 35738222026781) (lf 115455096930384) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 1062957274131955732) (lf 7315693605) (lf 7315693605)) (lf 3227987)) (node (node (lf 990895282651873428) (lf 900822187572265018) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852103) (lf 9002749773083725561864) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577896691) (lf 7969903257133114802212) (lf 16577896691) (lf 16577896691)) (lf 123157383241780)) (node (node (lf 59926403964965) (lf 1004421473286946824) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 9003001974662858768392) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727329235005) (lf 1062957275608350762) (lf 68727329235005) (lf 68727329235005)) (lf 1135006070465789976))) (node (node (node (lf 11208417415) (lf 109955994976296) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855638) (lf 1004421476508172344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 7969732111551181389844) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195173) (lf 990895278289190972) (lf 3195173) (lf 3195173))) (node (node (lf 12282159239) (lf 123158724673580) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 990910671653404760) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 6936723459416915230756) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 2214830105) (lf 138553498501184) (lf 2214830105) (lf 2214830105)) (node (lf 50033081294923) (lf 9002776794681489833992) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104664576181) (lf 8707628905994274553894) (lf 139104664576181) (lf 139104664576181)) (lf 918844286085726280)) (node (node (lf 92487031319405306755432466) (lf 120952655151116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973368853) (lf 846766893925957644) (lf 5973368853) (lf 5973368853)) (node (lf 139104664527069) (lf 882808893003497522) (lf 139104664527069) (lf 139104664527069)) (lf 981896874993221656))) (node (node (node (lf 5033271307) (lf 123157516566568) (lf 5033271307) (lf 5033271307)) (node (lf 31339772813337) (lf 111063828521034) (lf 31339772813337) (lf 31339772813337)) (node (lf 778319) (lf 7969759133148945661972) (lf 778319) (lf 778319)) (node (lf 3162419) (lf 120959433146448) (lf 3162419) (lf 3162419))) (node (node (lf 3959660571) (lf 837768491032854580) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 828737101985054728) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129722662957) (lf 6789203550022498926628) (lf 62129722662957) (lf 62129722662957)) (lf 3391869)) (node (node (lf 88253503491431971867082756) (lf 1008919579919499340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 7305757404690416893960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023609) (lf 945863685028069414) (lf 2023609) (lf 2023609)) (lf 138553498820732)) (node (node (lf 31339638579221) (lf 909808494965243924) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 846770192460890124) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 1098976173398556722) (lf 974959) (lf 974959)) (lf 85766202261532)))) (node (node (node (node (lf 1335431) (lf 1008908581581832220) (lf 1335431) (lf 1335431)) (node (lf 101716973740197) (lf 1004411579561197604) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961242) (lf 990895278289027084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 909828285167910968) (lf 2105569) (lf 2105569))) (node (node (lf 12013707411) (lf 123159932780584) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 1004423676470984774) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 7453331363877431509012) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1062960569982255178) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736230924) (lf 918834384642506806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 8117233999950018412552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958095) (lf 909834887874822180) (lf 1958095) (lf 1958095)) (lf 15033720872)) (node (node (lf 1333096278779019272) (lf 138553498501232) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 129756131049668) (lf 909801896888844296) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980598971) (lf 7969822195638356869162) (lf 16980598971) (lf 16980598971)) (lf 100059182366744))) (node (node (node (lf 11074084997) (lf 8043708243428550230044) (lf 11074084997) (lf 11074084997)) (node (lf 134702859460757) (lf 1004403883919212594) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369947) (lf 129749620490252) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 107764756643900) (lf 3178773) (lf 3178773))) (node (node (lf 810733704834072708) (lf 100063074762796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860085) (lf 120952655151184) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 7748542319452104507412) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 778273) (lf 123157785477178) (lf 778273) (lf 778273)) (node (lf 119310502125765) (lf 747672310303211528) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880275) (lf 990882084149657636) (lf 16577880275) (lf 16577880275)) (lf 123157785894970)) (node (node (lf 33538124849165) (lf 1099000913752653832) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 765693303332175884) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 990885382684540970) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 102258876825624))) (node (node (node (lf 1122313) (lf 15032746024) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 1099000916973879352) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218701) (lf 6272640663966070390804) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326245) (lf 9002956967253887303740) (lf 3326245) (lf 3326245))) (node (node (lf 31337759285257) (lf 123158993141804) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021045) (lf 1098997064119607384) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040960235) (lf 7969741127546529169444) (lf 16040960235) (lf 16040960235)) (lf 3408241)) (node (node (lf 15100813469) (lf 7896134315027861192776) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 7969795155348894924808) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023667) (lf 6936804525309719674918) (lf 2023667) (lf 2023667)) (lf 927853684363739212)) (node (node (lf 133603213615283) (lf 134155384815628) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852499033) (lf 972867685371379724) (lf 7852499033) (lf 7852499033)) (node (lf 9445872513900345131228) (lf 107764085555250) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 963883575726948376))) (node (node (node (lf 13624500363) (lf 1135009369000722472) (lf 13624500363) (lf 13624500363)) (node (lf 35737953542185) (lf 14966882384) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 882803393432010772) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 990907379896516690) (lf 3424565) (lf 3424565))) (node (node (lf 10537361547) (lf 918833285130879028) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 74772159496200) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 9002812838871671652388) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 88255274414894044026257412) (lf 1008926176989364300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 7969840191345168711688) (lf 1679437) (lf 1679437)) (node (lf 17248985273) (lf 1098986072358944806) (lf 17248985273) (lf 17248985273)) (lf 900805692213133336)) (node (node (lf 64325524299827) (lf 945837291984273428) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 972870983906312204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 9003074055346641010738) (lf 2105591) (lf 2105591)) (lf 1134992876326158364))))) (node (node (node (node (node (lf 286725) (lf 963856087935975452) (lf 286725) (lf 286725)) (node (lf 33538930286613) (lf 1004423673115541524) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106505241) (lf 846777889042399244) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056415) (lf 8117414170323392626744) (lf 2056415) (lf 2056415))) (node (node (lf 9887797121271134789642) (lf 7516717096) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11511056563710483300376) (lf 120959433171036) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9445746397716005191840) (lf 6936804515414115024916) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359035) (lf 1062970471492714588) (lf 3359035) (lf 3359035))) (node (node (lf 12550627467) (lf 900818889037381684) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 6051198663690790535176) (lf 1663171) (lf 1663171)) (node (lf 15906717900) (lf 7748461263454904713252) (lf 15906717900) (lf 15906717900)) (lf 117658683621400)) (node (node (lf 1368103) (lf 1008926177123582030) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 909834885995773960) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105529) (lf 1062940778772955174) (lf 2105529) (lf 2105529)) (lf 2953117720))) (node (node (node (lf 1335443) (lf 1134992876326354972) (lf 1335443) (lf 1335443)) (node (lf 134702859460787) (lf 1004423674189283364) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139083) (lf 118760409858060) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178761) (lf 990893079265935416) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 819754091852234796) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450858) (lf 1004418179181199434) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925315) (lf 9002857866071852417044) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 1062964968028782672) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682645) (lf 1008923976489680950) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 6936714436824497684488) (lf 127008023109831) (lf 127008023109831)) (node (lf 1657395039200723024) (lf 1062957275205697572) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 109964249595948)) (node (node (lf 90068884532266470469812234) (lf 1004403881100640264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 990866690986868744) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846119099) (lf 846770193803214890) (lf 16846119099) (lf 16846119099)) (lf 7516553240))) (node (node (node (lf 1105927) (lf 1008926173768138780) (lf 1105927) (lf 1105927)) (node (lf 9002839869819446395028) (lf 1004421476105519154) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 1098999263142838284) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 891816085681651772) (lf 3490073) (lf 3490073))) (node (node (lf 98966516703364) (lf 109955995140140) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738221977629) (lf 972892974609006674) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 1098959680724140052) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 1319063) (lf 123158993141824) (lf 1319063) (lf 1319063)) (node (lf 13490512009) (lf 6936741458422261956616) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056519836713138) (lf 9002983975657512042532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117658683621440)) (node (node (lf 1400999) (lf 14966882316) (lf 1400999) (lf 1400999)) (node (lf 1089990970954113218) (lf 81369229328396) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067180221) (lf 9002983978956046925866) (lf 139105067180221) (lf 139105067180221)) (lf 112155286831128))) (node (node (node (lf 9740205143286557491204) (lf 900818886352863272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1107986675685277862) (lf 1004418178241675324) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008927827197264028) (lf 7969741118750436147220) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3457321) (lf 972886384317235270) (lf 3457321) (lf 3457321))) (node (node (lf 48932092846089) (lf 117655261069356) (lf 48932092846089) (lf 48932092846089)) (node (lf 1135011022429913244) (lf 1099000919389798492) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040943787) (lf 882798996459175972) (lf 16040943787) (lf 16040943787)) (lf 3228021)) (node (node (lf 417827) (lf 9298122893429356281928) (lf 417827) (lf 417827)) (node (lf 129207314784459) (lf 828737103596027912) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880247) (lf 9002839861568947552294) (lf 16577880247) (lf 16577880247)) (lf 123159128072270)) (node (node (lf 8929061901273753084066) (lf 828743701672427540) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 828753594659684364) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872510601273245884) (lf 891810588123512882) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 117655261069336)))) (node (node (node (node (lf 1106053) (lf 1134992876326191132) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 1004393987374891044) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384969) (lf 972878680487821324) (lf 14564384969) (lf 14564384969)) (node (lf 1153058960071049438) (lf 107764488208440) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 1310856) (lf 123158993141800) (lf 1310856) (lf 1310856)) (node (lf 33539064487979) (lf 134153572876383) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 828743700665794580) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 990900775847329862) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 1008919578308886580) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 6936642379230459625480) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211051) (lf 9002839860469435924516) (lf 7584211051) (lf 7584211051)) (lf 89620667007004)) (node (node (lf 15503646887) (lf 981902374027870294) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468941) (lf 990899679288590344) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056315) (lf 9002983976757023670310) (lf 2056315) (lf 2056315)) (lf 109955994943512))) (node (node (node (lf 872488965) (lf 8043681221830785957916) (lf 872488965) (lf 872488965)) (node (lf 103916265447573) (lf 122608701194278) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224371956933029675210) (lf 108857020432396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293449) (lf 8707809059874974351416) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029715) (lf 918833285130780716) (lf 29138736029715) (lf 29138736029715)) (node (lf 1548349) (lf 1004423676739420234) (lf 1548349) (lf 1548349)) (node (lf 1597603) (lf 945863683820109844) (lf 1597603) (lf 1597603)) (node (lf 3342667) (lf 1062970465587003472) (lf 3342667) (lf 3342667))) (node (node (lf 990879889489084564) (lf 123157785083962) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 7969732104954111623176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679251) (lf 8117459195324550135844) (lf 7852679251) (lf 7852679251)) (lf 15033983020)) (node (node (lf 1053944578863022218) (lf 122604673957896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130856783569098) (lf 9002956938666584981512) (lf 130856783569098) (lf 130856783569098)) (node (lf 70926889558125) (lf 9002857878166480322602) (lf 70926889558125) (lf 70926889558125)) (lf 918833285130780696))) (node (node (node (lf 10134560903) (lf 100059182366760) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 107764488331320) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492372788972978204) (lf 6936714443421567451156) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3490077) (lf 7969903270327254335548) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 7516717100) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1062972121699680338) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 9003001981259928535060) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 1826967) (lf 123159664312384) (lf 1826967) (lf 1826967)) (node (lf 14564270217) (lf 7969759126551875895304) (lf 14564270217) (lf 14564270217)) (node (lf 13724936101522781798452) (lf 882798996593393702) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 15033983040)) (node (node (lf 1466419) (lf 122609640030220) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 747687700647411724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224653533) (lf 828760193340211250) (lf 141304224653533) (lf 141304224653533)) (lf 123158724673560))) (node (node (node (lf 13490004101) (lf 98963563118632) (lf 13490004101) (lf 13490004101)) (node (lf 1515577) (lf 1099000917242314812) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 6936741465019331723284) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1098989372907094090) (lf 3260715) (lf 3260715))) (node (node (lf 84628054252196339615170568) (lf 138553498501164) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 738665108095467528) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 8117333094534983532580) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 1466531) (lf 1135030264822464584) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 8707691939896383438856) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023669) (lf 8707709970787567370278) (lf 2023669) (lf 2023669)) (lf 123159933378650)) (node (node (lf 1482805) (lf 122608701046804) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 1062940778772611084) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007735) (lf 945853783786258482) (lf 1007735) (lf 1007735)) (lf 138553498501144)))) (node (node (node (node (lf 1597573) (lf 810733702350274588) (lf 1597573) (lf 1597573)) (node (lf 64324987297813) (lf 1004406082002976804) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398278219) (lf 107764756480012) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969217) (lf 1062957276547874872) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570453523) (lf 981902372551442472) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 972886377539240006) (lf 103916399648923) (lf 103916399648923)) (node (lf 942187) (lf 9002839851673342902292) (lf 942187) (lf 942187)) (node (lf 3473729) (lf 8707836089169320017990) (lf 3473729) (lf 3473729))) (node (node (lf 85837127663781805736280084) (lf 123157382823988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 666607517010395144) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958123) (lf 8117414159328276348964) (lf 1958123) (lf 1958123)) (lf 123156242333724)) (node (node (lf 31338833174537) (lf 1135024762163953750) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 8117459179931387346952) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980599027) (lf 6936804527508742930474) (lf 16980599027) (lf 16980599027)) (lf 7516520472))) (node (node (node (lf 2483134469) (lf 1008918477186629660) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 93464864358442) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 115454224498700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 9003002001051137835064) (lf 3244301) (lf 3244301))) (node (node (lf 3556974613) (lf 100059853537324) (lf 3556974613) (lf 3556974613)) (node (lf 68723839311931) (lf 122609640030288) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 1098986071150985236) (lf 7852564517) (lf 7852564517)) (lf 3424597)) (node (node (lf 990895282853224596) (lf 7896125300132025040954) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 44535120453641) (lf 6272640657369000624136) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846332147) (lf 8117477209723059650596) (lf 16846332147) (lf 16846332147)) (lf 123158390030390)) (node (node (lf 33538124898317) (lf 990866691188293640) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434569) (lf 9003074032256896827400) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792364093) (lf 1098986072627380266) (lf 68726792364093) (lf 68726792364093)) (lf 100059853537304))) (node (node (node (lf 13355901063) (lf 112155286667304) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407757334) (lf 990893079467360312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766861) (lf 8117306064141126238228) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227941) (lf 1062952873400860732) (lf 3227941) (lf 3227941))) (node (node (lf 14429642887) (lf 109958679560236) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 1004423677678944344) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742795) (lf 882796797435887652) (lf 7315742795) (lf 7315742795)) (lf 3342701)) (node (node (lf 4362346525) (lf 7896125307828606435400) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 6936777487219280986120) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980549813) (lf 9002776811174164250662) (lf 16980549813) (lf 16980549813)) (lf 963880284506996808)) (node (node (lf 102816619602099) (lf 122610311200780) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499027) (lf 107763145670668) (lf 7852499027) (lf 7852499027)) (node (lf 139104664527037) (lf 846774591849726002) (lf 139104664527037) (lf 139104664527037)) (lf 123158993141784))) (node (node (node (lf 5033517067) (lf 100063074762792) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 122609104093258) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 8707628896098669903892) (lf 1843423) (lf 1843423)) (node (lf 3227955) (lf 129755526299728) (lf 3227955) (lf 3227955))) (node (node (lf 6107144219) (lf 1008908583192444980) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 846751500762972168) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930637) (lf 6936777502612443775012) (lf 68727060930637) (lf 68727060930637)) (lf 3416479)) (node (node (lf 88255274414894044227608610) (lf 8043744298613848326220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8634004080183119200394) (lf 7453331357280361742344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577667257) (lf 972885282792341542) (lf 16577667257) (lf 16577667257)) (lf 85764859985944)) (node (node (lf 64325255864371) (lf 1004413777510744084) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 107763548373004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 909407) (lf 9002956961756329164850) (lf 909407) (lf 909407)) (lf 918820090991149084)))) (node (node (node (node (lf 1597575) (lf 9297996768450533867548) (lf 1597575) (lf 1597575)) (node (lf 101716973740181) (lf 90166329475108) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 1062952873400696844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7969903268128231079992) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 119854284357672) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 1098987168514957382) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 846758099175309332) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 1098989367538090058) (lf 3162439) (lf 3162439))) (node (node (lf 103914386186389) (lf 123157516648502) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 8707529810309797806088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 70926084186193) (lf 107763146031140) (lf 70926084186193) (lf 70926084186193)) (lf 15033983016)) (node (node (lf 1333096278779002888) (lf 666607518017028104) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 129757137707210) (lf 7969903241739952013320) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846315739) (lf 8117396148228301717546) (lf 16846315739) (lf 16846315739)) (lf 4295327768))) (node (node (node (lf 13221568645) (lf 1008919576698273820) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 1004406082942500914) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869853) (lf 134148203872268) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 945863686504464444) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 102258876825644) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064438813) (lf 122610311200848) (lf 33539064438813) (lf 33539064438813)) (node (lf 1958119) (lf 9002920916466635718676) (lf 1958119) (lf 1958119)) (lf 3391835)) (node (node (lf 221207) (lf 1135030263882940474) (lf 221207) (lf 221207)) (node (lf 13490512069) (lf 7969741112153366380552) (lf 13490512069) (lf 13490512069)) (node (lf 16577880243) (lf 1062939679261327396) (lf 16577880243) (lf 16577880243)) (lf 109964249595968)) (node (node (lf 59927477723173) (lf 81370235961356) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107619411) (lf 801722100888010764) (lf 6107619411) (lf 6107619411)) (node (lf 114852675792889672121417788) (lf 1062942977796210730) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 963872580610506776))) (node (node (node (lf 22541666164741) (lf 7516553256) (lf 22541666164741) (lf 22541666164741)) (node (lf 101717107859607) (lf 107764756766780) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890863261) (lf 6789149498030877360148) (lf 123709890863261) (lf 123709890863261)) (node (lf 3162407) (lf 8117540273311982485564) (lf 3162407) (lf 3162407))) (node (node (lf 48929945329673) (lf 112157702848556) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 1099000919121363032) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 8707610890496253411364) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 1843361) (lf 1008919579651063880) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 8117369107938839773192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023655) (lf 882806693174902822) (lf 2023655) (lf 2023655)) (lf 963882481382768716)) (node (node (lf 102816619585683) (lf 738671709124853780) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241853461) (lf 990882084149297164) (lf 6241853461) (lf 6241853461)) (node (lf 9445872513900345131196) (lf 972885283597647922) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 981897974504865816))) (node (node (node (lf 111062084173963) (lf 109955995140136) (lf 111062084173963) (lf 111062084173963)) (node (lf 35737953542169) (lf 115461875032146) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345474265) (lf 801722102901522452) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 1098993770953605202) (lf 3424567) (lf 3424567))) (node (node (lf 12550643867) (lf 123157382430772) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 972852292208394248) (lf 614467) (lf 614467)) (node (lf 110016824868412175078228012) (lf 6936804524210208047140) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3383707)) (node (node (lf 12080947362) (lf 123158993436748) (lf 12080947362) (lf 12080947362)) (node (lf 51132727140427) (lf 8117414143935113560072) (lf 51132727140427) (lf 51132727140427)) (node (lf 2007257) (lf 891803991053746214) (lf 2007257) (lf 2007257)) (lf 918820090991050776)) (node (node (lf 29140480991253) (lf 1004418175557320724) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 990885382684229644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 882808893406150712) (lf 2105583) (lf 2105583)) (lf 810733698323677212))))) (node (node (node (node (node (lf 90119) (lf 981870486713892892) (lf 90119) (lf 90119)) (node (lf 64325524332597) (lf 1062930883168428052) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973286937) (lf 107764488011788) (lf 5973286937) (lf 5973286937)) (node (lf 2023663) (lf 8707709980683172020280) (lf 2023663) (lf 2023663))) (node (node (lf 81000834017453136196747268) (lf 138546787123240) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416639157) (lf 122610312052828) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564941984) (lf 882806691966943252) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 1098999268511744092) (lf 3391803) (lf 3391803))) (node (node (lf 14698111115) (lf 9298059832039456702516) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 6272559592575707807752) (lf 1728707) (lf 1728707)) (node (lf 138554371817676) (lf 7969822192339821985828) (lf 138554371817676) (lf 138554371817676)) (lf 117660831105048)) (node (node (lf 56628540153895) (lf 123159127654478) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625501773) (lf 107761266982920) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248755897) (lf 1098969576328790054) (lf 17248755897) (lf 17248755897)) (lf 98959536488472))) (node (node (node (lf 1597587) (lf 7527172387765978988572) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 1062972118612672548) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510733373595) (lf 120959433146380) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 1062950674377605176) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 837768490630152236) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486450842) (lf 972888576562495562) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925283) (lf 891820488291565588) (lf 1925283) (lf 1925283)) (node (lf 3162443) (lf 990910671452045392) (lf 3162443) (lf 3162443))) (node (node (lf 121508719763613) (lf 1008926175512969270) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466157489772093634) (lf 882795696045195272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200706640) (lf 1098986072224727076) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 112161125400620)) (node (node (lf 12550758539) (lf 107761267105800) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 1062924286098538504) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298289549712696230074) (lf 7969840210036866383914) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819754091852234776))) (node (node (node (lf 2617319431) (lf 123155772211228) (lf 2617319431) (lf 2617319431)) (node (lf 9002857884217955877012) (lf 1004423675128807474) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 6272631656766815633428) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 7969885255928744820796) (lf 3522841) (lf 3522841))) (node (node (lf 1237015) (lf 112155286831148) (lf 1237015) (lf 1237015)) (node (lf 68723839311925) (lf 1004421478253002834) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 8117540251321749930004) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 1826977) (lf 963883575726948416) (lf 1826977) (lf 1826977)) (node (lf 14564270277) (lf 882798994580127752) (lf 14564270277) (lf 14564270277)) (node (lf 2007157) (lf 9003001990056021557284) (lf 2007157) (lf 2007157)) (lf 117660831105088)) (node (node (lf 1958059) (lf 122609103093772) (lf 1958059) (lf 1958059)) (node (lf 981902380672499858) (lf 972858889278226444) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139105067049149) (lf 9003001993354556440618) (lf 139105067049149) (lf 139105067049149)) (lf 117653516058648))) (node (node (node (lf 9740205152082650513412) (lf 918833285130780712) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107986675685277846) (lf 1004421476776607804) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1135030266232520860) (lf 8117315071340380995604) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162411) (lf 111063828398154) (lf 3162411) (lf 3162411))) (node (node (lf 84626873552489231146975240) (lf 123159932780588) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138551150198940) (lf 1099008059235991647) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 7305676355290286866468) (lf 16846250187) (lf 16846250187)) (lf 3277173)) (node (node (lf 1351843) (lf 1008926176720928840) (lf 1351843) (lf 1351843)) (node (lf 120410282221707) (lf 7748461248061741924360) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781975) (lf 882808892198191142) (lf 16577781975) (lf 16577781975)) (lf 123159128334414)) (node (node (lf 8929043885775664726162) (lf 1004403881905946644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 107763279904780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056887) (lf 9002902918560800620594) (lf 1056887) (lf 1056887)) (lf 1135024762163740696)))) (node (node (node (node (lf 1138821) (lf 6862999529118679597084) (lf 1138821) (lf 1138821)) (node (lf 33538661720085) (lf 1004400584444756004) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 990893079265738764) (lf 15101272265) (lf 15101272265)) (node (lf 2105473) (lf 945863686236028984) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 112157702848552) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 134155385471092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827459) (lf 7969822183543728963604) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 1062958370958999622) (lf 3375425) (lf 3375425))) (node (node (lf 51129237020685) (lf 1008923976355463220) (lf 51129237020685) (lf 51129237020685)) (node (lf 109964384813188) (lf 882786899952041992) (lf 109964384813188) (lf 109964384813188)) (node (lf 7584211047) (lf 882808892063973412) (lf 7584211047) (lf 7584211047)) (lf 837759151358033948)) (node (node (lf 1035927981061849222) (lf 9298140915524447191126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1062957273326649352) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389615707) (lf 9003001991155533185062) (lf 8389615707) (lf 8389615707)) (lf 112155286634520))) (node (node (node (lf 1409359877) (lf 1008916278163341340) (lf 1409359877) (lf 1409359877)) (node (lf 134702859493557) (lf 1004423674323501094) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191345281055680184474) (lf 1062958370958917644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326217) (lf 8707836081472738623544) (lf 3326217) (lf 3326217))) (node (node (lf 1677893651) (lf 123157382332460) (lf 1677893651) (lf 1677893651)) (node (lf 35738222026805) (lf 1098989367538212938) (lf 35738222026805) (lf 35738222026805)) (node (lf 1089999768120737954) (lf 972885281584381972) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3178833) (lf 1098999263142838352) (lf 3178833) (lf 3178833))) (node (node (lf 8117414157133615939732) (lf 1135009369000771642) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466157489704943750) (lf 8117306057544056471560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 8707755005684329529380) (lf 7852679219) (lf 7852679219)) (lf 819754099167117364)) (node (node (lf 33538124898341) (lf 1004418174752014344) (lf 33538124898341) (lf 33538124898341)) (node (lf 130856783569094) (lf 8707836055084459556872) (lf 130856783569094) (lf 130856783569094)) (node (lf 68727329366109) (lf 107763548684330) (lf 68727329366109) (lf 68727329366109)) (lf 123157382332440))) (node (node (node (lf 11208302727) (lf 102258474057768) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 122608701341752) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977997) (lf 882795696850501652) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522845) (lf 8707773033276978577468) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 138546787123244) (lf 12282159251) (lf 12282159251)) (node (lf 33538661785629) (lf 1098993765584724050) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892553) (lf 9003074038853966594068) (lf 1892553) (lf 1892553)) (lf 3178861)) (node (node (lf 122056529363094) (lf 123159932780608) (lf 122056529363094) (lf 122056529363094)) (node (lf 972888033719779464) (lf 8117333079141820743688) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980549875) (lf 7305676356389798494246) (lf 16980549875) (lf 16980549875)) (lf 13087146048)) (node (node (lf 92487031319406406334308386) (lf 118753631862796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241853523) (lf 765702099425329164) (lf 6241853523) (lf 6241853523)) (node (lf 141304224653501) (lf 7969822200036403380274) (lf 141304224653501) (lf 141304224653501)) (lf 109958679560216))) (node (node (node (lf 109960357789828) (lf 100059853537320) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558581) (lf 108864805265478) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 882798995385434132) (lf 778331) (lf 778331)) (node (lf 3309867) (lf 115461874925648) (lf 3309867) (lf 3309867))) (node (node (lf 84628054252200188107210760) (lf 138546787516460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 747672307484426248) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 8707628904894762926116) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 1351717) (lf 1135017065582559304) (lf 1351717) (lf 1351717)) (node (lf 129207314768011) (lf 9002839845076273135624) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896633) (lf 909834888009039910) (lf 16577896633) (lf 16577896633)) (lf 15033720944)) (node (node (lf 33538930286643) (lf 891794096455729172) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441649815) (lf 1098969576328445964) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007727) (lf 972875381953134642) (lf 1007727) (lf 1007727)) (lf 85764860084252)))) (node (node (node (node (lf 1138823) (lf 9297969746852769595420) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593222676) (lf 107763146154020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961290) (lf 103359462211596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105597) (lf 1098986073566904376) (lf 2105597) (lf 2105597))) (node (node (lf 10134659219) (lf 123159664312360) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 1004421477447696454) (lf 138001394393267) (lf 138001394393267)) (node (lf 876611) (lf 882808890990231572) (lf 876611) (lf 876611)) (node (lf 3506497) (lf 972888576092667978) (lf 3506497) (lf 3506497))) (node (node (lf 85837127663781805736280076) (lf 1135030263480287284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 7748299118475156291592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911055) (lf 8707709969688055742500) (lf 16040911055) (lf 16040911055)) (lf 123158389817372)) (node (node (lf 31338833158153) (lf 123159932960858) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097464516) (lf 8707754990291166740488) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980599019) (lf 882806693443338282) (lf 16980599019) (lf 16980599019)) (lf 138546786926616))) (node (node (node (lf 2483200005) (lf 918820093407363100) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 972870984376451114) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 118753162035212) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 9003074058645175894072) (lf 3293453) (lf 3293453))) (node (node (lf 3557007381) (lf 963870381587218476) (lf 3557007381) (lf 3557007381)) (node (lf 33539064504365) (lf 118753631862864) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 9002902902068126203924) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 270363) (lf 1008919578711539770) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 6936723444023752441864) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 945846087204864036) (lf 16443662547) (lf 16443662547)) (lf 102265520652346)) (node (node (lf 59927477723179) (lf 1004423672310235144) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418185) (lf 738671705165299724) (lf 62127843418185) (lf 62127843418185)) (node (lf 114852675792889672658419804) (lf 8707755008982864412714) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 918834384642424856))) (node (node (node (lf 13356032135) (lf 113254932512808) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 1004423675531460664) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733389981) (lf 8707601874500905631764) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260709) (lf 1098981670956695612) (lf 3260709) (lf 3260709))) (node (node (lf 14429905047) (lf 927853678659469356) (lf 14429905047) (lf 14429905047)) (node (lf 95509714816837451367415836) (lf 1062968266563772504) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315742763) (lf 7305658340891777351716) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 4362346521) (lf 1008918480139419720) (lf 4362346521) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 882803392626704392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554908754100) (lf 882803394639970342) (lf 138554908754100) (lf 138554908754100)) (lf 123158725419080)) (node (node (lf 100617462112403) (lf 129749620613132) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241804309) (lf 891802890870751244) (lf 6241804309) (lf 6241804309)) (node (lf 139104664395965) (lf 9002857882564526833714) (lf 139104664395965) (lf 139104664395965)) (lf 112157702848536))) (node (node (node (lf 11476885643) (lf 102258876825640) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558553) (lf 13153992767) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 9002776801278559600660) (lf 1827035) (lf 1827035)) (node (lf 3309875) (lf 134153572876368) (lf 3309875) (lf 3309875))) (node (node (lf 6107389979) (lf 9297996781644673400884) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 107761266425864) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930605) (lf 882803394505752612) (lf 68727060930605) (lf 68727060930605)) (lf 3506557)) (node (node (lf 88255274378863047984037892) (lf 1008923977966075980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058123378647646346) (lf 846751502105542664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2105589) (lf 990899681301856294) (lf 2105589) (lf 2105589)) (lf 837755296490422296)) (node (node (lf 33538661834789) (lf 81370236452884) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 891806189405683724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 9002983983354093436978) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 123155771621404)))) (node (node (node (node (lf 1204363) (lf 900805692213428252) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 122606553006116) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439179) (lf 1098981670956531724) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 8707773031077955321912) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 15033303080) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 1099000917913403462) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 7969840197942238478356) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 8117540281008563880010) (lf 3211591) (lf 3211591))) (node (node (lf 121506572230805) (lf 900819988549009462) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393167559) (lf 9002677715489687502856) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723052) (lf 945863684893851684) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 102265520603180)) (node (node (lf 1400875) (lf 1004384089891045384) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 8117477194329896861704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846315707) (lf 8707691958588081111082) (lf 16846315707) (lf 16846315707)) (lf 109955994976280))) (node (node (node (lf 11074183301) (lf 8043744272225569259548) (lf 11074183301) (lf 11074183301)) (node (lf 6936804533563976614036) (lf 122608701292594) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718605901) (lf 990910671452045324) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375385) (lf 972885284268736572) (lf 3375385) (lf 3375385))) (node (node (lf 98966516703378) (lf 123157785034796) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860077) (lf 129749620613200) (lf 68723570860077) (lf 68723570860077)) (node (lf 2023655) (lf 972858889278717972) (lf 2023655) (lf 2023655)) (lf 3490139)) (node (node (lf 778267) (lf 123158724673600) (lf 778267) (lf 778267)) (node (lf 110514274869385) (lf 8117315064743311228936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846315731) (lf 1098968476817162276) (lf 16846315731) (lf 16846315731)) (lf 112161125400640)) (node (node (lf 59926403915789) (lf 122606552645644) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 828743699054886924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067245805) (lf 1098971775352045610) (lf 139105067245805) (lf 139105067245805)) (lf 123157785034776))) (node (node (node (lf 40133852209157) (lf 138546786959400) (lf 40133852209157) (lf 40133852209157)) (node (lf 135802102669479) (lf 122608701374524) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 6936723450620822208532) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211559) (lf 8707836083671761879100) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846101) (lf 123159127375916) (lf 48932092846101) (lf 48932092846101)) (node (lf 139100905971869) (lf 1062970465587028060) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 303139) (lf 8043744296414825070664) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 9002812823478508863496) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023639) (lf 828753596270444582) (lf 2023639) (lf 2023639)) (lf 123158993854540)) (node (node (lf 133603213631667) (lf 1004392886789505044) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852466197) (lf 1062939679260966924) (lf 7852466197) (lf 7852466197)) (node (lf 9445872513900345000124) (lf 990899682107162674) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 123159127375896))) (node (node (node (lf 42334217805837) (lf 112155286831144) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638497305) (lf 122609640964178) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890961569) (lf 7969795161945964691476) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178809) (lf 990910678431400024) (lf 3178809) (lf 3178809))) (node (node (lf 14698127515) (lf 1135006070465888308) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 990866690986311688) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 882806693040685092) (lf 139104127639757) (lf 139104127639757)) (lf 3539327)) (node (node (lf 11074289796) (lf 1135030265090900044) (lf 11074289796) (lf 11074289796)) (node (lf 59928820162635) (lf 8707709954294892953608) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007225) (lf 945847186716491814) (lf 2007225) (lf 2007225)) (lf 123155771523096)) (node (node (lf 64324987412517) (lf 972858889748545556) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1062942977795899404) (lf 1777753) (lf 1777753)) (node (lf 2105567) (lf 7305757431078695960632) (lf 2105567) (lf 2105567)) (lf 837755296490553372))))))
set_option maxRecDepth 524288 in
private def p24512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c35f46458d8e191232dc68d0cb518e634686388c5f1a3431746798d1a19e231bc6c50c6d1b3636f86dc8ccb1b7c33246b58dda1ad233dc6ed0cf51ae637686b88d971bd437946bd8dea1af2343c6f50d0d19c637a86708d771bf435d46b78dfa1ada342c6fd0d091b2636b86e68d871b5c361468b8dae1a2a340c6d70d011ac637586b08d571bac35546358dd618d230ec6ef0c39002e377800a8bef1bfc2fb44998d96126230ec6c909310bb6366849880171874005428f85da0a3a148c2ed0521106e237841a87cf11c41f343e988e20fa275bc3b71d6d0d5e17e835686b70bf41ad435585fa0d5234fc3010d3d0c3e180830e9eab05a47aa4f5d86023d727b0c16b1ec13d6e1838f5a9e0b13347824f3389b23cca1e6c54307993b962598ee4863b0bec18e4ebf88b23afa0bec16702f910b623b842c86170c041854379860a0de21b9c30506e50dc618283709d7705b475d43ab88f60eaa1d4c47b07510ebe23d83ae878b0c1c1e2418f82d2063a0d6c16b0359078e0b681e283cf05b40f343c7860e0f1a196c30306590ff623c83fc87f711e41fd43f988f20fe20f5c16d03d507960b681e483d305b40f4432f86060cba195c30306550c9e181832686530c0c1944375860a0dd21bbc30506ed0f2e18383ca87eb11e41fa43f788f20fda242c475090910d623b8434886311dc218442f88ee10ba219c4770865120e23a8482890311d4240448788ea121a7afc3031ee53d4e1838f529e8b05ac7a244ad895a3d7a0c0c16703013b5e23c8ed6826b05b409a4ed182d23b427bdc0410d513de609480be8c871bb43214f778986063a7bacf6d1af5198e37686628cfb1bb433e4d739ae635ea7b9c057099a0cba7b8c16d0b3616540f54f6f802a05fa73cce7907a20f7c6564e799cf20f6465743c9860e0f227b6cd7507be31826b9cd7307b231827b5c167098605fc006818e9ed3055415980f3022939ee1ec8e7a9ecf041c0a7464f8d36193a187c03d061d3d9665a8e8307a639f21e4c54307913d8e23c856706420fea1e4c0a707913d8618284eb095d3d7e24f801d031d0c461c783109ebb010c1884f5b813a0f2a7acc4c71ea93d5e5128a21079e288a7aac04f031d3d4e23b84790789131e26584c70c1907460b281d09ea30c1c04e83c89e9f166c1534f4d860e0f22316c6c50c593d2e01c806e85bb056416e84611e8d3d262cd82a89e8f03f40984f4589d601ec0d64f439e723cfa7a0c5190a2a12ba79fc16300e2069279ecf3d01ca03745df4f3d981a036c5e34f3b89ae058c0388f25034a3ce633386309e6f2d0c63580dd1b353cd629a853905553cce0b180750349060602181809e63010c0bf4bab97560f841eb8bac97572eac1ec8bb29d7b133475e4f2f816e0452796c4c31e013cae301818d03950eb623a83ac8a4b1b7c36e85249e5318442c784f5087e16f42918f278de61bd436d4f0d8c260bd211ec167047a3c32792c0711dcd3c8e25885b109f93c8625984d702c601c477281a31e3f199c3284f1d9e02185c3064f1b860611ec23c832e9e33039406e8c869e2f15cc2c2860c9e2b01d425a80351e2a3b8c36286589e2b18dc0414f1380ea068a339c6ef0ce53c4678884f709f225fa788c8db09ea23b2787c16704623c3601f81809e173c2c66ac197032a3352785cd5d032633fa784cf09096a12cc7444f099a4a12c46934f07896239da1e6c0a70799094e17782529e0b095c75e4f0388f2035401480f9029d192637a86489e03165c2ca84ae9d7b05a475e4eff9cea3bec7334efd832634f277dc3851845179623d85e49df339d41c68c229def137c2824ef588ee169430641358a86029c0f341338266050c09a491b850209e448d431d8976012c18e4ef383263bc60bb8eef80ce1bc632986278de2189a776c6d10ca93bae35b86fd0c7d3ba62d7838d09f93b9e016838b01053b960af8035037e05ea771c15f042206bc0bd46d18dd61b42770c10b01793b7e2b580d704cd3b760df8c0c9db7008c007830e9db312d410a817a9daf15ac06b83f88d4f1a9c3778630818b15b42bb860c817f031400880be891311d42444ed58ae23b4e2c1860c9d9b0c147664ed189860974029818e9d9f025c05d4ecd89d601ec1ba46fb8df632941198c848df708e41158c9481330c041a3830e800b001400186fa812f026404b814e8bcb146c1d6430d86020c322f1c5e30bf2179275cc16d04523ae237dc52f03a1198623d83ac8c47188c33046d98bee149437d86fd0db11a7637786a68c3f187c34e46a986020c42333c6ef0ccd188631086a88d3f0e5418846218c421a7a765c301061d3b2627e86a70dde1b3a32fc6f10cbd3b1e018802d17b13b1604d80c28cd3197c37886688cbb1bbc32e417f82ce05fa33acbb717a608b45e8466b8cea1bac335418382ce060a761c09d01853b060ac812c81ab034406a802881a7034c06780289d7f166407f84309d7b015c0c742f785d60bda75dc21d0136079a75cc09b0a72079a6e8c145029204c26e4ce0b070a38520bbc15f02ed33ce6798dc91ba234640f88dd699e733cc10381ef040633ea6e8c1f5041633d26e4cdc919e737440fd821119e5374668681f71ba1372667e8dc903fe382275bc3b512e53ad61db83b312b93ace7598eb5005a00c45db4eb59d662c1401a8aea9d6700bc019803715d9) (q (ReplayFast.packedGroup 6 0x176a852c5390aad428e1c1810f10650d0e1a1908ca143149417c509f8c2a0bca292c5250d2942767c985baa137095c144509988f211dc84a50978a6e3d4a84ac09d078d0f3618383cca12700ec0bf5091846e3bca847c47708f6137c1b8508d80a20ca2845c5a502120aa23ddc2cd05821eea7cbc6130b1e3e5a844c2db1e9d421e0a1808ca10b186c78a507f851606b283ac04b031141a62619068a0a301cc1c19050976b06fc1ae4b5183622d4224cc03d008600ac1dd907506f6126483f8b3307a62eac5d88395071e2ed45d081bf21063b94104858916dd420e0399014a1031304195507f87b2126683a8309007a010c02082ff160a2c7c0af84b50a5a41fc1ca838f162a2c7458984d109aa12dc260849916221aac1d29066a0ff010401e8b1f07aa2c6a83ac03d008241d458f803d00820c2c1e88347163141f610881bb02f541ee2cc842ca0f3138428250778ace12ba83ac30b007a0d1c1ec83d3176141ce2758376a0e30e2c044506f80e60e14041446388c603fc235506d83fe31f2833c07309aa419a835c4d703723cfa834c257031d419e1c283589fbf15ac7ef4ec980e613541c28ec906b1419601a803115ed197e32f8652a0c712d4297817903a219cc328411782aa045a830c24d0505417e06e8068a0bb00240e94679856a22a2176c1d30cf20bb282dc2cd1185416604e80bc8927124c0e850578cba062282ac04701b6018a829c1bf02ed1bae26b86eaa0a310541ad504f8cce068a826c6310d3a0d62825c62106b1412631b9010a08f14dc7a64ff581ca3fd2822c537095d218609480bc8a8315044305043809201a2820c00d0032030281fc071010540f626c8358a07700343545039896a07fc0bc46f18de205da81bc05100dd40d631b8082a0670394034503180e6196431b8086a05f0144196502d80ea13641ad502b80e63b9a814c073010d409e16088bca04b195c811c6c90a9940861a3830aa03f029c2a181eaa03b137c280501b86960c3280cc0410131405e0b99015a01a020a809c03f02fd23de15988f6a02301c4043500f851a135c79f500d8c6a1952805c5372013174c2ab50079022203c15a8816a00b0e54185500387d60d04260832ca00302740604fff86920c3a431c34b061d1e1e29b8f5a8a83150413a82790f5115063c3827710c514f62a0853c9ffb16442de4ffb991a38a410a8d029ff300dc0b94ff782b204c27fac031032e12d41058ff380d23fc637881789fdf04242d28430890b186c2424fad8c323eb27f6c0f30b220a3a242c15b09093fae0ae84889fd31564066818a9fcf1e5c27b87949fcb144428f4fe381a600a40eb82669fc32db406e8c929e233f8478888ea9fc33c444cd84fb12f92f1e0888113178d3f7e06b83fc916f032406588b69fbb126c0d640f981f204aa052c0a50142053a7edc0fd05b204aa7ecc157058e184c13e82f49faf03f40a74fd581fe0d942194fd38a360eba7e1c0cd1f853f4606c814e8d0f0104060429185221a1c3484fcf81ea10f47974fcd808e05827e5c4e903593f262c785bc9f133e2408d46898d1204520f1c09b03c53f1e06b83fa9f8b0c1c182842e9f8715641294fc186ce041c2194fbf86be17f433046898c9a1a227dec64f0b753eee0998131011a00e40358fa89f73025c0604fb780720134014430d807a0c327dac6430d260be27d9c03901813ec607f845302613ebe08482a69f5b116c243411785ee045c7d5c64d0d2d117e30c845e9f3703cc7cd4fa981f203ec0144f9b85823e6a7d3c5371ea13e960a7826103953e8e27e86d58c721b5229ec53d0c193e862cc84510bc13e7e005865102f53e0e1668f829f3b181c0e54f9b8b220a427ccc6131f2f0bdc7cac5bd1f271b2c3484f7f81fe3dfa7c8c61908b63c527c7c5a508693e3605980ea9f173c84291441d89ea184422580f50b1e0d4c2de86f708393e26325864301d5193e32786f89f0f06fc0d8839d1e8a36f25fcc1bf17f13e165fd81bf1b853e0e30982f68c8319040744f8181fe10ca37bc68d0ded3dfe1af84329efb12cc7bbc1bf1dca3bb677684fc9ee70d7c2f24f6782b611742434f658212169421946c1863e0eaa323c0b3022917a618f83af0c0e0fea293c6470d81148629385e90a413d660aa8f3b8c2a0bda789c453090d117e22f8f129e5b1a4417b4f2581e6045a790c6990dc13c560ae84868c8319243204f1382b6121a322c6450d2d3c361de841a9df7130c7aa4ef98b1e106a779c03f03053ba61d0839b06be119a771c0cb01d50136026814e9db300ec0c14e79814e150c0f446ff801a006406146fd835e3c5237ac1691eed1bce0b48f588ddf00c477946ed9cf23d92375c4b11dd11b9e77c8e728dbf11dc7b346dd83723cea188c30506211b5e0b48f2c8d8f0bac78646c5837e3c8235fc4d91e251a6e0dc8f2486bb00dc76c4317896a3b8a17dc37f1df505ce0af817285f30bac17c41a182c606820d2c1630349068e0b181a285df0bf41ae425585f60c5a0c5c2ef04a905860b0818a831305840c4435985fa0d62128c2ef04a105e60af817882eb057c0ba417b82be05ea0e9c16503a5073e0b281ce85eb0bac17a42f385d60bca178c2eb05e10c6617d831886370bec18d43bf85fe0efa20cc46f08311076237841c882f11bc20b46998d361a62323c69b0c8d1936363864c8d1b) (ReplayFast.packedGroup 6 0x47368438ff6a38b471440d82b11011472e30a851ea393037464251c78aaa162a79dc6150a3e3c8479d51c585920acc45f500d836240328e1c145011947061818301069d46fe0ab81550efd46f68de82b5059a206a8dec93d05662122327c59101e616f632785bc8aa7154c7a0416180960582323c4490c8d3d8e7b184aea377154c12342bb85720aec41251b9841e33128dbc4db0a0146d605383caa36711442ed5143a2861222378c143090d01a63788068a3632cb419a8d2aa3432e8c8d08e22a2cb180c3039164a35f1f341da87dea35b208c49682c112a546ae6f981f71a7d37566888dd503fe395a128c0c904a146a61d9883c9de300c477851a7821e00028d2d11d1ce1468e21e894ea343036c65f519f803e07a28b3d16d22cd1cf639e874307621d028cec2af058a0b1c40e519b8f92054c411444b92a225241d989448887112c221897aa333138c1ba51978bb608e42f040898166111c044519587660d4c74d519382a63e327e7c2c51f9d464625e84d0827b054c09e82f4a31f02cc0ab82cd08921b1c09ec6930d2e190c326813c9f5f076c7d7518da31a1ff415988a6a31b0b1415787fea313180c30381df05db4624135416582ca0bb28c5c40f1fd546260a482aaa30f136c281518582d205b4132413d827a03aa8c1c6030bfa0b7c2ee5181844217728bfc4491fab3f5416080f30d1145f626d8504a213145c884517b81b631428bcc80b059a23ba8bbc60b012e02f2872c27721c945d61698800a2e704241735171846617728b7c22d0bb945b6183830307e945ae0b683070a8612ba396c72b0e5a12ba8b4c1d904cd106e1098d4481ef164c07b841aa2bb45743cc80b70ee9459e06a83faa2af0fec8ab83f4a2cb10d40a483fc8c9f193c08a5163859a202208cc0b302313e0622c8f80a2c3035c135515f819a0f9a40ac0b3016a20528aec0b3016a1ff2836d06d1a7e31441008cf88863050c218515b877a0f9a8acc3b5076e235a8abc0d10795455605987069e4b0af479251538c8a1c1a8a8c0c901d5453e2288432a29b1b1c7c98fc89fe33fc4031514b812e03628a4c3b51291451e1da88de9b9337246034e358b6a16c471a514581ae09a282bd0570ca141d625d9074a28705141fd514188321af635e86908a93152430e500d806a403481f4001806a0004806d00d02ed04e61a6806e82370a4c1224119823204dc08d40f1839a3f0a076c0f1027203b209ec13d022944fe029818e90eb1e54442827710e944f622a85daa277348468e8339164d3e2608482aa87df014c7c4405580aa0fbc19651398c4a019a89bc00f002e01ba89ac27d10a119a633481889f1309740c7485790ae3e2442951339e7240fa840c29903593e2618a88588113054c7c440858c6e41ba000c08900020212461c34500a2420242fc85f058e0abc461485f917a0aec467484f90a2217c15a884ea2630564095512f910e0afc43b512d80a20caa17fc88705aa1fca0e8c09103a10bb617f82eca1070dfc84146fd87021bf2255c5630955438603890e0a0ab065482a506383fe418a838c02d20e1445e25e9116a0a700d48294bb582be2ed2807c1b7201d449e0dc9126a19b0b247ac4fed888e43327eac2c11fd93c4e0ad8f129f63115c7ea4f8382aa3e0a7bfc15b1f611afe22b8f7e82c7058c35f435d82be0d7275fc4771d7d44ae17182e9225303f4155512780e2135c0d15125883e0dda891c03f025208dc06144ab895612a406a802906460fea7ddc1591f753f1e2b58fc6a24312f425f860ca0c306440f89060a23f03fc2184b6784120834599449995e62d9c24c8b62a23b2e2c19a8e64a23705240a2812ca233138c1bc511789b612ba88ac4570795444e262832aa22325b420387eca21f03040964b4b96962bec5d386c5165541b683681fd042a37ca836d06d1989443629e81e88e0f055c07547058e0a1c1c257510ba21602dc05987a8a2171de405a8810a213144c2574fbf889e0d7c7df8487028610cc30186608a4713dc3088522a20f17f430185daa20b0564046510187a60f7c8808a8e83a314bc0e85103842a08045075101a12e29fa87fc23902f943f627090eea1f743ec507820f147943ee0fe81f9142943e623c8477078e00447654f1f82be0d7478f86bea1ef071415450f58766224a879c391216143c61ee83d7158d435e23a847921ad435623c847b21a943be2ea8502a1db0cc4765507f8ce6059430e81d309a641fa875c21d215143a687481f1040628f2874ca4b03ee28ea7f9c0471fe5439e13e90e581d6191417a42ed812a14c417650e3803e003c05e50e1836a044c04346ef808e1bba86fc1ed017d3d4e1d28f52a1bb08b405f50b3821642ca85ac12908ea11dc85a50db845a0ba286cc4e10359435e1988410a1ab28347af8a1aa01314e41149008868711e423d8342a1a7426453f50d18072433e027806ea18326dc8608a9aa19b11d423b843d12f5432e2708502a1930a3479950c78a72026c11481e8a18b0e4c84750c3846605f27a9c04b09760c6a78dc47908ee0f1c7a98019093a3c6a860c47908f6014419f8328a17f0e547bd46eb83721baa85ec23b0aad42ee23b847b217301ec2758378a16f14e40f450b58bae119a859c5a908cd42c623b847b06e642be00786a8a15b11e423b83cca1570a4c17050a981360302853c5e1045e))) (q (ReplayFast.packedGroup 6 0x310c33a8b4b19ae0e2c5dc8b33164212c47d14bb989661b147728f7716a6195c24a90228ceb07b433a8bb917c21a6c62883df1a7d2ee60c986c518b60f7c6aa46758cea064c5f783df17712bc666f8af097c3311c1ef8cf08ceb19d41ef8be0988747ec6218afd165a1b145a64c439a620e2c62184b11f4635448fb8cea9a632fac8fb8bda98cf3e1467581b917b52fb630185fd0bba0ab48c1850b18ce2fb46984d419b0a3bf45d34d31a336232c79d88ea97db2c045f68d3118ae0f7c6a44bed97da064c5ef4d31832606c46a94c67975e362c0c98d4297d3180c2fe85dd045a08ac156918323360cc42d481ed18ce2fa46a04ce599ca06e40df8ce899cb2d445ec4be983da3acc8e083310b52227c42d84f319ca0cf438d8f410a522fa466b8cdf837206fc5904cd796060f7c5754be997d2335c03386250c561974364854d19be41d46984ce589e630843778af6984306e40df8ce485f70bec1c58c209a83216c44f84f309f247ca633c50b2422227a632cdc3188206c46a14c3387160dfc619469b8d363ce4893408993221fac4be884701960e2c0444c55a2ce3f048ab4b9da38a478a337cf212395126603080ee82c746442aa84990bfa181c2c586030bfa058c6a785df038e136c282839106f63cc40e48499066207b41168eb30cde2e7462a8b1f07ba2eca62ac3df07b62c6a622c07520792e765968afd169a06c45ce466f988a310c3378c6918b231dc62a8bca8cdf19bc1ee8d471b1e31546e34c439b1a35146218dc518ab064c80b4c4598ca0f7c1ed8c55188a319a632cd4107c2314c6228c649a8335046c48c45896a47d2337cc4507ba2f2a0b1c1c90932470484385fd1fd60cc426d8603097a14142aa91f106f6071c0468dab02a20564337817f04563c3c10d91d700560e4c0b14d2397162e4468dc3df161d058e5f18d2302c630ac6f18cb51a9a36d20b1cd1b1aae0f7c63781631951355e6578db11bba353608687ff851a1ffa691cd23185606d46da4d239a3606d46d883df18dd346e61283df17852f8e71f86fd9c860f7c64b466f89b614141bd86030bfa35dc69185df072643247a0866f164e2dc45c88b8515ee2d1c37e8b868cdf2f8c6878d4d0cdd058e89981628cdf346c5ea8d5700e600b481a866e9a9b33940da8bd497c707b483281931ace2f8c8dd821d1a9a12d46bd4d4d82f619443338d4ca37746ec8b58d7297c706ec0d78be2a193004c9024d2383da17641168d23241535de277850b113e47fc9084c619832344c0d88da6893315540e490872386136c30186070b1209a424c81c702fe3cc401f808d1b5614140a8815d02b21034630920b0bb2115412183cd1711318626d85051e6213bc2858c610bb2115412183cd1ade35dc8ff8ddf832a35ca6bbd213032a359a6b7d207190d318630185fd0a16177c15682211ade35dc90981951af60f846304d779aee32c46ef819501b609343c44d6f9c26321c1f08e168933181c0e491c30b1209a484383310b5207b430181c7011a36ac0a8815d02b248342ec8d4f0492090404d80bd03d614a42a18341241e35bc42d8b27167212626b7d0c91ade2c92864d0c9241135960cb81931ac9483e78591ff241d483630185fd0bbe0ab419885a903da0d1c1a09215241a2c9c5b18b3983222ce2864d0c903222cd40d88aeea41b136c2828399060a13bc285871b241a445c2948b272413419490481790cae1b242a68b90a42b0ab40f68f0b241f13bc285920d241e33fc909c87524233cec441520fa4122fa2906c8511e762172904c4b51b6a06c461550c995e606c45a14d6f95da06d45904d4f872a45f25f4ceef23ea2fa402481b11a9d355e67281631a352e765968b4d17622e7478f8b1899af011c0248cd69a9b35346b38d57219235ba8e9c24923a609028ecc24904ae091a7b6c6030c16181c01491d91e812cbe9048b2e9a473db46278d2707c2348a7b6cf6d1d063a1c1ee8cb49edb12d48fa8f6ca4172e3458783e11721482658283e11665481e70b83d91c1d2e265878b9107b22e228fac19323e9347e68f8c4f07b2349a8fbc19323ed4816012816d240702f41234d6196d2341c0c98d60a4030ed444951dda3ba255a8ffc8830fee0acc43c51fd8ebe0edc3b751fb974634e40c98d80a3f347ec8fe91f9165547f60ca819719b147ee6af8d0303262d928fcc19116752bc657881b315d92d468fb81b317c52c065808b51166147d60238eee9f0b06cc7c251f3a3f247d45ed91f319d547d68fb91f4a3f32bf48f98b4ca3ef011c8f751f59aa240345f551f3a01a3e8c0168b2ca3e317f430391c6a3df12cc77751ed98a6036c6834eef80623bbc0bc51eb835e397a5f4c049008e2fa28f4d1e9005a2c9a8f4cfa319c9479e296854ca36b150c8da501780e206c480b4be7896605e2377cbf517ce1bbc5ea4fa389ae06e40388fa301051bbe0d986eea3c7478c41151e58092011c6be51bf8c0e45b48df83f48aa7180c2fe85530bb946fe1e08f40a33746fc8cd51978c0617f48cb50a78c0617f485345258c2a14947ac51e3925a0af44654e1f98220e0470f4dab85b60aa260ecc1d1b5606c468b51e18c16477e05283c6a3bb3ad44b551db82ae1c228a4c93f229225428ecc0a50a89475e30185fd045608cc2ef51d58c2a0be28e9c09b0179474638a873b0ede0acc79d51cf88c2) (q (ReplayFast.packedGroup 6 0x2b6c1e78acf07823b2c1808f6288632a3402090190902121424185f920b210c21b1cae3151a01041b184ab15b6121482c83cf159d12ae80c8a8c86c72b8c546847308de11c44c5898506c640640208adb079e2b3c04e8f5b09563b2a78fca9d1e13012418c4f0780820e443544eff93b22a341c5838915ce42fc5714efd805a019a775c3911ded3ade2a791089cd715843064e3982e213dc6854e2b80f641ca6eec0571bb937166e2821503fe31ea6eec4cd065537262b383fa9b8f0a6c7e54dc5989e080467b4dbd8a7a0792344c0f30d123e6a29fc395204114ee29f853b0c1902b603180ad1ff136ae115817c8a6714d4299860c9b4b166c1554da385960bda529ca53029d0f9e059840301d63bac1f34d8f822a192434882f09b1b15742ad84ae9b0b0c7c1d746a7a0de1a9c8334d4d8a3635342f246458c8a47522f3c5e705f135e62678f009aef185c2ed4d67a12602326b1c159226217640964d5b8abe0fea6abc61b081e12026aacdd107f5354e26f83789aa313243064d4f82d2072a6a6cf450395352e7ce826a9a931174242494387a238aa483c94311f20b2c483494385860b444a148a78936140a33cc8a70cf222ca6a3c4e706e1351626e85029a63186c2444cf18c2a3e2c1794ce989a2130c24d91910a0a140c0e58ce91e2e42ec431839899d3166c89b81ac99cb13041a284d0910f137478b47f1856a1fc2231c463226211aa43bc7f3110e0b0443b4ce3a37a46b266fc02f20a933762cc914e997715948b44c658b4a3eba621c4b320a5308630d918a981316647c04bd38ad645125e7c5a11f612ee628d91188a4f0a0446340898112464220cc38b06fe3022044c0890832149a17dceff05f62f4a5a8ce151c1a0e2c6034b43837e3382305c0ff1fed149e1a691f080df004400c806e8a4b2ccc60e4419883246420b1c163168630ec0d88d3c8833146c044834b0831108e1d98764883317f46218feb011201b40358527214e2d445dc826d00b6180c285857f068a17748c182ad050e022c0e384191cea058c47588cb0a4a202220cc6030bfa177416d82ad230616a420c84231e12466c0f6860b0c0e45b41fa83fb014a2f3c20f83cb0a522fd442d88cb05e21a4c331819d184200dc0bd8657204630ac3628db4984331bc3628bc297eb30845fa81b317a92f3e0a4839b00fa112c5f780d505e21cac3498c210cc606740d98bf4883310dc2858cbb0832108e21186ec8833181c1fd841922ce05241a8807c8337066c331869296672f3c5994bf389c60dc25e9cc29070239aa211c60b014a47842118fd0979f07040db81bd179d2cce5998bd303662fca599c1bf1665149e293919098b7004c00d806e97f3014488945278112424c26d84bd0112149c28283930ba617640368461240a316c2fe8feb2336353c5fc8c5b0bfa3fac277826d0c06142c0e382a503b6445c3a6866f0ee12fe62fe8feb0112022c0e38c65048e45ac5ce8bf88a4f17f430185270ceb15542ef4527811201b40358c5b0bfa3fac26d84ef04da016c301850b055a0b6c16f85d50432466c1a2834b0a0a022c1cc830506a2149c65d8f6d1f8219d479d8cd7908e10f44cb45278c06142c3038cbb1eda3d047e0854523c2106630383f507760fec063919b0a1632ec8df8419108e254449d899705e203cc8a04419a33619bc411894f0f9203d420c80b30a4e039a65dd19b23a21d2a633cf45073125f675b83b112f9319601c917687633adc1d8898681df03bc32282f098b74644621c34d011130560d88da497f330547218d1f1b4638e45f68c9697df227c87a888c97db06c478f4be998ce31925a8c6030bfa08d48b74b4382c636f25a0c15d01192cd61de8cba8cdf19bc8ea4aef923a09e43e446ef9ab62d840c98cfc8ceb468c41145538806225a044c4bd0112134228ec8d3228e23aa0b1c16303662fe20b1cbd9037233a2044c0890dde058c7b781670cea154c11c851b17da181c0e48265232e3cc45a08603011a05748f8840d02fe3d040088545078e107c22a851d10e21f242258eff123521c614082750f71147643a885b09f204f63c7887f04ee21c2044c6ef02c63dbc0b386750aa608e416f82ad0a36071c8cb843717da3cc45a085a90c06181c046815d02fe3d04008802b23e210342a283ff078e107c22a8dc90112302c6cc8f071f4502262258089106a14743ea80b302791bbe5a086750662058c2d481ed0c0e470c0e481c704d202340ae8b430aaa47c41a38f090dde47e45a88b2703222cd43628aee96a306540cb8cd10d362f32377c87510b613e45788b5123d21bba5a1c33103da2fbc8fc8be916462bcc3628b4297d32fa48fb8d4b0d362f925f7c33103da216c5788b5119ca2fa6670869b17a12d065a081630cea07247988be91c2a35e40ca8b8e97d32d040b1867503923cc45f48e1497db180c2fe822723012d060e3867502c607245f78c4316632d046858bed16612d0662d8bed03222d0262dcb6d0326358a621c08d02ba216a5f7c67502c607245808be117da2fa6046815102ba2fa25f6c197032a33725f0cbe11a152fa630391c304d2058c30185fd0a1615542ee82ad24252f8660881b11b3d2d460df8b509773180c2fe822b22e12cce0dc81c119c519d6136833102c616a40f686030bfa07242c48feb0aaa1774156822b045a071c7598be917da) (ReplayFast.packedGroup 6 0x1541ff83bb06da3ffc48483e1126a0cd44da436d88e625741cc897c80bf11cc074847113021034236805f0842160c89084d080bf10dc23980e908e2260412a836d13121f7c206895d0a96243402a83ff027617ac1d68457107a02cc08a89370582193c02f86891d96010402189bd005627cc4ee81b90283420c772411582123e3a02fc13f027605042f582c10c9e045402f8640875b03a42398471130210344ae83b112e50db623980e900aa0db422a89732042256a1b6c599085a11c4239898107820fb42cc87670eca11b42c185db222e1832074c0550816103c1b680e90de211cc238896513063efc4bc83b7132903a630d836d1e26102c02a83ff08e611c40748143028a11fc219842f0c02180c1e485890cc2099c3ed8839128e248413b918e81d30db4207861b081611c4243844f01d21f443e583b70fc903a6205840f0c360db47898487089e03a4238883310560edc42140e9881e0db4227830b0c363c4c05989d9081e0db4227830b086e102c02a83ff04aa11cc23880e9055a0b04166892b0e8a251c3a38c6522120eb2074c0b30a9617c409f813b028217ac23886470b7a192c32180e900be25541bf8a7280bf017c0308a7313d629741bf8431046e1ab450b865b17cd0db6207840b08de04fc09d85eb08e2257c3f084b712ea0db422e845b107e263c4a582cd0c8e192479646f18c321bc225bc47108de12da378c4510de233724adca730702270a3aed16507510dae2ce85a1095d01564ad840b0eba408412a80550eba256c4b8847312e611bc4bd836b150a141454485af07aa25fc53e910707d60eba4b8c75d12e20e247b649718eba408402a8a8492b71d7402a847112e225dc4ad8347150a0e244e1495b92e20ee43aec47108e61d741af895b130225c602a908492b7102c3ae835f06ca015412a847308da1d942c1897112b62b241ec8a852032280a4adc30512b525c6239875d06be10344ae85830eca0d94182825508da0f541f0890914fa256e21483c11da524d61f083d9159e2a623aec05506da11bc205894f00aa0db4206846f08161624239898512ce1fa449a875d14a924d612a83d507c2242453e83eb1f0124267ff9019133a27ec19a83eb13dd22560208eca8ebb0a0444d436d88de11c4842898a80ab11bc238836d00aa1d744c5845d08b620fc4c787e1016611bc238898b0fc2103c4af83ff0276050444a806101d2190c3498f8312951d762398471089e0d7c4c0405586da01543ae847308e2103c4c0475d80aa0d047e9405586da11bc23883b900aa25d44af84b7876e26321dcc4711eee25da02ac427083e01541b6825508e611b4238847f06160ee44ad8a6f14fa0cd41ec89a713d601347a543b986da015420f830b04aa10dc212845108a60ee41b58501096d0ee6182847308e225c43ae897910660dac2a589091b1a1f4405983b922120eba1dcc13b08e215140e681db1faa24d202ac36d08de11c41dc897700aa25d21dcc36d08e20ee402a8f7792c20edc4c84055884e11b423f84c100aa053a358c4c1064d0ee61b6847108de262c5a084c1205d0db61b683b9081a11bc205896712f60edc4cb43b988e611c41bd838f1eee0cc41a0834d14de269c02483b90d620c627bbc38f06da3ddc182847308de11b4205876d130a259c5718f8b02b2022c4d3833514de119c1d383251e393e2e0468f8599ca3e068c883ae86db109420f8f77060a0954239846d06da0e3c1c9844f08aa0d7c53e8a890eca26241ec85b115c6152c4f58a5d121a088c2c185451da74484257436d88160db275ac013004a02f21b6c41f06da3ad47c0436d84aa107c8108a7d07b227ac2128f77060a11b41b6840d1f362b8c7c580391f0a269c4ab83351da629ba7cdd1fd0ead3e2e1828ae301aa0ff4769c3a71da53e164e1838b0a0a2a2275acf77060a11cc3b289871d6a0d341a08ae323860ff27bbcf7706ca0dac7c08473081610341d8895c9f0311cc20589729eef137c7c08f7720422a227c0c47308de0d8420589849eef11cc237840b130a0d844bd838b1edb40844e149d3870e0e2c4e94f6387b62a12240c61b09013ce64d883df13392b4e50183df15a53c7e1ed83e113fd3bfe26f84ae8d631ac435049d78712275a177c47308de01d426c82ee95cf11cc237847113160c7c4c24ae38ac641da56dc03b206d2b3e56483eb15a52abe00c80bc953b11bc22b845d12cd2a3604780bc896f12dc5444a298252088c05f4a09837a3c8a4ecc0bf13d526e61c985088d5f11cc23786ae839f14bc0ff81ce896f0e2c4e1448380de02f21b1c0191e990956546825506c628244ec838b0712120c5738ae3159e14fc1e98ada890709541bd838b07020e245738aaf15c6137c8579124886311cc23784d506a909562188473096e28a44dc8a8d086211cc23884830862095426884c1153928a64318a8c896f1a8435883b884ab11cc2388255096e1342357c07306ad10c6546833106c62824239843113720cd419c802f153a2b6c2608ecb001a010c19689d914520fac56783d706162b8c1ca838f15ce2abc255c1bf0d4d10c6198830e86c72a3402090ed1dfe0d8c55784310d5e11cc1dc4483867a3c7a218c47308de1a741ab807313b10d8e5468363071e3dea1b1ca8d00821aa45718a8d00820c04239847106c60d9c1b2835f08621d944c080d50956)))) (q (q (ReplayFast.packedGroup 6 0x138428290bb04aa0e62177cae1037e275212ad09920322b2c1e88ad48127024c0488a47215a2b2a0d1c07104aa12342458669034509560bb82550ca212448274255a0ae05da097c0ff02b6114c097413f8a32183209dc2251dbd01561878054820f114c242405580aa34c40ae805584aa015423982ef0fbe11cc41e85470be204fc09d85eb016615fc44981071312155448680bf04fe2792083c3b906d9040e0838102864b010405e42ef84aa11cc237898505de115c4b98459131210dc02a85470bea17c42f58949130e13d42db8f2723950bbe02a825508e611bc4c2847113020c9417780ff072e3b2c0208ec0872f1d943b3842f179e12bc2b38309064210348b383fb1aaa0d9c88d845b07390bbe02a83251ef611cc12a897308de26141cb842f01fe1d9c3b282ef093611fa192c05504aa11cc2378985085e03fc3b38765086225cc19282ef093611b47fb447f826611b62ea85068863015412a847308de261421787670eca11c44c0846d074211fc49b85bd0266175421845bd8b4a10bc5e784af0ace03fc22d82a70452155c2e485bc88ff11c4239825513021d9402a846f130a10bc3b38bcf095e159c277846d129211fc4c485c90b3216f67a0860c88ff01542a385f1027617ac15a83a70b71116e21785d5217910c616c855685df0dac177843284ab095402a85fd0bf211b4062442f8a6a14dc88f43c38d520bea1dfc84101661f8a1cbc9d313ae2b7a1b7c1090b4a0a9a12ac36f04aa11c41cb87e2874f1be434c82f6872f09541b7846f08e2262c02a839710820efc48780b50786264c75f8fa7074d0f0e238836f04aa01541df890f07860b4447143c38b5211c41b7825500aa0efc48780b5072e2104237898b0aae14d429b83c30d7e447c8db8977132213d4503812914d50f0e2368532877f11c4237898b0a8e17c409d85eb0aaa264c4a683bf07861be434c86c707e30a0444b43c38b7616e421b844509de25dc1af839c877f11c44c982cb11c50e5e238839712990e9e23887690ed611bc4c5846d0b323adc735860d124a15bc13989e4872f02cc08584710ed21dac237898b0be211b409f813b0bd60e5c4c985991d6e155448780bf04fa27942b7860c872f151c1b682cd05aa23221b7c30f1fd50c961928a8486db11247de8646864b0e1c544425584aa0c3e2be805484ab0154237847104aa0c94303830f0a5214e429b842f07f20c7c1d381450912259c4cb87e9076e101c5538ac5148602541df86b30d561abc4e7430f8c0e45b41879108864b095402a846d0cc20ebc2998325061e0154182846d095e139c062430f88de3fac3b642ef860a3bfa12ac51b0cc20d7c1d7831f061611b4540825514fa0fc4214860c84ab11b41e78a85084a157c306405f867a0c2a02ac36d00be015412a82ef061e11fc2f24355981202fa187c25500aa017c1778355061e0cf41d5435586be1aa40208f1f15a6107c1aa83df07b22b121aac9ff07a227ea177c30f099e0e5c187833d08e6015402f847113021d943b3843106de0cc4237836b0b7a0f0425784d307862a544d88aa700920c6435086ab06aa0bbc1bf8a3709c22b5a1e1c4730ece1d94238898100be095402a830f072e0dbc218836b0b7a0f6c22d8f39078626d222dc47300aa017c187847113021d943b3839706de09541ef83db06d616f41e084af09a60cf4198846f08b62aac54c8ad300920c6402086a10d521aac1bd835488b711cc3b3876508e2260402f8055061e0e5c1b7836b0b7a0cf419883c3137a27bc4f983810d5e01243108318878711c4239898107863dec020845508b626222dec43502920cf41fb4103820600a21b7c39708e61d9c3b2847113020c3c02f805504aa16f41e084cf095e0dbc1b2903a8b7b0c3c1cb833d08e611c44c08055096f157c1fa436f87860f0420f84af06de00a40208f1f15a50e5e02f805504aa0e5c23fca8107b60f44542841f14f90e5e23985f502760e5c4c4898711261f7c23f826d129219bc27b88de88ff11cc4a482811499116e2398987112617d4239813b0fbe02f422b8973129213d4140866e87730b5446f439788e211cc4c0805f08b61d943b3830f00aa10c41a784c1078212bc1cb83b888b711cc02a805f08620c3c1a784c108e226043b2876706d610d40a483ec8863230c23884731302017c02a830f06961d942368fc7124610c43ef889304f246fc78b8a4c886311cc3b38765099e0daa1dcc95b12e50e5e1b2845509fe0e5a1d6c45720b10c3e02a8473075a257421883b9061e116c19983391351116e54a8335136110c62608473075a2574195800d225a0154765845a87732a041998a6e875b0ee402f805504aa0eb41af841f06163d8c54043b980be10c41d6835f0771116e5408339134d10c602a842f064a1342217c3f50c0e0eba17acf9505e90ff67d582f487db157c1fc405f80be0db602a80e98c363faa02fc47308de2614238898b01d20c9402f84d081d311bc02f84731f02261202fc46f08e626145738fd280ab11cc237805501d2017c2f2898480bf015402f83ab06820db21d6d1910cc10db6074841100aa017c330805f00aa0db43ae8603086a050c672808c86db0154074805f07560fac208405f81d20154239847113021d943b3855f00be0db4216842f06d6052426083fc86db0954238847301d22604206805f12ba) (q (ReplayFast.packedGroup 6 0x1d4a322c167094e05ac28281630e4d12b628d847e851f184427b85b884a70a3c12942dd82120b72254c515039507760ee82aa894b146c8cc449f8a22008a245c7b109ee1eca179c613213a0bca183d1a5060e2e0c1998b86860f0cdc19c8e62860b10f4224899885830b0447f4301982e394c0878c9c85bb05b40b585a50555008e30a90a0803b421c0954015936e12a400a84ad081e1cb200ac015136e103c01187350e7a1c0c2548301060e0b742be9207003a0c0e0ab86450e0d0b762c480148047005424f870b081e134200ac023094a0b740d684a5002a14143a884a91ede0c0418287230732176463042dd894a0054282875109520c041818305134e007416e8f910732176438b87670592122a3a8c4a50a060056254801506020c140458d310a0e1d423aac4f919e11cf64db8c210ee11c762ac873c8e071c0c19889b68e071c743aa8c210e051d56385871d8e3a30844db475187361d8238ec01d05021c723a7caf116011d3630185de8e93158413447478c02177a3a1ce891cda0e14615474182ae475239ec3bd22bd1ce66cd873183623032382c1d5048512a625487310952308420184010e0512a61ff89b10ed612a4252849f0e0a101c61087548e5b12a4252849f0e591cc6201870a8e5334346d081b118251c9630982f28b77163c30985ba8e4712b439181bb035e2fea391cf6f095a2f6c0da8cea8e33052c306466b837e344a0e9c56104c9025604a828d03a619ac799471382be00d40398f9e8e0308441078cca8db7265447b46899cfe39a41c18c248c9f373c0ff8e30895b0c041828e690606399473883a5134e1ca20d1c035034500561808303234a005220ec1d504ca098c3008688802b00548e0830117161c642568e11032e1072256c2870e320c042568d75032610767b78d20802b47041808731002a348438c81710e49005600a8182873f18042fc858a86a7185c8e341618976058208ac6010bb9009e1ff86ec803b0d4c1cf8751003a1b6c3a789a70e86129418183050e460b9c28184f71c92393c1d28e54803b1b6c1a9839f0ea21d3c4d387430e26009c00e8023094a0c0400a8305060e04543a4841d0c9e140c1cd46db873e0d4c3a8871305aa1c8a1a9c39f0e26269c3a18027002a0c14183874d1f2218643a086db0e920d4c39c8feb08121c0405e874701662cd239cc301060a1cf473346db88a226d2291c2cf1e5d0e7e391839f0ea21d3c4d38743094a140c18283070a4604543a489a90e8213dc18291948a471c8c3a8874f0c22144439c82bf0eba1d041d985231e521b6c3a486cb133a10dc4de475d894a140c4d4439f860a30243a48723134e1d0c3a7875d073e1d0427c91948ebb129418083050a0a11841cc439f86020c14230839e8e8b1d743a249c384be063a39ac303060e032406587351fbe1daa4dec4f71ff926de24f84d0936b0c14183907a9363157c8b649a986020c141cd49a78a360c0c18283a8933b03fc7e2499783aa116a08dc11b0491265616686f891ef1be48ce88f6931f38a469f82031cad26364c682110e8926364c68c5903f631224c6c1f9042633ea4c3c60d085220aa4c1c5cd0b8618324c0c3930cc116de6e285b690df09f4139886e92f30c0c190904507d925d626d84dd0c19205629b85568f0320543c080b70f6125c620f846692cb029c76b495f8a6e0f2a4adc54f095d255603c814e85a70b4c497494b9c1e0f4470b4949996a0f6c65844c98992157c19749478ac209aa49ac07301050696146905d034924ae60b8c151a21248e30d840b1fd515ae2b591608b6f16dc6934921883e46d2113c233044e3b7a484c0e520852326023819520651f6e1c587db1bb5210e273842506ed20ae29d83ca8fcb10946a347db8fb60e2c1bd8f7b18f91f6e1bd87db00221aa23edc7db0fca0e2c1c2838d07a620ac6f887691bd120ae1c58dec8fcb0dec1c58385071a128c354800f0fb60f4c6f88de9224a37b23edc38b06f640846f747cb8a6e1da620f83ca8ebb07fc108821518f11d163a281fd041e375a3a2cca503ee320a39fc4a30aad1be6803919d05762062378c4a307951b1e29e81ea8d7f12d483e45e9a38617a21bfc4d506fe13f2359c7eb0faa0ecc3ef468982920a9a148c2b31eb203cc148428f8bda0a3a334c49d0aad193e3a0873f0051192e0ab8fb48c930e241c38c288c8302548314621a296053a2facc071c1a0e0470545f197be06bc5ff45eb8732354c1d045bd83822f422dbc16f1b8a378c0fe8cb48acf39c41c58c24828300d40df81408a0f141c6198e97070a30da283cea918820e04750448b9c8e39441d28e4c890b3d540e5447f82d6353a236c15b1a61116e2b0826688633ea4095442f97ea36cc69281b118510ee6019810d010d02160428658872f135c27e404b950e012c7988a2486db010c76542ef88f211ec19e86b080972a1c23d82ef136e012c4618a9b06da2af4556847508f60e9446f436d85de26dc1a5847b08ee0c3e268849b226e0de2177c05b0127051c046404b93aa012c0df81b10376024c5704255847602fa049ca3921fa29a2025c04b147206c44ea404b95ca42ec556825513aa06fc0398ae1150e085401b8093096a057c025865102f20bbc0e28a2e85df064c0c889b714ae0d2c674404ba1762ab417e800b038a28bc0258047218109565728a0505de) (ReplayFast.packedGroup 6 0x1fa2494c92907b61fa484c8ac715260cec53f492995a23c6c54f492788ea11ec41e491392262ad484c8ac30fd30f843f4491387aa2b0a44dc37d086e051c1cc834b01191fa644d87e888730f3c500809913d904b621c812c9137282c1ea89fd13da0d1c87c47e987b6280233ac00f003e030221cc4392132271c33a837d086e226c1e783d5122640643f48a8e9227274456e85d5047a2b640df8f56913742644e38675139a226c56383db15a2175411e8acd037e288244dd09912251fa62ea83a08873249c84c84750fd210e448b89f714a2226c56883db158e244e80c8a7e9137426411e8557144214e40f88a408fd311dc49384750876244c4e382ad129e226c309847708ea10ec489854b213224a43f483cf13a91fa623c847708ea262c05589cb0fd124a60a681470296294452d83cf0afa294a493d0990156271c156814d08ea11e4304847705be08b41118267125210ec4c5894f0fd2249c30981570806032c872492988ea10e44a987ed125209dc5284675938e11d44f9843b025a19d416f88ec825b10dc0a3814b025919d623a90990cea22bc46589f714a209ec42d49f78afe162456883db158d27ce23a847711cd226e13d889a93ab15fc56849cb82ae27524e3c14b086e051c098467588ea11e423b88e3077a239a21cc47508f211dc4c983bd133102560d7809486fb10e41be847508ee271c4bd4439887210dc1be86050bfe11d446d89451396242c16f8674939711d43ea815708f225dc16189a6938f10ec4bf47bb95a2085451047798ef2282c4ef81ff13c51de68818a4903fa28aa1bec7790f760e0c1be89ca8ef3423c3bc47bb95460e244e34779a1622a2c1c689c4887311d423b8fed106a10e4422451788a23c52289c6070bfa145c28989e50b151dde3dd8777056a1de209dc22f027527be23b80890aaa185c2cc85db0c1a27ae27f88f693cb154425749dd83d6079c10c908a8ac7158c06883f693b3166489e49d78abe162a4eac0cb21cd274e30d8f66939f115c07f8ec093931e8c20188e2937b133c25749b7821216947f783c9054d26d64c6812c936334641008cf4912f117c44b44fb8c2613ec165914c8e0b0b64382456387ea3f1c2b181e6935716642ee49a9840605d24d3c0b504fa100c065915305e126760209000932f130c0b48577018a14cc27484ae92b700bc82f44c5898a354200ac01512b50dae00a836a932b00545714103802a040a218c0150861263600a8fa8928f00546bc48f7802a36323d8c01522111dce00a8fba8ee3005488b476f802a3f8a3b6c0151e811dae00a8fb68daf005436b4767802a3c72347c0151e051a1600a8f0081a7005406940d5802a0352014c015005112be00a84ae84a71a4c347867d0d0a094a012c025002603023b2c34109a11c2617886970c9a1c223b1cbcd03723342077c15701dd04e609c839a8ec305b40b489468e4b0b2c392475f855a26321d8c37b0761077608081dc8ebb0a1c4cb46bf806a1afa3adc39120391d5602a89f68ea7015453c475180aa26aa3a5c05515751cf602a8a1c8e6f01544e4472f80aa2afa396c05515411c8602a8ab28e3f0154560471180aa2a42386c055156d191e4be91dc8577054c32342af855e0aea384c1551f9d04e61d0845706f1006e00d8013027119163ed8c008c1718647d044ad80aa28d2211c05514c50f0e0ca8cda867f05b40b481d2842f085c1e1871a85bb369417042178786085c21182dd0c161dbc25687650a220ab4253802106ea1d2c19f872b04da1d52305c2170c8a108e1e1875f07861dbc1e184ad08450b7610b84a7095a00841ba833f08fe180c2fe8505078615fc2ee82dd1e22059c0b48d4085bb129c28282dc867f129c282816702d247e416ed01b05f61912152ccf91a0607cc62842178786129c15282170a061dbc1e182dd0e560f0c27b877285bb11fc28582dd067e1c3422b860a85bb0b74173815908ae023433dc86307410cfe0b3816902d6345c6b681910e1e30743904217854a0b7423f86030bfa0f0c0448455067e0b842ef85470e9611fc30383c302da05a43b7821704da09ec13a82650e5d085e38683c3213e1a4c33d87090e561ccc0b882168e130f0c38a873301621c2219fc45508fe022419f470fa3963c8484f433f82b203fc39642a587861d2c23f86030e221c7c19f8159011a00842568013054a10dc38785ea8e5b0094009910e867f05b40b59128854b1c4438f872d054a0f0c395876d0e76164c19f877323b63e6219fc3c3095a1d940ac808d0042129c1bc847f0a16059c04484610e6617ac13d817119e234d41da83a50eae0cfc69642a587860ab4152872b05621cea396c3c30edd1c7e1e1870d0e3e1cb43b7815508fe1cd62858f3a8e5b0f0c38a471f87861d2a388c4ef0042129c256837907360e7423f83c302ce05ac388808d02b21c8c233808905c22ccc395471180261c3e1a58eca878712b401084a707863e440ae850308fe17f478a8489089e0de40468fff07351c3615682a50e1a1c8438882bd0e6d1c36387870d05661c7a387c2b105921c3a393c16d02d205ac0a28d4a8e4705b40b581430e460aaa152c16d02d60a94391c60308fd128625084d08e07113c1bc43c387861c0a38bcbe517a2064c579470b8c36121a1e1c4ad094e1414010837500260f0a381c4ad0eb61d8c32283b51842))) (q (q (ReplayFast.packedGroup 6 0x30c20a837d01760f4451540bb882a02ec0a681f503120bbc376418983ea27c410a8a9e817707d40f781ed012a012c05d8f7906f902ee06180bb0bc207bc0f6809500963de40c480c30872053405d85ff07ca07d409687790a6209540f983a50632011402484ba83e704b404a804b08ee11ec0f9821513c227d4304906883e707d404a804b08ee11ec0f98ab10c13005c1c783728a6307d4547821513d9095612a89f8897741a429841f383ea04b40f98a4920d228c20c4c1ef03da02540258f79018617fc05d81f50ef206241e98a0a831304b40f68215133e062484d89e08313012435286230976064c0c445ff818605340fa8a2b07a22882061c1ef03e607b404a804b148a17fc50081290136030c0208a82817707bc0f981ed012a012c3048687148a280404d812901751a1e30481f5082a0df41e88a0a882b10540f746098bfe07d40a683d30f7509560fa82548bff07d456e8215144509565618215143d07be0f781f58afe04b20f7c1ef03e607b404a804b04aa28ac5248a6d041e282c04d860913b63ecc4dd85ff03ea030c0858a8f217e3dec574837b09660002304c1bb13b517fe12a81ef145629b41078a0b03e6292409681ed0c0a052c0c985ff14610f362c4812c84ab04b41e682550b12299a12ac3d104a90f360f78211079a28622ffc25721ee078a1e6c2110426277c0f98a0f013607b4343425583de05345108ad1042229920a6c3bb212e42641be412d825a07b40a68a5b04aa292c108821314223bcc4f34255825a053452d81ef1422085420a89e683f3007c0d6414d825a11dc23c81f314760f3452881f913ce052c0a681470f2107e609681f314760254025814d08ea11e40a3814b201208f452c8a11138206fc2be89c914a507ce09681f303f607e40fb85ff0afe09544f345ff8bfe282a0f9c1cd03da07cc304817d21f518260f98201025a05340a3814b0c12296c84b8a510f2315f41e98a528c1307cc6d580ab039a18220f9c1cd025a07cc20a89e71b5618262bf87788bff296c7878a2a882b0254025812921bd07ce0968a4b13d207cc20a8f0f142907ce096857f149504b609681ef83da05f2096c1f3025a15f42ff87fe825b07cc2ff812d04f609fc13680950096053430481ef216a099c804857d13a2299c56c81c10f3917fe04a804b03e6425c096826d029a11e4304847b0f22216440385ff040607bc85a8a6504d20f947af8a608bff07cc84b8791025a2164403820908f211ec2ff8f5f13fa0f944f8485988f606540c88a2113420f944618a1a8f2304b413d827f08f21f1a0f9c1ed113607cc04d8fb30f21201e51083e521a91e4644d81f3013604b40f6809500961e445158207142a04a4061804114311e461058197137504b60f68095009604b444d87911456081c7bc8a148f2304b444d81f3013607b4105820314da02540258129018607d60208a8e83e707d44038a48825b15f404a804b04da07b40a68609025a099c29c81f3015621f42eb855683e707cc1368609029a04b413380950096425c23c8791144628844ef90d5216a40241f28a15144e26fc0e088588f2311e423d826d0c12053409682691ebe099c29c81ed0406155c04a804b212e07b423c85d710fa299c5308a6507ca225c05f412d83e6425c23c847b03de17fc7af8efb025a28044fe89f1133e0f940728790825b07cc0f785ff1df609b484b84790412288c51090d5025a0f943c845ff93c2082450641f384da07b404a804b0bfe21f444d85d703e608240f890a513c507ce13685ff10fa0254025889b0bae07b44ef81f3214a283a44dc89b145608344ef489b8412082c50545ff84da18240a6818504d207bc2ff90191432082c54745ff84da18240a6818504d207bc2ff858a83df09b404a804b1d7242d48748a0f03de285243ec87d1136279c10189e8913708241078a4a90fb28444ef82051429201e1058a0e83eb07d40f88a2a8f87201c13f827b0f85201e3c6827d10f91ffe5118209140102ee01c80ba882b105453681f714911fa626184d08bc30cdc19989ac8a6326cc4d189af08730f9418e441583fe084451e437d88ee11e43bc83cd0f7627f2192c3e512c10c1653a90bb1465095611e8a10825b037406f89a4813306a417040958fd20c1409684370c0a17fc04a85e101320f5c1e7857d04aa280204cc7e9212e29fc3f49097060a04b404c86050bfe10dc04a85e104aa27f204cc7e9212e43c47ff8092812b04b444d87e9212e0df404a8a7f07222a9455a83a505de2a4a04ac37d060a13fc3f485d5025a226c302814b07ae0f3c3ff83250022007c21c823d01360a9c0d6809914be29d45418a19147e28cc2c090e90a62025204cc2ef01322aa455c83a5152d0c961eb87ff025a226c20a82ef064a27e44fa83a513e110561eb87ff060a1fa42ea812d08ee297c53a89ed082a08f450c89c50376044c40347ff860a1fa42ea812d0c0a052c85d90f3055228cc52f89ed138a431c0da81130ffe28fa3f4c305086e18142ff847908ee11ec2ed87e91aa643cc00f83c7151e0f5453f4305825a11d423b8305122610ec424491388ee11d418288448fd304b423a84770fd2335a44dc927087a11d423b847b13091fa6489847508ee11ec3f4843d130a0ed444d89668fd3244c096847508f211dc49383b51082211441783bd12520e945588aa52132) (ReplayFast.packedGroup 6 0x21ce3c9888304ee21ca52ec07914ba00a2530c097017925d6026897494bf25ec21e883493e327c417347319b361cc46834a5d931a04041734a5b9b2e301c0d88cfe94b330f40d88dbe94af119c2f54a55842e00542ee4a5380623fc2528c16713ca05f2527c2e705d2075415545f18be22c840db8b248be306cc0de8b448a4b14942f881b5037633ba526cc3b1a7a06ec72a476b97b61dac60c46f78dee0b9a525cbd9037a305a524cbf1036e3012523c379084e0e8251aca351a5234e419b8b2a948b2dcc1998b7a948747ac6e14a4187be349a03ac4d900e928fe17482e7043227fa51ec1b719f901d603a83a520963d4a51dc197041647ba51cc4e70b4d28de40e85249417282c74a8339172d282e1998a0a946b46c419c8333165128ce59581bf15f520960df8c22903b24bc40e8819057e20923b1c9e30e9e065c0ca8763166128c65d781971a851d9e72f87671a8528be5d381971a79106620c8e1e945b2bcc59181bf16d928ae0dd8c10944f06f40df8c04944b06fc70a4a239a06302c0df8e26944301dc0144a1f852603140a78244943b28740e081b51b3d287670381b91b29286e06b86091dbd278e5f089e303722d0a4f1cbd103662fc24c1ce2f1dba341a133c2210456099a40ec2b1059620723c1c7770f0524be16482d5057a24ba168c2c3059e0b4441248979306225c1058cc493ab278c4ea4a1980ee4202501c2e914060b9a2d1c0770359167e2d1859f1379285e27090cb21fa23dc2e7858a942b036c6614a1183aa0b9a507c6070bfa162a4b2c9651dbd28362608dc894170cd45d74a079d022e3c19c8e74940b167c1554a0384320aaa500c5330a0527fe2d28f8893fb14cc2d349fb81ae02ea4fcc39b07420d9423349f789fe15924fac4a70a05036600b80d893e70ff47a649f1939e169a4f6c601052e09aa4edc5c713b527a6300829704cd279e173808905c1158e30b83cc83eb07d40c74135826a158a4a6c7c9080625324d2c9a5163a037c5d749e39e7a2bac06f8afc93c3107c85c49df814a3d324edc5d10185275679e8af293a33f4c85c49cd88d625c41cd456987be0f7474345658ad21594257443386d6040c21949c789ce030a2bdc56f0af6030a06cc01f01b127161a18eba93870a6403b90d8938317142e780c2937f15d42c380c2937702248c349b38a66140c04489ac93633b3417d49af8996270a4d6c94f0a05269607280db1991268e5bd80db193d26865b091c91c05267e5a680db18e5266e7208c9707ae38f24cbc555130f185c2ee495b8c5e256a4c1c89718a10bfe17f82c905961fea4bac0d9017525567048215190920ae4158e56929f23dc0a5420d841a346249ac98d017524a67a1903e924f0dac3dd491391ee2406044814a9137027c06c48978412083469f48898b6a16cc7584887896612d4667487d81aa0fda42cc0351269021601a81bf010a310a415c2151939201e10a8e608fff0d0c0f347e7876a266a3e3c3b510791ef6481890d076a2452384c7090f7a30bc0d88db68f7b06cc0df8bf68f77139c1bc442b88561c623c8ce251c0216d471347799a7a34ec2da8d1085df01cc177476b837a1d9e0dd8c408e8b040c1b3807c83fb07f410481f118f907f664681fd1b991c265eb8d2f0372339a37bc105020200a2054c0cf01511bce0ac83188d8f1d144d88c4c8d0f227c44583b5075e224a311cf6109c20e6a310cfc90dee3be2306c76d0395182614f80ba84030ecc46f41d1840207421fcc3f901a203020a3c039028d18166588cad07aa32d22ffc6d71a89154e2a985e18bc2039406e8c4a8bc32c8c06f8b048aa747b4596404b8096265a262c04b098914f60258dbc8a77012c4aa4533809625d2298c04b130d131e025882a8977012c4c1447b8096188223cc04b1f7111de0258ed488eb012c363413f809604fa21cc04b23bd1056025910c87fb012c29d43f1809614ca1f2c04b110d0f360258e6a86fb012c8904343809614f218cc04b1fad029602580a4860b012c3b5425580963e92026c04b009907d602584c683e7012c379414f80963c5a0a5c04b0ecd031602580c4828f012c76740978096025a061c04b0c1902ee025814e812b055415983fd1ed1020e0aa82c50e1100262a98792800700240018082812712441ac404b83e6024c0a58a83068629c423a814708f629ec0258a75074a02541988d670b12286452784d1098628b40c88892812b024c0a58a83068629c453d804b14ea0e940a3847b0b120d345278d67143222242688191098628b2025ca7b138a025402590c515160e2c4e281f5217628cc04a804b218a2a2c26b81b904aa030c54780bb05de286418286310d9e40fc791803314be08dc4f64305a17628cc04a804b218a2a2c4e28667224d0bbe772803520290956049814b15060d0c53880bb012a012c23d8255069a3b644808a7b074a29d485d90c5085e22aa12ac14b21ae2a0a0c4c49d09a1052e0c480c383e615f412a89ed03e62a0c04a804b212e29fc23d8093118629c41f290b514be15fc5278095009642d4302847902960bbc06187c70452155415387e7056a1ef2177c47508f20fc44a6425583e615f48808a8283eb01cc038830483e7218c04941efa04a05e20c4ca8f22020f4486989ec829b00c40c98ff2825b08840be40c3817611d43d740bb825a07bc6d583cd03ea)) (q (ReplayFast.packedGroup 6 0x27c05286c7015204042a1467b842e00a43a284670cf5150e51b88ae8867022c5a285df00da0a1c2198abb240510ce610808b168a177c036806b08660d242068bdf017a0e6c123846307921812219c2871842022c5a283450bbe01b40358bd1017a091c219855f0a8627748ab4433850e085c5a2802904da016c4ba8a71020a28dc3d189c9116e141c671843297c3126c7aa84a897a3085c5a28029017a091c3a291b508ce12dc538839c8bbf085c5e885de97af0a6c17145df8bbe2f5c10b893500d601b410b898d01162f8414480cf04ba072c30183190182358a5f2ce7703fe376a5f0c2df050e229c7aa84a90a052f5e5eb84e1038e085c5e64bd780da01ac10b808b0bbe10c404b80290ee626345eb807c97bf10345384bd787263bda2efc5df042e2f5c5e8c4e117a12f76301825d03952f5e10b83e50a0626f42678573179a24040e489e723120a225e8c1c7179b133c4d64b9797820e0464d45df90c622d41a68345042e01b404584cf07ca16142b98503095e26cc4d689470a86051c2ef845523c21bb22a1c4b71f8e41642a18247051129c610b8287168a29c40144b83818210c2176c2ed052b096414a80ba96e71b1c4854ae7803e036436f8ae6968b025c04f824683f707ec10881f71bc507ee69381fb19ed22fe2aa8a008ebf23b445f88ca8d8f1d7c363497792ee100c3ea4b43834e034a55ac455217124ae40e892a9443096404f8a2101752a9e61c8d3b19823a646dd8bed1d5d29ae0a48ab4824f049c09080ba9167040c21a47838ac229aa04fc09f0f051e2656885088c0b22cc30283e1154d09be3c4826f0f152cf614a812105c921be13f886e938f14cc2df850291f7271c47d4b3789c60dc259ad12509461da2215c42b098d2ca645487990502212a47dc7ad050223ea3cec27f04f61e723dac27f04f609c43da4b21889e421258ec01508cd271e13f827b0f89138e27189c68de31bc41bc4b018f7644641e640eda2921ef41bc89cf23361f0416282f10d26190c07689bfa35e1faa076c0b101d925f627184e7137d0f1e20f83c692af25f44ab4aa9a26a1e12432c1fb042233e23e1c8650f862aa447c4af18ac60a220fac3cd03e907860f0802895d3085c0a548ff85aa0b2447f4ae7878e1bb2487c403121d2b96456885504fe1e82571c5610a652b86564850095bf17bc7cc4add91ee0d4a56cc6170bbd2b5e7298c39021a330256acfd313612b4e61f810d198d2b4604484ba959f4664566c843018522d61f28504823706b450c83050235149e3d0852710a91dbe2b0876e90a322d44284acb8f4a0a0442e4ac989361342563ce8907be32ca562ccbb13792b0e359844b05022fba54bcfd31d9922d654b88b504f21e72560c24914220912169c4e91b8e0b4c0d649918fd6100c4c84abf81d21fc255ec035006e2f0a55dcf71132d27863d2840311c9127e0ab849e8fe327341d047c7873627841d047038e060e8238cc159026604ac25d87188f8320bc3e38846827b1fc409e47778eee1f0255cc7b1075d2ade04489c093e30a6c4f84ab5828a04aa484c337121113ee21f84fa834706c40d14431842e10c21f3c15307cd203e407918c901b0b44406480f8586203a28bc6190a2d25e61408d8e8e2725e46ad44db85fa1c4a1f3c0cb07cd0f9626d83e48ee7085c3b9476fa30a1dba559d173149d01d66e08e931b123a9c03a8e9e9563388c60683811c392ab676f818d22d5083e1078211192926c61bd89b08acf159c7404949939a11ac2a289f9095d15a6556856912912ab673f8e8307c232ba555cc8707a6383a43bc8771c251c0e381839a948f225c7fd491b948e0e6a3f8c91b0fe12aa614087aa954f0f5c73e48779c1a0e1c70a48658f8621923f9c0150b151e0e05180ba8eef0a043bb87828fe31f1413a87b68f831fcc3f8478385021e0c3e047f390ee0b34159887a8fe31fec3f887f2954b463c4bf42f58c260bd2160c2c111e50b4e1508246855f0abc16942ef870a0bba459ce871cf61812263c0a5098d1e0e159878290bf203445747fd91661ff4454467990be19e2406c80d22ea233a551cd691a22064c5bb49fd93fa232a550c24505b607aa1b9c07906e52a7e2d88ba895370a5c10c84148e3303fc38c46f385d21bcc1714a9987fe3f1c548431985d20b8c895825906312a464698a910f452a5e14082750f352a563d1840711a52a4e159905a8ffb0b343fe4a91880a238a4fed16311d922fe15a88be926b0564035806d12691c6638c80fd13f9203616382c510192a3e61089c895172a2c0cb819519a52a2e5928191166d2a265868c5f03263132543ca87148b291419c83351c8d2a1e5bb8e51066e391223dc149113611ec1234a8588c20b8216ec2dd05d109a68e1826895073c2c5b146f7931a1bda241c03909052146428878504ee2132540c19703222cf24d3c157134d29fe21d88e694fb10e43764a7b8f422364065843294f301e401444338f4203bc46343238c2616e47c98fd883bf076c0ef828886430c84191843294eb2f740da8cec94e706ec0d78bfc902f052403e80d290230b4440882cb102d29c603c8974857b0af44084a6f87921bb2407c2b10592203a536cda9183606c468a4a6b81a600a405d80a304d529a66308a6917f606bc5ed4a69836a06ec6754a67848e3f6c0f54a65a10e3b02531c0c901dd) (ReplayFast.packedGroup 6 0x3f7c20882ec83e701d4045806f226e0a1c169847906e203a430d840b0aea3c544ba854302420b9c14e8109053207cc234848307350dc6169837100ea022489b8649050e141a1b8c47905a60a1c03a91370ba20dc475e85df0bca146c24186499b8e053a2efc8c306e30b4c23c85d1045a0a1c03a91371fa6177c51f8be114ae119c1b880cf14be255c55345d1845a0a1c03a808b1fb6192475e8d4d226e44b47ee85d08c9301d489b8fd30ba2177e6e381c7029d174689b8be102720dd417d88db12ae058a23cc2d3050e01d489b85d10b1e11e22e8c0890c2e0b6c2e290d903e6072a23cc50908f20e6426f85028907072c51f8bb888f30b4c03a8287043208b423c82e708ce432c4ff4479914e3d5404591371fb643648c881ca85a7163c23c8075011601bc89b8c5b05a6091c01c8305090600a408f80510742033c7e988db12ae0a8a169c479050e01d40379137043a2aec2e88463019e236c16984168ba301d489b806f01160a1c23c821d157617441d0839b08ce0d7c4618075050e11e489b806f0116087455d85d1074227341cd8467084e25d42af858907e917467ed8a67226204cc24e84a308c63d540d6891b08f7146c0e5447980ea11ec23c858f8b1203a223dc287011601bc89b8c5b011211ec123830521a2120c0e580fd21b111ee30b8f7108ea07cc06181cb0abe0a7c4ba447980ea022c037913718b6142423c824700720c14241802901fe047c0288fd30bd511e603a8433050e229c045806f226e087453381eb08b23e1489644598a123f4c52b90cb211510ce2518502878f41b448543bb957e1bb21a8c9bf01621f02176c0e9226e06248c88f850b0a2b8438c8a56852b1d9c23d876a83bb04e43f840758afe01d2082c2112371040e4158d10819f1b9c3248e850716309a03bccbf1d560f647514075868a022c035806d0bbe01dc03a81050512085c1a8853b019e3f4c08180bb04ba09640e584a903ba180c5f982e305c211646bb41dd93fe07741b88603075d033e045806b00da01dc03a81050512085c1a885610bbe033c1a483a1052a276c2e3846103920bb417042958bbe033c1a483a1020a022c035806d00ee01d4144821706a20a543798bdd22550a5612c8b3d0175033e045806b00da01dc03a81050512085c1a885df052a033c1a58a8507410d4603d81c50f05033e045806d08f201ac1728935136a033c1c783c70dd90a5614a859f03bb0aac0ee8a78820b01dc116807506a2177c036806b01160d141368c21050e3f4c10b8433081a157c25b8d5b22ce0eec0a4807b17c2161c23282d9136a10dc20f8371071e10bc08245878abe022430b894701851196173859f140510ce10b8fd3050e08b4036806b0116161c21982d9126a26d422b8f4501b211922c3c2171d9a040c5f080bb01b20dd22a1c08913b510ce1438c2100da01ac045843305b602247a285079df6072a219c2171fa60a1c10c8a5d05ce02ec4ba80d9014a10cc7f790b908cb2f841bc4433871e133c2b9859f1291040e081837280eb01dc15685df00da0d1403a8289042e10cc23285070a7710347e34507869a09b402d85070696251c0a7839b038e2fa453d446598420ffc7e3834b07360bec4bb44338de60b8c5a1881680eb0d14036806b011601d410b898d0866103425b868f0a7601f2219c07500ee08b410b8935018e0a1c6108345055a177c13680d908660b4e0e382d288670eac02d84330a861194292c16311b5119622586b312ee03ba03ac07700da0d1403a816b038e1194206855f096e459c0d381ab05ce185c292446580ea01dc0e38287045a01b4035808b08ca02ec06c82d385a6053a232c1c702d6286437b8597029d07d642084030efd01d60368075029201f40fa821701a907d603a8149050e01dc11685df00d6022c4ba80a5086607d403686a90c0907d6610846b0ba202242e381f5039501d61a28075015310346ad4075850e3bec1a2806b00da177c03b8c21011602ec219822d0152150c1988217020600a4052846500ea0d2430240a981161b7c2ef8077184210cc116808b01520d2423284390c0902a603b808b10c602a203aca5f12ee01d2054c287045a2b9a03bc06d00d6022c10b80a900ee0a242b08a210b1e02ec069807b00ee0a240368217011601ac05485611442163c05d80cf1706161a2c7c149038a09aa2c3c06b0152022c036821700ee0a2451081470d8e30842ef84331216150e43182fa87670ecc486447b838219aa03bc06d00d6022c0548217168a00a403b80bb068a0a1c23d840d096e14ee0e381ab0b0a14961fe89bc8867218c1cd42a3949a292c0df81c11a2102a6036806b011602a421880970182085c035806d015226340458431043a0a8c2ef8417012e00a403e83510ee610dc1a28fd304da30841438a7117be2f8425b83bb083e0dc42308104882f2ccc29241058ebe232c47388ed11d6163c20b86bd213d02a62ef82170152040630b89470bb902a621982890ac230840458147068a177c7e9821700da01ac0808349081a161c05480290cf6041429d8b3704b2422c3638542820b11ac10b881700fa1b7c0828ce30872266a33dc3a10e8a119a080c4331842022c0a382890bbe085c036806b068a09b402d8fc7015200a433d810100fa041451b89c90a0e217c53d410180f214ec12c86c70546150a054cc21028e))))) (q (q (q (ReplayFast.packedGroup 6 0x9d222ccd39032e2e8a13ac7b508b21ea413a87a688b30a0413c88f084f7158404c817d04e207cc168832d02d2133c0e281c904f6052c2bb80c51402167c51882e30be2065c19fcceb036e344a13dca0f073e158c19681c504f629a2168c17d1ac2341c0e2873884e30cfc138833f03e6133c0be80991ac205a41fb81c907e238c468388cb11d61854168433f83e60264169833e865b2a04196433f82fa358419f8561230a133c0e480c50296167c17186791c050cfe1cf8a0f0ac6071413d8319115d0b4645787a31196238c1088215139509c613882d10f31026619f856d013207cc267872b08b2122e2a7876d0295116604c81f30e560cfc4e4873f23861c4a19fc099115e026419f86170b16157c4e4433f867e026416981f3099e05f44e483f711da152c5b78d651a190cfe04c81f3067e11644e443a98f62198219fc3a9067e07cc2678561141e052c1cf8099179a432c219850913923b7c4b28ed703d246d48458bcf15650ea619f81f3099e1584507814b073e026416989c917a63b7c29d8ed7067a2ab473c91b50352422c55984ed179e248443b88da84f744ac13086f2813302641d4827b0131118e1fb819318b9116619f8bd31dbe259476b8aad216e14542cf80c48133116404c81f311fa122c48b87250d221b2c231891489171ccc2a7894708d31db406244638c2a151c48b84f7059616e42f7870e88b3026422c87af0c2e162c2af890e88b302643d781f3141e026447e8915122e055c27b890f0cde3614288890c87ef3af489f8d5a813305c404c821703e6133c0be83f10c06071c28a876d19c2005428185391a1644ac51e43f18aee15b41f8409982fa07cc26783f702e2085c507839f0f921fac161909f19fa1a4c34886630ce206640c281cb033e285c0e18e3909f21fb43ea894f1aee118404c43f782e205f42f08273a20a02fa0f9c1f310b60fdc0f982d302fa09ca1fbca9503e70fdc43581f307ee1046208879287ef07cc1fb83a987521eba1fbc1f304f709fc13d87c883e707cc0be845904e611a4435919102fa341c1fb83190c9e185c171829306e2278a22cc1f302fa09cc44543f782fa341c8c88463073e0f1e718864f079a08541a181e70136323a139c7e91ac107ce1e3827303e50f1e1e381f3911607cc48143558cde17bc17a41f38f9a05f40b881f30bc205c40be893f05863de467e43259dae3af41fa83f7099644fa0f9c17d091607cc429845909a2130c28341f3891611640f9817d08c646440c484d10986222c23c85430f9a130468085e106aa3e9c1928d0486ab13042b68577141a12dc06887870aae14c41aa4543837e1c5a245c48b08b205f426884c310b6141e54a8d60891707cc22c84688907157c004446982fa118c13983c782fa11a40b883c688c715b42bb8d072322031476e89c71c5d0fc60a583f10aad116622c817d0906118c3e1448389061fa45404483965a06543f48cda88c70b4c231846888f315dc2b6919109a2030c26189c7166111a620387ae88c705f40b884d1098228d222cc3bb03e60b4c2b685772322030c4e3818902fa155c2e08294882309f444143c796460ce468143c3898213421ddc88b04e7101c3c9427184e609fc138879a84e71e14139884c865b0f0c59641f383e6283c1b8832c87530a0447e43719592140c26884bf13810cb61cf8d7703e60bb68e186f285a309e4452425d92aa33f20f9c2d102fa09740f982ed0f32212c03088aa85db05f454a831884bb0b44564839f15b2140c0be8295053a0974483833905450b461698ac9073e2b64281817d052a105c16881c510d62cc454581c1091606f40728aec85a305f467987c305a60e7c56c8ac90312134428184c30982105c176815905a22a1a176c09f05da079c7a38a1b05a22a2c00443199a0e380c1088e3085db027c0f442d396521e74554429d980a33f40df8e0684bb2c8c5b081bb15e507ce5918b6116de084445740fd8f620ea206bd09300a101de7a285e480a3218c2bf805080eb0e841cd84250f7501462c7807500de07cc7d98289226e035c03b80fd00a20dc42b185950b2e16642cd83cb035a3cac0e5832d04ba16241f640fd9fa603f4169829d23320bec4ab81c70a490a762b0856313b616542cc829c85a7185c4ec8b01073503f630b85dd135616542cd8b0103d20e6c17d8b7280ef035c03a806f03e63ecc144808b226e01dc1b882d30c9203f423180cf11b60a8c4ab85e51e8a38ac4db810913f503f61d0839b1e8a13ac1768f7308ce03f489842eda11a246c4fd42d38512072c782825d0de6105c36388ae80ef3ecc02d8fd300ee2b54169895705da1bcc12c83c685db0a8c46d42d387420e6c3e390b91fbe115c20883ba80ef01dc3798bdd063101de7e98417153201dc23180ed819e236a03bc41704da0e6c03b84a9027203b4457885f020501de1d0839b04ba095c05d86c71236109c3de897d0de201da06bc1f3051201d489b80d705da0b4a1b8c51b17f10bb686c81c70b36158a169d191029e0a6636b81ca81af01d403781f31f660a24045850905320ba437989cf01ae10e420886ec853301d42198509114e01bc0f98fb3053244b428d8f7313020a761e58604853301d4219850900de07cc7d991371fa60a6452b829d08b2436214ed08b03d21b1c3de892b115d0a66144856100de3ecc09989cf222a) (q (ReplayFast.packedGroup 6 0x25940ec91b5155a0dac276876906ca033c293413b81c600fc4e480f397a62142071c03f01c62a0c42d40e3869e133c01f8217038a3af40e48b5113923b7c1928aad236a0dac276836511b5019615f8a0f02d606da01fc0f302763cc401f8099057e0e7c50780e304a61cc403282670ac621ca133c279013200fc079813b057e283c071837100ca133c79882530e6244142848309012a099c3c9427981e604ec04c82bf141e0f1c07142678646267a032c2bf141e038c1b8833d099e0cc479882530e6244147758117042e2f34269826717b62cb46758d331a5634e40168071070201241d283590d5a18bc032855300820252133c19715fa06c45a6413b81e63cc401f813b038a2fa209dc03f01e63cc44c1811723861d244394117865a3582079c13b007e026415f839f141e099c0b481c5053a2f3425184df022e3dac07981d50ac60884882881d1c7d045e09d809904ce05a414e803f057e283c5e684df0946130c0e2839f0e6229a41dd82790446045a1ddc4df09fe17642b18689027909e60b4829d220a0afc5078bcd09be128c26181c502d2283c13c805703ea0eea133c09904ce04ea1e3c2530395099e15f8a0f042e072c0dbc29d09c22f3209dc0990276071401f8be9036e08e41cf8a0f04cd04ee01f80991c2204ec1e3822103a621cc6ba819517150f1e04c803f078e281c89d81bf18490f1e0f683c682770a5409d83f32026100472f89a50f2e0b2c3c5440188023f9a208c511110110064ea81c113450fce1f9840103822ebc0ca8d8a88032dec0ca8d6a87e72bf40ca8bea878f348474081bf09662bf48fa8bea836f06dc1e38dc3036a397a1e3c1c10372369a0dbcbfb188206dc60c433f867e290c0de81b31b4d0cfe19f8d42875b003455741eb8e9207aa1aac1cb04cf3dac2b0856304ce44140a48a4e8633283c0e540e39e620afc124804101c50afe2b68577117d0a765648add0a0509e656086f484e3139427480c481e7133c798816701e63daa129c16b142d07d629d83f683af28745248c10819b033414e8a2b1a1504ee4cb860106a5045e1a78ebd01e73b7c1dd40e3a20a474a070c4f712d9033614e8a270b79025687180bd00321dbc0c7403f807e02543f687eb09ee44143bf82d508921f248cd8adf1e7500fe04a8271013200fc564850301c20a0407282790199038604a803f2222038c27b8ac90a0609c47f080e1047a11e2070c0e309ee0382071c40712d503865b68e3700c203844b5893f07b60b2c1aa403f812a09c404c803f0502038c07280df04f2012c066c0cd12a6254448e84f71dbe07544d28223125a0afc5bf40cd85022532025c5090866140c4a9894d123a3b7c0eb81d51dae0734496917f07962f3c411403f899e02541388099007e03342a3804b1fc203cc08b910504a613dc42382d50166268437d8b0b0276118c2a9404b813203342a885770ada00fc267809504e208f411d821713ca138c0258f1101e60e6c19e804122ce455c5e790e28097342c5988e07035e367c272804a819b00fc04a80cd1fc2045c882831903ea211a18ccfe109ee094e42481f58166321a08bcf310aa606fc4ea40f3932213dc2018992819b00fc04a80cd129638547889105157d033601f8095067a010435480cd096e441482c40cd9322100c4c984f71c6e0f6c1e88e331c5a0eb484a403f812a35148c380c5007d025604c83530abe07d43f1809508021f3204ac1f501320d4c2b08271012a21c43e4409581320d4c2af81f50fc615843dc80cd0fd6156c30085550c2e0c646bb8997086e0ab416f82db0efe466c3df87c901e618548ea8117012a094c03f80ab039a1f5412289d91e620f144a541f581320d4c2ae81f509a100fe0fa850309be133c01f90cb1e6e0c8c8c38099078e35bc1a7910503960fcc75e8edf0eba284467186fc878f432c79b8323230e10cc4fa83bb87520d3c0e58057065d0c8e79885530362275201fc1f50a06432c2198d4513ea1424191894b1eb62f3c82c803f14b50c8e798833d008242fc39483230abe3152191cf5107b6250a0fac27101320d4c2af856103ea09e4201892483eb02641a9855f132218042aa83191aee265c21b82df05b6253430a81f501ba0f7c5b741f5880607d404a8938863302641a985610abe156c30085550632085c4de84ff09be25dc2fa8f310d5209240088aa0863315547a8894b0aaa010434f8f7b15b213fc16f8eb513790b46288866e84e31e4c1388407111509c6138879301c6227c04c80090abe17a41a988931142144427b86110a3e1b8434c8da3110509c61dd8271113d0a3e28983ae84e30a3c1388b62851f0cf4004827ba386356a138c79304e205fc01f8f1884e3026467f879301c20cc40f682711126144413d8d5d038a296a13dd1f70cde220a138c5e9001107ce1088e00813302644358099082207ca137c86f04dd07ce13d827103e6133c0be809910d6341c14785770c2e0c6432782e305261ce2147cd07051e15b44c18a010a66085c00a428f873e283c1e3427b813209ec208886a84f70264435827b0ada151c13881f3099e02643c9871b113e220c147848b11410a3e0ab82c309ee0c8c2f7866e84f702643c9809910d6026413d86170906162a13dc2710132220c44f88a10586055c8ea84f70d2219bc36585ef0a960a3a138c85b0133026413882d104f6) (ReplayFast.packedGroup 6 0x5641aa813085730ae446945b38b662f1c56945b3993e30640878e5c8543185c2d382a1130d040e08188ae876f24fc164882e803b056400e42b991b60edc47542b7a2f22332107c80f056e0ae4107404b8686012c0614497a04e233a247c497091e13f22d3c5fd0c0617722d2c9471aed164e53782448aeb2aac708456796f20f445c043b39c1a372c70b8cff03fe0eca2aecd730322347a2a9c205115d01de03b81048a8723b422488088a83367468481b31c6514f68d48846854b2034152451f8a3e200c16288c48a3f0b0c167881e854b147c3fe41fd83fa0a921b9c42706e50ae645e82b910010ade15b820e8a7720bc4b58967127e24c42c982908767242c1d98914885b3fbc7a281ad0b4210b2298c38d1f45080646d820111d5148677a825b06dd0ac615882cb10f50c8e5c78b85070a2bda09acfc7026907ee0fd83228a3f23fc40840fd863e03f221fcbd9187a08545e2427585963e6209fc2751141035606a8d5a802b005447b813e87e70fcc41a8849087e21120fbcdf11ca607dc69d45139cc239641ec8c9e8a1f21c4577450d8082474a27cc4a309f1132e2fc84ca85df06fc177450782aa25e227cc49b0c4513b622a89ee8997180c54d44c98c2e2952245c27714c511f6286850f0c390c061808c1e8887071c0f243019b5a06c468c420d841a29d453640d58292035215ec371230d04460f3811302222efa0edc1db0c190ade167880f056e206212ec1c70185084e1808ad683cf3214702810f180907960fc80c281bf037c0728b148147079c0f280a31e91083e40788f3057a22a2106ca7314d908161078443040a08346264205840e081462c420f84ba083c6868213189507ce0f9898f040e082c68841f3931e07cc68144438412080c1058ca4883711f4380841b18a50fce22183f289071ecc201891088fb327c4038d1287930f4c1ef8e5a86030f24180447b98a234dc1ec8d3e88f3027443e429784b60a5c061446397ca347222cd02502e9110630c8f14880300c403143f392fe11044cc43ed8b3e0a9a1e4c11102262f121e2c3c50dd90f1e05f8be2877711f4566430787920c1c12343a986aa0eb2069c6750182034c04d826a858325044b782cd10610abe16086f90db60aba160c6db05821be21cfcba90326361a1b8c5fd0e990d662fd874684f309e46ea4117822e13421aac125023e02ea196cd1d1ae2064c5c340d580fa0352179c4b5204a05ea15ac2b505e50c8e6878dd303fe390a183c3fd1ea10b461688449088e2242168c7fb088a1fd213dc27b23a90a862cd853c853b349c5c881931af509ee790852084f321948d541059fa63af423d41038206041469f821318a107e627482a103f211d213ac4490fed09be4fe826f12a60b54411426f85960b244244267a03e16948da42538d0a1772113c09b082906de6ef8b88835738d471b85b31c6503ce07987a280970a8402540f3919609dc45c40e39136182204cc1d300c902565b782151615019613a826f0a81009e074802680bb0e1470d404b89d2169a01fc1ab0395009e04c8027057e283c1cf8065007e072c0c2804b02de3dac1e6860f220a1e8c8cd80e28097009c04c803f042e0a7402582bf141e2f3426f839f00ba13fc2b188511562236a02ec0990096009c02e808d02b2019415f8a0f039600fc10b829d179a134c26785090f460dec184809523a63acc56089d505ce214414589291b35017604c804b004e019415f8a0f039600fc10b829d073e0d3c843808d1d7a05642b18a4f13fa38fa025c027009605fc00690131e6205bc04c803f042e0a744dd8bcd0946137c1d482bf073e0194267834f210e13241a989b30c1e44141aa81cb233606da025c099004e00fc10b829d04a60264013803f042e0a7403289bb03962f3425184df07520afc277834f1ebe3af42c3824b220a466c560885b01561e8c475804b11be0a04168402780ba009c10b80f301320f0c147413b8502232a08bc4c1060d03ce01f80f31e621344261811681e704ec01f82271c462e8c8d090131a72065c42983071bba03cc3584227807e234c42d911d00c2377435880f316d104ee01f87850f3e26fc7118ba3032e065469c8d811e623774183405d80ba3cc401f8217004e02642b3813b0a261984708885104f2149a09dc05d1e620d3c26080270ace05fc007800d02de00fc10b8099065e132411383530b16183c84391c301760fb40a887a311b607743e384a9030a038e09d88cb0502216a02ec03f10b6009c02e84591c45017604c826701c60cf401f8217051e009c3d1827b119608041408d07038a07b45b48e2f1b360174259817b0cb218dc81f8c0c84f700fc47540e384ce038c01f8217004e02641a78e111ebe3af42f282790ace149a13cd1c306c22b12133c03f004e045a071c03f004e133c071827907ee0c9476f8aad236a099c2b388da84f300fc08bc11710b5099e1b2839a804f00fc54a8027007e094e07189c881db36643628c0a81c70cf413d4027807e2a5404c803f1392157c1a984cf01c6404c01391c3011a0fb40ac89cd01d9089e2a8822713ca3af4138860c804f026401f89c90abe0d4c88283a113f227345288026836f0aa40c2813b0f46039406f8b0d0eee232a09dc85b0332199434a82f91195038e01f8a9501c6133c01f821701320d3c09d81c51d7a07244e48edf064a))) (q (ReplayFast.packedGroup 6 0x334147806d84023832035c04f0072008400480d7019a22b2027c0390042218c06b8b5080730024010801b10c6013c01c88b51c21013e77b88b50be900e601c86170116006c69880090a0a14cc2af89768073002428440218012008483c85090a0a185c5718be080430024010801b011634c401c89771f8e04f201cc26d0036013c010800910c6424c09e852700723f1c2b08be9052a071413282230b25013e010826d003600240459093027a149c01c8fc70ac234c44bb8be9052a07141128264807f14dc25b89768077006c03689bd09c60352010c01b0012218c045802105f6033c1368fd315aa177c1b9832501761f9410b856d0aee031456781c90eda036429c82648043218c17d80cf04da006c004808b1fa62b5484987e506e602ec6988a0f1586072c0b18efb04c20b4c2b18241048a04a4527401b869a2b2489b800910c60084280803b00360bec1ba85710b06033c421851b018500ee1a691370ae2160c01f804d21262b2400480210a0216244318b5113c63f4c01d404d9b8e097200dc03f069a2b2400480210a0215f443190930b12006c045913700de149c01c811b085d00fe849834d1592002401085010afa162489b88631fa60dd417d803f027a149c01c8417048207540d6403f819a00ee46b88dd0f42234446383b5093d00e647d887f0f1e09f44334021869a3e04010834d0b0615f42c48ac9226e0024431837505f6424c01c85dd0b4e166c0d681cb082e013c46e88d11e964564124803a8073022c004834d226e15f42c1802110c62b241ba82fb212600e42b88589031201bc4ed8089038e3ecc01d864712463d346b7842f15c900ee0b18a47115900e624385db0bc6191c6e3852480430d3456485050013218c7e98009069a44dc2be85710b06008401c919108ee12ec2cc85ea8073218c1cd89d9061d0086004834d226e3f4c431802100ea00a68c88476804300241a68ac90a05002610b808b1a62218c010839b0012025c01f80291592464447b84bb08cd00a60458d3110c600841cd8009012e00fc267846701ae17c2010c009012e00fc7e9808b07260c3c01080291a62133c01c810108cd00e658e856d0aee138a014c03b1fa60024010830f012e00fc0458d31099e00a400f836900f226f447b8b1d017625d4233843913b6251c2a28259141d00a60458fd300120c3c035802100da00e443191190f7600a406280a50dd900ee7e98009061e008404b803f011634c401d4021894e00841bc403b899e356c25b80a10f96157c7e3846713b624041448a0e8013025c004803b083e12da01dc009012e1154431839b0a06432c2538ac900da0352004c0f9012e1154431808b00120e6c28184a3094e2b244ef806d00d622ca004c08b012e109c05d804d0012424c07c8455007e00e406b82e9042e00ec06285510ed900ee1228ac11135002684980d7007603e404b8455089e10dc01f80391fa6218c004839301c6085c6ad84b702920f043b880c5049204d41538ce317c5038e277919b011625344c880e3017604246718f3b0bde14447cc898881c7022c0a484350866277a004c0d7007603e404b8455089e00fc01c8863139a12dc00489c9082e03340e281c7018a157204fc3e50a0500ee045809710c63f4c01c803f089e115407c80fb0736109c026836506ce273410b80d701fe422c1b781c5013e00a401d806d1ce2062425b80e3083a155c10287bc81ff035c4319093035a0cfc42d813b0ae903ee84985032196461c1f28a69018a09242a940f9812e115443184251a8a0e6a04bc86307320e8426f850310c60e641d0809701ae137c2cc821713d6185c10b80150b15025e7e988630bd644dc01083990742137c06b8503099e17c201fc039139e3f4c431808b01ae00fc04b8efb1f8e29f40e484c302d20fc204bc9cf012e085c0958a6b0b7203ec07c873f0cd20fc48c3813881f3356c53e4097939e025c07c83a10736175c09090b905c63cd42ab40f9a1fa12a48774097939e025c50781cb1386358c8654097873642e418c403f81ae00e44e78fd310c6022c7ed9093042e00fc10b909310c6022c77d81c50986072404b84c3009e022c218806d09a1025e08f812104aa091415f89e5018a139c1cd403f807e047c16f812101f2072c25485030272007c04b8a0e81f33d14865839a812f022c4af822503a617a201fcfdb01f229ac124823f0a7207aa01cc0d70116025c07f803910c605fc10b860f028e26ec0ec806b00520a7c1fa8efb12ea072c01f899500f6121486543f5842e0fd427c807b21961594242c4bb07310fd612a82bf04810a7e10b8039131a02f209dc13b0f4507664dd8217007205fc0458097226e433c15f83050396090414f90d8828f183c10b808b012e00e47e988630736051c0ec913712360c120ecc039042e218c1cd814702fe035c07f834d00d600a403d84cf137a27941208a0f03b21212192c3251f3a0fd2307c2170072022c04b80ff10c6218408f414795920da40358028823f0e641d089bb09be140c4f589c081ff3f4c431808b042e19d404b8147060a03fc08f85ea8c1b2eec5e481b3176d18264a281570fa917c630b89eb09fe1fca22cc4b508b117a625b89748bc3135450445df814a1f2a2e8c03502ed01a601880688b7b05f40bf800f21b2086c86590890286359a2dcc46102650d5623085e28263) (q (ReplayFast.packedGroup 6 0x24e40e185591f8613c4279816507cd073639d8fe90b0e24e2073c7bf02a624ec8ea86930c86039a0ccc7bf1232032443c815312764754349864300c2039e05980e6831723d406b82870f7e054c136893b125a47543498643031606640e690c31e621bf448c80c904da464a0e6c0b3189906663df82871232032443c826d127624b48ea86930cc6190c34c861505d602ac787821d046a039c5098cf51a3201844988077126e14440cc824f0bee1c3c2c284cf0b5613bc129893c83171efc47a82871232032443c815304da24ec8ea86930cfa190c39d81cd0156039c030819312623fa40c589390be6161c38784f7127907360b788f5050e246443c826d0afe091c0e68251030a02cc54442a790f207b417087bf103602c45ce817102fa02fc62640938092024a14fc6a9001e004459a404f82ae013a035c43d00d509c630c82708253181c0944291868a2b6a0eec70303b9076e14d8a1e81a705b40ed4025804a034a147c14308550a3610b83ec84a7085c12941f5881a07d2138c599236509960208ec283f30f5458b41e7801200540f390cb04ca26ec13884e102d60a1c47b814f0c2e2b442cd81f90b4643642de8ff7001e007c90141e783ce009a138c4e102d6071c86588f71381099613281e70512009a132d07902d6432c4fb91c3038e071413586170ac6166c86c801f0829079e0f390cb038e09740cf816b0c2e41e47c889eb018616342cd88830fee227c148887883cf162486581c7038a002423b85c503ce4364007817f04ba13842828f91173a098654586ee83cf432c0e3859b08ed044608881e7181e0434648425d82b2096e004808c802b13840b585030b7e172400a4241916a14148be84dd08ee0896004802683fb133c48941d383a625b20f7d201113d07ae1a887bc83a71f9c4c44037806200dc58a41ab996a074c58f81fd06620cf46628cb70092089412081eb03de31a45e58efd0c4a187c0d541eb999e08940e98b1f03fa0cf465b804906623cc462c888703d63bc212ac347004d09060fe834703a6009a112c1d303fa0d1c01381d3163e3cc462c819303de31a20fec1d3163e33140fe8ccb06720db462c822509a246443c684c101ca32542c2823f9fd61a1a0feccc503fa0f0c65b41fd8b12325411f81d3163e06540fe423f83a62c7c5e5833500923bf4312865d20ea07f2112c1d3163e064c0fec7e918d1024e039802d012644e20f7c1ef05163b440e98b1f038a072463b81fd00160a346528213199e36ac62c8031110e08940f686c51795089617082e3024e16a45e585311999084e2618169004107be0e28c7717960724261821703a62c7c01081ef199d07f612b90690032161423a41ef8dba33120f5c1bf179501a6072819700d1076623b814f004d074e4318cb483570cc4775833d197a3d4c65b419d94b234fa0cdc2130075024e34e861f00920e94049831a8293180c88f9118828f06ac7048e050b5e381a09dca7f11d904e62c18571140104d601a81b1207d017620c8e2700ba302a095c2b1109d04a62fd825b0ffd048603081570c2a066c02741159dca196431b86510d3a00d426a807306b63df40438413216504260d381ca81f7092c32040af821a00ea056c4b50062082c0cb81788017002c0568de6801704246ac80fb16be011c08a8cfb032600c40058df3066a378c03386250c4e187c3298f531bd63c1c6fd8c43180502b66f1800b00bf0cf444a400b8252378c02f837b02123564023811519f6064c64181211bd6002c6fc8395180637ec0df80ac8017320c02f81211bd60bf41bd81091ab2011c08a8cfb032600dc0af8c0300e6043c04086310c66002c31380af080104861bd81091ab2045467d81930722048202fcc8300be37ac6f1830b0d520d1c00780111bee0f741e98df9166a37d202fcde302123564023811519f6064c6418df30616017c19883471bce3d4c6fb895b0d4904861c78c031bf637e425981bf234d02b617e803702be01cc42c86310c6618dc00586270cb202b2084c129024205a40e484c3004237ec0848c028243300c090812981f62d7a090c1c900b6009c23b81090bfe37ea08fc28708b5046e31b8ee6822b3cc46f141099be61a6c0e28d928203007401d40ff868e0db207dc8631bc503e6807828d0cda1a2c16b40e38bf6045206cc2170201035610b8947132d03468ab83c4814b011c0c98068814301843cc4097835a126c272814a811700d481885d080f312d410581ee80df404436a839680db04cc2d9803a807300e46c2406b81ea3c32028c421098d00ee3ba803b1011013e14082f8807720040ab8923100a202c3f782810e821a4c321803b007f032c2028498807730844014039863e17f43038409228500861f289ac80133394004401b80d633fa004c009009e022c00d8d3100a225dc06b8051212600e40f68009009e085c045801b1a62356c06881350292008401f8ab9007644dc323830503f900ee2bb855f042e26f4138803a8043006c849803903da04d4431802101ae00240458d31141e0ebc1d940518042006c43180d71c2100e6004804f0116006c698890b00a2035c00482170116006c69880390042218c147806d1446218c00d80210072035c00482ad009e022c698805b17de182422582f10d26198c0ce806b944a301a028c009042e022c00d8d3100720084431806b00a2) (ReplayFast.packedGroup 6 0x6fc46d88d711a200e446c424f87060e34396875b0e5d091e123870d0afa0482123c7550e6e048423782470e960f4c39080b920162054396872f1812118422f838512f5091e1ee875482271cdc089805f0ea5044e388875302423dec1bd901910c61c343a882470d461a8436186ab04b21abc397872d071e1d2c08984230476093c0858265079e1c82127c12108de11341e785a9102a1c82089c46f022616d4226424788e611c478441218e6e1c7c090874b048e1d4c80c83db0e19048638f824f0e5e048439e875304ee1c8405c82530e59048638f824f0e5e048438680ff0ea504863a982770e4211cc05c872d09aa0e14833869d0d9e094c39e8121084609fc1ef875484ff0274891425388e6419c356865b0c720e1413b8721006a06fc5da8ee52052094c3aa42778ea60f641e8875520321c32129c1ed02160992127c753049e0d1c129425986f60e44357872c84a71c7c3868253072a0f6c3a542538e1a1c7c1ef8f7b0ea9093e127875284a3275c7a8424f8e3e093c802874a849f2254123c3e10ea901f6843807c848707240a7423f802a0f24289423380060a22118c157019600fc202863f0c861adc34985e707d103be0778416845712cc7768176844f0df4268421b8c1a06e40df8c4683f32eac0d581f91635081620b82b883cb082c0d541cd903a00ec0e1ca93092d037e06f91a08333036c00a412982a64542012c0250511012e04d821d025216140e381c503ca053c113804b04b227b2025c585043a053c113859b043a026c09489c5044e1484025418b82aa1f12090c1c11e45027e12380030485024e02d80268043130419e84d0802b327400a8ca3024231340048bc1238606fc64b8021068e0cf464f8d5b151d008600a8ca30042024c5e081bf21263132049cc97002a328c58680930b121fa46428c5f008e3cc42688c4d0afa13040d58c99066a28ea049c7e91e624644268802715121614260823e8043325c0048b0d0fd2008464f83391e622a2442940218fd2317c2c48c85032a0f0c64c833510a5005664b8863161a005419e8c990092062c7988c4d068e327c5e0819903563fd46428c9d042e3bac45a809f19362e5c1ca8371012600842618a88833300541a388630afe009a00acc9d033240146508863161a1fa462f80471e622a245e0818b189a00c41c480670c5218d409a801518d906664318b0d0fd2317c0238f311512062c62681ab0332327c7fa8c85078616148c8823f193906667988c4d035612d44318b0d0fd2317c0238a89031616241028eee8317218c1988b0d0786326419a8c9c82e3147c45588f90592204a0b2c009238503e6325870681730e3c14f406f87d61ac2021c003030100be0be800383163d74021802f000605c41ef85891d01010e02181ed046208cc001818b00de059401783df0b1230942d8810d038203e405c83df0ad21bb4734824f1b6102e61c28198805f16240c58233005e3d74741402f80060734128816500de062c0b8822b043608cc7ae80dd005e07b40488c2b021a070405c863b0c7a199c31a900f1b6a070c7368743205109460c5817104663d7474441658456010c119823102c907360b89093039a062c7ae8b8e839b062c7ae909304562dc4037818b212605c400181ed039a09442d88f5d15ee04340e080f907c22d1c5c6824f064606645c242518316424c1198f5d1721073611990930462010c5c4406f8316424c10d806f1eba2d5a037c18b1eba000c01781cd043608cc005818b0456374c037810d1801093e20f8e2a839b05c410d818b1eba3782037c5b10962300432281c100de06646c881c31bb1010e021818b0d5106965be838f16e906660e084d500e63c8c36a83b88317062c2608589212605c4115821b046608c426880d5067a00748438be3051a03a4671418b9e6205fc00790930b12062c0b8834f00ea46440a7418b875e0d3c8c841879846043471d4003800605c614385bd1ed6039e4dd81ca800708c40018f311965000e118800301cd03be7a2836f13a1000e0cc818b046608c40d581710b6203bc258821b03da06947988cab0716061c03d854d07161b8c37486e50c6e1b44001848f09fa124483f41c39c560dbc7a241a58462086c7988c7a833312540778233046206ac25881710b62086c2978bbd0fb613f43698637031631ec021836d0622320463e83db022631fc83883491611062e1188233035605c42d88f3101de12c45e18ca919563b241bf83a50da6329c31b902b05222c3a0c3cc7b18de16c425884d7072e1b3c33386730a5e06920b8c22b046204820b2c58917c503be118822b01de04867988c9681df08c40e080e79e622f0a01bc03718a200bc59540c78abe2a42058c7bf1036039c06381ed016221e40b8827f017e05f462540c781ce206c5ce80c7127624b486686930c861efc43c82810012009c5b080ef00c2032c498840d127103be14083ff22a9031e47a80e70f7e206c0a98b9d127624b417390cd0aaa185c349864302ca24c40638919019209dc7c683ff080a275c49c40c78ac20d4c1ff88790502018409080ef030a031c3a4416592761efc004802707fe103449c80b301960c0c140887881cf1efc40d8153173a24ec39d826d125a475434986910cfa19c415388f5050e246443c80c90316279c17381991262039c0e68185030e064c0e58587033e)))) (q (q (ReplayFast.packedGroup 6 0xa04118918f06260c54477804f11c103de15d89a6816b233456587a502ae00ec0a988dd05aa239406582b711de184c07b82f911d61a4c35a89e1088a03e405580b511620ad446082d9025e23a41de83e2856b164415a42b78076117c47540f78a8e1e940ab803b05aa2394065861305f21a4c34b86b90d1a23ac15b89e1086e114c2a580f911d222c405583d901ee1c7446088bb050e1c1215bc2c50075054e47589d31f2223bc01d88cd056e054c59088e882a7184c3d2815305ee1a5c34686930d720b5403588e485c717e42fe800903b10b5649188ea85a302ec05f421f84ba087a162c1590e15087e1bd82d1088e10dc22087f680d701ac2f6821e85871dc423b401f803e11e212cceb11d3a34fc0888c3c815f070405740918122093412c42bb858a0b0c01d4111870a044210fc403043d070e49781c280a317e4028410180b60402028c60300a102661368098826304c489841d583aa098a115d191027215c44e0418b838e06b42cb80c282b700245a0413781ea3e0c1668fab057503763ea87d701ba1f643d084f7026e00fc16a84490f8a062c79d85ef03c904de3e2815b01ba1f643d082cb0fae13dc308861b090e1224789843708161f4c3e883bd1f2e04dc31040dd8faa037421b844081bb117c01f80dd01ea145c3e940dd8f421f143eb845f007e433434b864d0316186429187ad01ba248c04487d10f421f143eb845f007e433434b868d0d261ae430c85170fa608ac03587b70b1a0f320efc1df14090b7e1d7864680fb002403e42d79db6371a164c4b509663ac215fc4e509d2053a158cac71d010a9e68e803518450a7e30b89eb018500ce01988631d6500ce55e8bd50066313a14dc32b081a0cba113c4132059065630983a70b75028605088aa800b0654072824d050619fc34186730c5a001446441fd832e05bc0f4ca8b16e209b4261811d09a105160a28dd114c1042600f810903d105961138065844a170c032917d08ed019614a82170b8613fc0b2847703fa07243a48064852b089411385c308ee103c14d850b09de02248cd80bf052a000214dc46122f9089e2e685c3044d0a56885866f0f010a468ae80bf0001024e0498b6910c63842091c5a10b3a26f208ec86304a902ee08e8123017509fe05f80148437086c3068c57036231d213bc377108610a421681ca83e709e487581f284eb2e841d28b98825704ac897884e84cb16bc72942598cba19cc2498fcc8307000c0c142539f8e0fda0c0c39b05f600fa088c4b3037e022a000cc8d177e00045858863190d00060c08c9304b2312c0df84b304a6322c1c58c8700b6009c1a3826518d63d1413a81c518ba064c0008855071e044213ad19100b60a6c0ec42658302324c12c8c4b09660e2c80681930fd2317212ccf31190d094e0c08c93190e094c7988c4a84a700b464381bf0d4e0e940108c888303094c02d8c871dd6322c1c082551e62312c3f48c5d008e064c77e86290c6a04d40c04253990e3cc4625833106721fa46478c5d0a7e064c648857d071206ac25a900d0303079c63540f181e2027a08bc4c10ec900e62b780390a9e1db2083c043022d02560c08107012906065918b67160905b60b681810ef5046e0e28a4e800f12cc2e88ef10cb2001c08d424f822200fa123cead0b623aba11cc50f10e508ae3e9871d0fa1087e065915a809f02241d7403f906a20dc3fa88210c2a1df402786930c860a040ab8c21104e00fc491883283cb13dc13a4181816602dc3d5416d816602d4409412189aa0bf40bb822b0a92194208ac11515f60ccc57c411586720cdc6164113896a294a086ce551a22305c15181151c95041e10481e481fb01cc0459029091a413206ec3ff1fd5028e69f81811ced025e29e88348103087c04085390ade185c0b680a304ae01541e681cb0b36467c04b40a38886028a036c29500d902062e0853902da11a202ac2170ed900f62bf82248023004436c40398b96170406140138062064c0bb40118ea600441988013061622541c787550e9604842be80388027004419887530026048444a87550e5e40142be874b00730f7438640138ea60044198873706da1cb439e838508e6419c3568639037e2162008c1130e6e1d4c3aa805500221d2c087801306161cdc3a5810f002611cc238803d007220e4204848080731cdc3a5810f08e200e485188330e5a0e34775872e807b043c3bf86a9007a1d4406e83470e19004e239846f08e2004c1848d57107a1c54422884106be0c841d5401388e611bc414882f1f7e20b2008c755006611cc008838f072a1cb4397801306da12ac39e401386f60e3c39686af0d5a196c1ca872f02421d542398013010220f405b810d121a3b9421182390e7902061c786c10eaa11c41df401388de11c42278013007220fc05987e0802711cc237883b01661f72008c1210eaa1aa4810830b0022004c38683d30e4214dc05c90470e5a03f4491812108e611ac4b985d3070a1cba02ac1210eaa11cc02a80810d5240841858011002600f4386875101ba0f4c39085370172257c823810701fa1f7a040c47308de11c454e838f08ae11744c286c11315015612381ed02161cdc3aa803302421d2c09982df04720b6439e824f04a6015412c83910d5a1cb431c80730101015639b80550e5e0e747c38ee51e8a196482484ac84a711cc23885090e5e) (q (ReplayFast.packedGroup 6 0x58c01e80e9010e272465f4087810e27247554087818a08541ef8ea91b721b1461b404b807a012a038c071162901e614b82e480e331440c98c6280c728bc713405b81d60d1c3f4404b9a7e2ea40cb8e2880670e7c051401387f62722008c0131b5e05ac01e8011219641e40198c67038e166c14f401180b6347473a8825009e39d401e8e7700b634740258e0d0416004c6d78a7718460a9c77286510ce6018c2d885ad0b5613d471d81c51ae2064403880111cce3d1414582931bb609340e74011896a057c17e812108fa12e40084071807a39dc02d8d1d009638341058ee50ca21a740098daf14ee14bc2958ddb00220a4c2888f4520ce399a031ce75007a39dc02d8d1d009638341058c231dca195c36482a7096a0bcc8f384950a5214bc7378f7d1bb6029c03883ca8097162473880c51cea004c6d7804b00b634740e28d7101ae2e1c1968031008e2f9c32c862d23de101c031404b807a39dc0098daf00b6347410a8463009632aa038c2fb083e033a009c0131cea01c471d8087001201e2043c4bf097a27044534079802639d40628b87004e004c73a80c51c1a016c68e803d1cee02b432b86c90062021c071820b096a04e42c185710b5214cc03c91e70a5e39bc8b58dda810f00f473b80131cea01c471d80c51c1a016c68e80870b52173c2e2837d0ac22b8c8c284af001214a45c38031032e01e2043c0131cea0b8c0f0407180e200f415680131cea085c0198371033e0a6456c40338b5239dc0628e0d00b634742e685c300122e1c018819700f214a429682c31cde094401940719846016c68e81af007a39dc35f86510cce01c47998e671e7e134c32c8637006a004c73a85011372026a038c28b00b6347401e8e770d7e196431b8071006a06bc0098e750a120dec0e1808681370dec8708e728027004c0048b868027308c02d8d1d006203f405781b3096641ac3338651002605dc7728d71032e00f47068e7708c60c5c04d8e3b0996090a07eccab015e135c02d8d1d036600f473b835d0ca2199c0d040af815e308a071c05b1a3a065c0c88b871df635c2057c0af007a39da057c28b00b634740578cab01fa376c071821d03c6095c6b880d7170e0cb402381a281c703f46ed80af1956016c68e8035036612cc2778e0d041605ec32886570caa1a7436486d10dd639cc5148e3b0b62479c0718e6e81fb016c68e81ff0d89038e49091b51cce0bec11340af80b6347410a86c480b7016c05780e31bb6016c0178e0d21fe39dc0808d71049a074433b862d19be03f2080c0e30012470c0be811f1ed5038e096805a815f4244655405b984638ec02d8e7521262e1c8098cab030e04040f381b51b5d016e0718e3b015e016c07ed093170d016e055805b0039038e8098caa812b02541c583891c6502566088387181d01ce5208c4e80df40841ca839106f603140c19019012a090403980e303ce07e475984b502f2196431b86510d3a01bc42c81b107c22d3a037cb1b160e311426c83a320a22c5c19d806e81c70cec810839507222ecc0d583d7175a0fac2f280e280e7090481090191d66060c1ca839106f601cc5d98ba9035609d45d0810f01fa06c40f38b5280e7090481090191d66060c1ca839100e607e65cf83e1162501ce0fc80c5012a12d40bc86510d3a0dec039825507c22e545d2824f074a31140e28b4e84ab01cc0fc80c5012a12d40bc86510d3a0dec58a8b11074a0d5c2098fd3236a0914434424f8d3a19745b58ba5167e0e940b08357049a104c8da8b5c8483408480c8395165d060e80c902116060e5457f83e115d500ce7388e7707be32aa015c02b030600ca0d6c2bf035908c637a84430395040e15189c9020601044ce83f8844b13ac254421394662e9a011c0231105083619b83391c3107865718502807b15f401e41cd90ee093a0cdca15174d04ce431802681ef0b3c02740eb818a009a065c1330335031606281e70426072a062c059232101f615481cc80d7221444f815d0c361e54243806b111e3d9c7d6844f0ff2228c09b889c80d730841bd806b061a2d02035c37b00fa308430d840b00d621d42b0879504fa21b40ae848716821e2489b82fb094a0eea035c15d090e1e5444c83ff02ae01ac3fc8f6708be3c4c44788a3113a13ec42e407d80fa0892035c0cb02ae02cc8c780eb114618fc22886b70d7601ac44e407d8b1e227a032c55b0a890166032857f00ca0f942818065001203140f385c50ae6053c55b80f70042470c14481c900b209ac45a8eeb00aa1d84184807d03c103de06280650b12176412e90dd0ad10316120806507ca140c032826d09de0314267857315d2142c05f80f7002a1e04387910a81ef002406281e7210e3d2410740c580ca00248e788b480cb04bc07b806504821dcc05f812f01ee019422087732336079c00490871e92090410784ef002a08342df80c522161cd43c0420d81ee04bc0f38009210e3d2412080650ee6083c00a817d22ba0c041f0820c81ef002412a812f04e6079c00490871b4a173c2e2837d0baa090407b80650462181426f916a84e704bc12080f700ca002453282e0848304bc0448009099e07643008ae884630e641204153875a0922097d187001235140ec40f7801209ca071c327065212741b140b586b20594071404f85aa23943d280b50216233407b88b111d6100c61088d510ba) (ReplayFast.packedGroup 6 0x1fa42be8013008a361c0238cdf14a6189c164865303ce06740b94045896a294c022804723ca0f648018d7e80f7002458a8c5118c606ac0238112809b3cc40048093003e037c1a3830b0126007c00480df068e028c628857d0356001458a80ad0cb218dc3f4801306f604d4638816b03ce0264042838f1e8a13ac03d80cb11ee0132051c57d0026002406d809b80de2ea48108009000a026c1f0838f1749026604c8009000a084c0df917a810b314466180851971026e0048b1516562e9c5cd820905dd0266004819a803f047400f4093812602640f38009004e00f41158139052a012204cc00b144602640048027007a38a40089191004240643f4802900260ebc70c8001148e212c42b83d9048a2f4c1338e2081333cc47064093823a0042026c04d052615e41228098811f056c42d408b802601aa024c35906e2085c0a584c3039500b65c08b7f16aa2bd45ba81ff0281009601a802d1655002e7988010800b012461b8005178a00f41ef8c3c800b00f461e8c23000a01040bf4005800a305c0458c0b040e002c611801f0026009461d84b100822f6415189a908b2195424a86d114120dec354408b9846007c0098005004a30ec2588c17009230dc7878bd9054608440ba86550da20f4461a83db187202e47bd8c3106f61782024c57d1846012407f8bd8809330f46118049186a40641ec8bc48093308c80c816f068e30f40098bc51d9610fc4318afb001a400c6168049096a162460580db14a501ce1a382d708ed01460e3822f00a217045784051845e071c5eb857a8047004c011806a8033035c0398f7500a2161400c825f0392022a00cc5850dda1bd40e480190116157c4f940518b0a13340e281c907de015c4d78ebd1e0a348c0b486ed0ad2030c147842100a2023c8ec89db024e3fac233408f8b6e0314158808f02b2028416e8b32811f251c2cf8159055e0b945f1408b8dda15a41fe80c308420342039c18500e6064c045858901ae2e2c68d829c81170614045407399fe16240398d208117022c66a800916722c9a045c0091505021e2c4810680e305b400a4069834e013201fc0dd016600fa031c3ff018e0d4a02fc85b09ee2282029c0e111a5012e16d8af0808709f40004031a3a602fa012c0c50239002e00f8011068e00940088013000a007c025804300a616d4753800b0b5208f43bc81bd006208d42ab853903ee212a018c7910b6a1de4018834b174900c625989a90cae1a0432c862d040616d419880e5006201a40529043050601146c18e8d049613340c740539aae394c0258043001616a411e8133046a26742ab8535054604ec88f85428017002c1328e568097031409940438b523954754800b009608a4021878706de04aa021cea900863ab2025cead133a010e1e78ea4804b007c00280110026012c85f8025008600f419e8e450b623a42021c33d1d1d009685f8041004a3aa41a58f7b06222e9c1bd8e9b008600f47584043987600b40248e55008600bc71380e51212081c31586290d0218d414282cd059640a2021cc3b1caa34f415184b50422010a012d0bf004a00f44318062804b01041888053004a392c2d8803d1d39014e60b85b1007a30f2012cf7b00820c4402490bf1e6200f40f982a306f600942d884b11a22043426d8d491519009669f825909660092025c011068e007a012c02509b5010e26d808b004b023c770401f912a0042005c889048d001600888950022004c0058004802f042c088400ba0320d2c013800b00a602ec11686fe8017002c80c90911a720d2c5d18031002e08b42bf9069133a1bd47558def01f63a8a00bd0190696009a005c01707fe04ca002c0130022406400f81ed046e08b411d822310c600146c0809317463aac6f78d39015a0934328865d02c2017c7454005a032218c005805f000a2d9459d8b5917262cac57d824d006a058432f9038800b3b1c0128d0319b233e451a8004804b12d40bc86590c5a00946af89091af9009625a81790cae1a0432c862d0ca2187c01280e5121241846f24025896a083470c814d08060c72005c8631c522ea46c3800b1a7e3b1c07290610d0618b444a83311191007e0388573003d004e008804b004a004a019c289238609aa012c071002f005c2b9822d003f0104012401780e23b4411682d08027012c008801300e2007c10b8895067a010c2bf8ed1098640642c2828704a63f4c37a801703920c1a00bc017018a010435483ad07520e740a48927029d007e03890192136007c021857f04f2218c0628d391bde3aac5d18e511d5200c429785b1037a0bca00fd01900e215fc02180c500821aa482080bf1a9226bc08140138096004480c80710afe218c02180c51a822a8c8fd8013006616c40438217203201048548ecb018209e419e801f0905021e7bd8355017d004e03880870ae6010c43180c5054640648fd80411d960cf404d81450025026e0208ecb00e215fc06280d9043a021c0218863154602340a18125051a338a043d01901d101c64319019004d018e5d38a9f16ed012e0088f310022218c025405b896605ea025c01100e247e40e2805b007a291c02580631696065c076404ba3f21fa4628804b068e021a038c07118a200f469f8589010f0f7c69c40718022021c038803d0b1247ec04d819307be2ea204dc3df1b0d021e2c484c3038a03143f4802103ea))) (q (q (ReplayFast.packedGroup 6 0xebc02684370afa441c0ad8009220a150a024c009004e056c0248004809b0024013815b000a0164024c4a1007e1472020c0411115011621b8009004e011c022811d0086033c06e80490026404c00a877303320732024c009004e0d0408e815b000a3f4c561801a808b10dc0228009004e011c0ad80050fd2045c8c882df07423cc43b1807304c1011e2be805903ce08ac0248138808b10dc10f8009004e056c38d888d0086222c01f80408087016408e83a0808307bc0024035800a00d41d789be807f062408b8ab8807b01640ad8005007a11ac04a403d87fe001404b844b154a1aca003c0091c2a2a0c0034035800a1a1c1d78281229100c602e803f0001001e002800916c6301c0038cfe805b00140048709066a1d3a00bc00904d100565b880151e622c9200acb7102de00545bf80c516c207f401e806f004d005601e8b81002e2ddc7bd803d1702005410a8040802f2bd40df8b77006a005c00a835d210600c40d2401782de2ddc80c801716f62d84016821d008500b62a384ef005a0e3c1ed8b7c808740645bd8547133a159a020c01515ea05045ba803116fa0e3c05c9021007a08fa018c3e1008d005e5928b7703d2005c020826d239a00f4018401780820114188804315ea005c5ba4047807a2e02022c31115ea05045ba404383da07c47628b54807302fc038403788063b8a012c96b004a16242364025804a2504156826d1062055417886930c8600dc14387cf123e02cc09483ff01d100de4188025128203141368759120a0ba40418969007209c2012c02512de25ac22f8831018a182c4b480f5087a1f3c05980370aaa261c4a0806b0b36141c1598932804b25ac4a087cf004a09b40ab861305f21a4c33e864308da1f3c01b8287123e032413683ff0b02102c3838963015603c201bc037106224143e78941008a010c4b7404588be25aa021c1570a960b1c4b58f7f08be25a44b7843b032900de48280f7120a02dc085827e804b055c30985a905820bdc34b864d106200942248118804b20c4012813712d100964b58b211062256403f804e803f009400f81e701cd007e01180370086011400491c3210e04c400f4045808a06f40dd8c28808b34940e08bd4803f00f400f4043806e00248e1908702622d041378025004600dc02180091682035446940438012470c843813100762d043d180b30086013c198800923862d043d18b9d04de232c0ea80630c2a22e406480f8806f008c0128009006e098404740438e9203ca01bc023004a0334004808d02ba470c3a482388047031401b8417038e00f401182870012470c8438131042e15cc2c281d90886167c022809e804703140048037082e0a1c01291c3210e04c40118b411fa6146c03b85e50352069c0ec82770042166c7744023818a002401b8417050e470c8438131000a00f40e381d90ae616140ad84430c8e027c8718022806f00dc021821d007a0a1c01280470099015605987a2809b162411f4047a03e15cc2c2844301a5010e004803d050e031401291c3210e04c4002809f02b6010c03b851d0402035402281cb0952180c02a8065013a438c05e830903b9011687181ac80870a347a7851d05723f4c0108ee8806f00248e19087026200dc10e815b173a3d3c1374037801200f48e1908702620a1c012809f0ae6161422181cb0c06022403e4025804a3af414380092386009475e8cbb099a015c00281c5004e07245a0829b0cc20d040138057099a0a6c10b84af09be0d8410240258012470c8438131004a00dc01e81530de900de3f482170012470c0128cbb1572056c00280590986047425781c5004e0b8c2b884e3082e0e6c100402580122d0400491c3210e04c406281c5082e00ec027826d000a07247e9851d0f4600940c688b9015203244e480b30606232a012c005018a105c28e80092386421c098821701aa076414380a90b120dac0c78467075a27240364023912a01d200fc50d0491004e0118f6b004608cc0be825b02b2008c00f8013046e022416d8f3100ee072c7a289b10736060409e80dd01660002011c17d0012470c110811e803f002401191c3210e007c110808d02b20b9c01289e90236098a012c009168208e4011801300124244798808d16820564173800f073611ac7b283f31e2238ca007c009004e045c7e9817f001e3cc401e91c3005208941ba81dd1add008e001801f80120bb2009c12f21220314004816514ca42440b3801302fa173c2e2816713760ebc33084c509be253a009c0c502ca11042e28059000a191c8a4801113760a7a008c005137e004402187bc802307ac002c0130009002e10c90aa800b0024046815d003e0314011800b001200dc0e28cd9000a00442c4913a8023007c06280230016057401b81c519b20014011801f001200842c48a34800b008c004800b1656011c00280250022019c312865d20ea00846944023800a00240088013003e0084136808b16823f4c046885b02a206fc13d8411004500de0b1885a805305f40b3800909863dac0e481d919761d741b58a38801b059c004803d02fe404c0be80b5001a470c044809f0c2e052c11884c30e91007e0088009004e013400f8013012600241a3857d0fd23cc444b807b006e2cac66c8cdf0c4a024467c91c30e9211ec1338028806f004c2be83470fd23cc444b807b001200dc04d83471e62) (ReplayFast.packedGroup 5 0x421c00080811e9e0144155400780020094000858f000a001c28e8001000a001c006825d0f8209b48a489bf02ae47543498643016600dc4b08005137e191c12e87c1016600041db8757018a0024843800f0026437410d819f038a002c000856b051213b4844853a801f000401c80038006008a006c007000a00048a4861504da26fc0ab91d500a61a543668fe512b9001e00380010006008c28d822d050e01dc0ed8104800f0024882817100720024882800105d20b842cd851b15e100060008009004e15f400380132026007400883411fa6470c08e804502b6001400b800d15860e6c1d08971005206da000c00700260024809801d008a056c000800f03ae015401d400f8012009c003801106823f4c809811d008a006c1cd83a1156a003a00dc00700260024809801d0022009c1a08045152e00c2003c0110012009c1a08fd3006a0044022811d0036001a01ac035002f004408e8045000a056c5f7839b0012470c013808d10e61c9c2b88583002e116c27181c9007b0d0c4de4035800e0024013801106820474022815b000a085c56185710b060e6c27189bd006a03bc20b81c7068500d600480270022011400385830ae2085c01a859f00d207640e48762806b0044267821704ba0b84004802705ce15c4480400784ba00440048027006a0a442678571023a0cc4022803d02b6384c10b890108ce048c0ec81c9000d00d60088009004e21441698571099e4614480825d0012470c00f875d05cd00460088009004e056c8c88117006900460218013008a00f4004815b000a004402381d90b1a00fc4df80410a3a45240ab81e512d6018451640478a360044004802707fe056c00289bf229244148c787c08023010c0228009004e15f40ad8005007e14740e986472292011c883808908c23de400840478012009c02280130ae200f44ed854100e60e8201fc009004e128401f40438092011c02140498092011c022800902b6001400a8dff1c0e0cd4029896a8093002408b8026808f002401380450afa056c4c3859b008e00846fe91051739011e00480270afa01144c3859b0b32169c01e815b000a0b7c1d7868706aa26fc3e0851d229201248cd82f1002a381c34b80b100c2193479281b90a750116004802702720594023403d8012009c2be815b086e0114156803d009a01641e182bd006901360228009004e15f415684370bc6010e0ad825d04dd00f602282ad086e00240138047007a013488280cd1e62404c1d081cc807b011415684370012009c2be8047028e178c0ad800503a61dcc021803c8093056c5ce4045808a10dc024815b000a01340218200809b002401380490682)) (q (ReplayFast.packedGroup 4 0x71415f81c7007a00ca005c0010ae61614001801f001601a4173400b8012085c000801f000a000c8438464800f00042bf8003000e003486d82a5078d001e0058000800b001c0048001010e001405f800d800208b400f400b8afe002a002c0010012001c043857f000a002e1368018800b00040048007010e2b240c482170afe000c0ad800500421fa48c88ab9029e0b7c13789bf22920ec45228061001607b410c822d005600344f88009146a001400080c5141600b402d86510cb219cc31b800f17622d6c24581d0801f00140048333022a40fc5a4400d800a002458c83331621002e00080090ae61614001803300f20a22001c0010afe00040178001018a00342d385e300060044009800b001e056c0028009082e216c00b8661041e005406c82b901420e3c0fd401782b6002c0068003001e00040628417130e085c00289470a39004e00080c50102095c150401180160034001800f000203140e584a90c061464264400f8012470c00081c7038a0a2457886010bf2165413581090315000e0018000801b002c00089e708fe0b84117800d1e8a179400785c7029d003e0ad8001018a00141ce85a50c8d003600589e7039611fc000814f128e1fa2005c009210e0004062859b0016023439189870096071c28c851503be12ba005c59b0012) (ReplayFast.packedGroup 2 0x9220a000c0008005000e0bfc0ad919b00d609b402f888311421c3c2f7813f05e9001e047800580021624000802f000a085c003800b000215fc01080092386356c001815b018a0ba40068417139202fc20d88ae801b00042b985850012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24512 : (runProg 6 (evenMask 217) (s24512,get4 s24512 0) p24512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h120 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1129 87)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s24512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5077 u86 86) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1298,Z6152,Z1298,Z1298⟩,⟨(R u42 Z2244 42),(R (R Z6961 u34 34) u70 70),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3253 127),(R Z7636 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5260 u84 84) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1411,(R Z6551 u34 34),Z1411,Z1411⟩,⟨(R Z2501 u104 104),Z7103,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3585,(R Z7761 u34 34),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z656 79),Z5543,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6729 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2800 u114 114) u120 120),Z7229,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5824 u48 48),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1928,Z6838,Z1928,Z1928⟩,⟨(R u124 Z3113 124),(R Z7378 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5139 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1319,Z6212,Z1319,Z1319⟩,⟨Z2327,(R (R Z6993 u34 34) u70 70),Z2327,Z2327⟩,⟨Z3320,(R Z7667 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5309 u48 48) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z6603 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z7124,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3645,Z7810,Z3645,Z3645⟩⟩,⟨⟨Z707,Z5626,Z707,Z707⟩,⟨Z1799,Z6749,Z1799,Z1799⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7252 u34 34),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R Z1045 u23 23),Z5964,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R (R Z1976 u70 70) u104 104),Z6862,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z3164 127),Z7433,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4943 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5179 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,Z6428,Z1336,Z1336⟩,⟨Z2357,(R Z7029 u70 70),Z2357,Z2357⟩,⟨Z3433,(R Z7693 u34 34),Z3433,Z3433⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5360 u86 86) u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1510,(R Z6651 u104 104),Z1510,Z1510⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7154 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3741⟩,⟨⟨(R u15 Z737 15),(R (R Z5714 u96 96) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u116 Z1852 116),Z6777,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2956 113),Z7283,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4520 u96 96)⟩,⟨⟨Z1096,(R Z6056 u70 70),Z1096,Z1096⟩,⟨Z2121,(R Z6890 u70 70),Z2121,Z2121⟩,⟨Z3210,Z7479,Z3210,Z3210⟩,(R Z5001 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z5222 u84 84),Z161,Z161⟩,⟨Z1381,Z6500,Z1381,Z1381⟩,⟨Z2394,(R Z7058 u34 34),Z2394,Z2394⟩,⟨Z3506,Z7726,Z3506,Z3506⟩⟩,⟨⟨Z583,(R (R Z5394 u86 86) u120 120),Z583,Z583⟩,⟨(R (R Z1547 u86 86) u96 96),Z6696,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2733 113),Z7190,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5775 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,Z6818,Z1900,Z1900⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7338,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4608 u48 48)⟩,⟨⟨Z1277,Z6108,Z1277,Z1277⟩,⟨(R u42 Z2155 42),(R Z6916 u70 70),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3227,(R Z7595 u34 34),Z3227,Z3227⟩,(R Z5042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5084 u48 48) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1302,Z6167,Z1302,Z1302⟩,⟨Z2273,(R Z6974 u70 70),Z2273,Z2273⟩,⟨(R u127 Z3258 127),Z7642,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z273 u8 8),(R Z5269 u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6563 u34 34),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R Z2505 u104 104),Z7109,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3595,(R Z7768 u34 34),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z660 79),Z5553,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1751,Z6735,Z1751,Z1751⟩,⟨(R (R (R Z2805 u86 86) u114 114) u120 120),Z7234,(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R (R Z2805 u86 86) u114 114) u120 120)⟩,(R (R Z4106 u48 48) u76 76)⟩,⟨⟨(R Z940 u23 23),(R Z5834 u48 48),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1939,(R Z6842 u34 34),Z1939,Z1939⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7388,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,(R (R Z4924 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5149,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1324,Z6231,Z1324,Z1324⟩,⟨Z2338,(R (R Z6999 u34 34) u70 70),Z2338,Z2338⟩,⟨Z3353,(R Z7672 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z455,(R (R Z5329 u86 86) u96 96),Z455,Z455⟩,⟨(R Z1497 u95 95),Z6612,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2537 113),(R Z7129 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3663,(R Z7825 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z716,(R Z5649 u48 48),Z716,Z716⟩,⟨Z1813,Z6755,Z1813,Z1813⟩,⟨Z2912,(R Z7258 u104 104),Z2912,Z2912⟩,(R Z4284 u86 86)⟩,⟨⟨(R u87 Z1064 87),Z5995,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2024 u104 104),(R Z6868 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3177,Z7440,Z3177,Z3177⟩,(R (R Z4968 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5189 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1340,Z6448,Z1340,Z1340⟩,⟨(R u42 Z2367 42),Z7040,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3452,Z7703,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5367 u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,Z6659,Z1514,Z1514⟩,⟨(R u113 Z2634 113),Z7165,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R (R Z5728 u48 48) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1859,Z6784,Z1859,Z1859⟩,⟨(R u42 Z2971 42),Z7292,(R u42 Z2971 42),(R u42 Z2971 42)⟩,(R Z4536 u96 96)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R (R Z6075 u70 70) u104 104),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R Z2133 u106 106),(R Z6899 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3214,Z7567,Z3214,Z3214⟩,(R (R (R Z5008 u48 48) u76 76) u96 96)⟩⟩,⟨⟨⟨Z165,(R Z5227 u84 84),Z165,Z165⟩,⟨(R Z1392 u95 95),Z6520,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2399 u106 106),Z7067,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3519,(R Z7743 u34 34),Z3519,Z3519⟩⟩,⟨⟨Z587,(R (R Z5409 u86 86) u120 120),Z587,Z587⟩,⟨(R (R Z1552 u86 86) u96 96),Z6712,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2744 113),(R Z7195 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5780 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,Z6824,Z1907,Z1907⟩,⟨(R u127 Z3062 127),(R Z7346 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4678 u48 48)⟩,⟨⟨Z1286,Z6128,Z1286,Z1286⟩,⟨Z2214,(R Z6923 u70 70),Z2214,Z2214⟩,⟨(R u63 Z3234 63),(R Z7605 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z5047 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5104 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1306,Z6188,Z1306,Z1306⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6980 u70 70),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3266 63),(R Z7647 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5284 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R Z6575 u104 104),Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z7114,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3615,(R Z7781 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z690,Z5576,Z690,Z690⟩,⟨(R (R Z1763 u106 106) u114 114),Z6739,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u63 Z2814 63),(R Z7241 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4146 u96 96)⟩,⟨⟨Z972,(R (R Z5857 u48 48) u120 120),Z972,Z972⟩,⟨Z1956,(R Z6847 u34 34),Z1956,Z1956⟩,⟨(R u63 Z3128 63),(R Z7413 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4931 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5154 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,Z6292,Z1328,Z1328⟩,⟨Z2344,(R (R Z7009 u70 70) u104 104),Z2344,Z2344⟩,⟨Z3372,Z7681,Z3372,Z3372⟩⟩,⟨⟨Z471,(R (R Z5337 u86 86) u120 120),Z471,Z471⟩,⟨Z1502,Z6628,Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z7133 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3691,(R Z7832 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z721 u70 70),(R Z5668 u48 48),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1818,Z6762,Z1818,Z1818⟩,⟨(R u49 Z2932 49),Z7264,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4384⟩,⟨⟨Z1082,Z6011,Z1082,Z1082⟩,⟨Z2031,Z6877,Z2031,Z2031⟩,⟨Z3195,(R Z7448 u34 34),Z3195,Z3195⟩,(R (R Z4976 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1362,Z6472,Z1362,Z1362⟩,⟨Z2377,(R Z7046 u104 104),Z2377,Z2377⟩,⟨Z3488,(R Z7713 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z551 79),(R Z5373 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1518,Z6672,Z1518,Z1518⟩,⟨(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),Z7173,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩,Z3813⟩,⟨⟨Z758,(R (R (R Z5747 u48 48) u96 96) u120 120),Z758,Z758⟩,⟨Z1871,Z6791,Z1871,Z1871⟩,⟨(R u124 Z2995 124),Z7302,(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4552 u96 96)⟩,⟨⟨Z1259,(R Z6084 u70 70),Z1259,Z1259⟩,⟨(R u42 Z2139 42),(R Z6905 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3219,Z7577,Z3219,Z3219⟩,(R Z5023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5238 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1396,(R Z6536 u34 34),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7075 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3528,(R (R Z7749 u34 34) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z591,(R Z5510 u96 96),Z591,Z591⟩,⟨(R Z1627 u24 24),(R Z6716 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2757,Z7201,Z2757,Z2757⟩,Z3868⟩,⟨⟨Z875,Z5790,Z875,Z875⟩,⟨Z1918,(R Z6829 u34 34),Z1918,Z1918⟩,⟨(R u124 (R u116 Z3105 116) 124),(R (R Z7355 u34 34) u104 104),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,(R (R Z4712 u48 48) u120 120)⟩,⟨⟨Z1290,Z6136,Z1290,Z1290⟩,⟨Z2229,(R Z6934 u70 70),Z2229,Z2229⟩,⟨(R u63 Z3239 63),(R Z7614 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5127 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1315,(R Z6196 u34 34),Z1315,Z1315⟩,⟨Z2317,(R Z6987 u70 70),Z2317,Z2317⟩,⟨(R u127 Z3293 127),(R Z7653 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5300 u84 84) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,Z6587,Z1481,Z1481⟩,⟨(R u49 Z2524 49),Z7119,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7799 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z696,(R Z5594 u48 48),Z696,Z696⟩,⟨Z1787,Z6743,Z1787,Z1787⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7247,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,(R Z4216 u84 84)⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R Z5865 u48 48),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6855,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z3153 127),(R Z7427 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4938 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5166,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1332,Z6336,Z1332,Z1332⟩,⟨(R u42 Z2353 42),(R (R Z7018 u70 70) u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3380,(R Z7689 u34 34),Z3380,Z3380⟩⟩,⟨⟨Z480,(R (R Z5348 u48 48) u86 86),Z480,Z480⟩,⟨Z1506,(R Z6636 u104 104),Z1506,Z1506⟩,⟨(R u49 Z2609 49),(R Z7145 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3719⟩,⟨⟨(R u15 Z727 15),(R Z5694 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1836,(R Z6769 u34 34),Z1836,Z1836⟩,⟨(R u113 Z2947 113),(R Z7273 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4472 u96 96)⟩,⟨⟨Z1086,Z6027,Z1086,Z1086⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z6885 u70 70),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨Z3199,(R Z7469 u104 104),Z3199,Z3199⟩,(R (R Z4987 u48 48) u76 76)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z5202 u84 84) u86 86),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1370,Z6488,Z1370,Z1370⟩,⟨Z2384,Z7052,Z2384,Z2384⟩,⟨Z3495,Z7718,Z3495,Z3495⟩⟩,⟨⟨(R Z562 u76 76),(R Z5384 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1532,Z6684,Z1532,Z1532⟩,⟨(R u49 Z2719 49),(R Z7181 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3826⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z5758 u120 120),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1894,(R Z6811 u104 104),Z1894,Z1894⟩,⟨(R u63 Z3037 63),Z7331,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4578 u120 120)⟩,⟨⟨Z1265,(R Z6099 u70 70),Z1265,Z1265⟩,⟨(R u42 Z2146 42),(R (R Z6910 u70 70) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3223,(R Z7589 u34 34),Z3223,Z3223⟩,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5254 u48 48) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1402,(R (R Z6543 u34 34) u104 104),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7096,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3561,(R Z7754 u34 34),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z645 79),(R Z5532 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R Z6722 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2769,(R Z7220 u104 104),Z2769,Z2769⟩,Z3879⟩,⟨⟨Z888,Z5806,Z888,Z888⟩,⟨Z1923,Z6833,Z1923,Z1923⟩,⟨(R u124 Z3109 124),(R Z7360 u34 34),(R u124 Z3109 124),(R u124 Z3109 124)⟩,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1294,(R Z6144 u104 104),Z1294,Z1294⟩,⟨Z2238,(R (R Z6939 u70 70) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7629,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z5070 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5078 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1299,Z6155,Z1299,Z1299⟩,⟨(R u42 Z2246 42),(R Z6970 u70 70),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3254 127),Z7638,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5264 u48 48) u84 84) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1418 u60 60),(R Z6552 u34 34),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2502 u104 104),Z7106,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3586,(R Z7762 u34 34),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z657 79),(R Z5547 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6730 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R Z7231 u104 104),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,(R Z4084 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z5827,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1933,(R Z6839 u34 34),Z1933,Z1933⟩,⟨(R u124 (R u116 Z3114 116) 124),(R Z7379 u104 104),(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5144 u48 48) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1320,Z6216,Z1320,Z1320⟩,⟨Z2328,(R (R (R Z6994 u34 34) u70 70) u104 104),Z2328,Z2328⟩,⟨Z3328,(R Z7668 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5311 u84 84) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1494 u95 95),(R Z6604 u104 104),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2534 113),Z7126,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3647,(R Z7818 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z709,(R Z5628 u48 48),Z709,Z709⟩,⟨Z1800,Z6752,Z1800,Z1800⟩,⟨(R Z2883 u24 24),(R Z7253 u34 34),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨(R Z1046 u23 23),Z5968,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1977,(R Z6864 u104 104),Z1977,Z1977⟩,⟨(R u127 Z3165 127),(R Z7434 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4948 u48 48) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5180 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,Z6431,Z1337,Z1337⟩,⟨Z2358,(R Z7030 u70 70),Z2358,Z2358⟩,⟨Z3434,(R Z7696 u34 34),Z3434,Z3434⟩⟩,⟨⟨(R Z510 u106 106),(R Z5362 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1511,(R Z6652 u104 104),Z1511,Z1511⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7156 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3746⟩,⟨⟨(R u79 Z742 79),(R Z5716 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1853,Z6781,Z1853,Z1853⟩,⟨(R u113 Z2958 113),Z7285,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4524 u96 96)⟩,⟨⟨(R Z1098 u24 24),(R (R Z6063 u34 34) u70 70),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2122,(R (R Z6891 u34 34) u70 70),Z2122,Z2122⟩,⟨Z3211,Z7481,Z3211,Z3211⟩,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5224 u84 84) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1388 u95 95),(R Z6507 u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2395 u106 106),(R Z7061 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3510,(R (R Z7734 u34 34) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z584,(R (R Z5404 u48 48) u86 86),Z584,Z584⟩,⟨(R (R Z1548 u86 86) u96 96),Z6699,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),Z7191,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5776 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,(R Z6819 u34 34),Z1901,Z1901⟩,⟨(R u127 Z3056 127),Z7341,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4610 u120 120)⟩,⟨⟨Z1282,Z6120,Z1282,Z1282⟩,⟨(R u42 (R Z2157 u34 34) 42),(R Z6917 u70 70),(R u42 (R Z2157 u34 34) 42),(R u42 (R Z2157 u34 34) 42)⟩,⟨Z3228,(R Z7596 u34 34),Z3228,Z3228⟩,(R (R Z5043 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5085 u86 86) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1303,Z6168,Z1303,Z1303⟩,⟨(R u124 Z2274 124),(R (R Z6975 u70 70) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3260 127),(R Z7644 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z5273 u48 48) u84 84),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1447,(R Z6564 u34 34),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z7110,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3602,(R Z7777 u104 104),Z3602,Z3602⟩⟩,⟨⟨Z671,(R Z5555 u48 48),Z671,Z671⟩,⟨(R (R Z1759 u106 106) u114 114),Z6736,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2806,Z7236,Z2806,Z2806⟩,(R (R Z4108 u48 48) u76 76)⟩,⟨⟨Z941,(R Z5853 u48 48),Z941,Z941⟩,⟨Z1940,(R Z6843 u34 34),Z1940,Z1940⟩,⟨(R u124 Z3120 124),Z7390,(R u124 Z3120 124),(R u124 Z3120 124)⟩,(R (R (R Z4926 u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨Z35,Z5151,Z35,Z35⟩,⟨Z1325,Z6232,Z1325,Z1325⟩,⟨Z2340,(R (R Z7000 u34 34) u70 70),Z2340,Z2340⟩,⟨Z3355,Z7674,Z3355,Z3355⟩⟩,⟨⟨Z459,(R Z5330 u86 86),Z459,Z459⟩,⟨(R Z1499 u95 95),Z6615,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z7130 u34 34) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3665,(R Z7826 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R Z718 u70 70),(R Z5657 u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1814,(R Z6757 u104 104),Z1814,Z1814⟩,⟨(R u49 Z2914 49),Z7260,(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z4298 u48 48) u86 86)⟩,⟨⟨(R u87 Z1065 87),(R Z6003 u104 104),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R (R Z2025 u71 71) u104 104),Z6870,(R (R Z2025 u71 71) u104 104),(R (R Z2025 u71 71) u104 104)⟩,⟨Z3182,Z7442,Z3182,Z3182⟩,(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5194 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,Z6452,Z1341,Z1341⟩,⟨Z2368,Z7041,Z2368,Z2368⟩,⟨Z3454,(R Z7705 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5369 u48 48) u86 86) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,Z6660,Z1515,Z1515⟩,⟨(R u113 Z2635 113),Z7166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3769⟩,⟨⟨(R u79 Z750 79),(R Z5738 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 Z1860 116),(R Z6786 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u42 Z2984 42),Z7295,(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R (R Z4538 u48 48) u96 96)⟩,⟨⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R Z6076 u70 70) u104 104),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R Z2134 u106 106),(R Z6900 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3216,(R Z7568 u34 34),Z3216,Z3216⟩,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5231 u48 48) u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1393 u95 95),Z6527,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2400 u106 106),Z7070,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3521,(R Z7746 u34 34),Z3521,Z3521⟩⟩,⟨⟨Z588,(R (R (R Z5412 u48 48) u86 86) u120 120),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6713 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z7197,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5783 u48 48) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6825,Z1911,Z1911⟩,⟨(R u127 Z3063 127),Z7348,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4680 u48 48)⟩,⟨⟨Z1287,(R Z6131 u34 34),Z1287,Z1287⟩,⟨Z2217,(R Z6927 u70 70),Z2217,Z2217⟩,⟨(R u63 Z3235 63),Z7611,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R (R Z5051 u48 48) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5105,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,Z6191,Z1307,Z1307⟩,⟨Z2295,(R Z6981 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z7648 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5288 u48 48) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z6580,Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z7116,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3616,Z7787,Z3616,Z3616⟩⟩,⟨⟨Z691,(R Z5577 u48 48),Z691,Z691⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R u127 Z2846 127),Z7243,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4148 u96 96)⟩,⟨⟨Z973,(R Z5859 u48 48),Z973,Z973⟩,⟨Z1958,(R Z6849 u104 104),Z1958,Z1958⟩,⟨(R u63 Z3140 63),Z7422,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R (R Z4933 u48 48) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5159,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1329,(R Z6312 u34 34),Z1329,Z1329⟩,⟨Z2345,(R Z7011 u70 70),Z2345,Z2345⟩,⟨Z3373,Z7683,Z3373,Z3373⟩⟩,⟨⟨(R u42 Z472 42),(R Z5339 u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1503,(R Z6631 u104 104),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z7135 u34 34),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3701⟩,⟨⟨(R Z722 u70 70),(R Z5669 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1823,Z6763,Z1823,Z1823⟩,⟨(R u113 Z2940 113),Z7267,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4406 u48 48)⟩,⟨⟨Z1083,Z6012,Z1083,Z1083⟩,⟨Z2033,Z6880,Z2033,Z2033⟩,⟨Z3196,(R Z7451 u34 34),Z3196,Z3196⟩,(R Z4978 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5198 u84 84) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1364,Z6476,Z1364,Z1364⟩,⟨Z2378,Z7048,Z2378,Z2378⟩,⟨Z3489,(R Z7714 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5378 u48 48) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,Z6675,Z1519,Z1519⟩,⟨Z2700,Z7177,Z2700,Z2700⟩,Z3816⟩,⟨⟨(R u15 Z759 15),(R (R Z5749 u48 48) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1873,Z6792,Z1873,Z1873⟩,⟨Z2998,Z7305,Z2998,Z2998⟩,Z4554⟩,⟨⟨Z1260,(R Z6087 u70 70),Z1260,Z1260⟩,⟨(R u42 Z2140 42),(R Z6906 u70 70),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3220,(R Z7578 u34 34),Z3220,Z3220⟩,(R Z5024 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5243 u48 48) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1397,(R Z6539 u34 34),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7077,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3553,(R (R Z7750 u34 34) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z621 15),(R Z5521 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R Z6719 u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2766,Z7215,Z2766,Z2766⟩,Z3874⟩,⟨⟨Z885,(R Z5792 u48 48),Z885,Z885⟩,⟨Z1919,Z6830,Z1919,Z1919⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7356 u34 34),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4718 u48 48)⟩,⟨⟨Z1291,Z6139,Z1291,Z1291⟩,⟨Z2230,(R Z6935 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3241 63),(R Z7617 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z5062 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5134 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1316,Z6200,Z1316,Z1316⟩,⟨Z2318,(R Z6988 u70 70),Z2318,Z2318⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7660 u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5303 u48 48) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,Z6588,Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z7120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R Z7801 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z697,(R Z5599 u96 96),Z697,Z697⟩,⟨Z1788,Z6744,Z1788,Z1788⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7249 u34 34),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,(R (R Z4238 u48 48) u84 84)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z5870 u48 48) u120 120),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6856 u104 104),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z3154 127),Z7429,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5167,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1333,Z6404,Z1333,Z1333⟩,⟨(R u42 Z2354 42),(R (R Z7020 u70 70) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3412,(R (R Z7690 u34 34) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5349 u86 86) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1507,(R Z6639 u104 104),Z1507,Z1507⟩,⟨(R u49 Z2610 49),Z7146,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨(R u15 Z730 15),(R (R Z5702 u48 48) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1846,(R Z6772 u104 104),Z1846,Z1846⟩,⟨(R u113 Z2952 113),(R Z7274 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4498 u48 48)⟩,⟨⟨Z1093,Z6028,Z1093,Z1093⟩,⟨Z2083,(R Z6886 u70 70),Z2083,Z2083⟩,⟨Z3200,(R Z7470 u104 104),Z3200,Z3200⟩,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5204 u48 48) u84 84) u86 86),Z141,Z141⟩,⟨Z1371,Z6492,Z1371,Z1371⟩,⟨Z2388,Z7053,Z2388,Z2388⟩,⟨Z3496,Z7722,Z3496,Z3496⟩⟩,⟨⟨Z579,(R (R Z5386 u48 48) u86 86),Z579,Z579⟩,⟨Z1533,Z6687,Z1533,Z1533⟩,⟨(R u113 Z2727 113),Z7183,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3827⟩,⟨⟨(R u79 Z788 79),Z5762,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,Z6813,Z1896,Z1896⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7332,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4590⟩,⟨⟨Z1268,(R Z6100 u70 70),Z1268,Z1268⟩,⟨(R u42 Z2148 42),(R Z6912 u70 70),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3224,(R (R Z7590 u34 34) u104 104),Z3224,Z3224⟩,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5257 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1405,(R (R Z6544 u34 34) u104 104),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7097 u34 34),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3566,(R Z7755 u34 34),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z646 79),(R Z5533 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6724 u70 70) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z7226,Z2773,Z2773⟩,Z3880⟩,⟨⟨Z889,(R Z5807 u48 48),Z889,Z889⟩,⟨Z1924,Z6834,Z1924,Z1924⟩,⟨(R u124 Z3110 124),(R Z7361 u34 34),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4911 u76 76)⟩,⟨⟨Z1295,Z6147,Z1295,Z1295⟩,⟨Z2240,(R Z6941 u70 70),Z2240,Z2240⟩,⟨(R u127 Z3249 127),Z7632,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z5072 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5082 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1300,Z6156,Z1300,Z1300⟩,⟨Z2251,(R Z6971 u70 70),Z2251,Z2251⟩,⟨(R u127 Z3255 127),Z7639,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z271 u8 8),(R (R (R Z5265 u84 84) u96 96) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1420 u60 60),(R Z6555 u34 34),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2503,Z7107,Z2503,Z2503⟩,⟨Z3589,(R Z7764 u34 34),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z658 79),(R Z5548 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2802 u86 86) u114 114) u120 120),Z7232,(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R (R Z2802 u86 86) u114 114) u120 120)⟩,(R Z4098 u76 76)⟩,⟨⟨Z917,(R Z5828 u48 48),Z917,Z917⟩,⟨Z1934,(R Z6840 u34 34),Z1934,Z1934⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7381 u104 104),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5147 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1321,Z6220,Z1321,Z1321⟩,⟨Z2329,(R (R Z6996 u34 34) u70 70),Z2329,Z2329⟩,⟨Z3351,(R Z7669 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z450 65),(R Z5327 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1495 u95 95),Z6608,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2535 113),Z7127,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3651,(R Z7821 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z710,(R Z5639 u48 48),Z710,Z710⟩,⟨Z1808,Z6753,Z1808,Z1808⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7255 u34 34),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,(R Z4276 u86 86)⟩,⟨⟨Z1048,Z5984,Z1048,Z1048⟩,⟨Z1978,(R Z6865 u104 104),Z1978,Z1978⟩,⟨(R u127 Z3166 127),(R Z7437 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5183 u48 48),Z88,Z88⟩,⟨Z1338,Z6432,Z1338,Z1338⟩,⟨(R u42 Z2365 42),(R Z7033 u70 70),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3437,(R Z7698 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5363 u86 86) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1512,Z6655,Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z7157 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),(R (R Z5721 u48 48) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1854 116),Z6782,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2961,Z7286,Z2961,Z2961⟩,(R Z4530 u96 96)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),(R (R Z6064 u34 34) u70 70),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R Z2130 u106 106),(R (R Z6894 u70 70) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3212,Z7482,Z3212,Z3212⟩,(R (R Z5003 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5225 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1389 u95 95),Z6512,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2396 u106 106),Z7063,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3512,(R Z7736 u34 34),Z3512,Z3512⟩⟩,⟨⟨Z585,(R (R Z5405 u86 86) u120 120),Z585,Z585⟩,⟨(R Z1549 u96 96),Z6700,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2739 113),(R Z7192 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3845⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5778,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,(R Z6822 u104 104),Z1905,Z1905⟩,⟨(R u127 Z3057 127),Z7342,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4634 u48 48)⟩,⟨⟨Z1283,Z6123,Z1283,Z1283⟩,⟨Z2191,(R Z6920 u70 70),Z2191,Z2191⟩,⟨Z3229,(R Z7598 u104 104),Z3229,Z3229⟩,(R (R Z5044 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5087 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1304,Z6172,Z1304,Z1304⟩,⟨(R u124 Z2276 124),(R Z6977 u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7645 u34 34) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R Z5281 u48 48) u84 84),(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104)⟩,⟨Z1452,(R Z6567 u34 34),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z7111 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3613,(R Z7778 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z688,(R Z5562 u48 48),Z688,Z688⟩,⟨(R Z1760 u106 106),Z6737,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2808 63),Z7237,(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u87 Z961 87),(R Z5854 u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1944,(R Z6844 u34 34),Z1944,Z1944⟩,⟨Z3124,Z7391,Z3124,Z3124⟩,(R (R Z4927 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5152,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1326,(R Z6256 u34 34),Z1326,Z1326⟩,⟨Z2342,(R (R Z7002 u70 70) u104 104),Z2342,Z2342⟩,⟨Z3357,Z7676,Z3357,Z3357⟩⟩,⟨⟨Z462,(R Z5331 u86 86),Z462,Z462⟩,⟨Z1500,Z6616,Z1500,Z1500⟩,⟨(R u113 Z2539 113),(R Z7131 u34 34),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3670,(R Z7828 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5659 u48 48) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1815,Z6759,Z1815,Z1815⟩,⟨(R u49 Z2920 49),Z7261,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4300 u48 48) u86 86)⟩,⟨⟨(R Z1074 u86 86),(R Z6004 u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2027 u71 71) u104 104),Z6873,(R (R Z2027 u71 71) u104 104),(R (R Z2027 u71 71) u104 104)⟩,⟨Z3188,Z7443,Z3188,Z3188⟩,(R Z4970 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5195 u84 84) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,(R Z6455 u34 34),Z1343,Z1343⟩,⟨(R Z2372 u48 48),Z7042,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3456,Z7707,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z6668,Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z7169,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3774⟩,⟨⟨(R u79 Z753 79),(R (R Z5739 u48 48) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 Z1864 116),Z6788,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2987 u60 60),(R Z7297 u34 34),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R (R Z4540 u48 48) u96 96)⟩,⟨⟨Z1235,(R Z6080 u70 70),Z1235,Z1235⟩,⟨Z2135,(R Z6901 u70 70),Z2135,Z2135⟩,⟨Z3217,(R Z7571 u104 104),Z3217,Z3217⟩,(R (R Z5017 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5232 u84 84) u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1394,Z6532,Z1394,Z1394⟩,⟨Z2401,Z7071,Z2401,Z2401⟩,⟨Z3522,(R Z7747 u34 34),Z3522,Z3522⟩⟩,⟨⟨Z589,(R (R Z5414 u48 48) u86 86),Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6714 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z7198,Z2750,Z2750⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5785 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z6827,Z1912,Z1912⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7351,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,(R Z4694 u48 48)⟩,⟨⟨Z1288,(R Z6132 u34 34),Z1288,Z1288⟩,⟨Z2218,(R Z6930 u70 70),Z2218,Z2218⟩,⟨(R u63 Z3237 63),(R Z7612 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z5053 u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5112 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1308,Z6192,Z1308,Z1308⟩,⟨Z2300,(R (R Z6982 u34 34) u70 70),Z2300,Z2300⟩,⟨(R u63 Z3273 63),(R Z7650 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5298 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,Z6583,Z1479,Z1479⟩,⟨(R u49 Z2518 49),Z7117,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3617,Z7789,Z3617,Z3617⟩⟩,⟨⟨Z694,(R (R Z5581 u48 48) u120 120),Z694,Z694⟩,⟨Z1770,(R Z6741 u104 104),Z1770,Z1770⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7244,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,(R Z4174 u48 48)⟩,⟨⟨Z978,(R Z5861 u120 120),Z978,Z978⟩,⟨Z1967,Z6852,Z1967,Z1967⟩,⟨(R u127 Z3151 127),Z7423,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4934 u76 76) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5161 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,(R Z6323 u104 104),Z1330,Z1330⟩,⟨Z2347,(R (R Z7016 u70 70) u104 104),Z2347,Z2347⟩,⟨Z3375,Z7684,Z3375,Z3375⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5341 u86 86) u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1504,(R Z6632 u104 104),Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R Z7136 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3710⟩,⟨⟨(R Z723 u70 70),Z5674,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,⟨(R u113 Z2943 113),Z7268,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4456 u48 48)⟩,⟨⟨Z1084,Z6015,Z1084,Z1084⟩,⟨Z2036,Z6883,Z2036,Z2036⟩,⟨Z3197,(R Z7452 u34 34),Z3197,Z3197⟩,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5199 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1366,Z6479,Z1366,Z1366⟩,⟨Z2382,Z7049,Z2382,Z2382⟩,⟨Z3491,(R Z7716 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5379 u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z6676,Z1520,Z1520⟩,⟨(R u49 Z2706 49),(R Z7178 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩,⟨⟨(R u15 Z761 15),Z5755,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,Z6807,Z1892,Z1892⟩,⟨(R u124 Z3004 124),Z7306,(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4568⟩,⟨⟨Z1262,(R Z6088 u70 70),Z1262,Z1262⟩,⟨(R u42 Z2142 42),(R (R Z6907 u34 34) u70 70),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3221,(R Z7581 u104 104),Z3221,Z3221⟩,(R (R Z5025 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5244 u84 84) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,(R Z6540 u34 34),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7080,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3557,(R (R Z7752 u34 34) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z622 15),(R Z5528 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,(R Z6720 u70 70),Z1629,Z1629⟩,⟨Z2767,Z7216,Z2767,Z2767⟩,Z3875⟩,⟨⟨Z886,Z5802,Z886,Z886⟩,⟨Z1920,Z6831,Z1920,Z1920⟩,⟨(R u124 Z3107 124),(R Z7357 u34 34),(R u124 Z3107 124),(R u124 Z3107 124)⟩,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z1292,Z6140,Z1292,Z1292⟩,⟨Z2236,(R (R Z6936 u34 34) u70 70),Z2236,Z2236⟩,⟨(R u63 Z3244 63),Z7622,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z5064 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5137,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1317,(R Z6207 u104 104),Z1317,Z1317⟩,⟨Z2319,(R Z6990 u70 70),Z2319,Z2319⟩,⟨Z3317,Z7662,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5304 u84 84) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,Z6599,Z1483,Z1483⟩,⟨(R u113 Z2531 113),(R Z7121 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3642,(R Z7802 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z703,(R (R Z5604 u48 48) u96 96),Z703,Z703⟩,⟨Z1789,Z6746,Z1789,Z1789⟩,⟨Z2873,(R (R Z7250 u34 34) u104 104),Z2873,Z2873⟩,(R (R Z4240 u48 48) u84 84)⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z5959,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6858,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z3162 127),Z7430,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5168 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1334,Z6408,Z1334,Z1334⟩,⟨(R u42 Z2355 42),(R (R Z7021 u70 70) u104 104),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3415,(R Z7691 u34 34),Z3415,Z3415⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5352 u86 86) u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1508,(R Z6640 u104 104),Z1508,Z1508⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7151,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3735⟩,⟨⟨(R u15 Z731 15),(R Z5704 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u116 Z1847 116),Z6774,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2953 113),(R Z7276 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4516 u96 96)⟩,⟨⟨Z1094,(R Z6031 u70 70),Z1094,Z1094⟩,⟨(R u42 Z2084 42),(R Z6888 u70 70),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3201,(R Z7472 u104 104),Z3201,Z3201⟩,(R Z4996 u76 76)⟩⟩,⟨⟨⟨Z155,(R (R (R Z5205 u84 84) u86 86) u120 120),Z155,Z155⟩,⟨Z1375,(R Z6495 u34 34),Z1375,Z1375⟩,⟨Z2389,Z7056,Z2389,Z2389⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩,⟨⟨Z580,(R (R Z5387 u86 86) u120 120),Z580,Z580⟩,⟨Z1536,Z6688,Z1536,Z1536⟩,⟨(R u113 Z2731 113),Z7186,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3829⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5764 u48 48),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1897,Z6814,Z1897,Z1897⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7333 u34 34),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4598⟩,⟨⟨Z1273,Z6103,Z1273,Z1273⟩,⟨(R u42 Z2149 42),(R Z6913 u70 70),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3225,(R Z7592 u34 34),Z3225,Z3225⟩,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5258 u84 84) u96 96),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1406,(R Z6547 u34 34),Z1406,Z1406⟩,⟨Z2492,(R Z7100 u104 104),Z2492,Z2492⟩,⟨Z3575,(R Z7758 u34 34),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5538 u48 48) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6726 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2778,Z7227,Z2778,Z2778⟩,Z3881⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R (R Z5811 u48 48) u120 120),(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1926,Z6835,Z1926,Z1926⟩,⟨(R u124 (R u116 Z3111 116) 124),(R Z7363 u104 104),(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4912 u76 76)⟩,⟨⟨Z1296,Z6148,Z1296,Z1296⟩,⟨Z2241,(R Z6942 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7633 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z5074 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5083 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1301,Z6163,Z1301,Z1301⟩,⟨(R u42 Z2257 42),(R (R Z6972 u34 34) u70 70),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3257 127),Z7641,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z272,(R (R Z5267 u84 84) u96 96),Z272,Z272⟩,⟨(R u124 Z1424 124),(R Z6556 u34 34),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2504 u104 104),(R Z7108 u34 34),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3591,(R Z7765 u34 34),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z659 79),Z5550,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6733,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2804 u86 86) u114 114),Z7233,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,(R Z4100 u76 76)⟩,⟨⟨Z926,(R (R Z5832 u48 48) u120 120),Z926,Z926⟩,⟨Z1938,(R (R Z6841 u34 34) u104 104),Z1938,Z1938⟩,⟨(R u124 Z3116 124),(R Z7382 u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R (R Z4923 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1323,Z6228,Z1323,Z1323⟩,⟨Z2330,(R (R Z6997 u34 34) u70 70),Z2330,Z2330⟩,⟨Z3352,(R Z7671 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z5328 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1496 u95 95),Z6611,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2536 113),(R Z7128 u34 34),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3661,(R Z7823 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z713,(R Z5643 u48 48),Z713,Z713⟩,⟨Z1812,(R Z6754 u34 34),Z1812,Z1812⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7256 u34 34),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,(R Z4278 u86 86)⟩,⟨⟨(R u87 Z1063 87),(R Z5991 u34 34),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2015,(R Z6867 u104 104),Z2015,Z2015⟩,⟨Z3175,Z7439,Z3175,Z3175⟩,(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5187 u48 48) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1339,Z6436,Z1339,Z1339⟩,⟨(R u42 Z2366 42),Z7038,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3439,Z7700,Z3439,Z3439⟩⟩,⟨⟨Z512,(R (R Z5364 u86 86) u96 96),Z512,Z512⟩,⟨Z1513,Z6656,Z1513,Z1513⟩,⟨(R u113 Z2633 113),Z7163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R Z5726 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u116 Z1858 116),(R Z6783 u34 34),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2965,Z7289,Z2965,Z2965⟩,(R Z4532 u96 96)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R Z6072 u70 70),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R Z2131 u106 106),(R Z6896 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3213,Z7485,Z3213,Z3213⟩,(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5226 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1390 u95 95),Z6516,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2397 u106 106),Z7064,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3517,(R (R Z7741 u34 34) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z586,(R (R Z5408 u48 48) u86 86),Z586,Z586⟩,⟨(R (R Z1550 u86 86) u96 96),Z6711,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),Z7193,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5779 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1906,Z6823,Z1906,Z1906⟩,⟨(R u127 Z3061 127),(R Z7343 u34 34),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4636 u48 48)⟩,⟨⟨Z1285,Z6124,Z1285,Z1285⟩,⟨Z2212,(R (R Z6922 u34 34) u70 70),Z2212,Z2212⟩,⟨(R u63 Z3233 63),Z7604,(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z5046 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1305,Z6184,Z1305,Z1305⟩,⟨(R u124 Z2285 124),(R Z6978 u70 70),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3264,(R Z7646 u34 34),Z3264,Z3264⟩⟩,⟨⟨Z406,(R (R Z5282 u84 84) u120 120),Z406,Z406⟩,⟨Z1470,(R Z6568 u34 34),Z1470,Z1470⟩,⟨(R u49 Z2512 49),Z7113,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3614,(R Z7780 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z689,(R Z5573 u48 48),Z689,Z689⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6738 u34 34),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u63 Z2811 63),(R Z7238 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z4142⟩,⟨⟨(R Z967 u84 84),Z5856,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R Z6846 u34 34),Z1955,Z1955⟩,⟨(R u63 Z3127 63),Z7394,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4928 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5153 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,Z6280,Z1327,Z1327⟩,⟨Z2343,(R Z7007 u70 70),Z2343,Z2343⟩,⟨Z3359,Z7680,Z3359,Z3359⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z5336 u48 48) u86 86),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1501,Z6627,Z1501,Z1501⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7132 u34 34),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3689,(R Z7829 u104 104),Z3689,Z3689⟩⟩,⟨⟨Z720,(R Z5662 u96 96),Z720,Z720⟩,⟨Z1817,Z6760,Z1817,Z1817⟩,⟨(R u49 Z2921 49),Z7263,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4370⟩,⟨⟨Z1081,Z6008,Z1081,Z1081⟩,⟨(R (R Z2028 u71 71) u104 104),Z6876,(R (R Z2028 u71 71) u104 104),(R (R Z2028 u71 71) u104 104)⟩,⟨Z3194,(R (R Z7446 u34 34) u104 104),Z3194,Z3194⟩,(R (R Z4975 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5196 u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z6456 u34 34),Z1356,Z1356⟩,⟨Z2376,(R Z7043 u34 34),Z2376,Z2376⟩,⟨Z3458,Z7710,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5372 u86 86) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1517,Z6671,Z1517,Z1517⟩,⟨(R u124 (R u116 Z2681 116) 124),Z7172,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3810⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R Z5743 u48 48) u96 96),(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨(R Z1866 u104 104),Z6789,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z2992 124),Z7298,(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨Z1257,(R Z6083 u70 70),Z1257,Z1257⟩,⟨(R u42 Z2137 42),(R Z6902 u70 70),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3218,Z7573,Z3218,Z3218⟩,(R (R Z5018 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5236 u84 84) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,(R Z6535 u34 34),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7072 u34 34),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3524,(R (R Z7748 u34 34) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z590,(R (R Z5416 u86 86) u120 120),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6715 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z7200,Z2753,Z2753⟩,Z3866⟩,⟨⟨Z864,(R Z5787 u120 120),Z864,Z864⟩,⟨Z1917,Z6828,Z1917,Z1917⟩,⟨(R u124 Z3101 124),(R Z7354 u34 34),(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R (R Z4710 u48 48) u120 120)⟩,⟨⟨Z1289,Z6135,Z1289,Z1289⟩,⟨Z2224,(R Z6931 u70 70),Z2224,Z2224⟩,⟨(R u63 Z3238 63),(R Z7613 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z5057 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5114,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1314,(R Z6195 u34 34),Z1314,Z1314⟩,⟨Z2316,(R (R Z6985 u70 70) u104 104),Z2316,Z2316⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7651 u34 34),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5299 u48 48) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,Z6584,Z1480,Z1480⟩,⟨(R u49 Z2519 49),(R Z7118 u34 34),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3618,(R Z7798 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z695,(R Z5583 u48 48),Z695,Z695⟩,⟨Z1786,Z6742,Z1786,Z1786⟩,⟨(R u127 Z2849 127),Z7246,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4176 u48 48)⟩,⟨⟨Z984,(R (R Z5863 u48 48) u120 120),Z984,Z984⟩,⟨(R Z1971 u104 104),Z6854,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3152 127),(R Z7424 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4936 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5162 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1331,Z6331,Z1331,Z1331⟩,⟨Z2348,(R (R Z7017 u70 70) u104 104),Z2348,Z2348⟩,⟨Z3378,Z7687,Z3378,Z3378⟩⟩,⟨⟨(R u42 Z478 42),(R Z5346 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1505,(R Z6635 u104 104),Z1505,Z1505⟩,⟨Z2594,Z7144,Z2594,Z2594⟩,Z3716⟩,⟨⟨(R u15 Z726 15),(R Z5683 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,Z6768,Z1827,Z1827⟩,⟨(R u113 Z2946 113),(R Z7272 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4470 u96 96)⟩,⟨⟨Z1085,Z6016,Z1085,Z1085⟩,⟨Z2042,(R Z6884 u70 70),Z2042,Z2042⟩,⟨Z3198,Z7459,Z3198,Z3198⟩,(R Z4982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5200 u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z6480,Z1369,Z1369⟩,⟨Z2383,Z7051,Z2383,Z2383⟩,⟨Z3493,(R Z7717 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z557 79),(R Z5382 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1525,Z6683,Z1525,Z1525⟩,⟨(R u49 Z2707 49),Z7179,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R Z5757 u48 48),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1893,(R Z6808 u34 34),Z1893,Z1893⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z7322 u34 34),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4574 u48 48)⟩,⟨⟨Z1264,(R Z6095 u70 70),Z1264,Z1264⟩,⟨(R u42 Z2143 42),(R Z6908 u70 70),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3222,Z7587,Z3222,Z3222⟩,(R (R Z5026 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5247 u84 84) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1400,(R (R Z6541 u34 34) u104 104),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7081,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3560,(R (R Z7753 u34 34) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z634 15),Z5531,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R (R Z6721 u34 34) u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2768,(R Z7217 u34 34),Z2768,Z2768⟩,Z3878⟩,⟨⟨Z887,(R Z5803 u48 48),Z887,Z887⟩,⟨Z1922,(R Z6832 u104 104),Z1922,Z1922⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7358 u34 34),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R Z4909 u76 76)⟩,⟨⟨Z1293,(R Z6143 u104 104),Z1293,Z1293⟩,⟨Z2237,(R Z6937 u70 70),Z2237,Z2237⟩,⟨(R u63 Z3247 63),Z7626,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z5069 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5138 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1318,(R Z6208 u104 104),Z1318,Z1318⟩,⟨Z2326,(R Z6991 u70 70),Z2326,Z2326⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5307 u48 48) u84 84) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z6600,Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z7123,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩,⟨⟨Z704,(R Z5614 u120 120),Z704,Z704⟩,⟨Z1796,Z6747,Z1796,Z1796⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7251 u34 34),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1023,Z5960,Z1023,Z1023⟩,⟨(R Z1975 u70 70),Z6859,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u127 Z3163 127),Z7432,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5178,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1335,(R Z6412 u34 34),Z1335,Z1335⟩,⟨Z2356,(R Z7027 u70 70),Z2356,Z2356⟩,⟨Z3432,(R Z7692 u34 34),Z3432,Z3432⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5359 u48 48) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1509,(R Z6647 u104 104),Z1509,Z1509⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7153 u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3739⟩,⟨⟨(R u15 Z734 15),(R (R Z5713 u48 48) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1848,Z6775,Z1848,Z1848⟩,⟨(R u113 Z2955 113),(R Z7277 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4518 u96 96)⟩,⟨⟨Z1095,(R Z6036 u70 70),Z1095,Z1095⟩,⟨Z2109,(R Z6889 u70 70),Z2109,Z2109⟩,⟨Z3208,(R Z7473 u104 104),Z3208,Z3208⟩,(R (R Z4998 u48 48) u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z5207 u84 84) u86 86),Z156,Z156⟩,⟨Z1376,(R Z6496 u34 34),Z1376,Z1376⟩,⟨Z2390,Z7057,Z2390,Z2390⟩,⟨Z3500,Z7725,Z3500,Z3500⟩⟩,⟨⟨Z581,(R (R Z5393 u48 48) u86 86),Z581,Z581⟩,⟨Z1545,Z6695,Z1545,Z1545⟩,⟨(R u113 Z2732 113),Z7187,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5774,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,Z6817,Z1899,Z1899⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7336 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4606 u48 48)⟩,⟨⟨Z1274,Z6104,Z1274,Z1274⟩,⟨(R u42 Z2152 42),(R Z6915 u70 70),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3226,(R Z7593 u34 34),Z3226,Z3226⟩,(R (R Z5032 u48 48) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z5259 u84 84) u96 96),Z267,Z267⟩,⟨Z1408,(R Z6548 u34 34),Z1408,Z1408⟩,⟨Z2493,Z7102,Z2493,Z2493⟩,⟨Z3581,(R Z7759 u34 34),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z648 79),(R Z5541 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6727 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,(R Z7228 u34 34),Z2787,Z2787⟩,Z3886⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z5813 u48 48),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1927,Z6837,Z1927,Z1927⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7377 u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R (R Z4917 u48 48) u76 76)⟩,⟨⟨Z1297,Z6151,Z1297,Z1297⟩,⟨Z2242,(R Z6944 u70 70),Z2242,Z2242⟩,⟨(R u127 Z3251 127),Z7634,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z5076 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24512 ok24512)
