import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 8855355968876922372112) (lf 12282290311) (lf 12282290311)) (node (lf 47834460741651) (lf 1008918473160163404) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332403) (lf 107763145932836) (lf 8255332403) (lf 8255332403))) (node (node (lf 40133852274697) (lf 107214866432024) (lf 40133852274697) (lf 40133852274697)) (node (lf 133603213631667) (lf 1080976068271767576) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106505241) (lf 93467615510536) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255135803) (lf 8707836073776157229098) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224988445433233416) (lf 927843788759089210) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 680003) (lf 7379562419573154644020) (lf 680003) (lf 680003)) (node (lf 1585337444088905760) (lf 9002749775282748817420) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3490065) (lf 8560262135479863541828) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 1117010368419266646) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 1008908577555513402) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145161) (lf 8117306064141126238228) (lf 16175145161) (lf 16175145161)) (lf 3195205))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 129205167055019) (lf 810743593928343576) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 1117005965339295822) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272185396) (lf 8707755005684329529380) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 5033385995) (lf 819750800632234030) (lf 5033385995) (lf 5033385995)) (node (lf 99517816152213) (lf 1117015860944044056) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 7305793433487435923464) (lf 136904298930391) (lf 136904298930391)) (node (lf 16443613405) (lf 1605700) (lf 16443613405) (lf 16443613405))) (node (node (lf 10134659219) (lf 107215269298240) (lf 10134659219) (lf 10134659219)) (node (lf 112163408068740) (lf 8855364995867386429492) (lf 112163408068740) (lf 112163408068740)) (node (lf 1892547) (lf 97865930522636) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 120959835799626) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 79170474541072) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 918839882737614912) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 134150351650836) (lf 16846250155) (lf 16846250155)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 810737552788455440) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 864791188308672536) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762089264516544363790356) (lf 9150666042126304673878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130775) (lf 8707908128071660404772) (lf 16712130775) (lf 16712130775))) (node (node (lf 5167521805) (lf 1008901984982138926) (lf 5167521805) (lf 5167521805)) (node (lf 135252212596902) (lf 864786791604420654) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765696388745191309338) (lf 129751499767816) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658034801) (lf 1769560) (lf 8658034801) (lf 8658034801))) (node (node (lf 5704458261) (lf 981894683016511560) (lf 5704458261) (lf 5704458261)) (node (lf 7896134315035445444742) (lf 8855274924974350483510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 8707745985290935238668) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 129757942218856) (lf 3375405) (lf 3375405))) (node (node (lf 270353) (lf 7896017190651223769104) (lf 270353) (lf 270353)) (node (lf 130305886871749) (lf 8855401031261475225664) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211023) (lf 8707773011286746021908) (lf 7584211023) (lf 7584211023)) (lf 3424597))) (node (node (node (lf 2617368583) (lf 963877532305375248) (lf 2617368583) (lf 2617368583)) (node (lf 1974447) (lf 981890277923356696) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 7305577260705321746440) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515480) (lf 118758665027626) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3154239499) (lf 864791194952532022) (lf 3154239499) (lf 3154239499)) (node (lf 12953542837) (lf 963865983540953134) (lf 12953542837) (lf 12953542837)) (node (lf 6241869909) (lf 8559955859918876213260) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7748524331441874059332) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 5838921751) (lf 5838921751)) (node (lf 119310502125765) (lf 8043645209526441345082) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 8707809035685718540300) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 417827) (lf 864770298930003984) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 963880277192114248) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 9003001981259928535060) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440993)))) (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (node (lf 1368201) (lf 963849490866536464) (lf 1368201) (lf 1368201)) (node (lf 133605361377491) (lf 8265105227498765598796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 115459727441956) (lf 16443662547) (lf 16443662547))) (node (node (lf 9740205143287027277828) (lf 112161125400600) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061900174174208146) (lf 1117005965339246616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287332377) (lf 97865662087176) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056379) (lf 107764085456946) (lf 2056379) (lf 2056379))) (node (node (lf 9731956877) (lf 981886984287633466) (lf 9731956877) (lf 9731956877)) (node (lf 1728707) (lf 8855301945472603127860) (lf 1728707) (lf 1728707)) (node (lf 123709823844512) (lf 7969741114352389636108) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408153) (lf 9003002007648207601732) (lf 3408153) (lf 3408153))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 93468420816916) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 1008901980485435416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 8855446074954330406990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 120957285662756) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476770955) (lf 878307492130979886) (lf 11476770955) (lf 11476770955)) (node (lf 16443154581) (lf 8043591159733843034158) (lf 16443154581) (lf 16443154581)) (node (lf 123159866687688) (lf 108860778528776) (lf 123159866687688) (lf 123159866687688)) (node (lf 137455329968348) (lf 127556503011396) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 98530627489893313900199942) (lf 1008905279020630068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 115458116829196) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8707854105766852788298) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 1116971880478343184) (lf 221199) (lf 221199)) (node (lf 59928551710789) (lf 8855355995265201438784) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194667) (lf 7748515297854340235284) (lf 7584194667) (lf 7584194667)) (lf 3408207))) (node (node (node (lf 11074084997) (lf 837759150552727568) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 1080963973643681816) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 107763280150566) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787525) (lf 1116999921649516590) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 7527172397661583638574) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 8117540244724680163336) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 1998964) (lf 8657969217) (lf 8657969217))) (node (node (lf 83418980840614172431630340) (lf 1117002671837872200) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 111060070252556) (lf 7047274535) (lf 7047274535)) (node (lf 3506477) (lf 8707836095766389784658) (lf 3506477) (lf 3506477))) (node (node (lf 4362346521) (lf 9150395787665754980368) (lf 4362346521) (lf 4362346521)) (node (lf 130305886871693) (lf 9150566950839874437184) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343)) (lf 3473751))) (node (node (node (lf 10134560903) (lf 1008895936393117712) (lf 10134560903) (lf 10134560903)) (node (lf 1974417) (lf 918844280247222296) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068054) (lf 8559955857719852957704) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775554793) (lf 107763548586026) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956871) (lf 927848737836482614) (lf 9731956871) (lf 9731956871)) (node (lf 12886425780) (lf 1116988373153251374) (lf 12886425780) (lf 12886425780)) (node (lf 6510321741) (lf 6272631652368769122316) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 8707773037675025088580) (lf 3449251) (lf 3449251))) (node (node (lf 14429642887) (lf 1117005970372755534) (lf 14429642887) (lf 14429642887)) (node (lf 119310502125705) (lf 7527172404258653405242) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 8707854071681992327180) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 1466531) (lf 8855301925681393827856) (lf 1466531) (lf 1466531)) (node (lf 1504262753983447054) (lf 1117002666804412488) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1657395039200706664) (lf 7305658340891777351716) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 1116971880478834704) (lf 1908873) (lf 1908873)) (node (lf 1089990970954113218) (lf 8855419052257054507084) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 129753378816036) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004101) (lf 13086916632) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412517) (lf 131948912214040) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769417) (lf 107761266884616) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846250171) (lf 108863597101106) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805715085) (lf 1116994973108994106) (lf 10805715085) (lf 10805715085)) (node (lf 97926681079912863791333380) (lf 7896107282434980642868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 7231889365801174908940) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 120959567364166) (lf 3391773) (lf 3391773))) (node (node (lf 6241394701) (lf 1117015865977405536) (lf 6241394701) (lf 6241394701)) (node (lf 129207314784459) (lf 7527172407557188288576) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 97866467393556) (lf 7181262891) (lf 7181262891)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3178881) (lf 872488965) (lf 872488965)) (node (lf 7315218469) (lf 900818886352863256) (lf 7315218469) (lf 7315218469)) (node (lf 51133264076821) (lf 1008926169741606996) (lf 51133264076821) (lf 51133264076821)) (node (lf 136355885498548) (lf 7969939285930133831716) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 11476885643) (lf 918841538044854318) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 7527091332868290822190) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007624) (lf 111059801817096) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007735) (lf 115462009143366) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 1080971125838446656) (lf 14161436819) (lf 14161436819)) (node (lf 127007486189767) (lf 8265123228703135580212) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 134154512400466) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 783705505637187600) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 8265069192104676802624) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177963) (lf 8707745989688981749780) (lf 16175177963) (lf 16175177963)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 900827137522073616) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 981886979388424216) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713690646) (lf 7231754255613330292744) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2039929) (lf 108862791794726) (lf 2039929) (lf 2039929))) (node (node (lf 112159850864778) (lf 900827139937992756) (lf 112159850864778) (lf 112159850864778)) (node (lf 1414197357163397146) (lf 8855337970971087274030) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1126020867820241050) (lf 6051198665889813790732) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075))) (node (node (lf 98966046916740) (lf 963882483530252364) (lf 98966046916740) (lf 98966046916740)) (node (lf 57730333745223) (lf 8265060179407863906358) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 115458116829196) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 9003074072938827055186) (lf 3506479) (lf 3506479))) (node (node (lf 6510092321) (lf 8264961079325340647440) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629901) (lf 7600977402648716738632) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911055) (lf 8117513229723985657876) (lf 16040911055) (lf 16040911055)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 1080971122617221136) (lf 11208417415) (lf 11208417415)) (node (lf 32439284441139) (lf 1008916274136809496) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348821) (lf 7231862342004387381256) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933528) (lf 8707755008982864412714) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745222791) (lf 1008913531129298998) (lf 11745222791) (lf 11745222791)) (node (lf 175930450911264) (lf 7084369478396991160372) (lf 175930450911264) (lf 175930450911264)) (node (lf 15101305051) (lf 7305649320498383061004) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))) (node (node (lf 84628054144109948558278664) (lf 123156241842260) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 128107668906121) (lf 8855337977568157040698) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196226605860044872) (lf 9003074034455920082956) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425)) (node (node (lf 98967120789636) (lf 8043681215233716191248) (lf 98967120789636) (lf 98967120789636)) (node (lf 131405532684431) (lf 8265123239698251857992) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177961) (lf 7453250307880231714852) (lf 16175177961) (lf 16175177961)) (lf 3309923)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 7181033515) (lf 8855419019271705673744) (lf 7181033515) (lf 7181033515)) (node (lf 51133264076883) (lf 9150666036628746534988) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 7969876235535350530084) (lf 2007157) (lf 2007157))) (node (node (lf 1812045835) (lf 123158389325848) (lf 1812045835) (lf 1812045835)) (node (lf 1387172460461588500) (lf 1117010363385823256) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103971162662587912732344344) (lf 120955406614536) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 134152364916786) (lf 2056437) (lf 2056437))) (node (node (lf 3422724115) (lf 918839888039215168) (lf 3422724115) (lf 3422724115)) (node (lf 112163609419970) (lf 8043699249423435006004) (lf 112163609419970) (lf 112163609419970)) (node (lf 942187) (lf 8560054939110678544396) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 8560262136579375169606) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873855795220) (lf 864770297587499024) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 129206509461643) (lf 8265042170506912530496) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 115458653700116) (lf 15906726059) (lf 15906726059)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 109964249595939) (lf 1409392645) (lf 1409392645)) (node (lf 164933992267812) (lf 981883680853491736) (lf 164933992267812) (lf 164933992267812)) (node (lf 64327672045637) (lf 1117015860944044116) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 9002983975657512042532) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 963865988708352046) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 837765193840148526) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398212635) (lf 115457848393736) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 1654858) (lf 2056439) (lf 2056439))) (node (node (lf 46730922074131) (lf 927851485340483656) (lf 46730922074131) (lf 46730922074131)) (node (lf 127008023109831) (lf 9150593965840568942644) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 107761535320076) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 134154915053656) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 7379508356586416799760) (lf 1237135) (lf 1237135)) (node (lf 59929625468941) (lf 1008911876090396736) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051020) (lf 8560181044298291658772) (lf 131957302051020) (lf 131957302051020)) (lf 3277139))) (node (node (node (lf 7231862348606289805445) (lf 927848735286345744) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 918839882200645656) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 9002641686692668473352) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122649) (lf 97867943788586) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1140973579) (lf 1008905283517022260) (lf 1140973579) (lf 1140973579)) (node (lf 12550758555) (lf 8265060175009817395246) (lf 12550758555) (lf 12550758555)) (node (lf 53332555817045) (lf 81373255860236) (lf 53332555817045) (lf 53332555817045)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619))) (node (node (lf 1677910035) (lf 1117004870861127756) (lf 1677910035) (lf 1677910035)) (node (lf 48933166948361) (lf 8265123229802647207990) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 9003074076237361938520) (lf 3277107) (lf 3277107))) (node (node (lf 1335331) (lf 9150422809263519252496) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 8265060189303468556360) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 8707836061681529323540) (lf 1974385) (lf 1974385)) (lf 3178845))) (node (node (node (lf 1122313) (lf 95662008287256) (lf 1122313) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 112155823800344) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 8707601867903835865096) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905574121688) (lf 120957688315946) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1187857) (lf 900822190994817082) (lf 1187857) (lf 1187857)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7969732107153134878732) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 8117513256112264724548) (lf 3375377) (lf 3375377))) (node (node (lf 10330573015638421438472) (lf 136350381572180) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8560262138234951729288) (lf 8855355991966666555450) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016103) (lf 7305649324896429572116) (lf 16712016103) (lf 16712016103)) (lf 3506497)) (node (node (lf 10847144912192639614982) (lf 918813494458548240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130855776862350) (lf 927853679062138956) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852679251) (lf 8117333094534983532580) (lf 7852679251) (lf 7852679251)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 9150503874056812068880) (lf 15503646887) (lf 15503646887)) (node (lf 102158438002440724053245970) (lf 1080976068271833164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 108862657576996) (lf 7718199347) (lf 7718199347))) (node (node (lf 9740205138888510980100) (lf 105564055535640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6863008549520194945170) (lf 1117004865827602456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 7969759126551875895304) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056435) (lf 8707854088174666743850) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971784716) (lf 107214866645050) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1614019) (lf 7600923348458071916596) (lf 1614019) (lf 1614019)) (node (lf 1585337444088872992) (lf 6272640659568023879692) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 3522833) (lf 8707836088069808390212) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 1008926174237950042) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385855918146) (lf 1080966172667183162) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016073) (lf 8560027921910960783380) (lf 16712016073) (lf 16712016073)) (lf 3260741))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 918829986595848216) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045651) (lf 9150548944137946316878) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 111061680865316) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033517067) (lf 878301994572759086) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 1117024657037197336) (lf 134702322573461) (lf 134702322573461)) (node (lf 136903762043081) (lf 107761266884616) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007277) (lf 115461874925636) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 963877535526600768) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 9150512901047276126260) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8560090967907697573900) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 129755928952906) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 981863889643962384) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 7896125303430559924288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 7305793440084505690132) (lf 15772246187) (lf 15772246187)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 878300893047848976) (lf 4630814725) (lf 4630814725)) (node (lf 1360147563759878182) (lf 900819985864507416) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 102762974708232082422267924) (lf 9150593986731289870426) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 9003074047650059616292) (lf 16712130743) (lf 16712130743))) (node (node (lf 106501) (lf 1008913530592428078) (lf 106501) (lf 106501)) (node (lf 135252212596886) (lf 8043645202929371578414) (lf 135252212596886) (lf 135252212596886)) (node (lf 12765696388194831515674) (lf 134149546344456) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8658034785) (lf 1802332) (lf 8658034785) (lf 8658034785))) (node (node (lf 46730922074117) (lf 1008916280780783688) (lf 46730922074117) (lf 46730922074117)) (node (lf 8486430125394151096454) (lf 7379562420672666271798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 9002893890470824935436) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 134155988795496) (lf 3391789) (lf 3391789))) (node (node (lf 532513) (lf 8043591143241168617488) (lf 532513) (lf 532513)) (node (lf 112713566560397) (lf 9150548936441364922432) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 115458653700116) (lf 7584210991) (lf 7584210991)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 981874338628845584) (lf 4764852231) (lf 4764852231)) (node (lf 16174669969) (lf 1008911876090232856) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 127554758180906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3154239495) (lf 878307492667850806) (lf 3154239495) (lf 3154239495)) (node (lf 1581243) (lf 981880382318870574) (lf 1581243) (lf 1581243)) (node (lf 6241869901) (lf 8707529812508821061644) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 7969885260326791331908) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 1008919579315667022) (lf 12282159251) (lf 12282159251)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 9002956940865608237068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 1351843) (lf 7896071233846752313360) (lf 1351843) (lf 1351843)) (node (lf 43435743043599) (lf 981894675970031688) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657386792662171752) (lf 9003056024455457079316) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473761)))) (node (node (node (node (lf 155655) (lf 3539313) (lf 155655) (lf 155655)) (node (lf 1908903) (lf 981863889644453904) (lf 1908903) (lf 1908903)) (node (lf 120410953375891) (lf 8855401037858544992332) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731907719) (lf 112163272884248) (lf 9731907719) (lf 9731907719)) (node (lf 8929061901273685835922) (lf 117653516222488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426865737) (lf 7969795155348894924808) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315739) (lf 1458226) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956873) (lf 1008908582051905594) (lf 9731956873) (lf 9731956873)) (node (lf 1613893) (lf 9150449850652492824628) (lf 1613893) (lf 1613893)) (node (lf 15101296800) (lf 9002758782482003574796) (lf 15101296800) (lf 15101296800)) (node (lf 3424537) (lf 9003074065242245660740) (lf 3424537) (lf 3424537))) (node (node (lf 14698373275) (lf 1117012567442522202) (lf 14698373275) (lf 14698373275)) (node (lf 120410416455883) (lf 8855446063959214129210) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 7748398204264028389396) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 1080959575597105176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 1008923970718318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320629) (lf 127554355527716) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 900815593925050414) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 8264952088618760306734) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354476007638) (lf 7969885227341442498568) (lf 136354476007638) (lf 136354476007638)) (node (lf 1056891) (lf 129755526299716) (lf 1056891) (lf 1056891))) (node (node (lf 14161207443) (lf 1008911876090257472) (lf 14161207443) (lf 14161207443)) (node (lf 98531217785703672605851654) (lf 1080962874132299828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 118756651761676) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 118761349382226) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 6641611572038928285712) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 9150503900445091135552) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7969876226739257507860) (lf 7584194637) (lf 7584194637)) (lf 3440975))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 11745452175) (lf 864793387331960856) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254343) (lf 6051162634893771505672) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 1359910) (lf 16577781943) (lf 16577781943))) (node (node (lf 79174300680324) (lf 878301994975412276) (lf 79174300680324) (lf 79174300680324)) (node (lf 67623924949035) (lf 7600959373956556062766) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 8560262102494514708488) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657838145) (lf 118761349382226) (lf 8657838145) (lf 8657838145))) (node (node (lf 98966046916740) (lf 927853684363739212) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166964805) (lf 8855301946572114755638) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 8117477196528920117260) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 9002984000946279481426) (lf 3359023) (lf 3359023))) (node (node (lf 6509830169) (lf 6863008529720864587792) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629957) (lf 8855446067257749012544) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194319) (lf 129752305074196) (lf 16175194319) (lf 16175194319)) (lf 3490135))) (node (node (node (lf 13355786375) (lf 1008885487811190800) (lf 13355786375) (lf 13355786375)) (node (lf 16174817425) (lf 927851479636181016) (lf 16174817425) (lf 16174817425)) (node (lf 1108004270018969750) (lf 8707529810309797806088) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775554777) (lf 7969876238833885413418) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13892722831) (lf 107214598209590) (lf 13892722831) (lf 13892722831)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 6567779557548658819084) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 115461874925636) (lf 3482023) (lf 3482023))) (node (node (lf 14429905047) (lf 117660831105108) (lf 14429905047) (lf 14429905047)) (node (lf 128107668906181) (lf 900822185693216826) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196226605860044900) (lf 9003001976861882023948) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473723)) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 131405532717255) (lf 8265105225299742343240) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 91270471270436) (lf 132507192107241) (lf 132507192107241)) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 8265105194513416765456) (lf 127554490237064) (lf 127554490237064)) (node (lf 981902380672499858) (lf 9150566957436944203852) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490069641) (lf 117658683621400) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412501) (lf 136347495596056) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287234073) (lf 1114120) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846119099) (lf 115460666966066) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715081) (lf 1116999922454822970) (lf 10805715081) (lf 10805715081)) (node (lf 97926681115941660810297348) (lf 8265042163909842763828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 7305676342096147333132) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 127556637229126) (lf 3440925) (lf 3440925))) (node (node (lf 6241296397) (lf 1117024662070427760) (lf 6241296397) (lf 6241296397)) (node (lf 120410282221707) (lf 7600959383852160712768) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 89619861889040) (lf 1409359877) (lf 1409359877)) (node (lf 7315218445) (lf 918833285130780696) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610181) (lf 1080983764853276756) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8117513238520078680100) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 927848737299611694) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 819750795330633774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 7969903241739952013320) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 118760544075846) (lf 1007727) (lf 1007727))) (node (node (lf 7748434236364146507923) (lf 1116998271643877440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 113812943986823) (lf 8855419039062914973748) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 134149814779916) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 120960775323736) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 8855365002464456196160) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 9002893894868871446548) (lf 132507057873101) (lf 132507057873101)) (lf 3162451))) (node (node (node (lf 11074183301) (lf 918823943845543952) (lf 11074183301) (lf 11074183301)) (node (lf 16040452239) (lf 1008908577555300376) (lf 16040452239) (lf 16040452239)) (node (lf 12618104419007622332438) (lf 76974940848136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528440393833) (lf 7969885243834116915238) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112159649513604) (lf 927848737702264884) (lf 112159649513604) (lf 112159649513604)) (node (lf 12550824107) (lf 9150485876150976970798) (lf 12550824107) (lf 12550824107)) (node (lf 1126020867820175514) (lf 6272559594774731063308) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195139) (lf 129756868477016) (lf 3195139) (lf 3195139))) (node (node (lf 98966046916740) (lf 981896882039767116) (lf 98966046916740) (lf 98966046916740)) (node (lf 48933166964745) (lf 8855355989767643299894) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 118756651761676) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 8707854113463434182744) (lf 3522863) (lf 3522863))) (node (node (lf 15100813457) (lf 7527109330774125920272) (lf 15100813457) (lf 15100813457)) (node (lf 1062970472097464516) (lf 918844280784126024) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 8560235087493820203028) (lf 16040911023) (lf 16040911023)) (lf 3473755))) (node (node (node (lf 13355901063) (lf 1116999919636250640) (lf 13355901063) (lf 13355901063)) (node (lf 63225610018867) (lf 1080973869248479256) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106603593) (lf 90169080578056) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708437736) (lf 111062083518506) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13892706439) (lf 1080971125167358006) (lf 13892706439) (lf 13892706439)) (node (lf 175930450911264) (lf 819754093865517108) (lf 175930450911264) (lf 175930450911264)) (node (lf 14832853197) (lf 7453223273088327909388) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 129755526299716) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454868) (lf 123158389325908) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1044953874296258756) (lf 918836584202731578) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803303) (lf 6272631656766815633428) (lf 136905372803303) (lf 136905372803303)) (lf 3408193)) (node (node (lf 1368103) (lf 8265042144118633463824) (lf 1368103) (lf 1368103)) (node (lf 130855776895174) (lf 8855446071655795523656) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990184) (lf 93469494558756) (lf 132507124990184) (lf 132507124990184)) (lf 3342691)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 7181131819) (lf 8855446040869469945872) (lf 7181131819) (lf 7181131819)) (node (lf 48933972369477) (lf 981897974504915022) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 8707745998485074772004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5033271307) (lf 131954482479128) (lf 5033271307) (lf 5033271307)) (node (lf 12148170917) (lf 1008926169741606936) (lf 12148170917) (lf 12148170917)) (node (lf 103972048106303450790821912) (lf 127552476479496) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16846266589) (lf 8707836078174203740210) (lf 16846266589) (lf 16846266589))) (node (node (lf 5570207763) (lf 918841539252813888) (lf 5570207763) (lf 5570207763)) (node (lf 918844288368394372) (lf 8265060178308352278580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106994141370981130044981282) (lf 8707628891700623392780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 8707836089169320017990) (lf 3359007) (lf 3359007))) (node (node (lf 1279072873855795212) (lf 900799095143333904) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8634058124478226456770) (lf 8855337980866691924032) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 118757188632596) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 107212047581200) (lf 2483134469) (lf 2483134469)) (node (lf 164933992267788) (lf 1008905279020367896) (lf 164933992267788) (lf 164933992267788)) (node (lf 51132995510293) (lf 1117024657037197396) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 8560280132286187012132) (lf 7986667575) (lf 7986667575))) (node (node (lf 106507) (lf 963877534318641198) (lf 106507) (lf 106507)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 118756383326216) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056431) (lf 118760812511306) (lf 2056431) (lf 2056431))) (node (node (lf 5704425491) (lf 927851487487967304) (lf 5704425491) (lf 5704425491)) (node (lf 118211393151111) (lf 9150666023434607001652) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 7748515293456293724172) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 127558113624156) (lf 3195179) (lf 3195179))) (node (node (lf 87971266216078) (lf 7527082309176361648144) (lf 87971266216078) (lf 87971266216078)) (node (lf 12249052438445024641036) (lf 1080969471202066496) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 111060607123476) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 1105927) (lf 79170474631184) (lf 1105927) (lf 1105927)) (node (lf 1071952929991475342) (lf 927847081589604376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 6051198663690790535176) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 97867943788586) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973575) (lf 1008913530995081268) (lf 1140973575) (lf 1140973575)) (node (lf 16845856939) (lf 8855355985369596788782) (lf 16845856939) (lf 16845856939)) (node (lf 53332555817037) (lf 7748299120674179547148) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260675) (lf 134155988795496) (lf 3260675) (lf 3260675))) (node (node (lf 1677910023) (lf 113262784577614) (lf 1677910023) (lf 1677910023)) (node (lf 57729259970569) (lf 8855446061760190873654) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 9003056064037875679324) (lf 3326259) (lf 3326259))) (node (node (lf 303139) (lf 7379562399781945344016) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 8855355999663247949896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 9002983966861419020308) (lf 62129856946281) (lf 62129856946281)) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 107214061027352) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617462112403) (lf 963882476215304216) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769431) (lf 7969741112153366380552) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 127554758180906) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 900827140340645946) (lf 9346855575561) (lf 9346855575561)) (node (lf 565315) (lf 8264979113515059462196) (lf 565315) (lf 565315)) (node (lf 1585337444088905816) (lf 8117306059743079727116) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3408145) (lf 8707809066472044118084) (lf 3408145) (lf 3408145))) (node (node (lf 1269787) (lf 136352529055828) (lf 1269787) (lf 1269787)) (node (lf 1044953874296258696) (lf 9150503897146556252218) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257865) (lf 7453223277486374420500) (lf 15638257865) (lf 15638257865)) (lf 3522881)) (node (node (lf 12282355879) (lf 7896125277042280857616) (lf 12282355879) (lf 12282355879)) (node (lf 1071970524325265550) (lf 8855365009061525962828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219)) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 927820693713305616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 1117004865827668044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 111061680865316) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205143286557491204) (lf 107215269134360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273753084066) (lf 113255335444504) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287332425) (lf 8560054936911655288840) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 9003001993354556440618) (lf 2056427) (lf 2056427))) (node (node (lf 1224996691971784712) (lf 963872585778118714) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630403) (lf 864790090139303988) (lf 1630403) (lf 1630403)) (node (lf 123709890961569) (lf 91268860657676) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277077) (lf 9002983993249698086980) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 14698111123) (lf 14698111123)) (node (lf 99740291179273090748661770) (lf 1116994970223018042) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 8707601874500905631764) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3293509))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 927837185984806936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995624981) (lf 8265123242996786741326) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724904574675183108148) (lf 115459727441956) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597722763) (lf 837765199141748782) (lf 9597722763) (lf 9597722763)) (node (lf 12148056213) (lf 7600869301964008489006) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930377) (lf 7969876220142187741192) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007261) (lf 118760409858116) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 981890282822516800) (lf 12013707411) (lf 12013707411)) (node (lf 47834058006599) (lf 963869282075836468) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 134153975529546) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 1008885487810838544) (lf 270351) (lf 270351)) (node (lf 1679437) (lf 8043699256020504772672) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7453367392674450538516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 819744752043212816) (lf 9463472261) (lf 9463472261)) (node (lf 1360147563759878158) (lf 918834384642424856) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 102762974726246480931749908) (lf 9150666044325327929434) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880279) (lf 93469628776486) (lf 16577880279) (lf 16577880279))) (node (node (lf 630797) (lf 1080971124630487086) (lf 630797) (lf 630797)) (node (lf 135252212498582) (lf 8265006131814288850990) (lf 135252212498582) (lf 135252212498582)) (node (lf 121510733439179) (lf 7969939270536971042824) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034753) (lf 1900648) (lf 8658034753) (lf 8658034753))) (node (node (lf 46732801155093) (lf 1080973872671359048) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486466154191170060422) (lf 7527136373262611120182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 134156257230956) (lf 3440941) (lf 3440941))) (node (node (lf 794657) (lf 8264952072126085890064) (lf 794657) (lf 794657)) (node (lf 130306960629963) (lf 8265123235300205346880) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449731119) (lf 118757188632596) (lf 7449731119) (lf 7449731119)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 1080969471201902616) (lf 1581201) (lf 1581201)) (node (lf 1108004270019068102) (lf 7969660047360073564168) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872528070710259417176) (lf 129753781469226) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5301985295) (lf 900827140072210486) (lf 5301985295) (lf 5301985295)) (node (lf 1532085) (lf 1008901980485746734) (lf 1532085) (lf 1532085)) (node (lf 53332555767885) (lf 9002677717688710758412) (lf 53332555767885) (lf 53332555767885)) (node (lf 3350935) (lf 111063828348996) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 1080977171206242382) (lf 14429642899) (lf 14429642899)) (node (lf 110514274869385) (lf 8855301948771138011194) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 8707836057283482812428) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 1368227) (lf 8043645186436697161744) (lf 1368227) (lf 1368227)) (node (lf 1504262753983479878) (lf 1008916274136907848) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1657395039200723052) (lf 9003074038853966594068) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3178869) (lf 155659) (lf 155659)) (node (lf 1351817) (lf 1008885487811330064) (lf 1351817) (lf 1351817)) (node (lf 133605092909203) (lf 9150548943038434689100) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 120957285662756) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490004103) (lf 113262784528408) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 119852807913496) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 8560090965708674318344) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315707) (lf 129754318340146) (lf 16846315707) (lf 16846315707))) (node (node (lf 88520417976457) (lf 1008913531397734458) (lf 88520417976457) (lf 88520417976457)) (node (lf 46734412161093) (lf 7600959377255090946100) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101264032) (lf 6567806579146423091212) (lf 15101264032) (lf 15101264032)) (node (lf 3490073) (lf 115462009143366) (lf 3490073) (lf 3490073))) (node (node (lf 981886983751221386) (lf 1080987066810892384) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 129206509478091) (lf 9150593969139103825978) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 8117333085738890510356) (lf 7449960491) (lf 7449960491)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 1080981565829988436) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662517) (lf 129753378816036) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 8855247898978539700270) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354006221000) (lf 8560181037701221892104) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056887) (lf 134153572876356) (lf 1056887) (lf 1056887))) (node (node (lf 12013756563) (lf 1008913531800387648) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821732469624815622) (lf 1116991671688134708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 120955675049996) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 120960372670546) (lf 3309861) (lf 3309861))) (node (node (lf 1288047087359016974) (lf 6862972500923845558288) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 59929625469003) (lf 927847081992372288) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315693645) (lf 8117450179329202356244) (lf 7315693645) (lf 7315693645)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 918836583665713176) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 120957419880486) (lf 16577650871) (lf 16577650871))) (node (node (lf 918813498284261508) (lf 837768497676632116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1414162721943142426) (lf 900815588623450158) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 138003407855771) (lf 8707836055084459556872) (lf 138003407855771) (lf 138003407855771)) (node (lf 14167680478939081080896) (lf 120960372670546) (lf 14167680478939081080896) (lf 14167680478939081080896))) (node (node (lf 10000416900) (lf 927853686511222860) (lf 10000416900) (lf 10000416900)) (node (lf 57729259987013) (lf 8855337975369133785142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 8707773006888699510796) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 8560280157574954451026) (lf 3408175) (lf 3408175))) (node (node (lf 4362346513) (lf 7084369458605781860368) (lf 4362346513) (lf 4362346513)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 134150351650836) (lf 16040943823) (lf 16040943823)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 1008913528579162128) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 109956800512024) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108003719927611542) (lf 6272631650169745866760) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456473) (lf 8707746001783609655338) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745222795) (lf 963870386754863158) (lf 11745222795) (lf 11745222795)) (node (lf 21475368992) (lf 9150593962542034059310) (lf 21475368992) (lf 21475368992)) (node (lf 12839366271999406669900) (lf 90169349013516) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3383707) (lf 118760409858116) (lf 3383707) (lf 3383707))) (node (node (lf 963870385950048390) (lf 119857706909780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119310502109321) (lf 8043681238323460374586) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 8707908114877520871436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506491)) (node (node (lf 10773348927598900822020) (lf 7600959357463881646096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 113813078204559) (lf 8855401035659521736776) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194349) (lf 7231889378995314442276) (lf 16175194349) (lf 16175194349)) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8855401004873196158992) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 8855446073854818779212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 107763145932836) (lf 16309182643) (lf 16309182643))) (node (node (lf 900799099506311300) (lf 117660831105048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987297813) (lf 1008923970718318616) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 115457848393736) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846332141) (lf 127555295051826) (lf 16846332141) (lf 16846332141))) (node (node (lf 720655664502898824) (lf 900825489529700416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97926681115943859833552900) (lf 8855337974269622157364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 93467883945996) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 129755660517446) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888104259596) (lf 783705503086870544) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 129207314800843) (lf 900825484228100160) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 107762072190996) (lf 16846266603) (lf 16846266603)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 95668450910254) (lf 2483101701) (lf 2483101701)) (node (lf 7315169293) (lf 927840484519739416) (lf 7315169293) (lf 7315169293)) (node (lf 48933972254741) (lf 1117012562409111636) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147507) (lf 9002956954059747770404) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624500363) (lf 95668451049518) (lf 13624500363) (lf 13624500363)) (node (lf 1396180759362289686) (lf 8855256906177794457646) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 51133398278219) (lf 8560199052099731406856) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 127556637229126) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 9150566944242804670516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 7305793435686459179020) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 127557845188696) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 6862999522521609830416) (lf 1269911) (lf 1269911)) (node (lf 51132458639373) (lf 963875879145603136) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726093) (lf 108861583835156) (lf 15906726093) (lf 15906726093)) (lf 3195219))) (node (node (node (lf 13221666949) (lf 918841536031588368) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1116994970222805016) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 7969624018563054534664) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 127554489745446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 112159850864772) (lf 981883685752750132) (lf 112159850864772) (lf 112159850864772)) (node (lf 12550824091) (lf 918829987132964910) (lf 12550824091) (lf 12550824091)) (node (lf 1126020317460381850) (lf 81373255860236) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3219847) (lf 129757136912476) (lf 3219847) (lf 3219847))) (node (node (lf 12080816260) (lf 1008918479804039244) (lf 12080816260) (lf 12080816260)) (node (lf 57729259986953) (lf 981884780365381686) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 120955675049996) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 9003002018643323879512) (lf 3162419) (lf 3162419))) (node (node (lf 15101075617) (lf 837748701165731856) (lf 15101075617) (lf 15101075617)) (node (lf 990904631520952460) (lf 7896125307828606435400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040714415) (lf 9002956945263654748180) (lf 16040714415) (lf 16040714415)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 95660598911000) (lf 13356032135) (lf 13356032135)) (node (lf 63225878454323) (lf 1117002666804314136) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882133) (lf 7969732104954111623176) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 115460130095146) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13892968591) (lf 864793393975787578) (lf 13892968591) (lf 13892968591)) (node (lf 175930450911264) (lf 7600896326860307644468) (lf 175930450911264) (lf 175930450911264)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 134153572876356) (lf 3293449) (lf 3293449))) (node (node (lf 10330573011789929414664) (lf 131952334995540) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 972888033719779464) (lf 8043699252721969889338) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175145191) (lf 90169885884436) (lf 16175145191) (lf 16175145191)) (lf 3440961)) (node (node (lf 10846928735012479320070) (lf 8855337954478412857360) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813011087502) (lf 9150593976835685220424) (lf 113813011087502) (lf 113813011087502)) (node (lf 1990771) (lf 7748398213060121411620) (lf 1990771) (lf 1990771)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 9150593946049359642640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327403610195) (lf 1008919572671791182) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087124272316500) (lf 9002893903664964468772) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2885804043) (lf 136352529055768) (lf 2885804043) (lf 2885804043)) (node (lf 12148170901) (lf 1080983764853276696) (lf 12148170901) (lf 12148170901)) (node (lf 103972048137830297584074776) (lf 129751499767816) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056429) (lf 108864805060676) (lf 2056429) (lf 2056429))) (node (node (lf 5570256915) (lf 927847087293972544) (lf 5570256915) (lf 5570256915)) (node (lf 918844288368394372) (lf 9150503893848021368884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 9002776796880513089548) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 115462277578826) (lf 3408159) (lf 3408159))) (node (node (lf 1279072873453092876) (lf 918813493921251344) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8043708269824413548682) (lf 9150485886046581620800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 120956211920916) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 783715955024183312) (lf 4630618117) (lf 4630618117)) (node (lf 164933992218636) (lf 1080962874132037656) (lf 164933992218636) (lf 164933992218636)) (node (lf 64327672045589) (lf 8855446079352376918102) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 8707854084876131860516) (lf 16712130803) (lf 16712130803))) (node (node (lf 139277) (lf 981880387217866798) (lf 139277) (lf 139277)) (node (lf 135801968320663) (lf 9150422825756193669166) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 120955406614536) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 120959835799626) (lf 2023663) (lf 2023663))) (node (node (lf 1677893637) (lf 109964249694280) (lf 1677893637) (lf 1677893637)) (node (lf 127007486173319) (lf 8043618185729653817398) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 7969876222341210996748) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 129757136912476) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 7600869285471334072336) (lf 1318945) (lf 1318945)) (node (lf 12249124496039062568972) (lf 1116998268757901376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211051) (lf 7748542319452104507412) (lf 7584211051) (lf 7584211051)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 89619862028304) (lf 2617319431) (lf 2617319431)) (node (lf 1581231) (lf 105558753935384) (lf 1581231) (lf 1581231)) (node (lf 119311441649815) (lf 81372987424776) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950943320) (lf 107763548586026) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154255887) (lf 1080962877555081268) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 9150503890549486485550) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321755) (lf 7969660049559096819724) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 134156257230956) (lf 3285391) (lf 3285391))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 57730333745161) (lf 7527136375461634375738) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 7969939272735994298380) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 9003074085033454960744) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 7527136352371890192400) (lf 319523) (lf 319523)) (node (lf 1062970472097415308) (lf 9150503904843137646664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084186217) (lf 8560280123490093989908) (lf 70926084186217) (lf 70926084186217)) (lf 3375457))) (node (node (node (lf 13745036271621) (lf 107214463729688) (lf 13745036271621) (lf 13745036271621)) (node (lf 133602945179827) (lf 981896874993221656) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348761) (lf 8707610875103090622472) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332411) (lf 129753781469226) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035172900632860393480) (lf 918836589504331834) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 8855274923874838855732) (lf 581699) (lf 581699)) (node (lf 1585320401323098144) (lf 8560027917512914272268) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440913) (lf 9002956971651933814852) (lf 3440913) (lf 3440913))) (node (node (lf 483355) (lf 1008923977362178134) (lf 483355) (lf 483355)) (node (lf 1044953874296242312) (lf 8265069188806141919290) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136905372803273) (lf 90169885884436) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 11745419399) (lf 8043699229632225706000) (lf 11745419399) (lf 11745419399)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 97867541135396) (lf 7986896947) (lf 7986896947)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 8265069165716397735952) (lf 1368229) (lf 1368229)) (node (lf 102158438020456222074355730) (lf 8043744298613848326220) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 1343524) (lf 16846332147) (lf 16846332147))) (node (node (lf 9740205143287027277830) (lf 109964249595928) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929043885775664726162) (lf 963883575726948376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769429) (lf 8707628889501600137224) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 8707908131370195288106) (lf 2056411) (lf 2056411))) (node (node (lf 1224996691971768328) (lf 963877535123947578) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 15101296856) (lf 91268860657676) (lf 15101296856) (lf 15101296856)) (node (lf 3375385) (lf 8707854102468317904964) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 1080983768276009050) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233316286277107722) (lf 8855419042361449857082) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 93468420816916) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 1053944579064422562) (lf 95663149137944) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 8855419053356566134862) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087123332661300) (lf 118758262374436) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10403029131) (lf 864786796906020910) (lf 10403029131) (lf 10403029131)) (node (lf 16443154597) (lf 810743596075876398) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867454570696) (lf 9002893888271801679880) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1941725) (lf 120959433146436) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 981891934036115520) (lf 14161191059) (lf 14161191059)) (node (lf 56630687948871) (lf 981883680853753908) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 1146892) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8707836091368343273546) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 1080943082922508304) (lf 221207) (lf 221207)) (node (lf 51132458688581) (lf 8265060184905422045248) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 878301992559493136) (lf 10000343173) (lf 10000343173)) (node (lf 1360147563759845390) (lf 100061195714584) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102762974726248130400518164) (lf 9150666047623862812768) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 7969759143044550311974) (lf 16577880247) (lf 16577880247))) (node (node (lf 112709673787531) (lf 1116988376039227438) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107986125593821334) (lf 8855301942174068244526) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 8117513223126915891208) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 1933420) (lf 8657969249) (lf 8657969249))) (node (node (lf 5704687637) (lf 1080973874818842696) (lf 5704687637) (lf 5704687637)) (node (lf 8486466157489704943750) (lf 864791189650931766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 8707754992490189996044) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 8117540285406610391122) (lf 3457325) (lf 3457325))) (node (node (lf 2214797329) (lf 8855247882485865283600) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 8855419045659984740416) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 120956211920916) (lf 16175194347) (lf 16175194347)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 1008885487810928656) (lf 9597689991) (lf 9597689991)) (node (lf 1974465) (lf 1116998268757737496) (lf 1974465) (lf 1974465)) (node (lf 972895731106496662) (lf 8117233999950018412552) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872528070710125199448) (lf 134151828045866) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 9731956875) (lf 918841538581725238) (lf 9731956875) (lf 9731956875)) (node (lf 1581237) (lf 1080959575597416494) (lf 1581237) (lf 1581237)) (node (lf 6510321749) (lf 6125057699778824273932) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 8117477227315245695044) (lf 3416479) (lf 3416479))) (node (node (lf 12282159239) (lf 1080977173353726030) (lf 12282159239) (lf 12282159239)) (node (lf 128107668906183) (lf 9150449853951027707962) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642343) (lf 9002983962463372509196) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 1400995) (lf 8265006115321614434320) (lf 1400995) (lf 1400995)) (node (lf 1504262753983479822) (lf 1080973869248577608) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657395039200723048) (lf 6272640672762163413028) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908901) (lf 1080943082922999824) (lf 1908901) (lf 1908901)) (node (lf 133605361344659) (lf 8265123241897275113548) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731907717) (lf 10939432984) (lf 9731907717) (lf 9731907717)) (node (lf 29140480991253) (lf 123151745450008) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 8707664918298619166728) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250203) (lf 134152364916786) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940489) (lf 1080966176089964602) (lf 9731940489) (lf 9731940489)) (node (lf 97926681115943860034904130) (lf 900818887158333492) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 93467883945996) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 118760544075846) (lf 3375389) (lf 3375389))) (node (node (lf 1812111373) (lf 1080987068958376032) (lf 1812111373) (lf 1812111373)) (node (lf 113813212455051) (lf 9150666026733141884986) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266859) (lf 8707628896098669903892) (lf 8255266859) (lf 8255266859)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 2885984269) (lf 864790088797028376) (lf 2885984269) (lf 2885984269)) (node (lf 64327672078421) (lf 1117010363385823316) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114357) (lf 134151425392676) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624270987) (lf 918829992434565166) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9150395804158429397038) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 8707754990291166740488) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1056879) (lf 1622086) (lf 1056879) (lf 1056879))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 14161240211) (lf 14161240211)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 1089999768120737954) (lf 127552744914956) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3326245) (lf 129756465823826) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 7084333429808762830864) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 8043708263219759530048) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 8560172037099036901396) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 900809545336029200) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 102260219002904) (lf 11745419407) (lf 11745419407)) (node (lf 12618104419557713788950) (lf 76974940848136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9150697582724241866934) (lf 129753513033766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 864790095440904244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1414197357163462682) (lf 8265042160611307880494) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1126020867820241098) (lf 9002983960264349253640) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162371) (lf 134154512400466) (lf 3162371) (lf 3162371))) (node (node (lf 12080816274) (lf 112163272949836) (lf 12080816274) (lf 12080816274)) (node (lf 40136939708425) (lf 918834385179476022) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9002920912068589207564) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 9003002015344788996178) (lf 3457327) (lf 3457327))) (node (node (lf 6509830161) (lf 819734302656217104) (lf 6509830161) (lf 6509830161)) (node (lf 130305886822541) (lf 9150666030031676768320) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 7969939277134040809492) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 1080953530431176720) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 963880277192015896) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 108863060230186) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706443) (lf 981891933365026870) (lf 13892706443) (lf 13892706443)) (node (lf 21475885121) (lf 9150666020136072118318) (lf 21475885121) (lf 21475885121)) (node (lf 123709890977997) (lf 7231862344203410636812) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178761) (lf 120959433146436) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 119859854393428) (lf 48929945329673) (lf 48929945329673)) (node (lf 128106595131529) (lf 8265042167208377647162) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 9003056020057410568204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935)) (node (node (lf 12148056197) (lf 900799095949033488) (lf 12148056197) (lf 12148056197)) (node (lf 131405532717199) (lf 9150548940839411433544) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 7305676355290286866468) (lf 16175194345) (lf 16175194345)) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 8265123208911926280208) (lf 3959808043) (lf 3959808043)) (node (lf 1089990970752647314) (lf 9150593979034708475980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 7748515306650433257508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 119859854393368) (lf 1138699) (lf 1138699)) (node (lf 1387172460461703188) (lf 1080981565829988376) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426767385) (lf 118756383326216) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846332125) (lf 129754318340146) (lf 16846332125) (lf 16846332125))) (node (node (lf 1204243) (lf 900827140743299136) (lf 1204243) (lf 1204243)) (node (lf 112713432342661) (lf 918833285667848244) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 8117333081340843999244) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626674442252) (lf 810727101253746704) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 120410416439435) (lf 8043681241621995257920) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 1212436) (lf 15906726091) (lf 15906726091)) (lf 3490121))) (node (node (node (lf 4630585349) (lf 107215269134371) (lf 4630585349) (lf 4630585349)) (node (lf 164929563033612) (lf 98961684070424) (lf 164929563033612) (lf 164929563033612)) (node (lf 64327403610133) (lf 1080987063388209236) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 8707836070477622345764) (lf 8121147479) (lf 8121147479))) (node (node (lf 7453250302387237781643) (lf 107214061338670) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1396180759362191382) (lf 7527109347266800336942) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 67626206978123) (lf 8707773004689676255240) (lf 67626206978123) (lf 67626206978123)) (node (lf 1720445434587955310) (lf 129755660517446) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 1677893651) (lf 918844288233209928) (lf 1677893651) (lf 1677893651)) (node (lf 118210990497927) (lf 8855446060660679245876) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 7453367388276404027404) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 129756868477016) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 7084360451406527102992) (lf 1269903) (lf 1269903)) (node (lf 59928551661581) (lf 981890277923520576) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 8117459186528457113620) (lf 16175177933) (lf 16175177933)) (lf 3227987))) (node (node (node (lf 13221798021) (lf 927831143100301328) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 900825483422728216) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 8707493781512778776584) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122665) (lf 129753513033766) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 981891933230809140) (lf 1171471) (lf 1171471)) (node (lf 16845856947) (lf 8043699246124900122670) (lf 16845856947) (lf 16845856947)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 134155183489116) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 1080963973643927606) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 8707908156658962727000) (lf 3195187) (lf 3195187))) (node (node (lf 123158188531856) (lf 8264979093723850162192) (lf 123158188531856) (lf 123158188531856)) (node (lf 1062962225558880396) (lf 8043699260418551283784) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855513644349823500462) (lf 8117540251321749930004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 95668450738200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 927853678659469336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106603545) (lf 8560027915313891016712) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905708339416) (lf 118758665027626) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7600842263877932630150) (lf 878307492936286266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581217) (lf 837768492375031860) (lf 1581217) (lf 1581217)) (node (lf 123160135155916) (lf 7748371178268217606156) (lf 123160135155916) (lf 123160135155916)) (node (lf 3326217) (lf 7969939303522319876164) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421454856) (lf 131954482479188) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1044945627757707400) (lf 8265060181606887161914) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 7231862348601457147924) (lf 136904835915977) (lf 136904835915977)) (lf 3473729)) (node (node (lf 10847144907794593103878) (lf 9150485859658302554128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130855776895118) (lf 9150666034429723279432) (lf 130855776895118) (lf 130855776895118)) (node (lf 8255348851) (lf 7969759141945038684196) (lf 8255348851) (lf 8255348851)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 9150666003643397701648) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 1080977167783460942) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087124272316468) (lf 108862657576996) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033287691) (lf 810743601377476654) (lf 5033287691) (lf 5033287691)) (node (lf 16443154611) (lf 1080987063388209176) (lf 16443154611) (lf 16443154611)) (node (lf 123709622509769) (lf 134149546344456) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056413) (lf 111063828348996) (lf 2056413) (lf 2056413))) (node (node (lf 5570453523) (lf 927848738507571264) (lf 5570453523) (lf 5570453523)) (node (lf 109964384813188) (lf 927840484922605620) (lf 109964384813188) (lf 109964384813188)) (node (lf 1990887) (lf 97865930522636) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 118760812511306) (lf 3440927) (lf 3440927))) (node (node (lf 1279072873855746060) (lf 927820693310210064) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 8634004080183119200394) (lf 7600977398250670227520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 129752305074196) (lf 16846250187) (lf 16846250187)) (lf 3293515))) (node (node (node (lf 2483200005) (lf 878297594512916496) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1116991671687872536) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 9150593984532266614870) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 9003001990056021557284) (lf 16712130791) (lf 16712130791))) (node (node (lf 5167521805) (lf 981891932828155950) (lf 5167521805) (lf 5167521805)) (node (lf 100617260679318) (lf 7527136368864564609070) (lf 100617260679318) (lf 100617260679318)) (node (lf 12765696388745191374874) (lf 127552476479496) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16779231470) (lf 1720402) (lf 16779231470) (lf 16779231470))) (node (node (lf 3556974613) (lf 963880284506996808) (lf 3556974613) (lf 3556974613)) (node (lf 8486466157489772093634) (lf 8264979114614571089974) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 8117450174931155845132) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 134155183489116) (lf 3309867) (lf 3309867))) (node (node (lf 270361) (lf 810727103401459728) (lf 270361) (lf 270361)) (node (lf 121509793849541) (lf 8265105220901695832128) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 8117477200926966628372) (lf 7584211047) (lf 7584211047)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 107212048072720) (lf 4764803079) (lf 4764803079)) (node (lf 1433745) (lf 963875879145439256) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 7231790284410349322248) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515496) (lf 1392682) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5301739535) (lf 878304194132918326) (lf 5301739535) (lf 5301739535)) (node (lf 1126002723126591642) (lf 927837186387722286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294605) (lf 8117234002149041668108) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 981897981551394894) (lf 5838675991) (lf 5838675991)) (node (lf 12101532535098123534344) (lf 864793388674187322) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781927) (lf 8560235083095773691916) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 352291) (lf 7600923328666862616592) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 927851480038883400) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 8707854076080038838292) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408225))) (node (node (node (lf 40133315338245) (lf 107214597963800) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816619585683) (lf 1008918473160097816) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882121) (lf 93467615510536) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255266875) (lf 134151828045866) (lf 8255266875) (lf 8255266875))) (node (node (lf 10035172900632860393480) (lf 918841538850160698) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 614467) (lf 9150422829054728552500) (lf 614467) (lf 614467)) (node (lf 12987084341976316444704) (lf 8707601870102859120652) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 3457297) (lf 8117540277710028996676) (lf 3457297) (lf 3457297))) (node (node (lf 745499) (lf 1080981571400237142) (lf 745499) (lf 745499)) (node (lf 1663051) (lf 981886979388637242) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 7748371182666264117268) (lf 16712081641) (lf 16712081641)) (lf 3178821)) (node (node (lf 15503581351) (lf 8265060158517142978576) (lf 15503581351) (lf 15503581351)) (node (lf 50033618231379) (lf 981896874993287244) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332435) (lf 97867541135396) (lf 8255332435) (lf 8255332435)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c28b45dd86060c822d6c58b0b1237c22c6c54b005e03e406a4517901a1fd4298856f0a2e16322c7c6530cae14c400480070bb6159c35b85f70a350876002821c8b1b187c14681528a97101c002c005040e392a28ac6dd0f7114462a3832a89db0f2c19044c38ade127636a87f68937001424d80351c56082c6f5449b841e081c72a44438dba1d6213ac6d50f15001606e80df01f2001413a85490002001c0fb87330daa1e6c01b849b005e002400180d501960e9405480ab1cd20f3c73e84431ce5126e0188d26888716241c24275806a00bc13a8407019602a46f94275805e09d406580a9041e39ea165c303063d09d60188274843b00dc01a8e1483eb208c399400581ba01fc0d481a5006e00c40198007000200140fa854903ee1cc439986d10daa1f643fa873b0f6a1fb410e85110a32162c2c6858f0b2215b42b786c10bca1ffc40088050dda1b9c37587cf104e1c443d087bf0fc61adc0cb83bd0c6e19543298f870a06110c26184ec843b03740d481a5006a00c40198009000e000c10e81950e1e1c5437686eb0ece1d1c167823d0cfa14c428d41f5800a037406f80f9006a00bc0048007000600040fa81f70e661b543cd82cb080e035406583a50156388c2c88384880f00d40188cf4859700cc01784071f0107d62a585150a1e001406e80df01f206a40d28035006200cc0178009000e000c0ca870f0e221c5437686e70dd61d9c4008747047a0b2c7c0849b01aa032c1d280ab03e9126e01a8031006600bc6758cd1093304940a944538dc21e7a165c0dd01be03e40d48035006200cc0178009000e000c16580d501960e9405581f5080f083c74a829d1b910b2e165820f19d60a7466842cb9a460a7467041f59c460e143cc879f0da21b843fd873f043a0b3c35585e70b5d001606e807f0352069401a803100660024003800103ea101c2a481f70e621ccc36886d50fea1fb400282cb0436065438787150dda1bac4138747047a14c428d856d0ade18d42ed85dd0d6d00163ab873b000e001400182790a320872222c747100e1c52203c0351c0e0eee1078ec4853320843984275841e355a0fac0dd0352069401a80310066002400380030002065438a86eb0e8e08f42c5873903ea1ccc36a873b0fda08741658275080e0a6429885490a350a6600080dd000e07d439986d50fda1e6c01a8031006606a40d281950e2a1bac3a3823d051a037c07c802f0012000c14c851b0b5a0e147c18f8119e90a6600080dd000e07d439986d50f6a1e6c39886d1106220343fd87cd006a00c401981a9034a065438986e90eba1c3c37688270a1e152c2a6854f0d6e19641dd8299083a18721ddc033006a00c40d481a5032a1c4c374875d0cb21c543758747047a1e8c3e087110dce205c3ef870f0dda209c3e787c300fe01f40d5803708a6126c24e84e70d8e1b2c22285af09320eea32cc6590531101e00080dd000e07d439a86e10f221ccc36a87ed0f6a1e6c39886d10ff61fd401a8031006606a40d281950e2a1bac3a3823d00fe1cf42038531088f15242b744078002037400381f50e621b4439986d50f361ed43f68831101a1f3401a8031006606a40d281950e2a1bac3a3823d0e261ba43ae8009080e146c29c8298880f03e406f828d0d9a00d40188033035206940ca87150dd61d1c11e87130dd21f0438886e7102e1f7c3b9870f0dda209c3e787c3035600dc00480050a9615342a78451080e100c7c384e1088e0bb424c46cd806a00c4019802f0012000c36680d5074a0e147c2473d806a00c401981a9034a065438a86eb0e8e08f438986e90f821c3c37688270f9e1f0c146807f01be03e40d5802f0012001c00180010e7a146c19585ad070a3e0c3668f871f1318dc2284f87835200240028407080613842604f838196009405581f11c451cf614681ab006e00d40188033005e0024002850f0a9615342a786b708a21b042d783a501aa1b34203840309c6186c2234739806a00c401981a9034a065438a86eb0e8e08f42c587a30e261ba43e0875d0e221b9c40b88010fbe1dcc38786ed104e1f3c3e1828d01ba01fc03e80f9035600bc003800300020ac4139827105da0a6410e85390e721cec39e873f0da21b5436c86e10f9a1fec40688310e661edc3cf81f70a92152c2a784991f0616bc2f386ab0d821b1c30e8f851f0e1074229849c9f0f06ac0d48035006200cc0178009000a11443668407084613027c2c0cb004602ac0a98dba9f0703e401b8035006200cc0178009000a0e941dd80d509d6138c20286cd8d9a3e060f181f08d9b334467b84bb824e054a24cc53900fe01f406f81ab0352069401b80330012000c1c283890b560eb425d84bf08a61aac28086cd0c3a126433246cd8c36127422044bb8356002400284bb0d6e1b34201861d0cb21142366c1a5083a186c27e86cc9eff041c7bec7e30dff201c37f4f7b82ca05a40164f7982ce058c0164f7781ba04127bac08b011e00b27b9c0bd01f909560f2825504493dc6244848708e22a627b7c1250c160a1a75ecf6f1d4e0eac75e4f6f875e0ed474f4f6d83ca008429082049ed710e42108ece9ed30d341ad835719553d9e1ff89509ecb01b403881ba9ebf01447af4f63809a054a7b0c41b085a3742624cf61189200c401a8cd098933d8462d803b18913d860198039007e312a7afc3c30641) (ReplayFast.packedGroup 6 0x1eb23cac8070f291d3e403874e8e8f201c3a347c190361f023aec81b0eb91f1e40d87c68fa320943e84769904a1da23a1c8250e851fb641487ec8dc720a437147cf90521f3a3e1c8290f851e9e41487a68ecf20a43b3475f90521d7a3fec7fd10211e7640a879c8fd720843f546cf90421b3a3d9c8210f651ade41786b68fe720ac35b47f1905a1ada3f6c8270d6d146e3f6851a8fd71fac28d47258fe6146a391c7f10a3506b639181ac8e431c840d6471f8e4a06b238dc71f03591b8e38d81ac801f1b8c00746df8dbe003a36dc6db001d1b5e36b800e8da71b4c00746cf8d9e003a1c3c2ff070d0e0e17f8382880b0c042024f61886a3d827fdc1e71ff513b618184ec9fdf07447f7431f86060c7a382c3030e093efe1818fbe9f87079c7e14fbd86123ef2802c1cf1f411efe36587be9f170c1c7c54817860e205a399c2fb0e651bb60f486ec9a470c1c691479985fa1e62398c0510e610c76181831c844b079c112422983ce08a2113c1e7044d3d7e1838f5e86330c0c18c43a3860e0e8a1cec30707390e6e183839a88230c24208420583ca0812115c1e7045509560568254850707a4141428783d20a1a209c30908250d161828344851707a4145428583d20a12144c1e9051108b60f3822c868f0c141a34343860a0d0a19fc305067d0d061828340873f0c1c1cf43a1860e0e8220bc309082d3fd61828ff49f6f079c7db47a183d21e82801c0550bb92cb60a08b2ca00305cc7ffc7e10e17206c3854ffd8352065238ec71d03591f2e3f387ca8ec3206c3b04ffb849602b4114455f8abe155c3394ff98b6214ba7fbc18902a93fd603a8561068d3fce0f486890d060a2a7f8c0f101da00b2189c2fb06253fbe36584fe9fdb3fb420e8437086636a27f6cfed0856109c6d54fed9b9e10fc77b4415861210527f5c4e71fbd3fa60e1817d03313f9e2158ef89fc71b0c7ee83ff0f9e1f4441488250fba1f147f18fa69fcb05f47ee83ff0f9e1f4441488250e1e1f140cc8fe38346113a7f0c6c3090e139c7e981c50e331fa40cc877d0e313f7e0e88fc49fbb060434083ff097d3f6e05e8831032d0c7e025831e9fb3123c243847515293f5e2e485c70a5d3f563f08819903620627e9c1c509ce13fa7e8cbbb17820ffc5e34fcf9b663c1420f8efc9f9b378478484291e9d3f2e35c86a8882b185420a4fc98c920cd42354415826210527e3c4e109ce310a7e2c6cb09fe1f641794fc3860e168c2974fc1809a1b62382c0510e090c861df83209f7f015c1904fbd824e105a7ddc55f0ab61afa13bc1e104ed3ee618481270829331e7dc8cc7083e33227dcc431084a33123fcc30908291d2e04286f58ff217f63ed86f48b1b16343a5454d81ba091a158c54d0bfa0ac428d81f90b5e1fca7dbc5a3016a08aa7dac5350add3c662e985cf0a5d3c0605e89ea9dc73c6478083551dc53c661ad834f1e313ece24b8bea9f63120c23e848117e9352e05e89a89a7f34ac0b78cd49a6f34dc6a58d3f075235a26a5cd371a960e9c6a04d4b875a34de6a68d4b076634da7d7cc7f1b0e05bc7304fad8d7219da783c6070c160b7a1d7c3af07563c1a0f8c1e303e11e163ed87849f5717bc35f41f1809e07c27d4c14703313e9e24384fe9f4b03ac1fb4fa38b8603741224fa18d8e14027cfce950d7d3e7612d80af01ea0e7a3aac8210ea93e6e0ea850c9f3303ac08a4f979f2e150429e8f0a9f2f386c29c8e1c9f2b1bc43c04f9388e211f453c4f91806e0c427c7c30500de03d41a34f8d9dda0edc6a94f8b81560e727c3c8290e953e1628081971f071f7c388c8250e213dbe2f3858d0f4d3a5634286830a5d03562cd85d681a3034400980d49a4702ac1cf4ce199c23bcc40e8ee499c333841d583a91ab1338679183b71a9132c66518cc1075232c2418c1a90205208e0bf84c0903b0ec41d48d388c6b03d431a481781560e82400cca319820edc62947fb8ff63bcc1da8d588ff70ecc1dc8d388fef355479e83b71ddd1fbe2cb85b88fcb1efc28087d98ef21f363f387e48f7f074417a47b98d02060416747a38b8e1afa3d0c61502620a1a3cfc6050a5e18fc318479b8a6e07b23ccc54f00ca0cb23c8c0830f171ca4378c8230de11e260928f628eb3145c3bf473f887a189239ec045021e033a086c10d01951b7636e88110c491cee326816b05851ce63cc88210e4d1cde0138013063d1cce29f8041087e0c52398c52b0e0b0f3419046ed8c261a4c14446eb8c9a05ac23446e9838a06b427f871b10521f72373c72b0ffa1c12372c6690d7d0c76028831c8dc3199438687e71039055634384d0829f055400a814e8db302a406546d58cda1afa366c3070d991b4632a814a8d9b168c05a839e8cfb0c0c1b5831e8cb3052c01186550222032a32ac123024206ea03fc07f0e6118d62ea83f68c3b17541fd431b86060c6a151c1e905463dba2d7c6e50e6d163e3ed87908b1b20a43ff454b90421e6228bc6d10f11001e00380010a9207da10ec0310066336203fc8210fe9001607c8035005e00142a5821d00fe035424dc3cf1c5901fe2a5800501f200d403f8e2f006a00cc6be802f0196008c154815280ff16341d28035000a152c10e83c31c461624001800901be0e143ce86d90fde1e6436887fb006635f424d853100fe03e40d481a5006200bc2d780cb0046065438786ed104e)) (q (ReplayFast.packedGroup 6 0x436e11485cd21b544662ea80f507f143de0b090f6a22f085c83342a18542426a88ac0a92225438e8718310a227166411451118b86085c11d87410e8e3e1c3bb8245034a4102887c21704761d043a38f870eee091435782f2a21b182c318510b82fe13847d450ef8d0243ba858c7ed2161417e0e087010e2e417a884cf7d020542de85b8102a20f0114065500ba01606527e7c47d02be3f3c2815101a20206141415105810205da880c7a122020a12881c13f037e0662838d071033d1bb614486ed0c2a1342880c61309a143fe0238094a1fb0f9c87dc7ad0fc543e60b5846aa1df085c7d190ef05a143de31d82b487270e4c0c484d2a173170437c87010f4e202485c501ba0360652596c0bd1f091eae59687aaa1eb1c7c3d850f380f20412878c7170ed943be3b4874c8e371c2c38d4f9180ba15247c850ed82fe12fa875c1b709a543a624e851aa1cf0fa41f3854708a60e1a872c79d0dad438e2b78781893a1e02870c0b50451437e025831aa1bb1c2c3ba82f4a1b7168c1fb50d98aba0d12828c68720a1435e19983f4a13b07142448141213a3f4a86ac5250c61434e11482250b4641aa024c0491f0140ae81583e6a1a31a1411547319b963d1421f842b1de63cbc02887310636127c20850cf89ea142a866c141032d432e7be9018a1931f443ef50c785e643160cd90c38e2e1de2860c0df020542fe848831288871f0c3ee850282b7183c327415982b6056413b84430db542f62d585e4a17705740bb50b987d20d442f350b78dfe1c8285ac1f3058942ce3e887a8a1631ffc2f250af8dfa041284ecfff02f11d4e2e180dd0f621e9c38187530ffe4272856c5c301ba1f743f18f870dfe201484ecfa3213a040a855c6f90b820e04854c7a707cd429e32286bea14b0e04851c5c507cd428630786bea13f1714122509d8466179284dc0531f0142662b7849d0e5141de3bc87238f9a140a229c4530e4541b606e85c31f0940ae8078102a03303740814fe58b32089a59dc30d1dc92ce60e680c120e91e563ca87e2966b085c1684b2d8f8e1142591c08102092c2e0e89032955f40642f24a3f8a063ffc0bb49c9947e2cec13489c904c22abc06e82671616070c05e8103163b1bfc3bb82ec947f2c8c59c8a3f1392097c1329093155e2c2c58e85ab15ff170c84a4a3f83822bfc58590430ef21c5c3648a3f017a41d40d48b2d03292c8e0e28b231676099c13482611616272455780bd0d9641da591c6c7038a40ac58e8fe51392097c13282e9155e2c2c34485c3208640cc3bc84d709ba1ebc59a906d03162c8c26980e5212f0dfc1f34fe58d8e40ac58e81c52072135c26e8b350d0e2bfc58580bd1fc92bfe12e82e3155e2bfc845c0bd211542563649072a12713d482746fd8e161bf27f2c2e920ea41b47f250918e5e1e1a847c0810926041c846cf7d0a05422e06e821702063e8c844cf870df1421e340838109814216178901702ed420e7bc82c4a10303941f4507f8d26135283ec14102e540e60e280bd200a40e43f181a90dfe040a83dc479064a18ec0b08450a0631704818507981be0fa41aa85e6a0ef037483ac2f3207a040a839d043203e1792838c71320df1c2c0b9506d871641ae0c584d28e3b1c4438e5069846a3452833c1810d020b42832c19b2012040a831c1810981418638b8764a0bf20c40cd505d8c9a1afa82dd03d05e541660af8176a0af17041f350558ac20d12829c1b7022941461c584d2a09f074c2855039838a40e2826c38b0c69412e0e780df0b82179440487cd0e021ebc281810507d211bc03c832306e941261c5904783161a4c2695045865e0fe42f4c6bd08d5178e2f486af0bc5410e0e19040a0570714274850120661f7c58587112055410636482f2a07f085c122503d8e021de211ec2f3047a40ee3a38776a073401481bcf83033540d60bf819aa0671b2c3f2503181be0f9a817c6ff020940b640285e6a0570b8c57f80c5205305f40cd50278156034a812c68709a5408e2e0832507d1408635582f2a03f1dec405501d818a16ac11e501b8e221c2280cd0110a05405e3868778a02b0c941af50138a0240463e68808a01f1e9c37c500d8b8a091a805c10720131bfc38a50078a2a1e0a7f2c0df16453f8e0af81729fb71fb43ee4fcf8dc61f727d3c06700d206ea7cec4d70a153e4636f87229eff3dfc8024f85820617947bbc70310153dce2e583f8905f172c2f9482d865e11aa415c0df020920a63b382ce904f04c430a8288904b004400e81528cb3013432c482189c23f9240dc1c11fb5205602680ca902318dc7f142b183ba0ac2403c1c51f091fee1838f9c8fef3fb47e747e78d863e9a39fc5390e7d1f6e3fd87f68fab07047b943af87620eba3d1c6850f450c86183832085f70bec7c8451185fa14423cdc1db0f350436022810c87130bfc1c4477d839a3dda196c2fd065907e60ee81f883ef07740fb438585fe0e120f6c1db03d909e60f0827886230bec188430f85f60c3a18ac2fb0629100e180840286530bf4194432b85fa0caa38fc77d0e3d1dee3be877a8ea71df43a947038efa1c0a0d6c7e703591c5e3f387168f4b1f9c3d247af8fce1eba3cbc7e70fa91c063f387008edf1f9c3cb470d8fce1c32007c76f001d1cbe3b7872e8def1dbc37b475b8ede1d6a36fc7db0dbd1eee3ed87ba900b201c40247ad900e) (ReplayFast.packedGroup 6 0x43e2930c5510aa61afa15ac6390569497e0398340a29700740b2914aa4bb166c1d1525b8b2614ba92cc5590685495603781ba84030804162499b9336121424989a0a4a712142498a849337266c24489ee99433284929925506aa3bc2929d2531945328692b92531941495e92a8ede9b27364c14782951d31364e6c98dcca4ab0d6c1a78f12a4a732fc1a68ca8a4a34284144524f81d606ea926c1c902e5492e0f283050ac23a5244ac4dd09fd224e44988950a5d492624484e71bad3dc67b88b05027e29727b8c147028228ba61fcf7115423dc423b8c3e852f09c414b50798b82037c3bc87770e021ebc40290790209491e2e6852ea48b13bc1c5850b035e06cc26986bb07ed490e06e91092009431e0e286cb218d490606f85c107d148fe0ea8508a47b02a4115523b8d761aa2816c5c1205948e60bf9232a46f11c47ee90c909f948d60e28198a46707140cd5231838640a23b2c7650825110e36181cb088644ca8dfc11b237d48be361912aa45b015c9125201807e4802915c349059548a614c86eea17f010c85f4793815208a237bc6f70f2547b621083a723d91e2e01a805d0f1545a60289168a44f0144165430f8f020c3a912c36105953dfe0e78f7ea44743740b94fb58046004c0a647818f023ed2910c35b05f5487e05e8a10a43b15242b6521b8b3208aa61acc3509ba30e287ad0f507cd48663d783e6a3970c8c1bb44c38986203a28ac2ff2396047c28a5217896a30d28e5c4b5239545ce1538f80865701942a7832a9847125461146db80a245ca28ac5150db53f567ea86649f6712547d9406380c61b3a90ac3cb2005484e05a85a3074548463058288a41f006c065520d85a60ba2905c2c3058a09f4904c2030a5d427e072909ea34b014c8d25207a0221402902c6c90b820734901c78305e940b63639005202340442f34783a05a1dda36ec6dd0f05480614a81eca3ff0a9484d51fd8b2e0e6a8fdc06b0681415603a9054a3f31e042b651f782561fe2829c1af20a507de03281f68bff17fc30182cea3eb15541a151f38a4a08aa8f8c2d31f6d04760258055023a318a8c5c6bd0be5047608e804b00ae462c63951ef8d0e133a8f6c4b517fd462e017918aa31b16642dc518ba3160a548c6518b8a820a548c551eb8b2e0e7a8f4ca79092a30028f3c5a3074104760258cc281330c0408e80990d9d479625886410951478e2a4805d03ed478616982889b270a446c951d9813616248ec51df846a33028eec54706aa017c19551db8a8e0d542b751d987620e128ebc2351c5544a6326912898a300ec01a8c50a3ab1b2c28051d38a86010c0f651d18386431a8e7c1c30d92431a8e6c5fb0c49472e08f8603080947268c287f0a38f05bc04251c58ef6207a04ec6c50cc2207c3bd82f480c31b1417a400f83ba0274030800ea38701348e0c127029946fe25a84048b5f16bc3c351bd802a3e028bfc04522fd46ee00a802301a5462e2fc842b231545f68be8812a373017404251b78bf218928cbc355232d46d62db826ca367020c37a856ca363151c2b651af80220b2a8d6c6090ff146ae0f69091062146a63378584a34f00dc1898f9501051e3e36e878ea34b0aac7c05181844e460411251a38bfa465a8d0c62f0ce5467e08f86cea33b14742dc458da2a216342a6519b8b2e348a8ccc4c50821465e02f8084a32b462c0f650bfa17e07b2815c2850506147c00e82048a8b14742a28d2307be0caa2edc03706aa1cb43c282fb076e0ea42a3835500be1c9c39687290a2e17f424e8511010a020c2b681c701be176c8155159a2b21cfa8c9c011063546462c883848ecb00542ee47238e461d928c7c6a505591ed624e87b4a31b15040f650998a6e42643cd518b8dba1caa8c4c541052207b28c3c20b06f5461607281ac84eb09d4369414982320a3c0a447bb8f761cb236fc6df0e59460e2b080750409460628e801b04090d961b2831ea2ff025400d80cca2fb1cbc0f6517ba18606628bcc651096145de0358344a2eb028c2c88386a2e70f3c2ee517186d60c628b7c1310c2a0a2a8b6c0510bb945ae02a867ca2d30f3c18d46e78c160a120a4c1490dce1e6a8b3c3cb063145961aa854700be0cb28b1c34d0a8e3ed28b0c45506ce457e2aa8344a2bb180c08f8402a2b70db418f51598ffa1caa8abc36f063d45562fd8622a2a718247de51518b861792899c48322651d7e3af8770a29f1b2483ac1cd20e945363bd86b6a297147c1a19149881a11b2850c6132141451e6cb8ec9052a381a879c56521e60de2851c0e5214545160af8450a1fb073c06f90fd0a051f2606f87c90f861eb43ee83e90d5e44d23c5c0850f1607b28a1c56506ed45060c5869309a144fe07380e9005944f60ea850aa277192c1634f2189b60e04790513983a6143289bc1cf218144d60e78502a267057c31b844ea263150c189512f825600b213dcf79005a09ec161512d8b821792895c1c502fe137481bd03709fd449e0ae8639056d3ece241848f18553ec67d88aa114e211fc54a4fb19f623ecc61f5121a2422a4c2428a74a24b449c2499124a25305ac2364a3f839628fa893d12717de1254537512788f611f453a5125892211e454c4f298c6e1982773cd37075e3b9c1db8f28825704bc09581baa247124c2448be8a24312442438a6ca23f069c0b8511d810242ea88dc1fb04b5))) (q (q (ReplayFast.packedGroup 6 0x4ec67dd8204a75f0a9c354539788f605849cb48218c6e20829d6c47b15154eae014852d082d4ea60a38a3a97f72f6c5fd8c0b26662d4a992d32520514e9e008801b01a5448e8918c39091a2fd29d2c04d01a6008c0a653a3892a123c5dc53a183ce07a449292b911e94e7e24786c527254dde9bb8706a73b1024267539b8b6e4a829ccc48909ce4c8a7edcfdb11294e5e26e817f0dd14cd699a84fea72b167411350e18b3a43829b9c6c502824e4c9b98b52a727050427592cea7231f2c3bc538f828213849675071828213ac838538d80d205b29c5c1bf20f94e2602786d8a70f0db41e953858c5a185a7f0c1411fc14a9e0ae8639254d4e0e3d78778a7031e9c840537f864a140c87d9080a6fb007c1a1537b83860bc29bcc4090c2d4dde0bf86e2a6eb147c29285d68fe7421c34087f2a59f06fc96782f0a6e70724362815d24454b3e3ba87790e161c5c96753678d761af41409367058d47260ae863923914dc60ae9000a6df1aec35e9365058a09ec7dd936d8a4e175a9b5c17d1f514da62529138a6cf06d416f536583ca07a416053638b3a1e4a9b0c1bf09fe1f843ef870b0e224b3e96781728fe71f443f9535f8aa216129aec5930b71491e2e892469fff3ffc0b8535b8032009c06953598caa05327c6cf8d1da54d560e49354a6a307ec9a853578ad249fa9aac13f24454d4e026814ca6a309f4160534f88d211940b48342a69b0c241828464a69707a418486150a5d4d262c18676a68f09f416143fd8c76058435d86bd0f8e1d841fe50018912072c0a090011fa54d1606f87aaa6873dec23543fd889e43dc1fe826f0c2d199e30486308cc7199c3568662a68313cc26947e583a21f92919d23309f94c36235930d08c94cfe0568228a67b3cd4776834d1e1d4cee5ec8497182d42ce84390b321494ce626a81b508d94cde0e5815d26454cd63ef80c50e2240a2999c0e50f5705843d5533182be42128e5c07923951eae192863b0f554cbe7628eaf069a3a82996c14102f14cae1698226a6531b0c28153278046007407b53259f0613f2991d00109f94c860b582c6a63f0754867531d82c2113a98dc6a722794c6609f81411655364e6c98e2f1afa0a4c6ff52339f0648ca98bc05f22ca1bde37b8082a62b0b8414582aca4ef15a493b53138d7a19ca988c2e305ce0a2280ac58f03ed1eae3d583e88edf0ffc22745df8bbe2fdc2468c3a8bbf125c2478be688ff1b042b4847f0bbe1dbc80a530f839649d2986c165082d4c2e06284e920510ad60ae82b4a613020c369c6f10da540a60e29028a60f134c26781850ff11f9627487e4a60b13a460c5303827e406a980d01724994bfe3638502a5fb05740b9501b837e406c0b952f98ad24be297dc4f109a53b8e7fa83768e47449c24a872299973b8c66552f9892249d297bc54721314bd623e8c2c862b010c18a52f380be4a1c8d852e3a5c63302978c493092a2e7293ac6c724ea140a977c32f0bad1c6e38d8172947f1b2c51f52ed825a06ea975c0eb014e02ac92792ad07e94ba60b582c4a5cf128433b52e5803a02523b7c76f10114b8e779834f1e2907de2a781f6a5c306c423552df8362143296ecea119260d3c75752db9cd239bc1a78c80a5b30d4c78952ab825a4aaa96bc7d10ee54b560958416833b0b4c1564179833a06840cf417582f2068c0ba52d382fa051c7f052d182fa3f82967c1a7033131066238aa308fa3102966c6c52109478614f91e0a59711fc2458a8aa10b072484252c9814e032a963c04b0129110e1ff8442a58b13cc35452c39c4e38541ac8c72a5833da495fcaa31876122462352bd94ce2f3495dc48917794ae60c582de8dc318e4370911ca56f017493e407f8a92478c03f856c8ebf1b140e4875ea56b0724959c2f1238a1992958cb0925362cda7b4cf69153e121c5484f69892a123c61b4ccb99963da465252af8ff21342956c07308ba0d12955c2d5051144868919120a553072c24a863902ba1b0c28187e1254f1c2c3b08819056a05cc1498660a54b16ac0628ce2a547125491752a18d7613d4354529f8d86072c24a8502a41f00449074e039c02380c6374a3f892628fa2c7c7350b1e1e6294ec48320b14a6e0e89288a4e3004c9385299869e49f294bc4830f311d7e893875f05e1380e1a78e028f2b1e5428152778d8249da94ac03318e14a4e16c822aa51707249455291a002140a947c32508a14a360b981a703294a2e24a92898d9641dc3df52878dea020a942c05f24f93f6e3408fdaa507008c0655071837e41c27eacfd50a054a060fd82c4a4ff18e4332527d806e020c93dcf9505f549e61e38d22a4ef18e42ef86651032200a93ac7e3100a177a939c2570bad49c600d8094a4df04a4143526d80d60d0a8fcd1f9062149ae00e828a8a2b078428a4fcf83963f3a847c1c7211d498e3229262a46f136491b45db8a76176a0a4c03f029116362e1858ca23b071c88e481188f6204292dc55124b522560e28894987f3f6461f5243839e490a91cc4dd2471441e0879106888711ec22151bf884a46fa891c4952245429607290a4a10f06048435267839a4062819c1cf206508062a1926682cf059c1004c51808631428a4c645229141462799050a4d303ac7b9526780860c42728c5470a923942910c5352441499626283a0a4c714b42958f7b005a0cdc23550f98c9a) (ReplayFast.packedGroup 6 0x505c57f8b8d15da097c13494170d622ad494d8b8c988750943bc87cd27f530be7dd8212971b2bfca128777100a1dcc3a187711f0e0d242d3828d0b760b940614aff8d7a4682576c46f06f63ba461f8a93985e11f454940c395da311c5c686c90bc2085c88882430472030c2a49098956b2ad423782690d7a2bfc9af8b558c5e19d257fc6bd04d22ad423786b1282e169c2dd8677284a1ddc402912128452ad635894170386097c13485a7156a08445aa92890d7a19cc57f4ab5a82e070ca13825f04d24db42c985a70b761af455a85650aa24d7c2eb862f0cea1a9c1728b5918863f7c7f584dd0d7612a44ba8c3324b63ace1c5939c9cc3414c8284c438b26089c5c58aeb042e397a5acc6c90bc22d0680f9040956b1af42c9825f04d24db4a1386f30d62505c5a081c30b26169c35d86bd16aa19cc17294250ef21f3455a82a5053a084c0f2855b278614bc00891c10c2d2d560e1862f284a1de43e6930515fd2d0635e84d70d4213cc33994250ef21f347f78aa1188e30e462186c9271d2bfe5768aff188d2ad6258930515da311c5c6911128563cca358d4170386509c12f826926da164c2d385bb0d7a1b1476880930de61ac417286a705e61dc43bb8767100a2ad42b285e11ed12ad623785930d760df41bd83cf07823ba48298fd91f66134c9d6941e9493202c3bd90428de748249b2920b28511ac676886c5282e070ca13826904be169c2dd82e50d4e0bcc3b887770ece2014379856527de178455a8a4916823acc0be82170d620b42379c2690126070c12f86c505e61dc43bc87cd0eea206438583490ca2164c14680f90d7616eca1783cf0782414c2698b591fde2d5431c927f0cc21fb429985f70de63fac44a8a8c8de71b140ae86f3210a00cc0b94b598b261944a1783c10d760f3c82984d30d8a0bcc3b887670eea1c2c3bc82271536507c0a08b591b3634ac73082a5286308bc705542f86ee0df477484aa8ebf4eb454746f38d8a1d7c0ae908502e6017421e80830c4a1ff43794b598ca2164c35d84ab1dd20ddc1e783c120a6134ca0f8a9b0282506c92684e102ba2d6254dca291536445c529541f970230c488b8ae496ab22547e98b549da31b140e182f50ca209a436294170b4e16ec3bb8805283e3b429a3c4af1d81482e06380c91ef148269b2920aa0ef4d940b592e9268e4822768c1c31da21b1483b4ed184d2505c328935f04be164ca178ed105ca089c73094310ad22e2c10b8aeaa8632b3c10b8b6ea85f505c8bc542d831a06eaa15c1931b894f9e35e8f7b225e06ec2348559025e175c9f3802ca8371b14967941aa85306c40dc8114a84f164c13485b8a60b1b2c28151d58eee20148ea94230d961794982542583860bb28eac7790eee1f3440291d528475054623542185860b040d882090229507e7b49121224617842b48a70a8371f3438b84ff1fd2294a59fc7790e2e1f343ba88190d8a2cfc27f80c528362ddc10b8ad8a83b1254534541b8ee61d0c3bc87cd0eea206436284ff047603145ec8b5126ae305255dc2471575506661b84eb18292cfe36284ff24622cfc5b793571715505e1348593212616e2a0ac6c90bc90de6182830306f1504e182830306e950460c192ed05bd2e16976828a833f48c40cf8a5502822e12a07c717281b2e240cd4f75811e3dd2a00c46f28014bbe9188b8ca1e30eac75c4ee98ab24bba773c7b921e2442a69bc59b0a5d0ebe69b8ee7075e0ee41da8ee8a43348643bc540b9532332aa04c4f507b9501e8e28662a80b0e046a45403904e44a20fcc06503f14f1e24193c69f933f2429747638e9e1d8aa00d2a31f614ffe26f87f29e53471479453fd9d8a196c76453fb83a2140a9fcc4e926494fde976802c8fcb1b2c3f24fd58d8618dc23d8fd4a7eb04c420b53f389e21aa29f8cef51e2e0d3c66152e1a5c214329f7c63925094fb60228094a7d706bc28553e98d8a1b044f453e781e63dec19d8076a51b06fc09f928ca24744848918497091e2f9299cc6bb0d7a4ce27bacf790d7a0b1c7ba81baa7cb2ea45a9815d25994bb609492ec8f2b12c4760435f8f2a0d7a7bac1e9025a3dd29f1c5230a52175a9b6c30526d9310662093e527c62a7a9f2c495090630f29f1c47b152d4f8622a8376a7bf15641a353dd8c160a1a9b6c30726da4ad607583f4a5671b0c3628bca9267297c52d8a4b12662982942c6c525653aee07480769d671b1495a4c979d763b4c7528eb3192e14ec1d492849ca7017c02e8e52a7b732ec78783551e69059e0b3827aa7b3123c2418be0a59729b4537847514e92a6654c8481092e12346174a99a5962a4c2398a98845b167411653d799763bb41a78f0ea7ab13742738be2978b2ee42708bc4a7a732ec776835b1e694f4687c8fb0a6c31b1c9b053cf9796072c53253cd8ab20cfa9e5c1d30a114d0e0a08bbaa6770b3c5c7524f831a493a892d33b14fd3ec68928fb0a5474d349a149338c6e1fca492c883125224cc9518924a79306fc53153c782be4d529e2c53524f947b636286c917ed3c7e78f8eed1e5647b47994b8982fe05f45c4537b8a7649f2861c1c326f6430c0ca512f8d7a01dc2368309225d4db6290936ca7871aec9d853c18b360e7a052c0a7014a06ea9dfc05101954ef6008801301ed4eee09682d505054ee60378342a76f167411453b584e243da9d9c0b10375)) (q (ReplayFast.packedGroup 6 0x2e9c5628a6317962ee40be80c50b56085c866844504754bbe35d82430d524af626b8269284a1de43bb8717100a4bc458592bd182e031497752bd9ed24af45e452f184be09a41a484d7284a1ddc402877903862b0c4999123257b16ec959c5ab2829448e7ef8a7f18020504a0d51218ed61d3c84f507183924102830d2bd0ec74e8c3b14e61979e3984a0b4fd1838a4f22622cbcb279e4acc8304bc994fe123c600488f9f66223a5d2cd53286239da561c28d0b7650943b887730eee3f7c7c38743100a305c62380c38b56030a528c6c5280e0bd2499c6c51fbe305461b9393153d17865a3826904be099412185bb03a644e424f81150a1611bc9d393a501724d8c26b84f11eea2dfc52882e520e23e2c9ef8bc30e0a0ddc2b28b610bc220865d08a5916ba2e945d18141104117863608933037e2b0c0bf819b0e2a20142d585e096c32ea45d98bc71fa22b1c1c08dbc95872edc5618b610282085c2d58d8e97872ef45e48e6117860ffc7974aed95da2992528cb7f1eea135c05c93a5274e11bc35e82e50d4a41c49ba93df0e0a0ddc105820f055a2e14162815714a2070ca07876d0ef241046228b8f222e2bba528c6c514a141c62e6881707ea0d9c9238a61053609f49e1821296ff04ac2094a51a3a205fc0be8b7516fe41c45284f75802e00940694b47968e448452591229d673acc7ba52d1818a41be2d58d589f8b41bc7e24fd99fb22fd2965cf7517322e4452b8b9b0d86072c95dc5ab155d49de2dd82e51fbe50943b88777167e3e1c40286c516a22bae5758b8b1852493e10b909e96cf4e545b351d5a5fe15a48085123968e44843ca4b518ad2179a59fd1d5182e16ac6234aa38eea206455186c5167e4d5c2d58b50a243074c08a5099a5964f645f4847717dd2b766028a8316f62b745a9c141042e361a331c6c505de1dd440c86630cc215a431c8b52a0ef1af42ac934f279941be0e881c914e12d1e5a39051896236365258ec096cf3dd45b39423038a50ac6c685ab17213f665f28bd9273e29c2759d0511d66295a7bace611fb13ace828849114c539865d585ab179d3636a11942b0ad23cd25a3c11104d20994121850b0d4a4e9c28584f122720b945a1935f063a496465093a5168e2e445ca8b9b0e6316ac3984b4789ae02e40e18b46978b2fdc5f3937314e52d1e17687790e2e503c36291d1246205fc5b64b438b9a174440b92eb07ea034c9568015249d2cf66e884271b592b1e9a18a64956b05fc26e92349543017c9e24a678a864ada4c3c4dd130d298635d86bd2709292e890912314e22a3c2458aa08ec71d8c53146f38de612aa520cbbd0912299a38cc17f02fa2cf2379d33909ed1ac6092814c88ff07940f1821287fb156c29742b796ca4b445dd4243a84e424c12f826926da1ac413285930b4e16ec35e824305ca41dc90493650de6089c0d881b9241601e4104808f012608447ba8ab515fe0e3c7ec8fb1056e07143618aaf158e2e6c5e0937f17650ade5e58b99177e11fc5d84243a84e424c12f826926da1ac4132824304220adc2c1871907fa29043b18a669483125495d43fd8b2615442eb82e50aca169c35d85bb1686299c53288831482292c361863924b63f6c2f0862d07fa298452f84f31d652d0e2dd8b430d8e1784401880910321f347e98bbd24fe2d1a5a1d099179d1c662b285a70b762f2c5e68a6316921b042f0880310324e8c93f42b78aca169c2dd86bd26be18bc33a846f056e0714172871924ea299238cc593044e16ec23785650b4e4c3c5638b651776085c27386a71cf10ade23785930aa2175c2b290930b4e16ec5e58a63158a2d241728b63042e0ada1fec3fd10050ade0be81bf21262ee40a082b70bc21aac168876d0e2e06540cc80b91cc22f1215bc15d20de200a121d4272126097c13486b104ca164c35d8aff1686024c35382e5285e0f3c1e0905309a6090c5de8a67179e2f345c484890282139c0e586c70e3213fa121c25f04d2509c5a1809321260b94358826504860adc9d18763890e297215bc6c30b26424c57f942f07821a9c35d83cf20a6134c2dd82b71482292c53086391fb50ade36181c50b4e16ec55790988487097c2c98269284e2d0c0498aff21261a9c17282270d6209942dd8a63158a2d245b1863902ba085c12181f304260a946c64243856e1d8c1214b4395fe509c84982690d6209942d385bb16863f665338bcf179a072c97894169687509c84982690d6209942d385bb283e49dc0e286c31fb2426497c8b4302ba40045ca50998d864dc2830cba921324cd45b24b67a75a50cc5338bab179a2d9c0e59060a867508c0e286c3155e50ae5d4909916ca0314992542397962b145cc8b631cf715a410b8e7aa75b4eb4a0fd05114c607147ec54178d8e2aba9fcc0c51a4d4fbe61f8bbd27462972924c1412491363653185930d7650bc5dc83cf078205048298d8d09a62f129d6ca6725e22f3293bcbcb169249dc5cc537196964dc45dd539d94b2298c52581c520c142662748ba8a0c303149fc5051892a125c5cc4fd994ca4be452b4ed1837e4332576cb4b17760ad40df906121992ad69048167036a02da551cc1515d62e2c06282171a1d1ac613494170b4e16ec3588ab515da15942c194250eee20145c68aa3188e3b442448c3a9da33fac61d4b8d8d921782576c59304be09a455a80930d62) (q (ReplayFast.packedGroup 6 0x13cc9fa841728420b9408b801d272a4f0c01cc03903be314c1198c8083bf077c10e931683bf35141198e6e80730ff465b8c8718d6315c63e8caf05fe026c0ef803900ca09d43cc43fd9d6e4c5c018803319c50c8635d859b06421aa413e862d042607941fe450f84d2097c07c86bd07ea0f649ba84f3082e4fd400e942127860cb664d8eb500be355c01880830dde145c3cc8e54833f50bc2cd83d68007097c13480c30486424c258936d0956099423780f9018e042408880c9033e4f8c7bd800304160d9c897400389564f8c7bd81bb26ea4d649b180b9089212c41a483a5051a1aec35e8925225e11b41bb855b040e4b5420584cb079a059c2eb84b320d60a2c016858700b62a6419689330a1e4c5c8b28003006a00cc3c68d7b0f3a0e1a287c50f006a00cc6bc450f81061bc4394879b1c3d0cb61968cad190a32346348cb518ee0bf4551432d9d6a0cb401a80331b050cb604186ef0de2145c394832d0a1e07b47154a999db22a6465b8c79190e323c63582ff1547028c1c381db023200fc8724a999d6e4c5c01a80331b09249625593e31ef606ec0bd8445096211bc191855906c203541e984d7124a16ec0cd92330e1e2ec49c08ac494a314ec7cb4925888a4314a12419f84ca030c8498445021202e412f826926da090c35d85cd0ba20cbc1fa83c307160f1ca1786a90aca0b9430c862d0a5e2494a1287790e2e29444bc8fc7033d24ce63f823118dd208629d803705f64dec3c3805f00ba1cbc0f68de88f572f4c534848f17b91cc654c9098888b070c7e8427d8d764eba061c26904be099412180c315fe159410582110aa2083c2c1827c85df1b1c80842b7838a4c9213ec6bb0c5e1aa426b82e50d7a19d423785bb04fa11147ef82b710524fe460a42b78b7611bc26b84451fbe0bbc0be80b9056e48c48e8870f0d923e1c575444589ae111215bc4d708de16ec05c811125d6034c02682ad04de0adc222cfd1088a50ac363901109fd0ade0e18fdf05de05f415b427d8d7618bc17286a90d7a19d423785bb03a61284278827d06320cfc06a8731022a50a406b82c5104233845cf8ba317221eac5a2482199c220a45fd8ada8e634dd420893950b764e944108b610ec62e443988b94904320a43b1882090531b243c1904290432f9c5398b7116a62b423b1d2db25c608c470146df89ba2ffa331c17d23a117860f181ef0059030e134825f26da030a177cb8b0cc62dda15bd1d103361aac364870f10522e2a13ec0eb03a613c45a18114818709f417282690212099412185bb0bc2030c15b8bab174e1d8c62242b7a5a22f3c5e58ac7056d030e2f0827d036e06e407380e901d6042c08482ef0692097c172826904864af435d80c30d51198e36485ab20e5030e15480c28bc309f40db81b30372039c07480eb0216042417786bb04be4edc172826926ea4f0406b826504860a3489c849f0a164bec23793df082217845e1882126ea1044670836b1f7e1774801802f16c203142d58c571a3633fc6b08d4d1a8e35b4671805f03be1e6c180811b01461b7a2f0c4d708de1af4499820b06d60b1467085e10d92070c17987790ee21d9c331493389ae4dd420893df0b761af41bb8fbf2006084c0f993c3058609bc4998ab10ee2410c5514ab19f0e1d9c1238ab70f722b5a551cc0318222de45408adb1816050410b83ff1b1524ce06281c312661b1417991d10ee205fc0be8f871575198e0e187170cc605f47f48aa317fe050453e4aa3a22e06b4511815d1561198e5b98b75271e29322f0cc0315024dcc60c42ef84d24f0413285bb26be496417785e11d664b2c25893da8bc31aec2588a4b0632332c7ec8fc509ae134c9ea42efa4b2097c134935f26ea4f0413282430d761af489c92fb063211bc2568ca108da105c172801505de33845c842efa4b24d7c18c8ca103864dbc9e18bc5042641040f587710ee61d9c3a1901d16d909f6134825f04ca090c2f08209011e024c106810f02260844177827d0b763acc25882e516cd09f60e186bb0b761af4525831b26b20b94a1287790f9a09f43548619053e0b045518fd9167e1f6c3314aa394964c1213ed425272a292c0e185bb09ae1a947ef82ad1fb22cfc0f49277154609f492342ef8bc20844089810f041a024c047820900f209a412f826504861af489c850b26b211bc25684d709e24ba417293950d4a0ab413782ef15b22e4455f8bab175239ec5ae4ad9818a41bc5e78bc702fe2bb2177c50b09ae0bba38cc141259d0bbe9ca8ad915ba1b1417787710ece2d1c38c8b6d96d22b2488b8bd68e331c642b491d71db12d1e9f28a8095b3031449986c50e324744520c17f02fa2db2499c1c3171250348e8870f0d561b243b3933a8e33070c36282f323a21dd40bf817d0e3220649ab8b868bc309a412f8265048616ec5a383490bc20b9473086a50552030c4998ba7177213ac222493385ca2902061d3950b7650943bb8805018624cc274939509ce2b749458a78926750649598b7714fe30045a98ad881872c2ca128777100a1dcc3a187711f0e0a342dd893301862b0e5e48c1681872b0c06192be95874aec7b44933a84a1de40e18ac3224624cc95dc5ab1da93986172826904be099412186bb0b761aa426b92ef088a29067308763148139867e88e61188b4e747e88c450d864aec5d08b5d02fa3f82222cfd116c6) (ReplayFast.packedGroup 6 0x2d861d38d4896bb138c2748c30899702cc265818c96b3150c02191aa96a710ac69d4ab19562102a5a3c1d31f312d160a0838107fe36f259fcb3f15222d0e2388a96967f122497a4aed8d8e404c2f24aeb8ab649ca56ece0f0462398a56dc4871fd52b66558823120d12ac65588cf495af14dc1aa805f0f21102e708840b1a612b1e0e2814127312b160e5932295472a8c8204abfa82e2e62551d01f28292a6e051919094e3107c2188f4e94c310dc217841d1ba124967fb91ea9043106c71a46f180ba017c6f445159b2a36842138d988a1f0f343544385870a10fc1fec4291d9d0e16756842b1d450c860e2923284fb11d45f5427b97d611dc53842438c5a3f5a0cfc6c7240d03a65e98bd717ba2e4453480c38d8a4e3a045cea119260d6c762405ba83a2f72001c0e90126016c12180c300060c7c1ee400384be09a4074936d0226042c10680930486030c001819f2126292c047808b00b64d648c783fd174a02d40efc31f07ad03a602d82430186000c0cf9093051a1aec12f826901d21aa413e82e50c5a4e540ef81e50ab609eca098d3707b109ee9ca8a4b04af0e1419041df81f21af4109855126be0d24a09882128520f641b1859b08d614bc0ef85150641077e61f86f081d309a412f805b0486030c00186bd04ae504c82981df062e0efc07481e504160dec2878075278609ec07380b681d3030c001805b04be09a427984d704ca067c8498a61124a0a94830850f05ca2a8c0748233284a1dc43b38faf16162a6a074c0e9157734fc62940e9a0c21114a1287790ee21c5c3b380e895474b0483085bb2129249602d825f04ae03e44928349051a143c5518ab7846a2ac61198df2954733d41188c4d111e08c4681492594c2030c121800300b6097c134825703be50a4132819f212616ec35e82130aca0d8c235844512492a861178e86953301743c84a618486000c02d825f1da6143c1c2cd53046639da190cd651c6e08bc74041df86ea077c1eb42578186000c0cf909314960c8410382568643030c134825f00b6090c001819f21262a6410781ef0596292c1d280f907ae077c8708ca1064229841c28d3d046639aa54cc0c30006067c8498a4b04af097c02d82430006095a28aca610a2a33e41198df68a2b223c28a4a6198aa08cc641488f80ba25e228ace47045e342212bcd531e6e08cc12b850f8b3a0b941134257846a37da0efc5590a1e03520b3c257276d03a654d940d2472121c546405b8186032406382430006424c1d280f90d7a097c134810f26c64db40cf80e903ca082c10381672786016c03a837b25465004165940b03be0c820cfc6bd16a903a607c82430186424c00180c70192099412f8269021e0424088936d26c60a3435d85bb0d7a03a42b28551041e067c354862d26be0aa414f8349088a20841e18363256a4f8c951930725aa223c28a90611052310228aca61195632cc6418c7518f631946628c8b1992028c0328cc7007e1452530ce531c4e25e629e8791806a1e440f6488f911e24968308b591881223e7a98e37199a3a047938f491bb23a6c21280351ca6028c28a482187a60dd43c6c3eb01a9067e07486bd078e067c9ba93e302ce4d643c6918e83bf077c9bd8ea48f1b0b945c2419f87ea4d7c19983fd033d1bc644789788daf1b5c7818f0b083a3bea36bc6d7083610cc7a846d79eb2109c7a443fd83d24fda0cfd359231d03a6109827d09e60f341e3837d149603a49ba819f27b6325a1c2ce5326f50c867818f1b1eae2a8466640e983c60a6c07441df990608c463a419fa4b241dc00e841681d317349f3924716fe2982001c2430186424c35d825f04d2000c328862f15fe1aa41058211041e160c17284f3272a15441d2828d01f212a422483fd070a45ac36b88211f7a47042fa9375005e0f7c074819f046608d4190419f833e077c3c68e0281d303a45288d5b0c3e204c39780390de1208635e942908d90c866f78c6d1bda0d3c190478d845e321c736805f0a864a62378ccef18962084677834f19e103a662b8d471a820d3c07446d78a1e03541eb43858d7a0a341568385285211b42d6c61527e90e1635e92e908aa0e14165850f26ea49ac92c450f87d60f5a1c2cc49074a004400a805923ea0a2c1df83df0bea0e142878235046637c46f38d731bea0bfc04d91d903ba046c3ce86d700ba31b2287ce11081708bc7324385989234c420585ad19ee33cc6688ce7189633a4180811b01460e140ee805d21c9102e29e80390e4e1cac2a587fd0c3e353c68e858901460e121fec0c702120444064935926da0ab40f492ed1ef650b2001c0c32126000c04984b0865b00fc62f40398a7a07b2001c26904be090c0619093074a0a3407c86bd096212ac1a48449000650a401c820b0aa2083c1b3836b08da0f741eb84f30b3603549a583df05ca4e548c791c122a600bc0ef832106530ca4119823518d90ca6626823118950c86410827584ea08cc11a8dec84eb34441188cee83bf077c10ecc79190e08bc62b41df81d2067c02f86f70651067e738822f1c4103a66a38cff1ae2350402f854124f900e60618243212612c4001942904be09a49b684ab08920d2407c86bd033e0c5c1b0846d03be039c07480eb276e4f8c89f81170816049c92e8167278600e419641df84be09a49b68243018603e435e91c106420fd41ec850f26ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce6314852ea66b03b405981ba9eb33a8c20e8eac9bcb36cc2178dac9bb33d646ec84331bc93d6621a843f1eb14cce7368d5d084e359a994c55d0c820d1a991c64108d1466e1e4919a881b0c1419a816508193b6e29f85351db509e62fd8278881b11a4206852ea64300f4987c5350a9247e2982c4f50a0d29769038a5c87330e641fb52fb99fa064c6c150bf8a8642fa97cc8270e7543ee06f8479204643ec68852f5838a137428052f18b5613a457652ef894244e2974c1cf2651488632693208f030d6c3c09220a5b713142d652d5865e404a968c5610e760812965c0b50b4608a295fce61082d4af628f8584a347468c39652bb838641043bc8701039a4a8e06f9299817a040a63ec1cd017a31f281ed03d020149f6a01873aa12f01442c182ca8fa71de43d785c101be425c06f87790eee1c044028103225a02e42d383d88f5b428414544c189d64daa1f3c0c523a106961c086810302421c26087d3034a1eb41f342cd82fa0b3293bc463068d49ae16a828aa08b074c0558fa50ba24bac89c410781d64114197942906ea0f0c95a4101820206940834ce78d821dd43bb8819100a339c33250c982ba1c7a260c50121921302903d26b240d49ce2528f9aa4d7097451382651342422c1718a4ea4cb0e4498352598d864e5a919c32f256948ae29a835b234d481e1338a90a3cf08948ecc0ad2765475e3178678a3ab190c33b51ab8926140a8cac6c7215a3442845c1c1211514561c285149deb3bd46ad51918b5a44a286ec36d21bd246648d89190059222e4458889005909de0e490dc823f047c13b4ef59dea0edc7a2517d8b2e0e82878c5790a5d3b2e69390f11d413a961ea8cc707b939b620d84331ac5366e7528ecb0852366a606ce6d22fa303423b8a82a2fb11d42478a7a9cdb29e45fe84831809386e28e8584995b079c6564d418c860b0a13ac2751cda386c1178d408637015c18d514b839207344d251498b8a4cca897c0570595448e2a0917d236d101608d842b0bf2101288ec05101991f6668887d9208143b627090eca22f037485b51058c821192356c6ad0d560ffc22784bf0f8b1f443e250eba6ee05ca872c5d30d7d40de0e29036a1c316dc2f950d18aaa0cfa83fc4f102a906260c4907e9eaf01147ab50c5827e2ca284cc32f20e520b632084a310593f1e1b98fc706f541a618382cb0632005c834508186c60c6283fc185005941de1c884f30b6a0f4a839c46708ca06e435e83f8a0df0cc42e883f8a0d7024ca145069871a14ba82dc3f307ea1af40dc846ca04f1a1c26a501787e60fd435d90ea988b062c83f468f89e24fac622468b8d161a3c297501381d60fe2806c05505953ffe00b802902993fde2a986450a5d3f6614d8f809fa3115426292650a4a10427e4c04f01953f1e02585dc9f8b17b435f4fb381561cf27d7c01d02991ce602a849887131ce41c44f9987923e2605580ce9ed30a345ac4f65821e45fa7abc0ab00593d4e00e87f89ea30f3c0684f4980aa48aa794c3031f913c9e02a83c10bb909de30182769e3716241c34f1380ae3e0277dc4f122793bc631492469dcf190c35f46e1892e1b8275ac0b523cd39ee03a8e7a9d6719043394e9b802e00940674e879eca0812740c541232939ee2b083429cdf19242354e6b85b64342732d0a1050937066ef8db1074e3702730c6110c1a1afa72ac6450d7e18442364e5384e23b9a723c1bf03822672302c6070c0a1afa720c6c51e520bd271bc68905bd38d60e08b2c9bef03948064df38e221dcc1764df18d92310a6f6c63f0c7a14ba6f4c2f503561dd43858d3e9bcf073486e911c9ba347943394dbd8b3248f26c5cff90c7a18a43394d71839a35c26bcc637090619926b8d05b020935b63ba87be9acb057c31b86c505ea1dd438587c710324934899842b0cc135860af84831f1135361368cab81ea17546554d3f838e441269bd017208115de2bb8e949a3b1a1c34186b909464c3419a8e949a231b1c89a4d09872e0fea67fc32f2231339e35a85e6811318a433840878c8211aa000c0890002021a665c2a703e133262528506998f165c1d14cc5867e4f3465bc55d0d7d32d69308584959717042e18aca995f0b2c1ea4cad83ca096a655c635192f3edc12d4c8f839a2a8a037c06f068132360e682f299170734364907905e52d463608b50990f07349424c858c121042641c52326f931fe2e08aa298fb416c0834c7b81be453a63cc5c1268931de19f8c6d868a01bc1fb4c6b8d8247522b9c5731d29315e84f90a30f5e1d4262ac5751d2931362a891a8902313644084aeb8b3a2baa528c5a714a1311634392fa988317ac9af4c3f8c8e4d4261cc5c5210130c6322914a982f00d43cd4bef8c9a4ba25e1c165229105660ae815884fb2f0c13e8bf508e22fba177c2ef25fd305635182ac98233b1c69383b71d41302e1198e5e97f71b0c27f4beb83963ffa5e4cd271cbe08bc7034a93876a349a3afcc3f0ebe2a4c61c475f9f661d7a5e2c0e5018a443a13ecbc3090e09f25e1cbe517d211ec5f04bab95b2102a5d4c3c7204d2e9e4bf898907fe25da550ce41154235b25d1cba31dbe0d447784ba386ae0d2c7894b9f9dda0ed46a94b8b80d649625c3c5510bad2de63fb8fed086a106c6ea4b3f967e30da5bbcbb909ba2eda5bacfb707a913b602584ec96db05dc5b3d01705d9) (ReplayFast.packedGroup 6 0x1982451c3050612228c89488ba92d73b041d5c46f075625aa5a2c41f1df125ae5a2896aa04f10646d44f5980560084013801911150eae182830908ce06c4181850d07560dcc10883748757409c23783ab214a221a767cf590866106c767517581d60fea884c6c90bcd34f62e085c312c64e8c461491781be037448b4b45968a34f44438473112134f623b848112792d168848d3d08de2d12884c47509062242852c943092a252283dc26310d9409e23783ab204e124c24b8990a04f11bc1d58899092222724b5c96b08de14ac29385211126123c2468981168a24fa733c7110ee61efa6edd3a3116d34f644e847712f533368bd8c8c968b0c0c1828b4499674b7c2334b798b86259a5a2c58306e52cee32186749263384c733822f1a6524b605e91d0924f4ccc69e41538552054a04fc6430581018e04f806292471c049334153805600640a94921994a32cc1d48ccc923f170c2e0891791624e8c4a648e38b8617044b493a3119122a693d8084910b1ae433a47d1896a45d20fcc54f03f11c7618183091fda3c14371cddb08523d2a356c1cf0d96140c3f4877b0d963232193c26700fb245c496807d00f622a40158021004e0c0c00c83070f52247c19380e512322cec3e881c512621ab41eb89230172238c490871d11091ab63e886e30fba1ab23e8c021003200ac013807d0f520c9c48c891b124e245c9d3892c8d5b245c496888508fa057c01080190056009c03e87a9064e246459d891b124e13fc35689208dc7008400c802b004e01f43d4832712322cec03d88a9123e03943e886e29677246c0bf8926923713cc39147a9860a0c1c95a4327922e24b403d88a9123e03943d489270e46213426b817b038a0c9c27e87dd0dc6238c49187d182be2212193c84d036a248448b892d060a0c242378471064d1ea648b891f125a01ec45484db070242943d487a70fa21f7441186ab25e9245e03e802b00320c1418383092126433448d89271676245c89c849f12424ad4442814d12462d1448f4b3ba19a249c03e909312360c141838349256a247c4908381167501f603d826d00560084013830300320c1c03e89190b6e0f5c00c8027019501f603e9108909b0c1c184902680fb01f4426892c91ef11bc5bc484d909a073c03d88a9060e0c240609019270a1be410b87a711ee429483d407d874a43ec03e891ea69b073c0815109a1f6247a87ec1cf22121402471c305061244a4471815d110943ee1828307272524c62d385b71262170457650f381260dda59dc91b06060c1c59d8916a19b13c439150c989524794236407b84be01ea44bc5b919c1220644b8c45110123ee183830911f631144a050bda01248e2855c1c112c6243444c897301be05f4825871d8e3a4332825c305061205740af901191e244a44be4c6b92a2432449ad12911cd211e423912910c1234e94f883a9197139c42f487da02213ea41bc83713221b1c4c948378d821b0c4c7407b84ba01ea3e0c8cb11a621f406f90c88e470c1c18491ee88831704a0b440189460eae320934c80f7098403d4379804e0c0c00c830701960f52193c467124501f648d884d004e0064183868f019a249c05f940480f701ec48d807d122e0c9c186892080fb01f403d891b2746247c49885c1109a0de49d983ab101242f21d5c0df0e0202fc081437981be1b0449a84a50b060de403c81c1274a04148558926864f246c4988527060616e42d58ef280fb01ec48d884d2746247c4988303125a1b1c03e85ab209501f642681cf0b82245c03e8935092231aa03ec84d122e43ec49186c70b82008418180190c824d3404a888508de020484790fd0756328a03dc9312746247c426823f26fe4f149d7892d0d8e073c03c83a50b8220dc17c8303060e0d2439186510b060de423784a30a062abc87e8923110a24843f087dd0fc6169c03d807d0f821e9c37f8805248244dc2f383270172026c298856f0f020f6c3fa84d70d9e04e420084408e4724d41a4892d0d8e073c2e080df06060c141848885253e1f743f187a70dfe201492085e721e612ac2249129202a1c8c47153c580f24e8c48f89310b820c0c18293af28260ddc252849f0aca221449a89230d82179c40188191af14ebe48b808111094dfe498802100324dfc36386c1125a24d49d78095275b1294982537f909a24c49d1891f0b82037c1818307275a24b49d984f5020a1c04404937f0bc94eb69d2892701be4eb29d7c4f5275d4f0e32084a126994ece0e38884a75f0c0c1848ca3197232f42108920a75b073c08286ff0fc640149d3c4d912414e9618383090d0e133c26b84f309e2246c49680bf1efd4e8e2ea93a2a0f7311449347c9864a41ec23c87c8a7470c1418380f507f515f62be8376a73f0c1418385cb07f54e767a38eff084e3d529ccc4250842317a9cbc66f0c614e4e2e583f2a70b44dc844909ea6fb0c1418380dd01be4df29c0c305061205740af88ea8c3b03d430e537f8b4e0f4a475c8eb225225aa9bec95b0c3a22da9bbd211104e04b40aa46118c2210425dec491090a2ef29b9c6311b25132635f84c9257d4dc634d86bea6df05f427480c5206d0d7e363856909220d7a776ceed1e7210fc6e243fd87fa37329b6c55d0c8245da2c9c5930b2a1afa9b1d319028e28f29a8c3a91d714d3e2448c3ca687182420b533b8d7a19da1ccc0ef0731)) (q (ReplayFast.packedGroup 6 0x43340cb83ab0056008417883fb12aa215436181c51fa6245c3f4888b060a0c247e78c6a87f7069439184d7109a06dc86682c9032e0fec3618837273e1c1a1fdc3fb0dc20b9c03e43fb80560c240d28019029a0bc439184d7109a06dc0bd891b219a0b240cb83ab0a560c1418386310e3a1bcc25583fb22521c1c36181c51fa61f7c3f4871109821f04421470790da02fc85546e1834a1c8c26b884d02f643341d5892d26de21b2178c1a50e46135c42681b702f643340cb83ab12e6217c9be86c30dd24e0444842638d8215a437041a58e0e06940138019060a0c1c9bf8263227a142c827807d036603341fa87d7227a138c178927b10bd0bc627182f08e331b1438c47d7832e1b141d5802b0042009c00c894f271e222a131c1a526fe1c1c0c08681032e135c3f987d712ae43ec4a682631162085c89082d084c74dfc03d82630d8a24b442a47d78fae0692178c07d0386065c362818105e21de438b87970332421c0a0888c8faf4dfc181830726b61f5a3f9c4d7034a4dfc3838197060a0c1c3608811103a1fcc2dd85c107e6256a40ec197060a0c2444947f3929e1a04013830300320c1418387f10fda1fcc3cb87ff12b6418c9d192b5116e033440e9150902317640d2937f0e0e065c2938303060e204403d935b112e20fa432cd391302354241fc6c109ae4dfc0c08681005600840138019060a0c1c184891f116220fc3cb8fdd12a244a482d888b11ce25340df91c8907f1b041828309123e1fc431b8639126a2542408c4d7034a4dfc0158021004e006440890430ef21c5c7f48141111520460e184d7032e204405c92310e221dcc030481186060c1c3ebc6a719c11c1e4b781a5032e0c0c183817d26fe254c9ad84eb018a33843518d5b0c36235c17386a700fa413c362892d10c9140e27a83d2834b065c38381a512de261436183ab06060c1c28189530b6e0f5c1e980b909ae05f481b45038d860eac27287d710ca073c41f8503117e1fa403d877b19191f5e1358b0b00f906960d2870710221f5c193483f839e4ba406090ca8faf21f426c84db129d0696408870712aa20fc0cb86c512e6137c87d8963210e06943eb85c50ef6230c646907a907f25544b984df00f6230c87d90b312c5204638381970b6e0604181830707a60f5c26b80b910221b148e84811860e0c0c2db83d7004e006403e826b01951c1e0cb8305060e0c2441b870712ee263c4c4881109b225fc41f887d00f623142e2905b12cd21f61d58fde907f0c14184881112fe44a4479863910f91c1e41b83ab0e0e25bc4c2883f12be4e8c3d488bf22f6219241fc83f1f0e170444e83ab1885227603d88bf01ca40fa41fc3ab0fba3f4a383c837032e0c141848681107e40444b98d3d0fe21e5c38388f1225225f4439c3ff21d91c1e41b8d3d032e40443f6870712e60eac44c815d2715211e1ff931c907f20dc1d58873107e1ea442385c10b86256c45984d91fbe01ea423c837032e0c14184884710fa224e31b863911d521f61d58fda908f20dc439883f0d02065c1d583050612204426c84fb0fba1fb431c88470aca15a442c8893225224fa42cc303060a43ca423c3ab10f920fe340819710be20444238639107e1fb43ee88d2907f17042e18859274620fa439c1810d02065c1d581cf1a221f744398637246e2272439c873032d22763f685c10b86376c4ad4873875634443ee8873113a18e43f685c10b8625749d188ba913b0eac0e787d922f601ec4514873875634443f487dd039e0c14184887311921fb4319846d02ae1c7c06e80df113923262e085c3113b23a49d188a290e70eac68887dd039e18e43f685c10b8621cc3ec807a90e70c14183830920b622ca27bc5c10b8a23120d2c4f709b6069227bc19720224ffc4b9419790e6065c4ac894913220c1418388e309ee262c44e92691e4225a244ec8e3131605fc4648949132225ec0cb895909ca20dc44e880691c70c1c1848c45122623244a48991038a25ec0cb895909ca0eac99248c9832e03144ac487390e625244c8819712b225ec27283ab039e13f43f186ff0182406446493a3226e25a20cbc949132225ec1818307032e264c41b891b131613649d387e3100a4ebc46488e310e6490c9d2915091c74ebc46493a70fc620143ee8f871236262c0cb899311c6252441b899107561ea44b485e5213e08cc89553af832e264c9d387e90ef6410c03d53a7929226444bd891b131613640cb8837075613ea0cbc91b032d4e962d393a4832f262c4a48991038a25ec26c83ab09fa05fc4a48991038a25ec26c87df0e2222742db8303060e065c9d2c0b907ad4dfe27a8379a09e0de244ec14111394b7e1848dc2929325ec013830300320c1c18492df26fe25644a48873019a02fc6708d511a721a844c0c4271ab52526866898b26fe25644bd8303060a0c1c18492b5227225a41c08ee51e3a0c341ff8949093e26029bfc4f525bf0c0c18392df07aa009c00c909301954b7e4bd802700322564866904f1316033443984df24f702fc6aa4ab5827e2ad2228c35508a145d6182830722e91e3e36188948a2314cc3c78510a32b4e8c446517b839e4652449c8e50ad223ca43fc52b0a4e148418283090c6e18e4449912910fd404618283090c6e18e48084881860e0c2444048e9860a0c24474912912b9211e1828309108d429631c82b504f2) (ReplayFast.packedGroup 6 0x21344a043278056054c00c824111a2030c9e1893f110e054449e814525be0ffc866894085f3054c2b84241818618bc0a987f31072030c19382411db6009c29384bd0452033c0108521040a194417c8305060e0c2472f8ec51d7e3ae47648eaf1ca216448b185f921d115c613089468483090425ec303064e054c18282610af90906013852704520c0c18283271d5239743568811026a4cbc18180cf004214841028e49060a3a742a383091d460c1c74f8153018619441d588e50ae222b43fa82410a2e1e64133826902c201f44288217039a23ec44384bd0e35204606183031cba1ab41838e9f01460c1474e80cf004214841028e4900ca07741938ea90a8e0c2475181530ca20be400c8d9502361fcc2b887f50d9e00cc134809519211fce1818305064e4cba356c303060a0c9c0a9857da65e251a193c0c312d619bc015830300320c243f980c30afe25da0a9c96b0186160c015830300320c1418484a50d5a263c4b9857d10da0c9c1bb81530cd61fce0a68514864f030c25286ad064e263a356c3790fe61ab419347f3819e23cc4bf8977113605843f9807d0d9640023f9c89b12ee00ac013801904ca21c43e0c0cb029a05043c7c0bd19a91ab62be83ab1fbe1ab4465472387564a6a295c3ff25bd13ee1828eae819f13ec4b5852b04d2033a2bec0c30afe2162067c0c300420064067872310da15f425280948afb030c182857f060615f465088508e470eac4658fde819f030c32183ab039a054c94480c30afe0c14013830300320c1c2be932f12864dfc067871d9d9624da0a9c1cd01860eac010801900f202540a986ad1132412c5b646ad87561ab2295c4fb0186190c182830922520eac0108019113625fc0e4815f0a5601e43e0878e8a5713ec44d81c9075614ac944898e8a571c8c4388305061244a44bf80c300560c0c00c93690f52251c4bb89670e3a0c942958e9c8f8325fc0af8305061201e40498947147e263c3d48967064a3ac48668ba68f1f02540bb81530e1635b44c74723913625ac061802b06060064252894712ee1c740408c910a5710a40a68d9689f71c8c03d80270a4e08a4061807d0c860c0c18282650a5619cc27d809f04ce081c44d88710d461d5c0408377128d1d5e4998c9c8a570c14184912901860eac2bf8583113625fc4628871128e057c0e380dd1a7e020485744fb8186190c27d80c30a5600ac3ab4723818601f44b586430a5600ac010801904ca02541b884fb0e461d5e8d082888e47082404f471d86060c141848eb11d460d3c64a47098c76211a383c97d118623c48a489628de7139c9b541a580f613ec0d246d38b060c0c18284a506e515f60618303060a15f2332c6652126149c2dc8baa8ccb030c2938303060e2eac2dc83d50d42100675984a90cf10de620080c28653190c8d0421d860a0c0c1bb41a5921a21b4461908b131d065e194821c82a712949a440cd8c860b12061c19701861b0c1bc81a5019a240c8008379034a05740af86d2819b0c241838c4509f6033406183ab12de13747ef40cd832e030c361837902a60eac181830506123f4c3f08819200242740ab80791d8212c4255846d0c66450c33240c382a603344aa891b130a0de44b981970756030c0a981a5121a13ee171807c86f30de448d8153032e13ec379889907561b0c7e946f382a6065c1d5896f0f1e25ca27dc7e11032054c0cb83ab0056006444c86c310fe053433088910c320c0c184851489ef00dc4544379819a3d62135c2e304d9054e066802b0042009c00c815326fe222a0a9c305061209ac0a98379093e32ca0a9c305061209ac89480cd0756424c4a7815311ce05740df814109c205fc0b987090e2206621bcc305061209ac89480cd07560de427a894f02a6239c42a81bf02ba245c0a090ea86f303341bc937f126d0de60108019012a13dc066802b06060de44a78855010205349cc814118cd13de9bf84f684d74dfc13584f7819a253c0158021004e0064445814d02824b7a135c0cd129e3d9c0a9c0cd034a0c1c18488ff188a254a09cc93f07fe23ea066c0cd04d60c0c18383091dca3c7409c84291e4a054c6dd413986060c1c1848ee5084e3c72066c139019a1c1c13584f70d42031438e44f786060c1c67040cd804e0e9400c904f019a1bca09cc26b0272135c39184f68273069418383090272311448681c5109a05ec0cb86c3075613ec3ef8711018a066a221c6390cc104e63e081a521f604e44468381110104e60cb87c121f61d5c13581390fe60e0422188e88fe70eac182830911de44a43ebc4ab1d811d5e4c2838112c504e60cb86390f82176413581a507560c0c18283090d8613ec95493370fc204e43b088191d82429493f866109621d5c299842b087e0d2424e91b11dc11f0638383a50a4e0c0c18388968e3b0c0c18488648e0f0e949ad46f384d613ac18183070dc33af469646d3860a0c24483912911bd13de27284df130909ae0cb826b12ee1b040d2890306120c1c622896f05c60f9c03e426b832e09ac3628309060e06944818c4512de0f9e0bf84e307cd09ae0d2890306120c1c622896f074a01f4135885f09ee02fc87d940512b513de0138019019d0bc627b8b791165069617881a50e46135c426817b123643341d5826904ca20dc03e91d11fbe03144aa43fb8da60212178c027034a246c00c884d02f6))) (q (q (ReplayFast.packedGroup 6 0x4c5a3b5c60923ed1d1e2758b5c8e4710dc538471d8386442a38dc6c524fd1b8e04a8217119912f62e184bc8303060487746d3882e37d2120c6c7048115c60be88f4864f07147d0409f8ef20bb204ac095013e15c412f825d10960984437832710ae17040e881e3004a079c00b86e28ae315c407c8095013e0c9c0f1802503ce005c130825d125e2474369870781be17043638e348ae3025404f8571039e03e40f1802503ce005c35680d7195a16ec371caa30da7032c56c46ad817a453a2b8c57101be19963658591817a41d22bec029002e05422b8c32704c2259204ac095013e0c9c4b08261131a097412f892910d207342e081e303ce31ec55b8aa28a573cf471482311cf1149e71b82e88a430eb41dc8d4889f7139c42e44bd94922e321c2c4bd070a260a25ec4dd09ce25b21f4c98713190e162708970812b027c12f8094843707348204095813e086c04a8385002e009406583270a5a00a40f181e509ea433c98281af093e1fe483f8ea507570db410943858436027c04a838506d64c121c2c095064e14b40148025002e032c27a8ea50a16141c0d7849f0ff241fa04ac2610a46005c04a85650b0a084412e82cb219e005c01280cb064e320c0d98cad0b761aec1c281af0a5a00a401281390a0a12849578ea4870b25144148914812b0c9c6418261219e075404a8385194224e44278945257624521c2c01705950de60e68c7e8437027c12f809f1d36098410d432781ea1754656418b8f8a3f7204fc09f03163dd204fc18b013e086e29485b90709027e0c588af013e229c10d88c11616139445a421b831622bc134883d01820c9c41a81e903c607640f281e706f21a8c3538cf51a2a34846aa8d071ab6142c2f884eb0a8217ec14881af1aae189471b8549101a229410d87ea86f30e14193c18b04d23a6a0c5c18b0b6e0eaa0c5c09f064e062c4558379107a424c1f488c086f303e41364327813e0de4460909304da0de4460818b064e005c2db82cb28110de61bc809f2512229a0c5c09f114e062c25e88c11fd622d225ec18b06f2027c45384f5275a141c45a88c710ee127c6b288b8831711bc0c593051181062e0c5887687d3121445a43ab864e0e160f181e717550c9e00b80250196027c45390931182399c00b80250196424c46080b9064d0de604f88a7039221da193d239117a00ac452902909ce22d2138c5c103a22a8a0c5c4891169027e0f1809f11420b8c45281e905ce227c138818b1bf9027e43b81e903ca488445c815f05c6229401481e303ce005c04f88c709060b9c0a5889f02fa04fc6ba9303045e361a0c5c18b03d2079c7478e590d4608c4746418b83160b9c44f418b90ee00a400b828d027e052c0f481e31b220a446ba402b831600aa189c5cf04b50c262428df0860f0c943d387c307d21ad49474095802e007c04a427f84fe0b7a182c5d5278108ee0c0868105a208ec3a3876a860716843c9402783a2170401342f18cd61afa10ec43b08523b320d2cfed0fee23dc3714139a7ae069409c834b19510696651813986a60d6476f40cf8866107477c40c3885e10b420c8efc80fb071403dc1c30382279a015c1e903ce1a4c16f40278d92480a010c1c91a6e493200cc96b01860084252832712d6030c01084a506f201f4067801910da218442f86c7004d00660108379034a01ec06783ab00321b1c8bd88bb116e009e0af9000803325ac0618021094a01f4015802700321f044b94021804e149c0d2807b045201f406780c307560064184802110a222b48bd80cb128602f49e18d291a1e24f410b8138804301f40108019012a12f20d2c07d019e008400c821d0e460bc40e4809520821dd438584bd034a030c1d58303061223444a193c3127e24f40af830485e30874443807d019e1b2417585d910760734820826d20f2465210ec96b0186129410e872311310876061896b094a033c03e83ab06060c240e490410eea1c2c10e82f112e6412c182d24d0c5e0e12178c0cf07563f7c3ec88ca843b069406783ab10861f6446d407d84be033c132807d0d92176410e85650f520bc43c19043019d0876189821d0626097c061826500fa0eac00c85211f02468427d80030c8245d418290930e461c1c4a14305804e0c0c00c8305060e3284069871c8a430c4c12f82131eda13ee0618643060a069418191a1265e2342189c0270a4e097c11480cf0bb2024c1068211021e199217cc53f0625069617c81a5064f22641d5929b00fa033c03d887b22f6099441d41a585f2033c1d5832700f601f40d281cb25fe1f843ee87df0e163e1c38886c709f606ac0ae815f1192228c1228aaf04664a3227dc3ab019e072c97f9291028a0994067885f215a22da0d2c2f9064e01f406785d904ca0692193c0cf07561b2494d81c92096488c0a2897285f3030c369802100320be404a801900560a340a884bd110e0c9c49e44bd897a324a17cc01900560a344b5815105f212f4132807d09f6051c6cb44fb819e1b241d588912702421217cc28d018600ac00c93c3094a24fc443893d02a20be40a2852b128112f618184fb069e3a82193c1451b2d0be686684a88483073c83641538d92379a067c0c30d5a15fc0678303060a4cba067c153110e054c4a382f9115a033c06b80e5273e24ea067c153064e250c12088d1019e23940ae81cb075604fc38d817b02fe) (ReplayFast.packedGroup 6 0x2ff22d9c4e70dbd163e29285b88b1b121c7e945718d12225a205c4f1209d100e242848d14fd0abe2d9852e83b3000c31786870d5206f635f80e38b6a21f2070c62b0a5d028e0518a27092a2ba2051c487091228b2015c02b151211ec543402b88fa308a014c11b0852100a00fc8a502ca119a00bc029012a007c42082e705ca212c42481c302fa005c3b6877920422cd200bc71703b2007c014884103ce078c0f48833004a005c06582e71096070c04a82e51092085c0be802b01c6038405180c510a606f42058029003e21041738095047e46d20dec5a7046a20ea051cce91a1a065409a803f023230543678d1b0e4e00e2015c01f00522104172884902fa0b9c2c68095042e212c0e181e903ce00ac4228e5903ca079c0d682af1c8900ae00f802910820b94424817d05ce163442581c303d2079415f81570359007e01480a3004a079c00b8571003e233c17186e3019602f4687401f803e0094294852305d6163c36486c50d9623744e488d90b9615fc87082e9037a00ac1d0458f85d607a40f38c8d0ef21c5c17480bd005638dc46a817b035e48e44968f9d11b115c617382e5004a005c065857103820bb43bc80bd124602522b8c1c1012a03740f481e503ce15c447a80bd042e16346868d03035a0abc0ab82bf11c1163604a82170ea21db4122c2450d662cd22bec687258912e63208674896f057c911444d89064cc2225cdd71ec236b2159c0bd056d054636385e680530a34014801702a207a40f1826b9d16381c1478d96837b0fdc1f981b30a1a12942508344833705541d140a3812a066c2e1826b037a037415880a3191e453c3df87711f0e08cc7d142b1839e1b1c3a940a3833606f437990312482028c259826b037a073c0cd86c7012a14b401481e303ce45ec8568501096e12e425a82b1056608d411986d2856711bc19180950b8607a40f2858d0bca42c44048633089646140ab82b3058e11ac47642b1839e025406e86c70b8644dc85b86f9217211347c387ed048e0acc2c740a3837a066c379826b0afa025406e85c30ea2091c92080651f4640c405186c71012454417f80950b861b1c40485e70a62162c3a8824703d2078c01281d9002e227411982310196439c675860105621fc2379c095123a0b8c84589008afb073c04a80dd0e024a620dec26b012a215c0de884b05c60b9c4248841042e427c3a887170de621720dec85704d602540cd87bf0ee23e1c84f81bd042e212227dc4f507b109ae04a823f033617649f18025003e03dc13584fb10ae21a4424817d012a170c10b8c57213e0dfc3a68f870ed21dc43ff82d120861aac33d86811096179443181d50b4e13c426786bf247e1aa422b876a89f7066c13586fb004a005c06584fb003e148c1a483430382025406e823f0bb24f8c2e1852d017a422c80c890b12021be438087a71012408c5a889051222190425086bf0d0e4c3227dc1c1012a037405e81030df23e1c7d184fb042e23d227dc5d90a5213ec1d285b903c6079c2d5840a89f70b9c3718095042e242c47e88f90afa13ea37dc0950ccb037435644fb8a5a07a40f193ad26e50e160ae815f0b1d09ae0cd81bd8bb2025411f826a8337199427d81bd116e066c0e7809510de02f480c86ff0eee1efc47a86892741066e04a890b017a00ac0e0901913061bec0bf8711070a066a437c1cf012a02f485e90188ccb13ec0de8869109200ac43184dd05c62c2c42544fb8cca06f404a885710d207140be8217213e1d443a687cd0ed22cd435584fb0a0119960de80950cca258410b81c1017a427c84490188ccb025406e886f04ce22e4332891c9173025410b80bd270922de133886e915f402480c41bd837a21be43781c112ca025411f80bd20321be47c3909f042e09ac48741bd83c600940f3801701962eac0128017019602540f48029003e14a40f385a70d3a16dc353839f0a1644f434781bd035e0b7c457894b10a6246447e80e5017a443a457c095115e215c4248bc5109522be04a81e70182345410b890111ea22bc48448b596222c4c2388b0e916701cc92a48b1817e417a457c0df039a030459c838102061abc85486f8915b1704455c5ab154522a6079802c914f13a47ef48a588ca43e43228286914701dc01648a1a28249e4622489fa4fa39ec5f7489d838a4bc244dc47702be4c041764115818e045225dc0550975163e2c781f8913300cc8e348978ab232da449c20b04b5062e0c587088033006499c4891803243c2446c0191ead1a2e00c868a911700647fb418980320622443c01918a915de00c85769103006468e4573803215ca43fc0191b1521f600c8dec90f70064841487780323bc2121c019048521c600c920a90db006490445e180321782432c019248d218600c925a90bf006489f485980323c6242ac0191ff1214600c8fd6909f00647cf479f80321e7a426c0191d29211e00c8f78908700647bd402d803200b2297c0190a5d20fe26e90c6907b07245b6483b83c6079c558483989a23a9241bc4ab06f51bce0e286f2819f10bc06748358b8644220e5c1cb23551f6603a92d083a307443ec481d8d8a4f1a13fc18304fd2046154814e8fef1b2c9fd47f38aba49da096c12d24d51f1634393408f8707448a540898c7a02222e6c0a91cd50e662e683988f83006411f80951fe105660f081588f531b149ab478386aa)) (q (ReplayFast.packedGroup 6 0xe9446a496da6a23b1a216c42d12d9241665989051bc932ce77f8f05087a36aa656ccad1b2a107c751496d886625b2656c41b086a3662651cea11b2e10fc7644c9d825a0ab264ac17d22051db6242876c92fb25f40f282be926b109449a8efc98ff0afc16281e911f521ee9b2887a98d73b1c75083b31d8531a6730846898c3006433a4c31880629e25dec28318620a125cfcb9f1e652bc65de8b9d090e2e52517ca2f266e2bc262bc84308d124ce7e689331fce2112095c12b257d315665e8eef06b63cea622c46f24a629ac9248bde9887190433b485590aa2134853400f89ba003a4c4c1e5131124be49786be98470ab4172828a981f1a5435f4bfb85ae0a125f5c6050c612f961918d60908306fc4204be1a2821054349494d912e25325e2c5f3105e49725d3c6bb0be52e8e29a88c0971b14cc4604b7986aa31ca5bbc4e716ed2db62d885f110fa236c34a8fc496bb008c8f54b5589122f4a465cfa7119516ce2d98c0f09c230022d9c4e90b652cf673c822f1c512c46255837c95b33954737852e956f398c697822f1c1d158e324856295272a4c761440f881e0552558d1e918092abe021930e951308c411a8d18950f14dc54346558caa4d4a543c03525e529c62558374916703240164273822222ec45987f283f309cc0fc4a6f9cd238541188ef294bf46bc8fa4a519cbe349c1198ec6949317ec7174a3f8b421afa510cc4f23be31ba4c9c2351d552646703898f9a4e08d4763498d99fa08cc6fd498b91a23acc6624989840616c44268940930f19040b649859cde08124c1cb9125362f624c0c36b07a925fe052881492fb23ec161497b81624a4a4bbc2d3050a149491e4973892a2ca2163c22105a623ec16349718b4a14ba206d263081a2f0a467c8cf07a525be0a081471441150e29f854314a2390a48cc69919691a3616f868d123125b64828de092d7166435187f092d31a7465a49678c822d524b2c0ab0b49258e35e86748d231a34348889092c31554737495f9e6e33041ac8ef292bb0d64750495b8d72256a471c8e323cd19c643e867092af255c35f47339b2e349c0c98ec28053365c75f8ec91d421ccc80380288abf157c339864304090b6e2d082da92b7169447d46938d264ae24acc5b511f5255e44b83450c8a215216dc2db044d255673087f8871f0e3c1fb49538d3a240a4a8d31926c62a424a7d2f90dd50fb616883ed03752536459834492973eec74349498d3e1afa4a3d3070821250e2d8869d128323ec35f493f80060ba249ec5e5180124ee169873a927324e41bb48f39c2223cc6cf493986fa128c9ef493788de4f4200fc7a1003d24d621d88449267211421f8fcc925f429c324852e925310fc6b349239ba212c2238c47114ba2ed423e8bb888e311c42448477177d247e914808484fb09f45f48be5245e2f8a48ec0df24b1246e00c931292331a442974917912e3e3a48ac68b26f1244e214843f1ac5244673091f6921f335c672842719b5243621e8d2c9217242c21d843d1d59242e753843f1dad242621c8d9c920f284424a8a0c920b10d421b84311e11240e44b8342920324046d78c69069e36e2480c90106b60d34630490198be0d546d148ff99263b141aa8eae91fb367476b842b1d9923ee32586470a5d23e60c484d291ef116c7fa459f8b3e1afa47acbeb039523ce1478e8c91e30384156419d8b463edc070819c91df376478148ed8c9e1afa475c5990a5d23a67008e0d087635d2473c6bf05be428432748e585b20ba2471c2d90375238634e86be85a301cc16844af97de12ba46fc6830a5d23769ea8be491b721f433948d987ee39ec65048d786ee11741be48d58d9a3382469d0a10576164c29748478376211c74348d18d7219ca467c0a90b463edc45083a2919b0d5497948cb82da06ea464c43f052a42fa461c5471185231e43e884e918b181429748c38a6a47e2460c05d0a9246ca45fd37510c122f643e86769177044408481ba917322e40a08147132d22e64d0813f137d21be908828502c621ba45bc84d0d51229634587ce90df033416285530b0921a62a0920090c71664995485d9f860f62411d0a1050d118e23188231a8e08bc7384823846208d468947cf8b3e0e8a266c4cd0d7d1ef634584d28eb717e48df46e99b2e0a3c74545ff9c52064c67a44bf99da38340c98d7488c733c471082331bdd061e6fc8cfb046638f20c1c187030600b2168c46321b102ce05983a082b32e8c99e411f89264a6a007c681038a12545fd87dd0f9e208c17f817f097e1f7c38887670fc21d843619239246a0b4416785ff2206026c09e813702b2457437487bd001e1d6c893811e90af13d428447c18f82096a429c35b217d00a62fc8028888f14cc223484b822606ea424cbef0829211642288491baa10e46d448498842108c6d94845967a3782420c48f20f90e7e3218672873b0e7c1ce859f09a120ee32084a30ced20ce58382e315f511c6531847114bd1fc643e86748fdb18d486d462383ca1a542da8fbb0a5d130e29984c30c451e2630591e08a9f153c3f5427b84f61db6238848914dd0c761e6831c8ea72f945f0847d14d91d462bd852e8df7147c31846f3806a44c47ca803523711b8e011822a8dbf0a743c446d38aaa0d1a315c047029518062a0829123990c568e9854321220c5225bc1c9096d17967c98a7b0912) (q (ReplayFast.packedGroup 6 0x470462b438f805a22a41c7415b8aba056a043c5090362021a70bcda71b920d6c6314ce58366142a4b9c9731391316e0d9850c983700dc0208c5a8c3f196c30f4b5d9836282c5db8379186525864b093d2942f285c35f48a981de22a2036c06d07f111060e7844096374bb43d64925924a47f22b1c3390ac5104620887f916ba4c1a58cce31084e38e250bcfbb0bad275e22a87528c231a1c308474799ce41c226fce611f71033e9c88d608187030c06744db964e136c58b40c38186137c21c8e1689bf030c6728f0489b3137c58c84d9163516ce70e904088371d1c2d940cfa73a033c784841b1e9d062e4eb89d1142e062c5094b31884e3bba272c4231dd5137e27284df1661132e1ea83eb1d4904be09784ca9c4302fc0804e1da03e178a70cc6b90d7a24ba059c5970165385e2118ef68ff7165c3fd93350609385644b852e9c1f47ac3704b5396264a6c5804913817a2832371c5a105ba1b8c3d6490f921e244c5a98d429b7306dc4a6456d80ba15242b64da19d42109c75f49ff817a27fa6c4c2311b11365600a928298d309a400b8b6c91d3031478045758c824b9a281c45b1b5502962ba80a50a06235e3538a928aeb140c2ba85d911ad140e13480d10b6e02962ba8213014a140c13485d918d2235a281c8e9014b15d41d285d90426235c05282691f9202ac28145758be215d2661ccc3084e32e22bac57f0ae9321e79784291b95122e246848b150515d62ba83a504d229be0688c108aeb083c4c8857511d309a40684575841e15d41eb8261114b4b2c5d54575814a09a400b85750b96160427a83d30a0e0e342568887125d15d610780a504d2005c2f7857517d613d43b1c8870d5115d613080a504d2483c2c091f50aea099c00b8d9508de13d41e980ab259620544528fab0c661d8c146856504d2321c4748b5914dd365698280a48993115c2644c87972a27bc6438be899bb2a0c5118a590d8a03742c84add8952240c23645f98c7e36e2052c0a504d2005c5b68add014a17e42f94ccf8d320bc22fcc269002e171c2e4891a8a2317e42884c65817a276a56ec57f014924a6632843f199d242e4948cdc9213242c6ca89091b4128fe51f923c955f02bc1d048d78116235a3cacadd1db11d2e7628e4b155e381a052c0a50e961e526fec3f703720afa052c0a50b020ddc1be85ed095609a400b833510a937ee05781ba996f181434a8897196d2c4685f8e06814b2c440528c109bf31a241744b118b0202941a485d911af3b147508e4b2642349a052c58116221604109826704d2235c0eb80a4993f07044d24c9b9d422d647034c919d4e2d647064c69982225b40278f888e9731a43a5896108de324433b864104f532466348a4a814b02947e44c6988de1d2c1be4ac394ee30e45114ab195622b0c244848715051d2e2bf8581149515b63a5856c92c32584754835d192125861ab83591935222e4b0852f111631a262ecc9f052a31723a9ce6108210a467448e0105223ab213dc27b0ea531b663690d087730ee46934df59d723b1c1d68ec29be32724243848f147525b64b68ea087630ec475c4def992637b60b78d969bcf031405e89f89bcb1a9c283433f9cf60cfa6f0c3d101a1362e6c58e8a9bb7037c2c84c97866e01da111c22304b518762ea861d01ea325a689cd13037537564248d95086e3ab26e8d2610a5d0cfe5f7833f24be15741624dbba31a4d7412d47f385821fcc15f4daf8baa36ba6dcc641068936ce7138f37046239da6d7c0f504b5016e02d8bd89b571afc44b864e9b5300447d7496b91f60b02424c433086a3682313c84922dd0b6e0f3896a857b4d4c7da8123024222ec40a425585ee0b6c8c0939504aa1afc15e88e281930c5c06480588c4311cc54745138c4e144c3104da3890e297232cc1090cb1367e0548d99849a4eda6c8ce5f1d8e08c47034d8b9d920a447034d7590ca3e926b6c0bd24712d16976828895272a4c750490590ca0fca225cf61089610c4813444b9ec22d1422544219b56373c2108dd6885b10b44824d6590b2096a6abc6410006354644086be9a93128c87c4d479c56355c11a8f409a7b10dc7984d3b8946021a524ca491bfd30262a08f5c927b302449e4d2d9a5a387269cc41d1a7534b670c841d1c2d30262f28c0908ee29fa694c695128134762ea93de9a373ad431a4d1986620e342974c318d1613424adc6bd12b524d68c884aa92674bb401648459266211421e893496c31a249304b4388fa2b82370cebd0dc22d846184b3f96862cfa68ac59f0735344e266812a9a1f167c1d04d0d89de413a195ca6d027e2c3a100c32b0401341e9ba86048b3f166c2cf4d038f9e49747734175827e05d267acb291fbe2c1256cc4c5082517a62f48ad899e3033464e4ceb99d64b2a618cebd1a49100e2018c3109263002070c0e112c533b61c6834699d744643664b4399d62d0c54f4ceb88ee4d3a674c3f90eb31af435d861710c90cae3ac832a99cb10847a54cdb90ca0fe266bc5930b712fee5d08c0514f22ff4226c6c508992a1e00188e080c70bf40314475839211d245fc355150d224e2f588be88871b1422141158baa224a073c0e70229184e3098bfa8b1b1b0c2c642af99ae0aba3f9c0730fe5335e1348016999b02440468093002e00b265bc5b104d2005c2974cb38382333223ac4751ac91c66247871891ab) (ReplayFast.packedGroup 6 0x139227bc3590a7613da83ec6b90d7a1e7a83dc01f082922d645a8b529a7302b469c5079941a2c2c4f0506d87e609641fa50658492084a1a6c98d08c60d3413a5063836a238a0a5c12302954166049837c9ec309a47b050158b2e4052825d14719350ec676383b11a4d40fe989839f1e8d40f6297885901d9261e35e86b9002200544c3489198b6303234dc89111a119c62f88269002e1a6c35085b10ce11a6e3988269002e16c434d85ed125d119670c846491bf165446f50378046004c10f87c0a05f0edc9bd50278fb24152811c45522bd4086019901f852a448a80ac3c10b7140461b1900c81331f2c0d68099089d3dee1068f7a9ba3081c7df80a49097042c4254dc1925e3d523cfc6bf05e243543cf4da598d62ac2462d03d043508b642c822c80f7040c9a6807a8f871f0c17a46978d2e374232fc6c50cbd1f5e3af87d6875b1bec46243a99b820ea46d683ad1b49402e31784ac83fb07f4136500984da093e12782129fe31aa47f88ff69acb078c13682071ac9401e8a98fbd0d061aa27fcc22b0a3a16744274ff791a21aa27f8c6850d0622427f6c33f225134e673582590d7d249e69c89269fcf0bdc0eb4c21838202f480547f98ff2030a30ec61d04d90de61bc8c209ba318146e84fdb8f4245048804f979cd61aa268dc2091a35316e7cb8c5a9faf124c3fb4fcf83ca213a4c3cee7130d3f3610580a49f5f1f8c0d5902e9f431a9489e4f9f82be120469f4e418392120c7204f9d894a3b62157c6730be618f431f82ae9bd3135c6644c5b893e0cbc62d83f89ae3071c04084970d8a37a46b8482b83e62fba183c0df10560c1c37c4f97865e1af424f92e09f2b08a429346d38da60df274ac283050a008c8f94e0188062f4a4c9c9931c01349611a8e069327264c6924ce395623b02669ce6b1d29229645283d69683334c671823119a120d65a088349f2720d480f87be98c3038c2da8c609f13231c2c24f7b840e0292736c0bd13ed2d8699f83f6840b14bc5b0923c80e71174039406da30601b41024223844621526a1cbe7172a2f7c1bc89ee9a7339b469c8d429ef3020c37a91da8b4316841144ebb9d760dda7bacc05092e29e27b6c4e726c13d9e26e8b269ec316e42cb8d748ae315c475d450f879e143a7aec0a921b5210e19b88428ab315648234ebb8686127c1a34e3d8d3a16d4497478d846a389a2acc5590f1923f671e88fc80e701cc0b6484390863aea5c6c03317193d6625593e109613d5e17e805f2611395e2be87cf0d51193e22f855d0c1a193a6cdd2870add34b63378f4e963308d472b4419883210bc798482190422c646964cad995a366a69cd3331a7120864108d2c9eab225c1a24f4fa57a18c27a3cb1b055910a66cb8ea108523afa79ed1910e753ce679d8cbd1e222b5c7144f2b8a4a308a790c2691c36097c3c945438a863e5a78ec36b244d3c5678a8cc11c5a2b5c7a04ea79cfe08c471745d78bae23826cecea7043a367278ccb9b25362fca784c5931e0b1a744708251142d3c0e34393069e0338642364eff869e36d277ec96122be04e21a5c46304ae0d2c13a4ef9844e14749564e43832e09d41a7846295431a7426746dda0aa096c6d793cc8a7f14fc36e4a898a6e14cc2988e42931b2a844c68a89154130260f68039181136fe38587c720b2472c6b04c9f837e327a46ac55d068d03f60d580fc876723545d543a987660ea46df401fa1f2007a163c69d0b6a250429782c726cd104620889249def46743278cd69c2b164c70a4ef393c24a6c5064ef18b2a140c2c94eef9cc236aa325c64b21c93a8e2128ea29ddb164c50b4eeb803221f48724ee586c20fd2369c6d306e93b8e0a788449dc3129433b48bd8be222f2057c0af19b53b662c1867894bf082c104837c8ac70d8452f444b8d8a3b62207c46f089503ce07990d6830b061420742238ba2158a076c0ed0445045607a811484b3167412c48eb83ce23aa4a2c01704d225124bac01704d225d2216c42d1dd906760f3819c90df182c43748d98692236276fc1c120c90b1e0f382c691eb124c47a484783ca211a469c1e911a5076627981d89db3123c9c745bf8b7a16fc3f546e39b321b8a765c75f1d8138c68c1837a871f38c41c74c21950a30749458c209d7b411c3438393243538c61998e309d1308347444e9b851a3a6a758c28d19353a9675790151c953a7e0ff825a9d3b4a040dc911a9d370e941a48c9a9d2b366435f4e939ed63ab2747c73b095537c66f8826c904310cc41046e38dc61afa68dcd1b1b5d3a36106837c9d13083c1bb4dfb83f609b212cc259267d136e129826c816702cc6fd917c89b3136426d8b289cf31f041364df183f62fba4b9cdf112e628da738c20904163b8a737c427236d36866d08ec88237046c08c8e929cd333fc2554e679392398e9fe8ec09cbb23ec4364e5984162fba72ad2ed0505047608e8cb89acf33941fa4d5d9f1e3fd412d4a258b82170c5124cf99ace33e48918d5c9b7306cc6dc4331866217441f94e5187ee0fd42e883449c7b38f421e84231b85252e27489c48c27184c9dd894a915322a4724c86507ed39166be8e25085638ba71ecdcd1e62109479f4dd79bae3d542158f469c733ccc79c84231e5538d600a92e49a27116422b8d12861f14d41874e3191520fe270ec1e7071e484a248d1250922124c5414c579f6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77e0ef91772725188613d8621091a120461546218c422a5241fc17f107d36f61ae92d89b3702f44f74d8986f6489a6bec0df00f535766f78ec0919f1c344674d55838204fc040911f18412c8e0e38b229a7f489c1ec4d37839242ea070c5cf01c134660df92fc9a1302f49464ce38386296264fc62d0a5d321e6438a79028e28ca643c13f02822c5a248c15f0d9611f49aa405b8922016a3b5c4550ed5320668c8e48910f460c3758ff48e1b4464965906c81fb0204386870101fa34fa38ac887174d1c4e0e081790e261c5438586ff01fa05c2639c055009a0f7229fc53f070d31b60e38d371a7d315e04d85891f2109de13b924c8f771eec8df4c0d8a7a1e2a5ebc53521c52ea602e80370a6a15241ad8d9a95b3115486848bda4c219da44cc8bd10a20bc237ac4552359196e251837a888f017437a865b088d1bd61ae8898888f1bd4223472388aa1c8a17cc041087e0be2391cad900463f4229fc4b3082d009e5488a8514ba009c54744259bc61c8c21e84251e950be629f82f896f30d5402f8f7896eb3bfc631454f809e2ea217ec2fd0a9d034e02780d296d3069c3ef87111da12d866e58d891af92b7613282e893d70f340684981853e4842206c525081923ae012903c86030c047494839836e418a116c1e7045912be29684ae820f024c08345a18b42434a3f4c2111f991e3e0778d088e3f071464f40e78126039a076c5cf01d902c613480b08dbb479456e461f9ffe315a264c4c912a917a61db8c86881b14b420645718a66187a257c51f0db910862aa8c6c8737103c21042478b962faa11dc0190d51055e3ee8f870fd21c7c1238157216908e634393f2815f0e84057839a82671a8c099421f837e07040e18998826712bc2cc81e711b64c14099859903ce087c70c84ac844f38ac5bc8e1e843f02c427a913d0266087c136824d0d7d087e27a89ea82671a7486781af09ea44f4982849f02663a1435182e92436008c2098fb51f6e16641138635016208540f385a7049a25043d68c1503d6087c11c903b2849087e47e8b5d16be278405e823a826712bc10f83c125960ddc44b88eb026609347304133895e087c1e08377112e23ac05883c9016a433c0d881af09ea44f410a85a720fe20e4265833321421814172814f0266211470e805903d615c4a1289e11ee21e3a2b8c7730e8608e210fc4f5227a02c4136930509ea02c4257857107aa0d8418b90cf036606c489e81e7043e17a401681fd00ed17a627a93051d7a433c0d881af093e17a40a782d3026609343a94571a22a02a49df920f0c6a15c41bb44af89ea4c141d280b116c20d241b584af0d1249844758b6913024e2488a8fc1049a18148254b6989ea0dac257868924c223ac86781af06ce4b2c05a83c9223220e43068cd296c313d49828b61094227ac65a4b6189ea4c1405886a30d3a25a4930866d0daa23ac4be82d30c2e2d8412692ca96c33af420980151b2a32ba4f5c68912fb486c39b84ae8fdb32d49308c608bd3008c172921a816317a405891388bd302c435187ed04be4454a1480b1231a16649958fe525961a9c16d82290026006c88a81e712fa27ac1ea896906c617a476547ed842219e404990508163097c05844af9b7a2dd2058c4af0126135425785990452084405886a300460e7c759938d109512be7f286892596166435391150d46079c2578bd716d22d8436a866d24c2175c3f6906c97af12bc35385992596445426a8b6116d316641148fe50036004c4f54b61930216e24f5c68905ca4ec447dcf81042513565b484b0895f1a9c82786a31fca166411482e5095e0e7c0098f810426080c2cc81e70a5e0a0474744afa22a1a9c96585990b72260484981e711f63f94344822900364cfc257851f0502175c39d8e50895f079c43088eb1dce155c25742bf841617c48ce85830422083c9ae918d13d62fbc15f84d5022a357460683751c4e39dc36d822f1aa5135615f85f116c2160c5588ec1057f082c4f58bef0be2160c2dc85950fde0d9c15f84d504da12ac5b4c6a7209d13565f7931b09550afe5f7935d231a446c0db81b303720afc20a84d5126a1a9c28549eb841617c42c18211041e46344f5836b06ce2da411f8bd708923a925ebc58f1ded23b624f88ec96d32da413280d117912da613680f91c0e392c7508a67192527ae2f8858313d6338c5b0cf9b227209b24f5c20b0be2160c9ae918d04b606cc2868ce2848309944f585a705c623a45b4825d04ce2b245ed824103022f6477d8bd688d32134497434388d2119c2ae8342967b314c640822f18e51cf659e8d548ba304147bb815088573a9c7a2433d8856408203dc1cf211a01ea198c02f019631220efc63516c217441fb80ef07e6157419e8fa506621cf47b593ed03bd3dae2e883f31eb71574470473d8e7a23845d54ed7817a26e25b0c5d10a3a4b2c5b04e859f6e1f126f1c7231bad16be7d6933b0b490bee022810f1f3107de1a781f70b5e0bea3f6c3f10c6a218c3f687590036408a111c269002e088a6afc22f1d0933f667e91231abd35be7ad8d6f0326378a766d2fb1c75245644680a48dbb191448a46078e76234c5f741e580ea15841a2845b068607942c9852f0c0e182c85385d50fb101be82a8daf00de1b72749c1e1233d2cc67fa82c0930b460c4c244e589ca3a4c76b44e589ca2cc476644e59ed6) (ReplayFast.packedGroup 6 0x489c1ec850b035e424c00b90e1174e2f142e485c7048641fc11d866682cf089c0b284f521261a6435181670f9e0c5c86784fb0a0e06bc0d8915b066218b414f825904261a8c27a83d90c5a141c9d686992126005c98f8fbb0a5e166c6fd88ec84b3005c1e1920f042609644ad82c28663059498f83311e0e0ba23e7d2270f9d21b6128826c8f9f05940b386a3044e2eaa12ccfbb276214bc42c85a482cf059c8ad930482cf05943518699044e424c00b84f5260a059c12c8ccf0f3e0b947db87bb196a084a12cd30502ce089c27a825909f6084a12cc6bd0596004c66941678f9e09640b38aeb002602d477282ca8f9f059434c8fbb0d46424c27a86051f8634fc3ddc3170db20f623b1cfb707b10cc60b282cb275a18c2113c165040b015c8b9416589ea05941028ec91d86108c75f4165844e05942db83c10d1e081449884f50a0e104c24f900d22b60f3c099912f06621f3c66c433189ea059428383c10d1e24c4209849f201a44bc1e7886d19a1089e0b283c10d1e081449884f50a0e104c22a849f257e1284620900d225e1eec224915b079e0a348498a170662089c2708762866313d42db81330f9e13d428581af036616dc09980b721260cc46e6854103da1c9c28b8c631b9245946da4a1782ca16dc1e0868f040a24c427a85070826127c806915b079e04cc8978a170f9e371a50bc4f502ca141c1e0868f1262104c24f900d225e21b46c0493189ea08140938ec9121b365c21e8ec290db081427a8e2f087a38a23e7c7cf121a356a3e7c22f0e7a10f473f4165a126005c27a857d0d5248ec34286830c224afc00a81650596127c79447bb8f9e13d43dd9157263e1f441e085b70266142c34781af0b5a149a3e8cdf90d5110966e7842514c237323ddc86d09ea4c7c3dd90cf0a0e06bc8ad849f0f9e105430886a90266149a3e7c20509ea053c47e47bb90da08140a784f5263e0c7c6eb86890d520f04099850b0d1e06bc6f785268f67250441145cd968208cc11a8d72858f1e6c604427fa3fe084a102c20509ea09fc16385cd0bff3f2c8d045cd858e09fc1029093002e12fe07191a0858f424c98f84f5040a21b425f80570a1606cc163850f0db21a0c6b242c784fe12fc27a850b05ca06cc102886d21264c7c16386a90d0a1a0c2e68d64858f424c98f84f504fe08144368507097e142c17281b3058e0f0434785fe8ec702f44f845ff8b4e44bc24f8ee516ba17fc346c0bd1a4d17fe5028a0913aa27844e78a11141e4fa42e0863b0d024534a1244bf89ea142c0d98507040a21b413f828d2126005c98f87630b4e16d41e083cf0d1e09b431a82e50f9e39dc29785f522b612fc02a91c116ba24c434685410c4a204c39785ff156d1a367028e09096a38322ffc79b182e00ec62744bf8bea09b411f8c490bfe398412887b3097e3734346879b0e4e0a643dd8c5923c6342a346c68d1a0112fe62485330c4a204c397879b097d1ece7668e811add17fe62485ff1ade1ecc3e8819319f91f466e991231b051ece71d91231e9917fe3d985ff1b9a1a343ddc1931abd1a360c98e3e8bff1ecc62483a50a66189440688130a961cbc3cd868d0bfe35ec6b987d11b011ece62487bb0a66189440688130f661cbc3cd8cd119e633ec8df8cf68f77373462c8d631a9e34046b587bb182d1f3e2da9093026608ac1b692708ec713d428581b3040a21b413f9093002e4c7c35488b705ca1a1445185cd8456173405a83d8840b13d48498017040a16dc3b1420589ea13ec102827f2126005c283866d244e44bc165801305ca3fe45e444fb86d6141a102c4f52126005c2c292bd0aaa08146728cda840b16142ab935f257a386c8498017263e13ec6ca820500a239e227dc5850aae32d4343868926be424c98f84fb1f6e1f3c00980231cf113ee8ab858509ea4c7c84984fb0266142c0d988a39cee09b2346ce33032635fa163c4f504fe142c0d8868d04fe13d428581b121260b1a436d39b21c11a363548fcb0d0a21b2163c0170b6a397213fd093002e13d498f8a170b6a0f041e785b70a0e142c0d781b1036633544ac82c7062e3b941b0836d02661a7417480b704fe1a3445142c7942e424c1e0868f0b6e169c163931f1b0e2c3c5ca8a6d17c627bc8f6813f02fe02f48614d8789ea142c0d98507263e424c25082cb1a8600447284cd589ea285c2db83cf07820b1c98f90931b0e053c66a8f131b262c3a66acf130e7209b431a84bf241a3354580ced71601361e27a8a170a1606cc0d785071e2616dc98f9093275a0dac24f836d02661a74174826d042639dc12888e6960326e45808b1518f62c3250bc4f51bc50b1e849801709ea0d246c382cb002a0b1c354923b116e1a2492890cf0362080c89d42c789ea142c0d981b10b6e4c7c8498349063e04cc6c3801704da37ec1748e77058d1a364a08a170ab62bac42c82810d190b3e0be82ce9b0f13d4283915b1c91335649882951b0e08bc66a4e4989ea4c7c72482e90d121aa41e090930b6e09b431a850b036606bc2da8f13002e04cc71b8e770a5e183c78282129cef174c74f4e499e260d24849801709ea4c7c17486890d5217c43f6846f22d6451c0a9cb05137e2cac51b815315e5387674e826c9bdf16b447e4de38d521a246ebd31f05d1373e2128dd71b9a108c6e74c2b982e00d48d14a95937e2cac5828c7b163d)) (q (ReplayFast.packedGroup 6 0xb8c6ca8287073637ec136864b02aa23ac9df41559b2a483c06886a503d2055444683d282ab0a7c3c78d951ec60b8c3058287073637ec169826d1b5e483c0688ccb01724aac352869907a602ac3e789031006141c09c907b003e0554681827c900734b410947cf853e182c10987bb8b0618c21cdc60b03d20e6c428833287371a643c7920f1b2a1eec8c5427d84fa22d40a3839a8f77182c14f828705a607a47d582bb12b63d7c48a478f8c160a7c6ca82888ebb1a6477388771a051d1e30581e910ca4972306c24b044906160c287e88bc33df468844df84d2005c4284095847e025442c4425849a4e521cbc85910a209b2199c6990d7d06162c0831882b746f420940afa33a161446f86d480b311bc33c8a4a805f17b413480170b2e238443e869d125e250c35186a704ce09842f8815b259602bc44b8eef230636ac49284df0d260e5c0c284d1035e0344174850b0c1a09fc01783191f62129c0d28b9f12c22f4a017c28d01a2005c19981890bc200bc02c83610ebe10946f38cf88c1b33348bb44df8b2e205c1d08013003617747aa80a500f20da428380c30ebe2e7c5fd40af91c21a9c2cb80af0c1a24941fc81b702aa2aba057c269002e165c34e86a7128623840ad826104ce24bc35180af08221e3c1fc81b702aa137c4aa80150bba3e547bd82ac82b721f449790a102b6105409684d1015d1bf62c881a912591bde34a88988cb7316c5fe44c79cc2137c7de8457098e1afa2e3c4a1097102de82980b68b43020459186fd02e111e6249847915150d7e5d386a885eb45c43f440b38fb602cc370429784364e0c920426384220562051c29715ca098c56081d91362289c0518acd09260bd4688835e85eb02040e387e10fc61c2c37f817703562c8a051c29715ca028c1318ac103b226c451381c705ea11bc2518ae102be168427e8ac50fbe1c4409f8aa7017a40a41708ab88b4311bc26b8a2715c2057c0ec89b109d2137456a8ae30d0e0e4c2d080bd17c22ae40be930305ce2a9a17aca2701460bd455384fb829e124609f8d9685eb18bc76c429784c6196c560426383b226c451381c705da1dd43bc870b0e02098c14b8acd01023e7c570810105ea02fc56a42f58146128498242978146098c0ec89b1144e071c17687791bd2028c0ec89b111624eb456a4263944e2b9413182f515c1098e1318aa7144e2b9408f8acd0146190405185832341098e51381d913622b9408f8acd0d96098c2d3849115c20a5c051864103b226c404a882d065e06e47b98ae7191e16ec6a84491944e0bd623e929a84c7289c0ec89b1038e0bb43bc87cd0fee2d0c58584d701460254320826305ea1a2435488770d7d0bd636581d913620a5e6ed8ade84c707644d88a27038e0bb43bc811f159a1ebc38b87750eba2ae451380a303b226c404a8491027e2ad464a8ae115c6135c32086870d521afc30c862910ee0a5c4288adf15662b9c92083231a91028e05185c703b226c40e68ae90d8a028c27d8ae504c60bd43ba8581144e1bdc38ac0d11bce349a051c0a303b209b237bc26315d20594982846f093e36fc57040a385ce2b9c513865b15ca07644d880a31a221f7c38887e10e163424553465b83b226c498f8ad501a2166e0608d2686bf099c5734263959a2ba41318497144d098e2cd865b15ce2ba45668ae503b226c40e78a27096202041af83230dee098c57090f915651bde0ec89b10ad2073c7ea465b8b362b94133929b1581171e1338ac08b37171c5738ae904ce2b040ec89b10b362b322e4c1650631171e56685c715822ba42b482e703b226c4553931f15aa16ac2f188030e16355490345c783b226c45668ae90b3735c451343e586fe411a198d0c5151d09662e090948193024c06441d984be0762121c1eb046d089e48d88c683b3089c12c81d915ca090c8498ad48487090c51381c904d22b9c8208777100a1dd43e385ab115a505456f86b50b7603ac89c83f925de11bc191914515c10766513824303b22b5494d833109262b32198c26915ce16ac1218a27039222b494d8aa315be11f42dd92d515c1076616181d915990b0e513811f04850766121826915ce1b2451381c9012a0bd43bc87cd05862b840af847d112a4d5457181d9154d0b0e121826915ce1b2451381c905ea1de43d787cd01260254251865b20b2041c1918337062e2b7c2e08b0b07ca135c1bf888111f24bd45714227848609a457386c9144e0724574822705ea1de43e69093253e2b92113c2c315aa0cc45728a2704862ba41348ae70d9207242d582f515461dd42dd85c10f8e2b7c1138be5202513ee051929a86632ba4513824304d22b9c36481c905ea1de43e6929e8587289c1218ae904d22b9c5668569092e1d1a12cc20b0aca090c1348ae70d92289c0e482f50eea1de43bb88190f9a201412c8ae90b062b347eb8ae521262b542d585e284b3090c1348ae70d92289c6bc8ae117de2acc38d846f092a44e4572424788b206ea121c26504be2b02113c22718b6097c56f422784be2b820cdd1dd00be1bda0b3c49f227105960b29093002e13d40b385b70a1606bc0cd8317275a13ec41790e10486199c198815524261eea0cdc4f502ce142c0d781650a0e16dc1139093002e489c16583d90026096433784ad0336090c38a892f0b462eaa0cdc2470cce43540cd425982ca13d416580130b6e) (ReplayFast.packedGroup 6 0x4c42f8093016d250e05493be8e6f1cdc73547c1804602a43e049398a8214f47a244359d8210d46cb493186923bf248dcd69045e3a0a48bc1d70375245634c8eea9207190c42748ef9baa3b02475c8ef1bb236c421b8f0a807b00f46288c71006233ba46fc3d50d4e0f5a45dc211262522d631f8676915b038c2be489f9f0e1d9c1224899879222562cb802f0b71222e0af802090ff0d9c56c473586b600dc29d873505321e143fa83110b564872437c2ff10dd21ee2fc8fce90e346848f291d68d231a443368a3e87730ee4763444786ba111a437c0310a62315a142c66f06d60a1418c479f8aaa1e7a42cc5550b0914a629485b88c0b1814311484b804640dc14448438b060e7a416c4ab01260d844168ee8872f053c6cb832b872e0caa416c23f03b23d6428a48278a060dda401c20d0b6e37423f4c14f1ee2365a2f5c5eb26b91f3e1e487ee843b367410e8ea28f7b26845488a5d240a2a123d5d2dd19351e7e1b392ac834f30cc0bf892c83432964540899d18f629da020c043183500fe020803f2529063e28e858481ff06840d381a9010203fc0c781708f131b5493085848b9b17345a08d85045e363a3b7d15910d11b8e8ec86e28ebb40549ae83f285af1afc16b92508e8f0d8418c44ed89da141a384c6a10a0d1c16136820b062516160c28584883b425c384922706d61c148b680c706de014410782bd022204249e5820b055a07a4976802d10863b2a20cc4191e5a107479f470980a227ac6ca8f5105ce1b6437b820b24761f0237bc18504d91a4634886d48dcf365436c87c08ba3073c2e8410581ba041480790a28c9733646d383b71b9518ee0c291a88c0f40541e0802e82c70b4c91e89770a4a0a24955801502c622ec36c403d807a00dc0218c4a8bdf3174637459d86ce46a22c0c261202915fe5f782030c0d156639d83470aba2cc2286ca7d0e1229ea277c15f0edd13360408b3c8993005c7f8448b802e16dc4ac8dfb10f511c67898f7a848b05f410b8244860f057c0e38081060d11ae43f85b10a3e1bdc46d44518902057c0e4863b20e21dd438587c708a205da207c41517de1e821dfc5b5044d0e5e0a0814714610d2e4a48ff08687073404e432da20a182498642c398a60d4c6a2429f87f206e42354185830a160414f857f04d2005c1618a4b0e620bd42868507036206cc27787e90bde0b2c1df888b002200541fb8525082e0d0a17ac7ab09163dd2161c2c30fd2160418e820f053e17c43c742c38fd2083c1308581053e17c418c922707b24b2c12b4185874a061214fc29f0fd10a8e01a832c853f15fc2c082f5050b0594258422d807e407a0cbc4c912aa4afc3de845709990436938804527da4b240868fa682ab19bc6268e1b0d2d04c621292510046183497640d58c160a7c3188131053e182c3dd822d0262035414f860b03d241640cb86e705c60e5c305829f01aa04c41169059032e0a1c35186e706fa007417186a51fb605541998373265220bc1ee8d1b04d9065e09880d5032d08b609880d50c160a7c95586a50d461a640f482850c62024c0cb926f050e1e847ed9323002a008c00e85dd11760f643a383330dca21f431f8ced06f5065e14f860b0c62190c3dd8676826303540cb860b0d4a0a7c34c86a307363b9c0f4885110b204c4375822d06960a1416593cb002a09ec3109311090a0a8c161434b8d4a1a641cd829f032e053c77380d50c1607a4428885902621bac116840f01460a8c17191d5041621ba151c64304da4f2c2388621167e19dc2b28f92826304c4413907b0ab2105a116c60b0d321a8c352829f01aa0e6c0cb8ee7045a0d2c0f48ee710ca190c955859d04ae0a8c9138109036205ac4388b4523ee2f8468a8f1e8b3b190c107867686970e6c34c81971dce08b430581e910b2219442886a301aa0a7c0aa82571f020d2c9de82e31ac90d2e305829f051200548b9422d8c160b4c3c480230459065e35180d50c160a7c955926f0dce0a1c169801522e6065c151815504ad0a8e45d8256832f0e6c35286990d46182c14f8287002a0b2c3739173003a03543d0926f26463d5416992ab032e4f2c13d88bb0695065e35286990d460e6c06a829f0f42182c93793230dce0a1c00a82cb0546103c8b9801d1eaa0b4c0aa8e350696065c4f78a6d017a05bc5a042b98e623b02129cf131096084a06ac6a504a6413c15c84b10c16094c352904f057207a43e7869909521934199885910ca05ac134829f019a3fb444f8fbb0262035420b42b984a61f3c305829f2556024c2ce8ccb11760ae4109860b272d1676305829f272e094c04986a50f9e182c14f81e90b3a0a249bb80150046007431886a50d461a6477388770eba24e41ec85dc8b3b094c169809328521f3c351839b019a09f61038baa81ab035482342538d460a140aa87cf053e1a9434c860b07ba09f47c0801526220a7c7c080150f12004c30592ab03d2081c7bd8bef04da35948d689170c964464129839d12e109f614f86a304fa182c144802302aa1a640f48bab045616743cf427d8d4609f23e7c29f0dce182c143801522e61f3c35182d317551f3e305829f24de4aac35188bb02a90e6e305829f0c610a160aa829f0d4a182c0f4839b05120a149bb8015004618c42ee875d07b11e3e7058ed3046a34aa1cdc29f1e2609f61698bab02ab0a7c34c860b0f1e))) (q (q (ReplayFast.packedGroup 6 0x15548fa85f10b26175c29785c72772213411f8617104a1a9c5de884505c60b540ec891688d311a49368b8b1eb511a64a988591cf6118600888fa84e719e425c90d082d3154c2c240298c8200a489c9050805300a4139913904221914320864d08c23efc84085dd2852005402a846718461e840b44461805209cc89c86411d822ac422fca9304a71a9c608402984e61af410886490c82193422483a504be094c014820f1ffe11a44524253842209cc829906b0c821af41b1846704a63f2c71e83c10f8a4eaa014c3750c9e00a2139c6bd25aa44e410886450c82193435c845f0a1e0dd415e820f04e5117e22f804d021204449ac445fa2da1af496a913904221914320864d041e0dd4139c273025a32740b44337974230149458c0084a71a7c3d484f30b5a024c82c837b079a117c19b846120a61afc001825f0e76261412947a989e616b489c87a9029e16b40b4c20f1b2605a23d4c4f30006429c7de820f231d05a64b98ec081cf05a483580e711651d763e384ee8e37320466d444382ba1c6c2218d37224e2e349264693818a07f2241c2f704d903ce1d280d10dc102ce35383f5036e40940dc81b3223203bc1a4826d05ce3a2405983a511be25fc82540b381a202cc2f240ef802e40541fa83f30eba241407786bd062e0f2c00b80f3005a2f0c6b387d70cea0dac339444d84ba028a21dd2071bce2aea13ac1870b9a10ec13a434384ce09744a8917b12de028a0d1c1c1103a036c06f86930c6e120c22687750ef20d0c94280810f8e068c2888d608f2f0e2c919444f90c21b520d1c7cb0e02113c0d581a302051d8e2c1900c8833106471c42afa6260aba38ec97d0ec5061e0c3891b046208d468b44719e26084a211cf1306f90d7e23881850be60b942128a51199609a406885b71ef63c4c20e83cd06bd08b6211822c89df11dc277430789020c1a381c169192d1ad631f88bc85fb077417e425584920952206c6450819183600987c0815b02b4306459d8aaa1672151c04305451a4e0e480608a1b06bc41c42f59a0e14ba074c2f501d111ce25288ec88d316d423443ad83c60eb2201c5251de10c9e6898910864b21244854309908a076216bc82305760b5a182d17720aa02920fec0bd1375035e05e9031201e44da05ad30b1f060c9a04ec4e7158e2da427e4089816a29a42398a5901122a0453c809d061229fa04eca79013a022406b84d709c229f411c85a7016e46748278089150202d4534847314b2410c3bb880519c61b244ce80d1017a323c63e85e3047a16ec03c835506b615942b481eb042634d454181fd10f5035e2398a5901122a04821877901ae2674164c0bd20bd035e06b817f081629f206bc47314b2022454090430ef21c5c6718a791f5228cc06b81a188de44e206bc00308e629640448a8120861dd440c80b514d2035c82792ef15061ea4522864d1291035e0018a7b08e629640448a8120861de43cb87750f8e29e405a9139081612b453e850d10e6291433d8ee6816b0224540847314b202d482187790e2e1e5c06b81d302ce102c2858a7b14fa29e426b871d1fba28cc1728a4c81af11cc52c80891502410c3bc8ce3013a1b244ce80d114f202f438b859120be356c0d4843d032902d61648324813b11cc52c809d0c5e29e405a8a7f15623faa05ac0b50d4a413a05ac09d0c5e02d42018a8301122a042398a590d921864821877510320c142218a450c5a267442f859119ba068406b809507ee446c32ec2e51f6d100e2398a5901122a04364846f112244e453b8ddb13390c16239861901122a0404e862f1506296482187751032110c52280b502ce37c205ac47314b2022454090430eee20143ba8819013a18bc54186190d9229a417a85690cba1ad45a8409d88e629640448a811466100c82187790e2e338c30c888914f2442c53e86a501aa0ba48238693259602d436685a3060a24541998a830c66027444882f4880711cc52c8a7f0f7e1de43e68325059229a420187f6864b11cc52c832514fd17960a7897688e702245408265133a0974511908b05c62932192cab125350b26164936914fe29e4273826516162962164c2c9149a1a240448a81133a0c942398a1704721aa41718a7d09ae29640bf85e4864b18bc643814f14f21a9438142c9864a0b22381c99d01a202f466f84e7199229fa239c2c9149a29fc1718a59253611bc76c42c994fe29e427382c901122a0481c899d15ba29e453f888905ce355c52c893d1fd50c9650b8325047229f49b48e47133a12940be8089150229e4270847314660b9c52c85e58d9224b2239ca791ca62cec52243258d4a3322080c89f0df102261338a59020229fc3658269133a1efc3bc87cd226a0404558846f020229fc2f28325030a222432088810112214435f4325820229fc52c8a6908064a6a080c10104d226741308cdc820306140808a1723163b82080c1850aea29ec534870314ee04043218a4514f211cc8a48261144504060c28677030a15d453d8a690e0629dc1928269133a25c41308a2715862e9c3d88a3f24ae0402381ca27105d040638180bd020128fe250882f1989289e4448b6c942f12946f249eb88363b0a4d8c2150d2525c67df897092ef321c6cb4971816e45b44c8495b846a349a4aac49f1bc9217e05e8de7133a2774501847513f502de801916d0d4e1cca012c0250046) (ReplayFast.packedGroup 6 0x3584720929d1af2017c2884101827a283c17087d502022e0a0e5c13d141e073c4ba86af0b76140497a84d718661a1c35f81bd0c7e18f4320823b07223c0a0b3c1cf03963ebc47a413d83a6156c0cd8167027a44e461b8b3f114d04f65488167185a057c0df80470ab6066c23782ed107a1dd43bc870b10321f340b9813d05a230dc9b48c3b0d8a094a168c4e91fdd094e07c8e41019e35e429988cc82cf156c0cd81670fca30da0b3c167008d074e1328bba808f2a445f3804708de124c89c8c36808f09945dd8047253630da023c57f000609945dd8a910392156c0cd81d9209e102c26b8c3302fe011c60f85c501ca0e0485990f5170605740af868916ae41746164047881644e482781d30006404c7d28747008e094c822854f102e343c292845b07da0b44256900b20aa33c2023c0eb03a619549ac8047168d15fe1328bbb0ab6066c59587e5186e068454881c90ab6066c17687750ef21c2c38b80c52519158e0a789511b2d156e1328bbb0ac6424c61b929b186e2a4459f84930ab62f9a2b1cbbb152225d46199093186e13743df8fdf0ef22cfc96084930e2e2f9c55a8d571655156e132856309e6156a2b1c1d9177615fc1bf8797183e03942e284d70ac630dc90c87be8aff13cc1328bbb03b21e5c60f80e50ac6411c61b8b830f7e227c3b8455b8ab6158e24f93ca8ab709942b1855b186d158e548801f012611bc9e592c10c82158c6cb8c730c3d158e0b78c988ab74a6c5dd44cd865e12f61c5901688d3160c41d446182be0c1c2408c1f18da2eb208fcc37023e2f9a228c6271089113619780b283c3076c0f08dfe887701ac7aa43e786c621621dec6951dd50cde03e9095282e298c26689e686531a14341869a85b7053c45c8d9683370ca45e9819b18021c54132808917420cdc94d858308de310c49e419b85b6300c1948bd3033612941de8f9b17410ef61948bd326d227e43648de90df9066e16d8c0306522f4c60286c1011206fc1de8ba120861dd43bc87c707ce03e40ec913902ce413c41a840b08de2ff45fd84d717fe4b3c0af8d6102fe04f48c2819a87cf0b6c1de8ba10112300c60286c106522f4c4fc8de70b2231ec0d1865b17f10ef617385e485b709a44fc8de70382099c5d082ed0ef21c0493382da8653022421d8ba1065227e404083e718061b2463e432987ce300c0ec85c3011210ec5d086c9077a20a42b28569180a15d45fe848102be11449aa8b4f06522c5a21dc43b04ca27e221dc08904ba028c06e83e718062c8c37c8f871f46085c1718b72877b0f9c6018c010d8e02240e587e30dfe0ef421d89f916460374226443b84ca0ef61a483bd17410f9e1338ba104d227e404481c7010209840518b1d0ef90efe1088c92877b3004700929a87130834703435f8942141a1a2c88d270d032630a80c88613097c965820f04d21fbc5d540afa6ba02ba16fc0df0b821742067c1c9019e018216dc2610145089e401835e83d3410c3bb88050ee61d0c3bc87a50e0202f463d86c90b560f9c9598b39203a38842f185bd01b2214c60b83890779060e6d490fe82570e9470740c988aa3d4c8b040299c6a18aa012c2251276460a00fc0c9003e024c2da802508fe038c46d8227097e1a5460788970ab60ddc18b88fa804b099406485b50d4e413c00f8093016200a482c847f07820f3c83580251d960c5c2068f2880531a9c82784ab0192007c049802908fe38f2014c69d0d461a9c82784ab019216d400f8093016209a435e8003127e053c4168377079e41ac829846d05be032400f80931eb200a42d640c98d4609a429486a70b1e007c04980c906f616e47b0837d0b2e097c36d85dd1f7e414c00a8213204a105c44340c984d214a4353904f0b1e007c0648eb311a204ac2cb930713d504ae134801f0a5203248ce8226819309a42c786a7209e3d849ae80c9124a47bc4f540c98d4e413c255845711c100a613486db202a414c3e2401f8d4e413c014809301621a8c0f480c920a638dc095836b06c63b6400f8eca825707a405880930192414c71b82e30d3a49843518029029e1a9c2d382bf05b6165c9a540c983d21a9c13487cf208e1a8c36d82e30052053c34e820f012602c42d381110212504416d93ab082604ac2d6820b0bd6149c38180c903050b6e2b2826906121fa46cb84bd12a107a656e80298b061a8c1348a8705b61a9c827800305ca0d1410781e9182a3ffc1df87ef1c7a12ac01443bf8d4e413c15f836b00510afe1a486e107aa0afa0f4c0030d4e0d240f490a10f5a1d4400a85b50b2e177437082be868b0b9416d80030222083c08482bd1e8d0b6e35180030afe1a74543864705b625640f181e91ffe0ab216dc6a7209e09a43f784ab260e1d7c20d8f32805300a476542d58036486c03742738d3a225c16a834500220b2c34e889705aa0d1441291771b72005c353827308c217c41df842d18c21fc416d80d108761c1216ac5c705a9118634e88971d6641541a2917708c10efe1a286d507d617ac90783d485ab005c34e889704e60b5418c82cb07820efc63081bd0022005431a84a922c21d6437b82e31cb20a0a16ac0170d3a225c13982d501c617e4320863d0022007418287ef11510b5600b869d112e09cc33a867311c24ab425483f108aa1d647f381bb1cb24eea139c33f190611a4139898b0ac621fc336879f21a2)) (q (ReplayFast.packedGroup 6 0x614105821119260d242b28d9702de009c218820f02a107e61088c9301ce3b0489c825f030a15941ee83d3041e0af49658d970a5605bc218802680c3018416781f90a4a0b7c1a483a5041e011c758863083f30b7c16786a501ce018498286a3002e08440ec8047030a15943a886091d82324c3af829f081a31cc0fc42df80c2039c98280471b190b3e02383e70d4a039c0309305041e1a8c00b81d900fa15ec76082d10a4a4efc42e8baa80fb0614023891880c31a9410786a30422018402380e70a0e3b046498da501ce3b04023818f0692141c0ec820b07ce400c6cb816f01121d7c03e866722da0a341dc815080fb41cc23381b5073a37d2030c0e70a0e01f435180170422011c76082cf18d60f9c80182d1126e0182168c04701ce1d4430484650ebd0b3e0238ab082a3393476a8c0d1c19018602385850aaa039c30c85651d820544649822114ea295c0308a42853f061402380e7059e0dd40c7935f1c320a7a167c555065e16120ecc20f0d46067e7638e071b2208d40548d26808f0614023415181ce3572023c0470422039c317814f1ab9011e2bc85830cd2159416784f902a2099412f8047088a07644418a5d05da139c0cf41d99616139c7c981d8808f299458584e7008d07a624280fc82a318bc167833f0af2083c2c186690aca071400b81e9109e0bb40a785bb033e054417784d71012266c62287af05be0b44920835314610cfe167858301ce29cc317814f01fa25442428dc485db21dc42742cf8c5e0b3c1078a3b05a303540a7826a859f039c155c6a50a0d0a163b68620847705049d4419f944a067a110c3531d5d07e67608d97195a05bc3de40618c7201820f4c629012a213a093c8b1013d018632f91c500c1039e10780e7030a16740fc812706920a141d281e881cf039c351820f1b2105560558fc881cf039c351812703f20a140aa92cb07ae19bc3c980a91f9243541468371030a16741d287aa82ab1a8c093828504760f5c054866f02aa36645f541558d46049c0fc828504760f5c07381551b2a02a47e484f509e6005c2bd8815030a1674337862d193e08848c78935051508ee0aa812709e6484a0aac155050a06142ce86a3024e233c1ee421d843a365a0e9c5c103a5080606f85c11ede415a01fc03f1aed0556304866f030a039c00b812702aa3c746ca934320ee1d4448c41558c121a8c0c280e7002e049c1008c852686115c00a867d07ae0f740aa859f0ea108063518185024e19bc27983dd06d62462073c12721260804134859d0cde18c47a790d5095614b43048bc31e0206c4073420184020dac093820f1d3508ce1d28c9a840319bc31d85510a46063c34b904f0961049e09381f98c7615442a98332824f0dac09381f904021a84537420186d6049c3518c6a83f3007c093836b1822007c1b381f9041e1c346c841f9803e03e4093837106ce0dac1a4866f18d6324c4b68ea11d5e3b1c6918f8b098a14ec02f90d5234e0a3421489790556381a093c20f024d07a61ef81e8824f049c1ef836706d60d240f4c20b1d423abc70382011c95074e36085e6824f19bc351837106ce0dac1a48ec719263a8475780370a760c44093877f0f0e3ae4397858907363a2c107820b1c0e0a6472582fd03f2474a093c6cd1cbe08c470382331996349a061c7f90186049c21641cb84d2005c2b986e4834710fc5ba415781fa047c0ab8b810346244c5948bb920861de438b817d141a07340ca813f151d069e43b83328347047c5dc80fd02ae2e04506817d0d92005c31781a30336244c4968c7b09ae30740d386a90b4e06f488885d50145069e34e84c883470a340f4415785ca2a3c07e811f17721b2459487c30ef21c5c09f8a0d039a16444898ffc823f0b9c07fc11f05d629740d180ff02ae053c6cb813f164a11f41a14157829e0bac0ab8a5c81ff053c08f82eb14ba03fc0abc491165103fe0d1811f0e3e0b8c0a780fd0c820bac52e81a7129e49f439d846f09460cfc1378d110fc21f743f1870b0ece1bfc07f817d059e19ec35986bf0baa028c06e815681ff2bdc5b5813f010203fc61041a785d629740d380fd05d629740e582eb092229720e5c6c702fa2bcc0ae80bd2116423c85b80a3161e037c67f8b1e834f124457b41a385ce0b6a09ec643108619cc33a8e590951047e98f87148203258c33a8885037a3f2a07ec10117762a4407e8563023e04f4507862f0b8e30b40af8f9d17ce0204240883c82032a442b1811f01fa04f4507825d01460374080808124e62f9a08fc563027a283c05e8c3703462eec41f8c330d9632343bc871701fa25d43178a9105ca047c5c1858326164684456819a834709740d38a91034603f461b813d141e02f40e080a303a6037480c84690df21bfc5f38f870fc6124c2d081cb02ba15344158b5683a72a44616815f027a283c05e81c10146445c0be82e31705069e0d1813d141e02f40688cd905ce053a0d1ca9105ce4c6207ec563051a30ec54882d101fa0b9c5dd40fd8d8a069c28386c5027a283c6468779017a070423780fd17ce127c616815f0346074c0d683df02fe08ea168ca910ac630ec61b82e725162eea0d3c13d141e135c27881a684a712a4760423b827a283c0e680610eea20643e3870b0d8a0bac230913302be35847208d7902e614cc20287b52361074e030877510321f1c38586c52266) (q (ReplayFast.packedGroup 6 0xc3c1b989f70b6e166c5ee42fb807a083401e915b04d20bec182831b0bda16dc35084c71a4e36846f3431b85f61a8401e915b1d420b448a38b11007a456c651430585f609a46f042fb807a06148ad8ea105a202942ec82fb2336010e7038ec51d5e3b0c75c8043074e230a17dc03d05a2456c75081850bb20824549874a85a300f405282d1030a456c99742d18be202940ac834905a100f601e80a5030a0d241688ca085af36f46548351197d00f62db80b70be216dc01e4223851a451c6c5812505ad00f613480d11ef63a8401e8ec51a4e02942ec8e0719263abc45f80c11185077e7508da11621030e272819a814b030c2db874703be172c11180a513120dc2111c1df0b96030c134801700d60da40c2895708d6492c11184ac83bf030c2db874703be0294035836912a5077e06188f724963f12061c269002e17c46f280c308d63b2a061c0c304d2005c19a85ed10a9030e2db838120aa17c406190df0636084a061c38120aa0d042f685f11ef6029418281df0876147c2ae82fb1f5a4dc465b80c30e622e7c0cd43818be2310c6c685070ce23b021a0d1fb0682464c052437184c2460a02cc4b100b23b021b7c2511dd90c4e0b285c91bca0dac9ae858f0b7246741b690031f7e1654239831311a6084a1aace7b10b2084a1a9c2f10a0d0cde80682c385860c4c058916917910b0e18982d1058645a435182ad0612005c19b83cb0b6a236c4e48d271dae0d0c2b48f3b032637221a1c0bd138d0cde189831885a316dc18c42c385860c4c8b48bc922ce0b8c05b91690e390b0e18980b70b6e0d0c00b85b50dee0b0c12682ef1f110b0e1a180170d460b0c05b85b5062616dc156816506120b4423791690b4e0bbc7c485bb16a60cdc95843438d460c4c8b482ad06850b0e18991690d460ab416183438162084482982650a4d0b0e2f8831322d21a8c1568309002e0d0c44289630d6a3e240de84b90b2e437c34984211576354c1618a3086870c4c198cc4102d22382189c6a3055a0c242d3801f061e0c4c1b1836b06de03bc6f28d5d147a265c51a870714750c4e187801f002e1a8c189836d016e0d842da80ef0662386478482128663007c18986a3016e059400b85b511b612aa189c6a3055a041a187c5b7016d0b4603c86a3055a0b448ab810686130c043518d9286030a340a741ad9d8a3abc1a88ec0834705f40d6417182e2329c62f8437194906860d193f082e3212449441439e1a109c78b406599c20c045c88ea100ca2f440a182c7168d050e0448bd916aa4a6a032cb91011207241348bdb20821ddc40287711f0e1de43d787750e161b242e08aa30bce097c5648c391bee151c0328bd925364a2c244830e80cb0684032854701122e4407c814317ba4dec1c292cc828702245c881c901f219449778ba917aa066c0af817102862f5a180c301041e2642180c08b058f08344c84299829e365c127c23b066108667d8934683b315e433685d682cf122407e414d8af219e2091d1d50c86009c33a411f84d2295c53981c3159622aa04dc6d7124e08d441040558102059a01dc265023d00c6750900d00133a8400380090076053c8ff8f270db6082c408836d19260d8402a828d053a026c70386db026a02dc0188d2681373c5c7178f431d32356c792805f006a305c04d872706024704798403b800e053c15e82a5175609247da82e5044900260038ea11d820824004803b0ebe0594801403b88de01548069003230e0d8c0a782a502ca00ea090d0651b2100ee358814d0e761f64090812303b2093c12e89168013204423787630cf1001e75083091c9647fc408822106860d4c18982131d920a741468a8900aa381c00385fb1d2e08c411a8e5b1a42043c36c400788de398c2b8854903ba2034409880f05321cbc24e82c70ad6002401d80070fd608fc10c85870b5239f43c98d58862747fc408846f04420c4c0834353868620442378221242a19e4731860706a612ec20c8aa11d7e3b0c90b8eb886a74854761829d1d160a347648549085e17ec7a484c286870884762433f8a6238b2189c29d0e710c26750831300aa08847c0830886273a84152822106133b041d5900c844345ac0a7828d054a0aa414e841d1d82455c764901119260c242038e071c9615040f6872b0ffa1c9c28b85411d16088475791550f1611dc3cc43099c96324c74582211d5e381c20391890a821c9c3c58517252d0bd624c8d8a85df154c2a888e085bf39ec31a90268323031404440fb9df2479a04cc3591d8100c6018854103da1ca424e87270a2e0f2c2378d9722d640341a483611d5e3b148b291db0c6e195c01881ed0e5a1ca424e85fd0e4e145c0ed85a71d5e3b0c02f8ad723ba45948cb91b1032203ec896815f01322022168d15b19250b3e2598382853f0d5461541f9855a0b848b741d98426097c8c141519d82365c20f8d3c820f19e47318d8b139100b69d8802d0096084a03ec1a5023d01861b3870c808f168c189402781ce009c1328ec1002e01f47cd8185008e09742bd810700c20bd419782d0820f3b047cd875e80c31494013807d05ce1eea013c047030a246435180e700c244e40238ec1004e2ac43528c6b22da0c241d840278d4a039c0309139008e3b043af81070d4607640fc8317081a18c4154804701ce018489c8ec10ebe0764351810703f20c5c2068631051a) (ReplayFast.packedGroup 6 0x11d42b182771b2e2fb40ae8b4d053a1cea03ac2e70ac501c6965852680cb4a6c5cd401f804e084a004c45b11a9001e325843f1de9000e18580308003007c185803100020024001820f1d8a324c1038e4b1a4e007c1028ec91e260a6c74585fb000e3b1c12f8d970232019475c92cb070901960ee886e803f001c76380091926000400182071c9601741078d2701f23a84045902e800f00048ff80010d46007c8978009192600041038e4b00ba083c76280f91d42328c91540038002000c0038ec70a620eea003c00300020d4475085350775000e0848001077600040048c9301f21594132825f040e392c02e800700e23a8404592b71752469c0018ec106fa123c08f40038ca20194001407180ea01c41e680010aca002464980f9225e48b415e8eaf1b2e00cc5bc87830ca21124827883680eb000478982071c9600246498ec1057a365c22382a71d9101c6000804f0bb9001e2b2825f0002013c1348f5d1cbe001c06380ab073216e42ee8001040e392c0048c9301f23a84045896d256d001e0048c93000215941038e4b01f2001c750808b256e0e9406940658b563b1c00f84d4800f000402785dd06a23b1c2c5800107be081c725854903ba078c1d283c31d7235d417f8a9b0bea114a000c0091926381c03280010692097c0388ec5042611fc04588ff06ba409c2b080751cf63b04075800702220144975893280e3001c0048c931c0e0194000807106b23b0418592dd0692009c764803504d20424088837103da1cac3fe80a9074a024c047896d0e4639bc75f40a986160c5432a8ca2812709a41d28c6b011f14a405740719c0e019400083491d42489c00340658a7a150476386a31d91000600382bd0002451c06a826a800300246498e07000e0194725820b1d8a0af40888109006a03e40f68ad70e5a3abc2fe80011aba01c47508361244d01c66cb830b1192214c764876b085101967038009192603e40f98a9904260a34021c027061d00de0b1826a804b0d5c7504007800e349a004c10f1a4e0834003c0430669000e00480070006083c106820701f23b1c6498ec51b2e392c16f80330a620e0476088cd245a3aba004c003041a002478982de80130a9400140078756000e001810f1a4e0cd40588025000e09a4001810f0226084400486a30d4e433c339873d07d2038a003c037000e09a40018093001203f40328071091a12245f940718006023c04982cb04d2043c693821104ca3c649978071174a02c418d40718006024c08781130216097c254845d0d46238c5d540658126084420040258006024c08790df004a010e0588bc8804b000c087809304ca097c01240378006044c278850a804b2eac9658064800f09a4001810f1a4e001c54f80251a1a0642012c269000608440048007153e15d454b80fd021e349c089810b16fe2a741ff8e25045e08d473a80b11e5d001e134826514ca000c0498a7303d24a6a001c00308de44e41348025008600dc2378269041644e46ae800700e20d64649407182ce2fca021c025000611bc0048679008620446ae404388de44e4134803794e607a454f40258012000c237825f0b060dec1098fad26763b9c8c14003804a364400182131d8200945e4801f04d2099400483510222042444c86a70a163c6446c932f03ca4c4a001c0251b223b04004866d004a1a9c470904f00062f24134802704ca19648a392b0804b097c00480f9006e04246cf80a906063d74021802705e2084c7138cbb1e6a22fc78780251fe9010e760825f006e04246cf811103ce00243488213008601c4471404384be157c004403781622642004c04304be03e41638c93006e0d240048ea105be067c19a8d910452381c6cc8d27259614747d28111021225b4533850d11c6392c743816b1ce1002601b834900860b1c6498ec704be03e4185839b066a067c6c882291c0e349c112851d0222042402882d3001214343748847111e392a1cdc0370692010c1638c931d8e03e4103820f1c963b1429888c100660b668ff8d96806f010c1638037225e097c19a819f1b2208a469382251e421474088810900a2084c16c8846858f043c16340379d42010c12f8c93006e0b7c19a819f1b22349c6cc92cb1e423e944b68ec50116084c73d88c31d5d0b7e103820f0736392a021c269003e02c41d58bc906a2043c750896911321a9c04582131d723b0c02186a305be0e9c36f904a8757083c103820d003e392c897839b9d8a324c07c8ea1011600dc5d1438598163b1a114c19f04523642086c10f02190e0e0e685b286a3007c8b440cb812e032a1a6c02f0be5095e12b915b06990a16169813084f71884142847904f5095e4c6825706a2118a082c37f020909861fe8427087e370a113c1851d8a09841134371851a0c3e0a79146844f0dc4113830e86e31594017918b06e21e8c3c943718706256c1b842d785ae4f6a1c1c2271c0d0e061ae816f0ad90dc60178ec6867f14dc19f4341963237aa19acd251d8d0c6e3c68f36861f00bc6c843058e6a478a17dd0d5075900f61b5873705961b54009803c85a302fc86040a581ca493c3a78720807b063c115402f8b6e029401e802f272500f6634803d05f609a400b85b10e121a542f6892f04320bec2f885b7014a3f1a01ec2fb0be202942db8fc7007a0b4413485b722fd0b4617d85f10cf2398c16880a504d2))))) (q (q (q (ReplayFast.packedGroup 6 0x24410680c3051a0bd48a340c3816e030c7d98d27005e02dc353869d05460da40618ceb0b1e08242de82e705ca09b40eb854d0ff6104422c892481871a9c05b8091011a1a74288802f0b1e03c47de82a3016e456c06880c281e300bc15180b706d202cc1a4915b041a451c0ef802f0b1e02dc151834922b608342d68417182a008c8dd84d90256324205bc2a3005e090406880b706d61fbc35382be816f1a8c1da802f233a0a8c05b80f1076e09b401d8197036d0c9e2de8d26836f00bc13686a709060b9c1938ee2832f00bc01d839f036e06cc74382e711f61a9c0a78015032e21121dbc2a3048203c425180b7005e46742c7825d076e46342a08f8f1d110ede12e802f0aa20a8c1da80d1016e075c19386a701872a4c06140f1805e090415180b7076a0edc2c783bd0b722254078826d05c60b9c7c08011002a0a241038e89080637f400440f184ba00bc8c6858f0546150407880f500123a221dec3bd0887034469343bd842600bc12082a3016e0ed41db858f077a09b417385bd076a088a1dec2130d7207ec41343b7805e335a1dac02f26b90ea61a48ea11b2e381c4648ec88483034412041939a4e1a9c2648e1703263152196c02f0ab9090669383191d4209041da86a71d85090601782a3011e0a8c18c846f011609044c142b5818a02f413442a381a200bc151918d17910a8e05b86a3041a083c33c837d12c2349c7318bdd018208ba13cc0271d1906a640381a921f906061d38acf17e206045b741a183423a820a1c143069e330a00bc5d3002d05de1de849082e70da488c40198ca236dc6d68c671bba377c02f85470a6a15bc3c087f5074a0ea41db85170b3e337c2a2801881c3190469d847d094606d435484d30659032e2fc8452810733848cc87da80831d8415a870b02ba0724362881f0c7205cc0bb92a724fe1984221811900ba00cc2a485330bf6020c37787550b7e1fac13c867f0d6d00fe02082a3007d005e00b80e08003000406541a7802e069a310c00111450d0e0008342805b005c016461d800235f2303c017186117e6000890685db005c176407d800201f20aac00102a917ce000911c830700040c141578002055a226c00108990d1600b83448be3000496345ed80023bca16dc00105b503fe00080fe8203005c08043bd802e0ef2194c017065102ce00080b2889f005c22745eb802e34a22f3c0011b35177e00b8c9e81e700040794029800200a2241c001090509ce000827281df000407741bd802e06f22ecc0171205175e00089428ba3005c34841fd800207f22e5c001264d171600b87f08b7b000434945b78002487a2d8c0010dcd168e00086f68697005c1a54197802e065a245c0010915054e00081528b430004436459d8002244a2cac0170f65162e0008a948b0f000458044bf802e12fa2bfc0011c3915de00b8ff08aeb00046f34573802e33a22b8c01711e115b600b871a843f000410f456b802e1d422b0c0170fd9157e00b907c8abb00046fd455b800241e203dc00100f5155600090fe8aa700049df4551800240222a7c0171b811536000861c8a8300046b2453b8002350a29bc0171c7914c600b8c608a5f0004736452d802e3e22294c017116d148e00b8e148a3b000438f44db8002136a288c01711f10e3e00b838e8a1b005c4b545018002252a275c0011c69062e000818a89ab005c70c44c9800223a2263c0011b29130e00089fe8983000463244bb8002483a259c01719b5126600b89408927005c4974491802e236a247c017118d123600088b8890b005c4494019802e0062240c0170d15062600b818888ff005c2bb447d802e220223cc01710f911d600b887688e700046a6446b802e2192234c0012591119e000927088cb000440a44638002352a230c0171099115e00086d881a3000406840f7800203da136c00104d9075e00081d688a700044d044478002269a21fc001135910de000886a885f0004433442d8002216a214c001137d109e00089b4883f00044db4419800226e2206c0011381102e00089c4880f00044cb44058002272a1ffc00113b10ff600b852e87db00044d543e9800226ba1f3c001140d0f7e000899e87af00044ef43cb800228721ddc00113dd0ee600089da875b00044f843ab800227b21d3c00113e50e6e0008a128733000450243858002273a1c0c00114210dc60008a0a86a300044f0431b80022752181c00114110b7e0008a14858f000450d427b800227a2134c0011405099600089bc84bf00044e3425380022742122c00113f508be00089f6845300044ca41f3800226ca0f4c0011375079e00089a483cb00044d441e3800227320c8c001143d05ae0008a0082cf00044cc411f8002278a089c00113cd044600089d2821f00044ee410b80022862084c001138503e600089a281d700044f240e3800227f200bc001002d034e14684fa818f1fa47ef8298816309ec129407580ea171a057c1c714ad02a61138064812711dc7f14075804e15d2032c56300ca01d484989f5017a13d453980fd0282024c4a2862f05ca171c0808b7117da11bc0be815f203501d603a8b9b14e606fc07e8bdb09d603146f9932c80eb29cc03281bf01fa4c7c17382e317b62c545b884c10e1e3e1c3b3826504ba27d456880dd0489019603a80fd17e629cc244806481272fdc03a8b9b0d8a03f453985df0282) (ReplayFast.packedGroup 6 0x2d22025c077016e00bc35186870b6a050c095815305ce09b4826819300963fd444b83470976023413f8d271cc63574231404b86e60dec2c0804b011a06243e2419380ee02dc0bbc6a30b6a050c255415389560072095c6a300ee02dc017812b003a00241b3838b016504ae1078077016e0d241d2828d02560d8c64d412b816e16d4108820b041e01dc2b586a302861a1c09582ad095608841ba412b825602dc30a84cf078229c20a1c583092101de09580b7005e030c0a1820f004e082c4b482ef09020e4c0a9866d0daa113c669817704da136c03781150196185426881b500ee1b72065c3a5066e032a0bbc0b70256050c017896902a616d4013825d05ce076413984bc82a702dc0a1802f05de14c44b44143828602dc35185b505ce1244253801c828700bc13680b70b6a05dc10c412b89e602da079c4b1003900260a986a3061e064c1a486a70d3a00243518153003a00bc07883a501e644f4189812b032e09cc45d814281e7002407883a503260d243518153018603cc0a1827306a9065e2da83492142124c0de84991b561e2499740f383260d24061800901e216d434e8153003a03cc8508789185e0ff2079c5a7005e054c0c9834901e20f3c6938343018616d435e8f0504261594242825d01e5064e34e8009032603c42da819705a63a542128498832f064c07883a50d46054c0cb86db057a412a0cbc1531791064e3518153061d05a617b81d6825700bc2d3812a82873a849978e0304160c54207814282a700240178f810026005410381690b2e47ac66383c51fb631fc0da81b90dda0b8c140826d02a615020b4d09b00923e0410780111e2607c400e802f032e05a48ce8ebb032505a678981f102d1065e0f88f13016e05a635383d482a7166412682dd0b2904ce650839680b300bc099400980b2083c0048059225e0164106808b00120e5a02cc14f00b24c6c004833702d21a8c184815280d74cbc035808a82a70074237802f095a1cec651815282d30c2402c8009003a11bc01786a7227a142c0d88d4102d2054e0a98b0e82d3053c16186a31945053610881a08257272409580f30ad2161a095cb0904be2c843628dda81e703cc20f825904c903ce2f188090e020e0c58181c12545019658780fd08522c7c6458b0480b31a8c00480c300b2083c789909b011601947648e8b0526365a02cc0f30012362c19b8ea100b21fcc032802f01860074237821306aa47d443f882504c200ec0a94059801202dc19b80c31d42362c03283a527e2380c18a84390d4e0162079c0091cf6081c6c5833700ca082c9974065803a11bc01785a700ca106458984411619016665e8f11074a0cdc7148ea1069e2d62004c009003a016424f82071ce20c2c0794107a62623440de4059816e0e9400480590692081c6c58e0716b23a84079c0310585016602c802f0d2a00742af836f0c090026351800880b30074017855f19ad00261a48059001201246c58107074a03c6068832680130074004820f06ce016435380cb074a225407940cb9b161eaa004c059003a0ddc10981f11f0200440098009005e1a9c34e88e10a464d749ef84af0995016600e836b06da11c200ec01d0d4601640658de5016e0e9407883490416041c11082c281e301640788859003a032c6f280b7066e030c1d286a30272041e6c58c9a8203108409c40f19bca1a8c44280b712c606f2065c20f00b3032c351867905464c1402c40cb81961a8c00e837d1e26041a065c6a301e20076017801d1bca02dc7c080150196182c9ee810104da02542da85ea820300746f28f81002a032c9ee860b025602da065cde5003a083c33c8f13041a0df402c401d8196040400e82870c1e0a0c01782e30b422382065c101003a0a1c292851f27ba032c4b1848e81973794080801d27ba0a0c3d0802f05c609b4169814f1b5e032a094c0c30b0a084a092c02f0b1d007600e812504a2428400e812503fe0a8c2da83fc824b040400e802f04da0b8c81540cb805e169c760815101fa41841bc80ca824704542d1401d824600541658129024613ac00e81010f42084c0928139072d049642c932322bd048e6f280b702463b640138695267606f2091d10d1bca049408087a1005e169c091826d1d8205443af906101964b0467f8378824704043d082f725da379412e85cb21323b2a080cde5016e0404091812b8b6a0ff41018c7f02524c42091cde5016e147c30a85310dd63b2a080c1011bca02dc091802f04da1574305801f012a0244425848a824700bc6f2855d17de3b647654101820204ac0ea8122825704ac0804123865a048a095c6a70a11048e0808bef0246475415c4123824616142ab8169058a06c401788572339040608080c3016e007c3058622820302dc080814d0a610406080920d04ba218a080c02f02024af402c4101818602dc01792ab12d2084c080855105d215742d086210d1214dc473410185ee097430982030576164c1fe40f1841a041a035c06b0aa9030e01780f104da0b9c01480b701861a742b086a70d46040410691471ccd03c606184eb08ce03c40868209005e02dc34e85610d4e1a8c0808daf1a4e398c0958b8b035a14ba095c0c3016e1a8c35381010a6e0862078c69d016e16d47fd897b2226093412e85370932075c46540c3842203c205bc2a3016e084406180f18d46248a061c6a3016e)) (q (ReplayFast.packedGroup 6 0x321c171818d037605b403984a11202106c00c4045808a333c317814f0d4a18a423584df012a011402a80a704da00248ad82e300924e5407080d104e903861ee84c709760d12053c62f029e18a423580090d7601148ad80e70cd608340538467265e0cac8838cd30b99011607080270c5e007433b84791f5a040c022910708ae2592081c6a50c5e007431488b5041a040c18f83651f8e0f647e1801d1755040e31786a5188600741ee87db0a0e053c643893d1b890386013933a814f225c936936d05d9021e51c81091666050405e86c703510196317814e80ab18bc0cb869900aa035404386bf0c823b9c032814f0fd20a6416d8d970f7e04fc0d187750ef21dcc54587610e2e1d0c87b93b5051e064c6b680bd151a26c411b40878d32015417882aa80ab065c314846b012a028c08184d700aa05ec1a88bad14ba03740c086f90f4e029c19180e1172a0c1c5da84a1010d038631484df01fa065c0bd835108d62eb404a80550206135c52e80a301ba060437c87a720620dfc05383230c5e002434c93ad01c2066c98384e3176d06060cb835103022c8c0cd93ad172905ee31782db0c52137c04a80a30cca03f202ac62909be03f42dd86bd02ae015494d846f1052159433b40558c52137c07e81570d8e040c26b8197012a028c317846b00120d445bb8bad056240c4920837f06463c0c0708f7114ba01545ca4103832e18a426f80fd020604160ab90390ab5040e0cb8629012a137c07e80a308d605ec1a88bad0382037408281031dbe1be40be817f0f4e2d7c5db903109e20f92082c629032e05ec1a8846b175a070404a80a30c5e002405c80bf0336297427a93ad02ca2e541ed8081020905ee314809509be03f4051846b0c5e070c82187790ee21c5c7c381cb0732427c10a848d03323fa406a817b1c6e0c6a0e5c62909be03f482182c90ef101960cb862f160a10a434c862900ca2ca40db87e52066066c26b84dd164e072c0d380bd0b15072e320926508f106de31484df03960d32032c62f032e06dc59384f1044e07340cd93ad248a01920e6cb0501fa410c3bc8701146e10a4710808119922c3a0dbc2270c5e05fc0cb8b05085203f4364892d0d32065c31784d71992019423a8352835b137481941a3827e291a0cbc2670075064e09f8a4e813b122404e410b8666042a0c4c02f1b7506060e082d0811f00bc047407780ee0232057c1cd015d05de189802a82c34c6c0154153805e46320a1ca17005504be015915b09d904ae4aa802a80f713e403d409d838a0272094c5030d7d042e470834a81ff0a543b740f3817a0f7a061c263027102de2bc85d8814f028c61c8bac811b3794015404b817a0e9a015c69d016e16d401584d5005e0234136849321ca03fc01780b7011a09b42ea80f30186012c22285a10b6a00ac26a80a70d4e169c085935f025244bc04589090a75042e01780b7011a09b404a85bb009616d401584d5014e1a9c2d38eb312c6083c23782ad0c2a23f407e941702ad03fe01780b7011a09b42da802b0926012c26a80a701e6030c04a85a123fe0a7413f86170ac2115406540f3811a012c05b802f04da025414683a5069203cc8ff8003193503ce05b86a701e60f3c39940f3869217d402580b70b6a00ac26a802f011a09b4053828d1b2e3a8417c8ec8814f1a5487285de811b0b9c025c0b70056012c017826d0012175429b404b816e00ac2da800900960ce41fe808d003a029c31484b0814f02dc01580090b6a0234025833908c20cec2a7801d08aa1a9c1f591ef07e20ff422e84d505c6185c17b92ed0376063400980a7195d012e01580b7005e002488c826d0d460b8c93e808d0b6a135400e846f11c216ec2358bc3050612bc0798eb3029e03fc2b2820f00960cdc0a640f3816e00ac079808d8b6a13543538009003a00bc1978cff0d4609b422684cd05c63cf447082f7011a39542b9812f048d03be2f0934c8167084c12e8e3080ef00bc1b080ee805701dc05b81770055023601783ef07e202ca03bc4a90055012e2d380a90302071493a402b8d3a00ac05b802f003a0b9c172826d01ea175402583f905aa3d52025c02f04da175407a83f708e60f0452f402b816e0024025802f05ce0b9403b84bf088a00ac0858bc7179e09ec5e58bc116ca137423d82b2805702dc00482e700ee12fc025802b011a04ac1eb8baf026b137481c412b8096169c2e08b7715d902362d38bcd1762044c36085c101be2cb2015c0b7001201dc25f804b0b4e1b2482087790ee21ddc38b8767100a00ac896800905ca169c5be83e7184a05f405e87b9032a08f4137813503d63052015c5a704e200ac94d407780120b9c05b85b50d4601dc0a1802f04da0bbc1fe8c3f009602340958445021700bc0a982f30ef21f34025816102164bd41634161817a164406f8c27107e30a20a9c6c50d96311a095cbc7179e09ec5d98bcb178224745a5408d80120b9c2b28445016e16d435180770286169c04685b327dd023605b85b5001200bc173826d05de0ff461f856505ca169c2f185b310121f3497f8bb116c62efc5a4811301be05840d14077816e002401782e704da16d417783fd187e159434e85a70ac214b423785bb088a01dc0548aa3157d01de2d38077005e023494d827b17662f043e48b4a811b2d6c61482c7268a30f203bcaa324ea044c5d88bbf18f2) (q (ReplayFast.packedGroup 6 0x9c00f837720ca07fc12880511ebe11a406a85270c5a040a090c2bd024107ee7278eab03ee3ada090c06d03e20ea41b5812083e30d2401586db01a20f241bb83a507a2083c6b38eb10011076634e841083ab051423b888a839b121c1dd4047844e011a0e5c2270c4105de11381768393089c1a1407d844e01f207ec22701f9055e11381568387089c2b141bf844e120a0dec2270b1506de113857e835b089c5c341a7844e14ea0d1c2272579067e1138d068333089c9ba4193844e4d7a0c8c227088d06361138afc8317089c5c74187844e2ab20c2c227145506061138bb282f7089c54f4175844e0b7a0b6c227058d05ae113827a826f089c12f4133844e2f3a093c22715dd043e11381908217089c0b54107844e2992082c2271831040e23085a507f903de01981371ead02c61468045016103d621a80c28103004404040eb8392410407583ab0ad2125c67340eb839241043ba870b1ae21ab40d5884117bd00be0178daf04d9038673d93b904b5030e7508c93041a324c061812f1c0e08d40cf91071a4d032e14a8d968187324c0978ec6817f02fc20c40b38d9232ca04fc09f021d02060a186a908fe3eb2023c0f503f618d48378473008e0ff4140850c80db089c136405780224b1202ac0c1074a110a00ec01100ae19e402b801d051a011406184f500a9015e02b808101660384250834900da36a48af801d057a060c152829d09ea005400880cb07b901b605984f501c21284336801d00ae06142b28015002201b41ea83dd0b3e169c17780eb01fa0e0c52e40eb908a1054107857081c302cc98280c381a2015c2cd80888167007400a828d0092061417289670692082c061847321a1005600e8349002202cc2e4900d225e0b2c00a813d1e561712059c28d0b920112058c0110cf1029e5478a8d035a2972043c3591f19007602b801d0103022405f844280e70344608401d802200740c282ae803b087c008801d09ea01542b285630fd216cc2d387d080ab00440838ff6803b007402b8349002201548f289230aca01cc26b89490b7602044148a9e8103015c585805480e700ac032c0110aed0076008801d110a1aa44b184b9069201941a4814f043e135c02b8089063201cc0938a5c80e70044477406580e602c202bc057010200441df867880af01942378081037e012402b8b6702e901962508227069201943368087063208441a4826d0216093403792dc810f01943368227002213d404387d1001223842ea826c810f13d4032808106920b94036871d0422083c59e406d85ca0a340b284f5074a12841a48011021a12ec15e915f0416083c2bb8c151c06114418a8ea080cb0044032806d010e027c25f84f50bfd027e068868c810f0ba434480f100e70044039406d80220a34174868900da01ce27a81bd0d5101b614680d11a4e03042f2406580224c4a02bc055009204fc040846f005600442bb84d7017a1c4a02aca6314ba1114024846f09ce051c27e87df0fc61c4437f881a809f00442be819a809311bc0228049005600443e884d7088a013c2058b07017a417c04f404f89fa2c2c3f1841f0dfe02f4418832080930114237802b0022099c171857709ae09740248aab08162bec8458b36809300440e2804909fa109c1f687dd056e085c3b385bd20ce15f40844049817a40e415b8afc808b01141728019005600442bb804915fe083c02784251755013e015801101a20af418e857d231e16b428a40498032004419486d510e10116008802b0aee089c26b82e7020a03f200cc02b00320b9c022803b09ae156c11380fd2072055a022c01905ca0b9c251846f005600444218583234200ec98983290c66135c022857d0ea601240088d270a1e0af428a4049888a02f40c584fd16161f840b3811f0eba03aa022c02b0076135c17380d11a4e03142618b0b017a043a01dc0110d5211fc7fb40198b06004400c86730c6600ac7fb84d704ce00ec175846f04ba0124022840b10662cdc8458aaa808b128c23781c509fa1f7c3f187110dfe013c022881b080d013e3f186ff0fbe1c4440d840c808b11bc0e284fd0fc21f1c00884ef01e215f40434019894611bc0088843008a006467a804f253628ba027c445165e28ec44d8b06808b00ac016c01109ae15da00cc24f25363dc2008c027008a0064008802d23aa02cc01680110d4a48fc62180b0805b333c0088fa1036e18a404a862f00ca11bc02a80491b2d004635280110a0e00b4352801100ca015425284a10b92184410e402d836e18a4027802d05e1013e35285070023013c0088019008a015c6218ff5003d015e06a804f00ca0064022862f06f60b5c6ae826b1461013e0db86290cd60ccc016c09504d9004623a8ccf08ea006402286a50c5218bc7d68c4300220df405840118d7e11e445a8ee7002200b4036801e805b013c0eb86bf08f200ac07a856d0be617744c381bb11ca16bc1ca841b030d0046027802b059641a400880150b4a4194016404f8026008c2ee838f059500663178f8100aa005402b80530032190433591ad1959006633b86a3009e015c35283dd003101269b1823b091a45ec4b74019834e0ccc34c8057002a004c02286a50c5218bc9e08019128e1bd4251813280331a9402786a300ae069c009833327820ebc0088629012a03dc06a8053002a06dc022862f23de081c13684830582) (ReplayFast.packedGroup 6 0x13c46354007801a000c0a7805f006a002406880071d4100360318003029e007401a80091f7e00046938065001a16b433387651b26127c05f400d8002349c001814f001a3efc02f80090bba01ac722811d046a372c7a2833d1e5d01ae2ee8013001200740328001000600d486a83a100120ec2032c00309e208e428586fb0cce06bc303406380be00d41a4830d0b923a8202fc0d10aea349a00ec0350012000c252806300be03440cb814f00ca0074246864a80cb053c195864a80bf018c001814f0012004411c84a1006a034402f4063894a0c6202fc7db19c2141401c808316fe14945574039921e17a4750403580061792006c0470012000c7b28029001a141c86f8034801b002400690dd000600a47b28034801b000c7b2800906321f6c2f2400980060024353850b112a18d40df4003801600343528003001a135c02f82e505ce00e410f819b013e018c2e38f9d00ca042c122811101c6410496b8fdc80cb007405e80a91482473a031c19b0112050404f8719020a09a45c480b2801b142c0d88507227a000c02f80d1001a0d7c24f83190fb603a403680630c5a039c04a932f08b60cca031c19b063248ec03189d709c9018e7e5846d265e401c0a6400d8a0e0194256913d0a1606cc0068065000603440d7850700be018c91d806d04fa096a031c2e501a218643168c8500c6066c04f806b020a0ad46098b7b0d92138433140638fb617741b0806d0396004c2598095073a040a006c06500060344283913d00be0a3475a8063005e003430c80e71a4e15d415a806b018233847df83611e72148478a406b813e0224720844b180d00363548e6b0c223ed4068800c80c701942568506801b349c47e857480074c7c0b284f5260a433c1e983dd036602ac0018011094a12849508e571f2e0fe4037806c8007059427a83d307ba02ac86781b3260a4c7c15e84c702aa441c32e800300d618b4805856d0019000e02f930502ca13d41ee82bd098e0f4c0aa8063093e02ac883931f05ca01d431680e713021cec34c8077092604a41c6932f043a381c6498003034d01de235925c80eb4c7c0b284f507ba0af426383d302aa01ae9508fcb0d520ab40db8ff280c716b49a182ac80bf3bec278868f0a1606cc02f82e51f6e226406882390722072c2ef405f80161a3c1728fb704720a9c5d540478712017c6cb802f041a0234031804711e60a5406a8f44808f0e24023807901860d2485f406380f2030c1c48349008e017c6cb8235217e08c4146828f1a4e3a2c0b18e5e80bf0834703804700f2030c1a48301217d011e03c80c3061600bc760820d011a03d421980471dba3b3c70991c300b308d4699404780f200bc07a82a900f200bc0a780f4805f08340178d2700160cd2017c02f0156441a017c091005e011c1e884571b21011e703802f074a0da41b68349270e00ac6b38009006f0a345ac8ea0806b30440cd86a5194500be0688d2706d20db40058e890669003600083d301560034292862d0c120e8c45082e8801b00040138377002201b404a80d50d3212ec2ac812880170584036800d0692023409581430d4600d40b991190c6a0fac0238077001600bc103869d1dde088c0ef403582ee0024146800d02560d240368ea11ce200dc5ac80590d4e00d202cc12b00da381c74481ef097634742d84035801200d48ff8732806f04ac1d280d10d4e04940ec86e0806b0a3401586a70a1606cc1198188801b01b4015800d011a00d41078211022a0cc404785c9001201d41d2828d00de1eaa01ac6a3011a003403685a702ee00dc045803500de115422d88e10baa36840d34035806a0e9401cc0c5088500d6036911900120a340068177006e022c750823f19262d6401a4037841a04345e440359db6381c757820703ee392a006c00b001a1a8c2cc821109210036005812f041a1a8c233921b05a6362c08683311d42235c7038c9b062a01ac651400b805601640a9400380023a8407385a71d8a3abc2ed91d31b220a3415e8036800300048ad82050006381c01a8c92800745b41e18eb90006000406a916d00a211a41358e0703b648948ad802707861b6c17f800b198232fc6548c890a7a162401c85470e5e1c942fa860319721f1426384168017000406a8e070006489c1a48051244a009c8b683a5079a1b6c05c826b00be003400581171d8a0cfc3cd87910e4e1cb439485170a9617f424e8085038e018c97b91dd22ca46c41f183e108921b048d68f850236370c78d84b51b8d018e6da81191d21017e75782ff03b602e402f8ec50f362b5c14f8727038e145c367806322ca02840af90b680033b248b683c3079a014436d8001057a081c789828d1fb248b44868ec71d1614e42fd91cd101a3ae47578e4b0b120bf2000c30b006245b41e680510db6000422b852a8003014436d800108ae2d82000d16d07860e9402886db087a025c49c829510d21c9c395854b0ffa078478e80011e4607c47a04001887a03f443480010e4e152c11880ff0b5217d422b84c70a7e39ca0f0c22d1d7d025e8b683c3074a126c711858903c238943ad84b50f6e1e741c380970aa5078678e8e2b22da126c1e1805108d210f407e8e230b120bfc29c81650f8a16b46c981e11492012439f880d0fd6159c61a41f181fa144c31286010d82194c28c85f71d2e42c42d685c1059d048603681f10242)))) (q (q (ReplayFast.packedGroup 6 0x13c01e806d010601bc01382110af2258c00a8123008a038415e8139228e107400e40158106005c237803d0422009c037802906b2010c034829d00e2357400a805680e3005c037895d005101a6013801700de00a41ac804f001601cc15e80691325010e027801d0086364c806829080d3013c013900d00e500a6005804f04222884108801708de009c027806f00160af42f78073003a47c420e8543007e32c4961846f02e207b439587fd062a144c6534017809e020c00580170052009c108857900d20af42f7801d083a01c404585d1033a31d40b88ca512420c52045c211009e002c3ab4071809e00f4036800b049a1d5a034c0290422005c027806780162882014c0290162020a014c04f007a01b404180750052084c0868467008a0934735804300e60bc47604043807a4832014c04f00ea00a41094017809e01d403c8213002e00740278042808b013c5e44017809e020c005828d002e01146d9401780ea00f403c804f0106084c00b8075009e01e4041801f065200f40418075009e01e400f8073057a01b412682130daa002c3c7404fa25e083c045403d810601bc17b803d00ce013c15291a500a6083c4688eb3265e36e4368404f809e00f415e8bc8809f019c01e82f7010601bc03a8069004e01c4027867704260564320843a80e30aa43358cd31a72004c368406980ce020c03780690ce64c4c759863d0c7e3f0c63b932e80d3019c17b808300de0844034866d19a647643cf92dc80d3020c25c896300ce01bc12e92cb0201019e806803d80e244bc03882f7010601a40338073050a0b4c0568425163640fc01e8b3a80cf019c03ec075003d01a60338071010601d400f807317920b8c000867912c62cec20e8e6480cf0bdc038806f0016083410885f106ca0434034806704ba238c12b407181060044048820f0106000c03a807117de12a459d407180e6020c04a82e101220bdc037800b03f201f404b81b90f3e2e1458d842504220974721819901a20fd41e38070812f09740398083012202540fc807d0cda0bdc371800b012e4c542638baa812f024417b8083012e06ec03e80730006149485081ad07e2432204bc083012a01d40da80cd03f214540cb40958122083c035409185ee020c03788d11d6619cc1cf863d011601cc096894d265d022e037820d0115021600587950eae2eac1ad835d1d4200046d9408380064142037c003010600440428211041a020c005867900de02440c18073016248345d54091810a020c108867900de083412e800b016202445d54085810602141078011080102160418089004e021412e82e705c600740488bc9057a131c6c9813d0505024600e82e3037e04c46c5408580da02240418027010a135c0058075072e0a34048900d008a19d425c85c50c7a03b47dc84650136055c1dd9033172902460138073002f0a34036800b008a0b9400b80b72142075c3d68b85098e02b45d5408f9c22032c76e408980ea084a042c08300ea084c00580270aed020e5fa822f039e02a4363808501062fa2042d005215a2b4c12e8b0b1739020e2738bf480ef002c7634075800601d4124806d05c6095203ac02b040e3642039c2ad1b26007202ac055011101c6422819680df00bc086406ba28e0072032c4ab07160cbc82d83f3081211aa031c0fd000605ec273800302f62c2c08382e70385015602a80578006079c03181671616015c07c84dd0006079a031c4530006079c0c886c700ae03e497a87df0e2213740bf851d1f52017e173801c80af000c0c881e700ae022444e87e50b86017c0b340578d0e114c03181e70056015c17381e515b6059a031c687003a079c015819108a612340a7805d03ca015c04480d12549017e12e822880bb186c146814709ce053c6e6828d028e053c3528dc6803b000c00e404f9f5a009c442401d8056019402e804f003a07a41c580350afa13cc035401d803a0b8c027842700c60a6428080b4809f017400e806305d60a64015903909d2139c02789c900be125452e405f80be0a64031903909ce45ec051405d803a0b8c14c80630d8e01c4213810902fa1a0497a87dd0ece2cd402e4065803a0b8c031829900de09740324071a072139c7b3406580e2019413240718d8e01c405e903901be44dc26e86f915f2227c5544071884e04241f692f501ca227c3ee406f805601bc06281fd006a15f402f819f0c6101be00e82e300c60a640e2802b00de099421385c102fa22740f480351392017c1f680e5249e227c10b874d0fba1c3c3a087ff046e1da494f858d032a074c0a482cc80df0a64031903909d200ac273804f0d0e007426b86a905c6097403280d706fe01ae33391ee80cb2bd48458aa480c70a6400e825d030e04dc06e81c9038a406437c82e3113e063202fc25d0039017612e83ec806b00442be401d803a0a643f48b0b09ce10a405e81bc803b0a643f48b0b09ae1efc3bc87cd05d2007482480f0803b0a643f486cb25ea139c5934009808e324a003d1e300ba247a001c00702ca13d400583dd07a602ac86781af260a4c7c0018de302aa441c07380d50a4e41940384007800e00247df8e0701a2263a003c00900e600740038003029e23bc0cd401d800e0aaa006cce10bc9001e001814f00be00d4004800d1d42001c2f48442800f003401a8009000e007435287da803b00d400491bb2686) (ReplayFast.packedGroup 6 0xd24825400f80ea1834232400d8022011c008800105ce00341078422801b0b9c00e801104ba003c09f800d003200ac05e80750382084c2bd852909ae22bc0bc401980320814008800104f20066013801100ea011c1094011802a1944828400f8006013c000806300ae0bac00681c50d8e45ec856900509ae0b8c0408da300c6015c006908b14a90026760816f00110036036800f0006002c02b8185145200340169038801f0b9c008400d801e003451680a3017a0272006c00d00d9004627d801c801b003402f400f83e6003c051801115b60fa2008c01d05c64b4c21f400f85ce01b2006c05d014500161858031001a009c185820f000a007420e8d2706d6455c1058583000602341b185651aba015402b806308c61b0400785a3223203cc10081d306fe202c1ec877b09ae32348168a62801f01cc17092070c4e0542006d12f004e0c2c002801d05ce001e009806c800b00c48a34001800a0004036823f001600bc003836706d6009c88c81210a8600340078011001601d47508d27046a0d040fb8e1e802300bc0008005000e0d9c0908066801f002c2a1806d047e01d40fd8a20801b002c1d94007808a00160038001041e002c2378003000a15dc05884d7018d0016001800100da11bc010800f05ca010c00280410096018a002c075000201b400680070006003c14d8021041e006c11f800b005e0d246498d2f1a0a34c468f80051a6614cc0ee91e300fe15242d485fb03ea0064495851a801f0004010806d001a083c00d81eb005e0d24237801d0046085411b87450e921c2c38b928d0009001e000802f0022001a006c0010542014c03682a50296000c174803d1c6d001e036802500ea007c17d400580ea324c6978d0500da08fc00380331b2d0006171805109f20014005805b001e065c02482e70076053c000800d06d63c4c1cf93131cca01ca006c2e7029e065c0058515082a364c0ad8035098a0032000c14f0016000406884c7006a104c28a405b80a213e400280110955003e02884f9001d0146001800f0b0602c414c400f8956001624f846f001e481c002825d009f28a4031805721160b8c529400580ae02f4031917b0d8e139c07781a91efe036c06c800502760d2412e887510f20fea007c46f0946127c28e804f04ba01d45f7800f05c60142007c49f0a3a128c224846f02fa016c3618fe126de03f4051800f033645ec1c2837102ba0294032839880b701840a084e700b5018607e80a322f60e0202dc17d246a1c3c38887670fbe13fc35586c7166a049a028c05b0282014455e818b22f60ffa02dc0fd014645ec18d40518d86139c3f387e10e16346420280bd0351013e24f82e70531010e03a8caa80330064020846f0d92008483a81ab04ee31ec83887730e8605040218c1c80830064237804103a2006405e804f0032010403680131cd21b1c237807b035640045d6404f803211bc02086c700421872020c04f02661b0c00c806d002611bc2558cff030202f430e401980da004c020816d02d60064945810e803305b4365846f094603f40ba8019028a12da020c06d0026014408980410946055c1cd81d5009101060288113085e10dc0368013069211bc03a83cb20e21dd43bd876109562fbc1298041224d0146363846f00ea013c1a881411fa61f8438580511a322fbc0f14051888a024c08f404f88de4a6a025c6c700ae4a6c30e8a5a808701b4009802f00ea36bc030821504864192010c021017a015a010c04b017602f40368013008600241a4846f009e01442ce80fd085a129424f85b70606057c06780f7004101460a082d8809f012c05e80030225012e05e846f009605ac1a881411ed9012e27c80bd1fd617b2021c0bd00da004c0218045805e0222021c0b900da004c1a4823f001601d41b3836b004e002460889930a8607ec11a86f1205d00f61258053054a05a43684025849a006c011c00b14a1006e00b8013047e083c0008009001601d47508ec71c960c147624017841e0834009837d041a0af476080130012365c0b7805500ae018c1078f5f079a362431a8ec3064610c452e82971509004e009820f041a005c0128c931d820d641ae912f1d51004e00b8ec1002600f4012800b00ea084c03c80c306ae351a009c03d00162eac01e8013201a084400b802500164b0c4ad895e80270054328818f004e068c1088017004a01d403982d30456004c00d802305162fbc1658930807b0054328803d031e009c02182bd247a0b4c0394043807a00543288075008601440c985b0808700f408a8211002e009409c84bb23e900f60868017004a2584012810d0bae0212014c00b1c06349c11a92e2803f0a9c00f402584ba01dc0128029002a000c025929b090e179a014c025000602a42d580150ca200f401484d709e6111482087790e2e2c2c222903517e100f602d898280530094001801501521b04014803d015e086c3e980eb14d500f600a83a7039a4a6a014c025000618d48268029074e20fc1d640298152000c22290410ef21c0400a86c100522fc40bf91d109c22372014c5ab03a24a2c9a688c51a4e036c7af84f71d41009600180a90b560ee404f8b99004a413409a8b96804b000c5cc80150ca22bc400180a907722e4c5cc80df098203ba00bc00322f20056001804f00de002c03a8017002a084c086831f004a351a00ac01708de)) (q (ReplayFast.packedGroup 4 0xaf4002845e801f0014007834900260054036400f806e0042002c1eb0009002e0f5800f001601f4039401585ce00460a7800b0dd20072005c1eb00160016002800f0111002e005829d029d002e06a8015002207ac0058017003a058c6cb82950855005e0f5800b0a86003c01f828d03da1cb43c28ea1002e0c4200ac015001e07ac00c801d0bde026400d4019802a004414680d1074a007c750401580220084750801900460b8c00080150ca2034426381a3074a3da414440238002001a010c1eb00d60a3400780111d42006400b83150342032428a4017874a0342008c00b1d42005c1a4800f03d6000400880210bde023c7608075046a37b43798d048037032c756401783d6005c0058d97011e0a5402c40178016005c750801b003e021c010c011217d007e47783148037003c0b888010629005e005801b1d422d6485f80170fb5006e00e800f03d6001c0098bab05c20bdc07d80288033003c0f58088802f338496d803880230c9411a88ea801f011c086800b03d6119c003825d17560b8c112400d8022011c006806d0022000405e800f002e349a007c68d001a01b400c8011000200ac06884bb001e1af435d85cf0ba617542be850f0da6006c026861e803701cc6ae934b034a029a007c0d1001a01b400c801100ea16c40078317074a) (q (ReplayFast.packedGroup 1 0x34c000400380060032000c05f000e0024002820f000100260238006800300040028423000a0a940018009001a015a004c0091b2d0016703800f0016) (ReplayFast.packedGroup 0 0x300ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31857 : (runProg 6 (evenMask 217) (s31857,get4 s31857 0) p31857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h22 h28 h40 h76 h78 h84 h86 h88 h92 h94 h104 h106 h114 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s31857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z4873,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2087,(R Z5798 u106 106),Z2087,Z2087⟩,⟨(R u49 Z2930 49),(R (R Z7228 u28 28) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z159,(R Z4076 u76 76),Z159,Z159⟩,⟨Z1274,(R Z5026 u76 76),Z1274,Z1274⟩,⟨Z2251,(R (R Z6786 u40 40) u104 104),Z2251,Z2251⟩,⟨(R u63 Z3140 63),Z7481,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4482,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5532,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2478 u40 40) u47 47),Z6916,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3397,Z7760,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),Z4688,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,(R Z5689 u106 106),Z1873,Z1873⟩,⟨(R u84 Z2692 84),Z7049,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1064,(R Z4952 u76 76),Z1064,Z1064⟩,⟨Z2141,(R Z5821 u106 106),Z2141,Z2141⟩,⟨(R Z2988 u62 62),Z7263,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z212 1),Z4318,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1322,(R Z5052 u76 76),Z1322,Z1322⟩,⟨Z2274,Z6839,Z2274,Z2274⟩,⟨(R u126 Z3220 126),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4528 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5563,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2532 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R (R Z7799 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4744 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,(R Z5718 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R (R Z7117 u28 28) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1141,(R Z4980 u76 76),Z1141,Z1141⟩,⟨Z2158,Z5860,Z2158,Z2158⟩,⟨(R u127 Z3050 127),Z7290,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4354,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5457 u106 106),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2319 u47 47),(R (R Z6867 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u14 Z472 14),Z4572,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1813,Z5595,Z1813,Z1813⟩,⟨(R u49 Z2550 49),Z6999,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3527,(R (R Z7830 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4820,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1956,Z5740,Z1956,Z1956⟩,⟨(R u63 Z2814 63),Z7150,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5007 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,Z6739,Z2230,Z2230⟩,⟨(R Z3094 u28 28),(R (R Z7429 u28 28) u92 92),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z314 15),Z4426,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 Z1527 94),(R Z5488 u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u14 Z2355 14),Z6898,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3326,Z7735,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1846,Z5658,Z1846,Z1846⟩,⟨(R u113 Z2636 113),Z7025,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,(R Z5768 u106 106),Z1989,Z1989⟩,⟨(R Z2881 u24 24),Z7169,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4883 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2121,Z5803,Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R (R Z7232 u28 28) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4086 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1286,(R Z5034 u76 76),Z1286,Z1286⟩,⟨Z2255,(R (R Z6811 u40 40) u104 104),Z2255,Z2255⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7568 u28 28) u92 92),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4494,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6927,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3433,Z7765,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),(R Z4962 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,Z5832,Z2145,Z2145⟩,⟨(R u126 Z2992 126),(R (R Z7274 u40 40) u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4328,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1333 94),Z5426,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6849 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R u126 Z3224 126) u128 128),(R (R Z7649 u28 28) u92 92),(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1787,(R Z5568 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2536 113),(R (R Z6976 u28 28) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7813,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),(R Z4749 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1930,Z5722,Z1930,Z1930⟩,⟨(R u22 Z2757 22),Z7131,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1156 88),(R Z4988 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R (R Z7333 u28 28) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z286,Z4364,Z286,Z286⟩,⟨Z1447,Z5464,Z1447,Z1447⟩,⟨Z2338,Z6874,Z2338,Z2338⟩,⟨(R u63 Z3273 63),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z483,Z4584,Z483,Z483⟩,⟨Z1818,Z5604,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3533,Z7835,Z3533,Z3533⟩⟩,⟨⟨(R u15 Z764 15),Z4824,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u127 Z2837 127),(R (R Z7155 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5012 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2238 u111 111),Z6745,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3099,(R (R Z7446 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z331 79),Z4440,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R (R Z1547 u78 78) u86 86) 94),(R Z5492 u106 106),(R u94 (R (R Z1547 u78 78) u86 86) 94),(R u94 (R (R Z1547 u78 78) u86 86) 94)⟩,⟨(R u14 Z2363 14),Z6902,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3333,Z7746,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z556 79),Z4644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨Z2664,Z7032,Z2664,Z2664⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4856,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5772 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7179,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2130 u106 106),Z5808,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),(R (R Z7236 u28 28) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4096 u76 76) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1297,(R (R Z5039 u76 76) u106 106),Z1297,Z1297⟩,⟨Z2259,(R (R Z6819 u28 28) u92 92),Z2259,Z2259⟩,⟨(R u127 Z3165 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4506,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1735,Z5545,Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6936,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R Z7778 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z686 14),Z4716,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1905,Z5708,Z1905,Z1905⟩,⟨(R u49 Z2719 49),(R (R Z7095 u28 28) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3887,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1083 22),(R Z4969 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2149,(R Z5843 u106 106),Z2149,Z2149⟩,⟨(R (R Z3015 u106 106) u114 114),Z7278,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z237 65),Z4336,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6856 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z7654 u28 28) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4544,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1797,Z5577,Z1797,Z1797⟩,⟨(R u49 Z2542 49),(R (R Z6980 u28 28) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R (R Z7822 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R Z4806 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,Z5728,Z1934,Z1934⟩,⟨(R u126 Z2781 126),Z7135,(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4012,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),(R Z4997 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u47 47),Z6721,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3071,(R (R Z7363 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4384,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5470,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R Z2344 u111 111),Z6884,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3318,(R (R Z7679 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4600,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1826,Z5621,Z1826,Z1826⟩,⟨(R u113 Z2621 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7842,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z768 15),Z4834,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1970,Z5753,Z1970,Z1970⟩,⟨(R u127 Z2849 127),Z7159,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,(R Z5017 u76 76),Z1236,Z1236⟩,⟨Z2243,Z6754,Z2243,Z2243⟩,⟨(R Z3118 u128 128),Z7459,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4456,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u31 31),Z5510,(R (R (R Z1629 u28 28) u30 30) u31 31),(R (R (R Z1629 u28 28) u30 30) u31 31)⟩,⟨(R u126 Z2377 126),Z6908,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R (R Z7751 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z587,(R Z4658 u106 106),Z587,Z587⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨(R Z2672 u20 20),Z7036,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3614⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z4863,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2022,Z5779,Z2022,Z2022⟩,⟨(R u88 Z2898 88),Z7194,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1027 22),Z4895,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2137,Z5814,Z2137,Z2137⟩,⟨Z2965,Z7252,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z199 1),(R Z4108 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5045 u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2264,(R (R Z6825 u28 28) u92 92),Z2264,Z2264⟩,⟨(R u126 (R u94 Z3210 94) 126),(R (R Z7617 u40 40) u104 104),(R u126 (R u94 Z3210 94) 126),(R u126 (R u94 Z3210 94) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4518,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5554,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u49 Z2518 49),Z6943,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7788,Z3458,Z3458⟩⟩,⟨⟨(R (R u14 Z694 14) u30 30),(R Z4740 u76 76),(R (R u14 Z694 14) u30 30),(R (R u14 Z694 14) u30 30)⟩,⟨Z1913,Z5713,Z1913,Z1913⟩,⟨(R u113 Z2733 113),(R (R Z7112 u28 28) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3934,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R Z4974 u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2153,(R Z5848 u106 106),Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z7286,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z247,Z4346,Z247,Z247⟩,⟨Z1381,(R Z5447 u106 106),Z1381,Z1381⟩,⟨Z2304,(R (R Z6863 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z463,Z4558,Z463,Z463⟩,⟨Z1808,Z5582,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z7826 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),Z4816,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1944,(R Z5734 u106 106),Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u114 114),Z7142,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩,Z3703⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,⟨Z1171,(R Z5003 u76 76),Z1171,Z1171⟩,⟨Z2219,Z6730,Z2219,Z2219⟩,⟨Z3083,(R (R Z7411 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z302 15),Z4406,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1481 94),Z5477,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2349,(R (R Z6894 u40 40) u104 104),Z2349,Z2349⟩,⟨Z3322,(R (R Z7685 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z513 15),Z4616,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1833,Z5643,Z1833,Z1833⟩,⟨(R u113 Z2632 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7848,Z3559,Z3559⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨(R Z1974 u104 104),Z5757,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,Z7165,Z2859,Z2859⟩,Z3742⟩⟩,⟨⟨⟨Z141,(R Z4063 u76 76),Z141,Z141⟩,⟨Z1260,(R (R Z5022 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2247,Z6762,Z2247,Z2247⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z7470 u40 40) u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z353,Z4474,Z353,Z353⟩,⟨Z1659,Z5527,Z1659,Z1659⟩,⟨Z2454,Z6912,Z2454,Z2454⟩,⟨Z3392,Z7755,Z3392,Z3392⟩⟩,⟨⟨(R Z591 u28 28),(R Z4666 u106 106),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1868,Z5677,Z1868,Z1868⟩,⟨(R u84 Z2682 84),Z7044,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3618⟩,⟨⟨(R Z941 u20 20),(R Z4869 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5789 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u49 Z2920 49),Z7198,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z4874,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2107,(R Z5799 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z7229 u28 28) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4078 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1282,(R Z5027 u76 76),Z1282,Z1282⟩,⟨Z2252,Z6788,Z2252,Z2252⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7484,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4488 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2479 u40 40) u47 47),Z6917,(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,⟨Z3399,Z7761,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),Z4694,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1892,(R Z5690 u106 106),Z1892,Z1892⟩,⟨(R u84 Z2693 84),Z7050,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R Z4957 u76 76),Z1065,Z1065⟩,⟨Z2142,Z5826,Z2142,Z2142⟩,⟨Z2989,(R (R Z7265 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z213 1),Z4320,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,(R Z5054 u76 76),Z1324,Z1324⟩,⟨Z2276,(R (R Z6841 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u126 (R u94 Z3221 94) 126),(R (R Z7646 u28 28) u92 92),(R u126 (R u94 Z3221 94) 126),(R u126 (R u94 Z3221 94) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4532,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6968,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R (R Z7801 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),(R Z4746 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z5719,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z7128,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z4981 u76 76),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2160,Z5864,Z2160,Z2160⟩,⟨(R u127 Z3051 127),Z7292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),Z4356,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5459,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2321 u47 47),(R (R Z6868 u40 40) u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z474,Z4576,Z474,Z474⟩,⟨Z1814,Z5598,Z1814,Z1814⟩,⟨(R u49 Z2551 49),Z7000,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3528,(R (R Z7831 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),Z4821,(R u15 (R u14 Z761 14) 15),(R u15 (R u14 Z761 14) 15)⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u63 Z2815 63),(R (R Z7152 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4030,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1218 88),(R Z5008 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,(R (R Z6741 u40 40) u104 104),Z2235,Z2235⟩,⟨(R Z3095 u28 28),(R (R Z7431 u28 28) u92 92),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z317 15),Z4428,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5489 u106 106),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u14 Z2357 14),Z6899,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3327,Z7736,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),Z4636,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1847,Z5659,Z1847,Z1847⟩,⟨Z2645,Z7026,Z2645,Z2645⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4853,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1990,(R Z5769 u106 106),Z1990,Z1990⟩,⟨(R (R Z2882 u24 24) u40 40),Z7171,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4884 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2122,Z5804,Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R (R Z7233 u28 28) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4088 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1287,(R (R Z5036 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2256,Z6813,Z2256,Z2256⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4498,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6931,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3434,Z7768,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z660 79),Z4704,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1899,Z5702,Z1899,Z1899⟩,⟨(R u49 Z2707 49),Z7076,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),(R Z4963 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,(R Z5839 u106 106),Z2146,Z2146⟩,⟨Z2995,(R (R Z7275 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z227 65),Z4330,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1334,Z5427,Z1334,Z1334⟩,⟨(R (R Z2291 u76 76) u106 106),Z6851,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7650 u28 28) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4539,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1788,(R Z5569 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2537 113),(R (R Z6977 u28 28) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R (R Z7818 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),Z4799,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u22 Z2769 22),Z7132,(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R Z4991 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2197,Z6714,Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4372,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1465,Z5465,Z1465,Z1465⟩,⟨Z2339,Z6875,Z2339,Z2339⟩,⟨(R u63 Z3274 63),(R (R Z7673 u28 28) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4590,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1820,Z5605,Z1820,Z1820⟩,⟨(R u49 Z2607 49),Z7012,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3536,Z7836,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z765 15),Z4826,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1967,Z5747,Z1967,Z1967⟩,⟨(R u127 Z2840 127),(R (R Z7156 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4035,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1228 88),(R Z5013 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u111 111),Z6746,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3100,Z7448,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z335 79),(R Z4444 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1606,Z5503,Z1606,Z1606⟩,⟨(R u14 Z2366 14),Z6904,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3335,(R (R Z7748 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z557 79),(R Z4652 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1858,(R Z5665 u106 106),Z1858,Z1858⟩,⟨(R Z2669 u20 20),Z7033,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3594⟩,⟨⟨Z864,Z4859,Z864,Z864⟩,⟨Z2015,Z5775,Z2015,Z2015⟩,⟨Z2886,(R (R Z7181 u40 40) u104 104),Z2886,Z2886⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4890,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2131 u106 106),Z5809,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z7237 u28 28) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4098 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1298,(R (R Z5040 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2260,(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),Z2260,Z2260⟩,⟨(R u127 Z3166 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4508,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1736,Z5547,Z1736,Z1736⟩,⟨(R u49 Z2511 49),Z6937,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,(R (R Z7779 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z689 14),Z4724,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1906,Z5709,Z1906,Z1906⟩,⟨(R u113 Z2727 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1086 22),(R Z4970 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2150,(R Z5844 u106 106),Z2150,Z2150⟩,⟨Z3018,Z7279,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),Z4340,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1361,(R Z5436 u106 106),Z1361,Z1361⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R (R Z7655 u28 28) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨Z1798,Z5578,Z1798,Z1798⟩,⟨(R u49 Z2543 49),(R (R Z6981 u28 28) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R (R Z7823 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z4811,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,Z5729,Z1941,Z1941⟩,⟨Z2782,Z7136,Z2782,Z2782⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4014,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1165 88),(R Z4998 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2215 u47 47),(R (R Z6724 u40 40) u104 104),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3073,Z7365,Z3073,Z3073⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4392,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 Z1478 94),Z5471,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2345 u111 111),Z6886,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3319,(R (R Z7680 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4604,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1827,Z5622,Z1827,Z1827⟩,⟨(R u113 Z2622 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,Z7844,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z793 79),Z4840,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1971 u104 104),(R Z5754 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2850 127),Z7160,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1239,(R Z5018 u76 76),Z1239,Z1239⟩,⟨Z2244,(R (R Z6757 u40 40) u104 104),Z2244,Z2244⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7461 u40 40) u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),Z4460,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R Z5514 u106 106),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u126 Z2382 126),Z6909,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R (R Z7752 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z588 u28 28),(R Z4660 u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1865 u104 104),(R Z5673 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2678,Z7038,Z2678,Z2678⟩,Z3615⟩,⟨⟨Z917,Z4864,Z917,Z917⟩,⟨(R (R Z2024 u104 104) u111 111),Z5783,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z7195 u40 40) u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1032 22),Z4898,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2138,(R Z5818 u106 106),Z2138,Z2138⟩,⟨Z2981,Z7255,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z201 1),(R Z4112 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1319 94),(R Z5047 u76 76),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2266,(R (R Z6826 u28 28) u92 92),Z2266,Z2266⟩,⟨(R u126 Z3211 126),Z7625,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4520,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1760 u106 106),Z5555,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z6944,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7789,Z3460,Z3460⟩⟩,⟨⟨(R (R u14 Z695 14) u30 30),(R Z4741 u76 76),(R (R u14 Z695 14) u30 30),(R (R u14 Z695 14) u30 30)⟩,⟨Z1918,Z5714,Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R (R Z7113 u28 28) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z4975 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2154,(R Z5850 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3037 63),Z7287,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),Z4348,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨Z2312,(R (R Z6864 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3254 127),(R (R Z7662 u28 28) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4560,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1809,Z5584,Z1809,Z1809⟩,⟨(R u49 Z2547 49),Z6995,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,(R (R Z7827 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4817,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1946 u40 40),(R Z5735 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2806,(R (R Z7145 u40 40) u104 104),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨Z88,(R Z4021 u106 106),Z88,Z88⟩,⟨(R Z1181 u95 95),(R Z5004 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2223,Z6731,Z2223,Z2223⟩,⟨Z3085,(R (R Z7416 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z305 15),Z4408,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 Z1482 94),Z5478,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2350,Z6895,Z2350,Z2350⟩,⟨Z3323,(R (R Z7686 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z517 15),(R Z4624 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1834,Z5647,Z1834,Z1834⟩,⟨(R u113 Z2633 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7850,Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4849,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1975,Z5758,Z1975,Z1975⟩,⟨Z2860,Z7166,Z2860,Z2860⟩,Z3756⟩⟩,⟨⟨⟨Z146,(R Z4064 u76 76),Z146,Z146⟩,⟨Z1264,(R Z5023 u76 76),Z1264,Z1264⟩,⟨Z2248,Z6774,Z2248,Z2248⟩,⟨Z3124,(R (R Z7471 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z354,Z4476,Z354,Z354⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5528,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2475 u40 40) u47 47),Z6913,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,⟨Z3393,Z7757,Z3393,Z3393⟩⟩,⟨⟨Z618,(R Z4668 u106 106),Z618,Z618⟩,⟨(R Z1869 u104 104),Z5678,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2683 84),Z7045,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3619⟩,⟨⟨(R u84 Z948 84),Z4870,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2029 u111 111),Z5793,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2921 49),Z7199,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z4876 u106 106),Z969,Z969⟩,⟨Z2108,(R Z5800 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R (R Z7230 u28 28) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4080 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1283,(R (R Z5029 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2253,Z6790,Z2253,Z2253⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7485,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4490,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2493,(R (R Z6920 u28 28) u92 92),Z2493,Z2493⟩,⟨Z3417,Z7762,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),Z4696,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1894,(R Z5691 u106 106),Z1894,Z1894⟩,⟨(R Z2694 u114 114),Z7051,(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z4958 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2143,Z5828,Z2143,Z2143⟩,⟨(R Z2990 u62 62),(R (R Z7272 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1331 94),Z5423,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2285,Z6843,Z2285,Z2285⟩,⟨(R u126 (R u94 Z3222 94) 126),(R (R Z7647 u28 28) u92 92),(R u126 (R u94 Z3222 94) 126),(R u126 (R u94 Z3222 94) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1770,(R Z5566 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R (R Z6972 u28 28) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R (R Z7802 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R Z4747 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨Z2750,Z7129,Z2750,Z2750⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4982 u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2161,Z5866,Z2161,Z2161⟩,⟨(R u127 Z3056 127),(R (R Z7295 u28 28) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4360,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5460,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2326,Z6869,Z2326,Z2326⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z475,Z4578,Z475,Z475⟩,⟨Z1815,Z5599,Z1815,Z1815⟩,⟨Z2594,(R (R Z7002 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3530,(R (R Z7832 u40 40) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4822,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1958,Z5743,Z1958,Z1958⟩,⟨(R u63 Z2826 63),(R (R Z7153 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5009 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2236 u111 111),Z6743,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3096 u28 28),(R (R Z7432 u28 28) u92 92),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z320 15),Z4432,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5490 u106 106),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2359,Z6900,Z2359,Z2359⟩,⟨Z3328,(R (R Z7741 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),Z4638,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1848,Z5660,Z1848,Z1848⟩,⟨Z2647,Z7029,Z2647,Z2647⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4854,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5770 u106 106),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7172,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4885 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2125,Z5805,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R (R Z7234 u28 28) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4092 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1288,(R (R Z5037 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2257,Z6815,Z2257,Z2257⟩,⟨(R u127 Z3163 127),(R (R Z7576 u28 28) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z390,Z4500,Z390,Z390⟩,⟨Z1723,Z5543,Z1723,Z1723⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6933,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3437,(R (R Z7776 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z669 u78 78),Z4710,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨(R u49 Z2713 49),Z7078,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨Z2147,(R Z5840 u106 106),Z2147,Z2147⟩,⟨(R u126 Z2998 126),(R (R Z7276 u40 40) u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1338 u92 92),Z5428,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6853,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z7651 u28 28) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1789,(R Z5570 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2538 113),(R (R Z6978 u28 28) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R (R Z7819 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4801,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1932,(R Z5725 u106 106),Z1932,Z1932⟩,⟨(R u22 Z2772 22),Z7133,(R u22 Z2772 22),(R u22 Z2772 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),(R Z4993 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2198,Z6716,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z7339 u28 28) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z295 u78 78),Z4374,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z5466 u106 106),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨Z2340,Z6876,Z2340,Z2340⟩,⟨(R Z3290 u62 62),(R (R Z7674 u28 28) u92 92),(R Z3290 u62 62),(R Z3290 u62 62)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4592,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1821,Z5614,Z1821,Z1821⟩,⟨(R u49 Z2609 49),Z7014,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3538,Z7837,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z766 15),Z4827,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨(R u127 Z2846 127),(R (R Z7157 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2241 u111 111),Z6749,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3105,Z7451,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z340 79),Z4446,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),Z5504,(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31)⟩,⟨(R Z2369 u62 62),(R (R Z6905 u28 28) u92 92),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3341,(R (R Z7749 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z562 u76 76),(R Z4654 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1859,Z5667,Z1859,Z1859⟩,⟨(R Z2670 u20 20),Z7034,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3595⟩,⟨⟨(R Z888 u20 20),Z4860,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2016,Z5776,Z2016,Z2016⟩,⟨(R u88 Z2889 88),Z7192,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z4891,Z1023,Z1023⟩,⟨(R Z2133 u106 106),Z5811,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),(R (R Z7250 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4100 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1308,(R Z5043 u76 76),Z1308,Z1308⟩,⟨Z2261,(R (R Z6823 u28 28) u92 92),Z2261,Z2261⟩,⟨(R u126 Z3208 126),(R (R Z7615 u40 40) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z401 u104 104),Z4514,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1737,Z5548,Z1737,Z1737⟩,⟨(R u49 Z2514 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3455,(R (R Z7780 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R u14 Z692 14) u30 30),(R Z4736 u76 76),(R (R u14 Z692 14) u30 30),(R (R u14 Z692 14) u30 30)⟩,⟨Z1911,(R Z5710 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R (R Z7108 u28 28) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1095 22),(R Z4971 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2151,(R Z5845 u106 106),Z2151,Z2151⟩,⟨(R u63 Z3019 63),Z7282,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4342 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5440,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2300,Z6860,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R Z7657 u28 28) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨Z1799,Z5579,Z1799,Z1799⟩,⟨(R u49 Z2544 49),Z6992,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R (R Z7824 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z4814,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1942,(R Z5732 u106 106),Z1942,Z1942⟩,⟨(R u126 Z2787 126),(R (R Z7138 u40 40) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R Z5000 u76 76),Z1167,Z1167⟩,⟨Z2217,Z6726,Z2217,Z2217⟩,⟨Z3079,(R (R Z7380 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4402,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u94 Z1479 94),(R Z5474 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2347 u111 111),(R (R Z6889 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3320,(R (R Z7683 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4608,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1828,(R Z5633 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2623 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,Z7845,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z794 79),(R Z4842 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1972 u104 104),Z5755,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2852 127),Z7162,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4061 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,(R Z5019 u76 76),Z1242,Z1242⟩,⟨Z2245,Z6759,Z2245,Z2245⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7468 u40 40) u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),Z4470,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5524,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u126 Z2388 126),(R (R Z6910 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,(R (R Z7753 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z589 u28 28),(R Z4662 u106 106),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1866 u104 104),Z5675,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u84 Z2680 84),(R (R Z7041 u28 28) u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3616⟩,⟨⟨(R Z938 u20 20),Z4865,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5784,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2912,Z7196,Z2912,Z2912⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,Z4899,Z1049,Z1049⟩,⟨Z2139,(R Z5819 u106 106),Z2139,Z2139⟩,⟨(R Z2986 u62 62),Z7256,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1320 94),(R Z5048 u76 76),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2267,(R (R Z6827 u28 28) u92 92),Z2267,Z2267⟩,⟨(R u126 (R u94 Z3212 94) 126),(R (R Z7643 u28 28) u92 92),(R u126 (R u94 Z3212 94) 126),(R u126 (R u94 Z3212 94) 126)⟩⟩,⟨⟨(R u1 Z424 1),Z4522,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1761 u114 114),Z5557,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2530 113),Z6945,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,(R (R Z7797 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4742 u76 76),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R (R Z7114 u28 28) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z4976 u76 76),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2155,Z5857,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z7288,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4350,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1387,Z5452,Z1387,Z1387⟩,⟨Z2313,(R (R Z6865 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3257 127),(R (R Z7663 u28 28) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4564 u106 106),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1810,Z5593,Z1810,Z1810⟩,⟨(R u49 Z2548 49),Z6996,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,(R (R Z7828 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z758,Z4818,Z758,Z758⟩,⟨(R Z1947 u40 40),(R Z5736 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2808 63),Z7146,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4022 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5005 u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2224,(R (R Z6736 u28 28) u92 92),Z2224,Z2224⟩,⟨Z3092,(R (R Z7424 u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z308 15),Z4410,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,Z5479,Z1491,Z1491⟩,⟨(R u14 Z2352 14),Z6896,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3324,(R (R Z7687 u28 28) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1838,Z5654,Z1838,Z1838⟩,⟨(R u113 Z2634 113),Z7022,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7852,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4850,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u104 104),Z5759,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2870,Z7167,Z2870,Z2870⟩,Z3758⟩⟩,⟨⟨⟨Z152,(R Z4068 u76 76),Z152,Z152⟩,⟨Z1265,(R Z5024 u76 76),Z1265,Z1265⟩,⟨Z2249,Z6777,Z2249,Z2249⟩,⟨(R u63 Z3137 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4478,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5529,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2476 u40 40) u47 47),Z6914,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3394,Z7758,Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z4680,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R Z1870 u104 104),Z5683,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2690,(R (R Z7046 u40 40) u104 104),Z2690,Z2690⟩,Z3620⟩,⟨⟨(R u84 Z949 84),Z4871,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2083,(R Z5796 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R (R Z7215 u28 28) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4879,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2109,Z5802,Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4084 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1285,(R Z5030 u76 76),Z1285,Z1285⟩,⟨Z2254,Z6791,Z2254,Z2254⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7486,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4492,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z6925 u40 40) u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3432,Z7764,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),Z4698,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1896,Z5699,Z1896,Z1896⟩,⟨Z2700,(R (R Z7070 u28 28) u92 92),Z2700,Z2700⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),(R (R Z4959 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,Z5829,Z2144,Z2144⟩,⟨(R Z2991 u62 62),(R (R Z7273 u40 40) u104 104),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4326,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1332 94),(R Z5424 u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2289 u106 106),Z6847,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 (R u94 Z3223 94) 126),(R (R Z7648 u28 28) u92 92),(R u126 (R u94 Z3223 94) 126),(R u126 (R u94 Z3223 94) 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1782,(R Z5567 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2535 113),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R Z4748 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1929,Z5721,Z1929,Z1929⟩,⟨Z2753,(R (R Z7130 u40 40) u104 104),Z2753,Z2753⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z4984 u76 76) u106 106),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2162,Z5869,Z2162,Z2162⟩,⟨(R u127 Z3057 127),Z7302,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z277,Z4362,Z277,Z277⟩,⟨(R Z1393 u95 95),Z5461,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,Z6870,Z2327,Z2327⟩,⟨(R u63 Z3272 63),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4580,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1817,(R Z5601 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z7007,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z7833,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z763 15),Z4823,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u127 Z2834 127),(R (R Z7154 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5010 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2237 u111 111),Z6744,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3097 u28 28),(R (R Z7433 u28 28) u92 92),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z328 79),Z4436,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5491 u106 106),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u14 Z2361 14),Z6901,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3331,Z7744,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z555 79),Z4640,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1852,Z5661,Z1852,Z1852⟩,⟨Z2652,Z7030,Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4855,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5771 u106 106),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7173,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4886 u106 106),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2128,Z5807,Z2128,Z2128⟩,⟨(R u113 Z2953 113),(R (R Z7235 u28 28) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4094 u76 76) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1296,(R (R Z5038 u76 76) u106 106),Z1296,Z1296⟩,⟨Z2258,Z6816,Z2258,Z2258⟩,⟨(R u127 Z3164 127),(R (R Z7577 u28 28) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4502,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1733,(R Z5544 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2509 49),(R (R Z6934 u28 28) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R (R Z7777 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z676 14),Z4712,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1901,Z5705,Z1901,Z1901⟩,⟨(R u49 Z2718 49),Z7080,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u22 Z1082 22),(R Z4968 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2148,(R Z5841 u106 106),Z2148,Z2148⟩,⟨(R u126 Z3004 126),(R (R Z7277 u40 40) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5429,Z1355,Z1355⟩,⟨(R Z2293 u76 76),Z6854,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z6979 u28 28) u92 92),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3496,(R (R Z7821 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z4802,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,Z5727,Z1933,Z1933⟩,⟨(R Z2774 u62 62),Z7134,(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1161 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2212 u47 47),(R (R Z6719 u28 28) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,(R (R Z7341 u28 28) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z296 u86 86),Z4378,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5469,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2342 u111 111),Z6877,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3317,(R (R Z7677 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4596 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1822,(R Z5618 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2610 49),Z7015,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,Z7839,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z767 15),(R Z4831 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1969,Z5750,Z1969,Z1969⟩,⟨(R u127 Z2847 127),Z7158,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z5015 u76 76),Z1235,Z1235⟩,⟨Z2242,(R (R Z6752 u28 28) u92 92),Z2242,Z2242⟩,⟨Z3111,(R (R Z7454 u40 40) u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z341 79),Z4452,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31),Z5506,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31)⟩,⟨Z2376,Z6907,Z2376,Z2376⟩,⟨Z3351,(R (R Z7750 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z580,(R Z4656 u106 106),Z580,Z580⟩,⟨Z1860,Z5668,Z1860,Z1860⟩,⟨(R Z2671 u20 20),Z7035,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3613⟩,⟨⟨(R u84 Z904 84),(R Z4861 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2019,Z5777,Z2019,Z2019⟩,⟨(R u88 Z2892 88),Z7193,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1025 22),Z4894,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2134 u106 106),Z5812,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z7251,Z2961,Z2961⟩⟩,⟨⟨Z194,(R Z4104 u76 76),Z194,Z194⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5044 u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2262,(R (R Z6824 u28 28) u92 92),Z2262,Z2262⟩,⟨(R u126 Z3209 126),(R (R Z7616 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z406,Z4516,Z406,Z406⟩,⟨Z1751,(R Z5552 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2515 49),Z6942,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3456,(R (R Z7781 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z693 14),(R Z4737 u76 76),(R u14 Z693 14),(R u14 Z693 14)⟩,⟨Z1912,Z5712,Z1912,Z1912⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R Z4972 u76 76) u106 106),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2152,(R Z5847 u106 106),Z2152,Z2152⟩,⟨(R u63 Z3024 63),Z7285,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z244,(R Z4344 u106 106),Z244,Z244⟩,⟨(R (R Z1366 u28 28) u31 31),Z5445,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2303,Z6861,Z2303,Z2303⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7658 u28 28) u92 92),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R u14 Z460 14),Z4556,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1800,Z5581,Z1800,Z1800⟩,⟨(R u49 Z2545 49),Z6993,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R (R Z7825 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),Z4815,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1943,(R Z5733 u106 106),Z1943,Z1943⟩,⟨(R u126 Z2793 126),Z7141,(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,(R Z5002 u76 76),Z1168,Z1168⟩,⟨Z2218,Z6729,Z2218,Z2218⟩,⟨Z3082,(R (R Z7381 u40 40) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R u94 Z1480 94),Z5476,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2348,Z6891,Z2348,Z2348⟩,⟨Z3321,(R (R Z7684 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z512,Z4612,Z512,Z512⟩,⟨Z1832,(R Z5635 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2624 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7846,Z3555,Z3555⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4845,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1973 u104 104),Z5756,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,Z7163,Z2855,Z2855⟩,Z3741⟩⟩,⟨⟨⟨Z139,(R Z4062 u76 76),Z139,Z139⟩,⟨Z1259,(R Z5021 u76 76),Z1259,Z1259⟩,⟨Z2246,Z6761,Z2246,Z2246⟩,⟨(R (R Z3122 u92 92) u128 128),(R (R Z7469 u40 40) u104 104),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨Z349,Z4472,Z349,Z349⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5525 u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6911,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩,⟨⟨(R Z590 u28 28),(R Z4664 u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1867 u104 104),Z5676,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2681,Z7043,Z2681,Z2681⟩,Z3617⟩,⟨⟨(R Z940 u20 20),Z4866,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5786,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u49 Z2917 49),Z7197,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,Z4901,Z1063,Z1063⟩,⟨Z2140,(R Z5820 u106 106),Z2140,Z2140⟩,⟨(R Z2987 u62 62),(R (R Z7258 u40 40) u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1321 94),(R Z5051 u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2273,(R (R Z6828 u28 28) u92 92),Z2273,Z2273⟩,⟨(R u126 (R u94 Z3213 94) 126),(R (R Z7644 u28 28) u92 92),(R u126 (R u94 Z3213 94) 126),(R u126 (R u94 Z3213 94) 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5559 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2531 113),(R (R Z6959 u28 28) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,(R (R Z7798 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R u14 Z697 14) u30 30),(R Z4743 u76 76),(R (R u14 Z697 14) u30 30),(R (R u14 Z697 14) u30 30)⟩,⟨Z1920,Z5717,Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R (R Z7116 u28 28) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z4977 u76 76),Z1129,Z1129⟩,⟨Z2156,Z5858,Z2156,Z2156⟩,⟨(R u127 Z3049 127),Z7289,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u14 Z262 14),Z4352,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5455,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2318 u47 47),(R (R Z6866 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R u14 Z471 14),Z4568,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1812,Z5594,Z1812,Z1812⟩,⟨(R u49 Z2549 49),Z6997,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R (R Z7829 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R Z4819 u106 106),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1955,Z5739,Z1955,Z1955⟩,⟨(R u63 Z2811 63),Z7148,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4024 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5006 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,Z6738,Z2229,Z2229⟩,⟨(R Z3093 u28 28),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z309 15),Z4424,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1499 u95 95),(R Z5481 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2353,Z6897,Z2353,Z2353⟩,⟨Z3325,(R (R Z7734 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),Z4632,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1843 u40 40),(R Z5656 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2635 113),Z7024,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4851,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z5761 u106 106),Z1977,Z1977⟩,⟨(R Z2880 u40 40),Z7168,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3759⟩⟩,⟨⟨⟨Z154,(R Z4072 u76 76),Z154,Z154⟩,⟨Z1273,(R Z5025 u76 76),Z1273,Z1273⟩,⟨Z2250,(R (R Z6781 u28 28) u92 92),Z2250,Z2250⟩,⟨(R u63 Z3139 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4480,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5530,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u47 47),Z6915,(R Z2477 u47 47),(R Z2477 u47 47)⟩,⟨Z3395,Z7759,Z3395,Z3395⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z4684,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨Z1871,(R Z5688 u106 106),Z1871,Z1871⟩,⟨(R u84 Z2691 84),Z7047,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3632⟩,⟨⟨(R u84 Z950 84),Z4872,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2084,(R Z5797 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2929 49),(R (R Z7220 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31857 ok31857)
