import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 14496464984) (lf 57349)) (node (lf 4362346521) (lf 138546787123224) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 136354475212896) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807456308923179341512744) (lf 1062924286635638792) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633913991695749628042) (lf 837755298235498524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 918844280784126024) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194349) (lf 8117513229723985657876) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035172900632860393480) (lf 1335320) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 99517749035156) (lf 918836583665713192) (lf 99517749035156) (lf 99517749035156)) (node (lf 67626072694811) (lf 11006369828) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 7969885243834116915238) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 112162400469046) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 129757338304620) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 909828287583830072) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1204363) (lf 3244349) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 131948912214040) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212746) (lf 8265042163909842763828) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 7305739392490930634764) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 1425552) (lf 8265060165114212745244) (lf 1425552) (lf 1425552)) (node (lf 103367511432038939215052822) (lf 8265123241897275113548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 801730901410463780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 138549404860456) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1135017065582231592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 1062940778773151782) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537050976269) (lf 4295295000) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 13422362688) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 8707529810309797806088) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 108859436351548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 837755296490520604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 927841584434233398) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 9396191244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 12482723880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106603593) (lf 1135026961187029076) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 8707755005684329529380) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 16107462768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 1135024762163740712) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725987057741) (lf 14966227004) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000063196) (lf 828760191998033970) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8117288054694580748428) (lf 13690830872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 131954818023496) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 765686707470549000) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 120953259130940) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 10469670940) (lf 31338833158153) (lf 31338833158153)) (node (lf 63227757748243) (lf 1008916274136809536) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194347) (lf 8117396136133673811988) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 3506553) (lf 3154239495) (lf 3154239495)) (node (lf 64325524332597) (lf 918833285130780712) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332287234073) (lf 1004384090159480844) (lf 53332287234073) (lf 53332287234073)) (node (lf 66527500640313) (lf 990882084955062308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 136351119769646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 14967079004) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 11946328114) (lf 2023663) (lf 2023663))) (node (node (lf 1564833) (lf 918834384642424856) (lf 1564833) (lf 1564833)) (node (lf 963883583378350214) (lf 138552290541646) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 6912794663) (lf 891787499989942280) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 13556842570) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3227955) (lf 15838576744) (lf 155655)) (node (lf 6510092321) (lf 1117002666804314136) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 138555109113976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 7969660049559096819724) (lf 1925227) (lf 1925227))) (node (node (lf 79174032212100) (lf 3244381) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 9297996768450533867548) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672078421) (lf 9150548940839411433544) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679251) (lf 747687702123823140) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 89620667170844) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 112155286831144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825607806998102042) (lf 122606553301028) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 118758396592166) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 981863889644453904) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 131953610063926) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695256) (lf 630578718649188360) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249018097) (lf 12348883000) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 10773348927599102173218) (lf 1008923970718318616) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928551710733) (lf 8265060178308352278580) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930667) (lf 828739304229896204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 1080949679992766492) (lf 16107552912) (lf 16107552912)) (node (lf 135804250415303) (lf 963883575726997582) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389300) (lf 8117396144929766834212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 1008918473160097832) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 14966784056) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329235005) (lf 101166478721066) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 5637472280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 14362001472) (lf 614467) (lf 614467)) (node (lf 942187) (lf 7305649318299359805448) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 14093533244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3195211) (lf 1351813) (lf 1351813)) (node (lf 127005875298439) (lf 85767544438812) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322920488879339913230) (lf 1080966172667019322) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 738671706776043540) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 13825065000) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1135043453861691476) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781943) (lf 8707773020082839044132) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 102265520652346) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023577) (lf 1135030259721961512) (lf 66524816023577) (lf 66524816023577)) (node (lf 51132995575837) (lf 1004421477447696454) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007735) (lf 11945869362) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489035404) (lf 14630469656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98530627489893313900199942) (lf 13690896460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 101164197019656) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 129750157590588) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293831) (lf 3375445) (lf 22541129293831) (lf 22541129293831)) (node (lf 10920940896786378440712) (lf 131951865233436) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020455122562727954) (lf 1135019264605519936) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1062930883168141332) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 33538661720085) (lf 981883680853491752) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 14966423564) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955257345633878072) (lf 1062939679798427684) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 963870385950048390) (lf 810727101253746704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 109963242962996) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053652125) (lf 15838576735) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 891813885987225656) (lf 1958079) (lf 1958079))) (node (node (lf 1564827) (lf 102260219002904) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 118756383326216) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 972888577971781706) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 990907374527807570) (lf 77978150488493595035746308)) (node (lf 123156108116112) (lf 1008918473160097816) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233317385788735498) (lf 9150404814656219037748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 6789140486433576091660) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960827576454) (lf 3318163) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745452175) (lf 1008892084880932892) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262711230546) (lf 963882476215369804) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880243) (lf 8707610890496253411364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 1080953531236483100) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 131948912050216) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1004421475300212774) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 11141021734) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 900805692213133336) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 109963645616186) (lf 516155) (lf 516155)) (node (lf 12987084341976450662432) (lf 8117197971152999383048) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3162371) (lf 8707836081472738623544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 1409392645) (lf 1409392645)) (node (lf 98967120789636) (lf 1135026961187029016) (lf 98967120789636) (lf 98967120789636)) (node (lf 13758980237) (lf 1080962874132299828) (lf 13758980237) (lf 13758980237)) (node (lf 13429788193594314408036) (lf 1062926485121630220) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 9298140883638609985564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 1135020364117213262) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147507) (lf 972867685371576356) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161436819) (lf 1335360) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 117653516222504) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 122607895478328) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 1062942977796046890) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 136347495235608) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369576581) (lf 16643981376) (lf 15369576581) (lf 15369576581)) (node (lf 1925349) (lf 738665112659066888) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 15838576700) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 95667980976156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 1116994970223018042) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135037413930598604) (lf 7969741118750436147220) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918813498284261508) (lf 3195253) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864371) (lf 15033172008) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882073) (lf 9298276023513268551766) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440393833) (lf 11006705700) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 810733704834072708) (lf 131952334995520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 98967723868206) (lf 136351858475188) (lf 136351858475188)) (node (lf 105180088500219139439820828) (lf 13556768842) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105591) (lf 891810590539431986) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 16912449560) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 131955086458956) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 891787497708158984) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 120959567364166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666164741) (lf 3424599) (lf 22541666164741) (lf 22541666164741)) (node (lf 10994736881380117200906) (lf 810733699129049116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361344659) (lf 123151745450048) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040714415) (lf 111060607123476) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3539325) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740197) (lf 100059853537320) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 12819005460) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754200477880) (lf 828753594928267302) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48932092846089) (lf 9664004112) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 117659824472116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763637916) (lf 950367) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 990893079265771576) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 112155286831128) (lf 1826959) (lf 1826959)) (node (lf 57730333745161) (lf 131955757547606) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 9127755784) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424553) (lf 118761349382226) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 118755041280088) (lf 1335429)) (node (lf 417827) (lf 1117005965339246616) (lf 417827) (lf 417827)) (node (lf 1053962173398221003) (lf 98961684168756) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906726091) (lf 8117306059743079727116) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 7896107269240841109532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 1126035163082014898) (lf 97867541135396) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422724115) (lf 113260637044776) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418967) (lf 109956800512040) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 14966669354) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 8707836071577133973542) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 1134992876326060056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 123157785346106) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764448) (lf 6789068426640514777096) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3285391) (lf 13288128572) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1117024657037197336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906611405) (lf 918834384642506806) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314358860) (lf 118756651761676) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143965709) (lf 3244397) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 9298275991627431346204) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061472918) (lf 1117010363385823316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 90167738597412) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1335380) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 136347495596072) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 122609640030268) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 129753781469226) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682645) (lf 12214255640) (lf 121506840682645) (lf 121506840682645)) (node (lf 125358017413252) (lf 13422461000) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 990910671452045372) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 10469507100) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 97866467393556) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 900815587817930792) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 9298276029010826690656) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621122617) (lf 8117540260117842952228) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 119857706909780) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 11677630510) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 14497079384) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 118759201898546) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614215221262) (lf 918833285130780696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 117661569302606) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 74773770502152) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 108859436630086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926082057) (lf 3178841) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199679471754) (lf 8855247889082935050268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133055538421906) (lf 1135030259721961536) (lf 133055538421906) (lf 133055538421906)) (node (lf 13577380161132323242088) (lf 120956211920916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 828761849185206420) (lf 1008906378532012072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136354476007624) (lf 1004400584444756004) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056315) (lf 909818389160493094) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 98965710602256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 136351522422836) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 122609640308818) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 108863999754296) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 119852807749656) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125705) (lf 131956025983066) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 972852294088065032) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 14093811794) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 14764802140) (lf 90117)) (node (lf 6509830169) (lf 109956800512024) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 138553498501216) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751456828358694338600) (lf 6051198665889813790732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605869320014209028) (lf 3490139) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 963880277192114248) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 8117540251321749930004) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784716) (lf 123156241842200) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101167217803412) (lf 1008908577555300392) (lf 101167217803412) (lf 101167217803412)) (node (lf 104576584825608357357961290) (lf 11006631972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 891803993469665318) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 131951059927056) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 12214501430) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 5460866824533992112136) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 115461069619256) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3277117) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 136347495596056) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8855337974269622157364) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 101164465455116) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 1966254) (lf 9298077833243826683932) (lf 1966254) (lf 1966254)) (node (lf 119311441748167) (lf 9150566957436944203852) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 828752495416639524) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 138546787147816) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 112155823800360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 122607492825138) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492541) (lf 91267250585638) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237020685) (lf 109955994943512) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 13690830912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 666607519426314248) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 13556596796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 100617059360903) (lf 85766202261532) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 9298167919530025418806) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 8117540246923703418892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 3375473) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 524328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882133) (lf 1117015860944044116) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880279) (lf 891802893958037540) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 16107044931) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279119897) (lf 1008926169741606952) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555702301) (lf 13288333382) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468831452) (lf 101167015591986) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 990879889489084564) (lf 13825064984) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 136352864600136) (lf 56630687948871) (lf 56630687948871)) (node (lf 1089999768121016482) (lf 93467615510536) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3375385) (lf 120954064437308) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 117658213859356) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 1117002666804314176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 828743703081713684) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 3539321) (lf 5301723143) (lf 5301723143)) (node (lf 31339638464533) (lf 927840484519739432) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769369) (lf 1004392886252634124) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 990882085760368676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 1080987066810892384) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 138550143057966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 852063) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023647) (lf 972875383832248370) (lf 2023647) (lf 2023647))) (node (node (lf 1826977) (lf 100061195714584) (lf 1826977) (lf 1826977)) (node (lf 1035941177416278150) (lf 14362001492) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911047) (lf 111059801817096) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 129755928952906) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3277107) (lf 950376) (lf 155659)) (node (lf 10805813393) (lf 1135017065582231576) (lf 10805813393) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 819750795330633774) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976939) (lf 6125057699778824273932) (lf 7449976939) (lf 7449976939))) (node (node (lf 900799099506311300) (lf 3277149) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 918820090991345692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076821) (lf 9298122893429356281928) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679219) (lf 7305658340891777351716) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 89620667334684) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 113254932676648) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 12819152934) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 120957419880486) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 10469212184) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 136351656640566) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12986944728738600517664) (lf 7305541231908302716936) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249018081) (lf 129754720993336) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 1117010363385823256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625468941) (lf 927840484922605620) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 8707691942095406694412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476885643) (lf 3342691) (lf 11476885643) (lf 11476885643)) (node (lf 1966224) (lf 1134992876326518812) (lf 1966224) (lf 1966224)) (node (lf 119311441649815) (lf 981897974504915022) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434528969722038816768052) (lf 8707691955289546227748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 1117004865827602472) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 1004418177973239864) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 7969822195638356869162) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 117653515862040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 14630469696) (lf 680003) (lf 680003)) (node (lf 876611) (lf 90169080578056) (lf 876611) (lf 876611)) (node (lf 3244301) (lf 14496235580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 981870486713860124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 1116994970222854202) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 90169885884436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112710479126669) (lf 3506545) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538930286643) (lf 688168) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348761) (lf 9150566962934502342742) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577650871) (lf 115459727441956) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279021593) (lf 1117024657037197352) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556701) (lf 1004423676470984774) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 972875381952970802) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 15033171992) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 117661435084876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 7969822176946659196936) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 7748542346939895201862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338247) (lf 3424597) (lf 40133315338247) (lf 40133315338247)) (node (lf 10920940896786378424328) (lf 136349911810076) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 102158438020456222074355730) (lf 1117005965339246656) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 81371645575188) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299813) (lf 1008905279020367912) (lf 64325524299813) (lf 64325524299813)) (node (lf 136904298930391) (lf 122604942688268) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 765703200144965670) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13745439023113) (lf 79170474541072) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260044443) (lf 112162266251316) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520908) (lf 15839518828) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445859000902036996286) (lf 12348522552) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1116994970222805016) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 16643981396) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 120955406614536) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1062960569982451786) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 990910672257384536) (lf 1106053)) (node (lf 303139) (lf 1117004865827602456) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 837768492375031860) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 738667308729532428) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960827576452) (lf 3375457) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452267) (lf 1080949679992602652) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 981896874993287244) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846315731) (lf 765702100633337892) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 1134996726765027356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 136347495432232) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 1004423674323501094) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 7969939287029645459494) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 963856087935844376) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 112162668904506) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 630578721601978376) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 990893080071340088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 125356406513826) (lf 1080987063388209176) (lf 125356406513826) (lf 125356406513826)) (node (lf 130306960629963) (lf 1135006070466052148) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144652) (lf 108861046964236) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 8855446047466539712540) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571270) (lf 981902372551442516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147495) (lf 990882084149493796) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 13423108168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 119852807913512) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 516156) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 118758665027626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 138546786926616) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369609349) (lf 16912449600) (lf 15369609349) (lf 15369609349)) (node (lf 1990885) (lf 8707601867903835865096) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 950332) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 9150548933142830039098) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399366860) (lf 8707610881700160389140) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918820095555379338) (lf 3277173) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 33538661834789) (lf 16107044904) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287332425) (lf 9298167939321234718810) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440393785) (lf 129753378816036) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 98966516703364) (lf 138549404860480) (lf 98966516703364) (lf 98966516703364)) (node (lf 16644513974) (lf 11677466670) (lf 16644513974) (lf 16644513974)) (node (lf 105181121531399715726917660) (lf 14966931530) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105583) (lf 111062620389426) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 819754091852234776) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 136353133035596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941733) (lf 9127297032) (lf 1941733) (lf 1941733)) (node (lf 3522845) (lf 129755660517446) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649227) (lf 7379508363183486566428) (lf 102816082649227) (lf 102816082649227)) (node (lf 133055538446547) (lf 136347495596096) (lf 133055538446547) (lf 133055538446547)) (node (lf 1974385) (lf 909808495569223700) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3359103) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 918834384642424872) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007638) (lf 9932890132) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905708208312) (lf 101166210285606) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 84626873552489231146975240) (lf 810727101253877776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 119858847760436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232406172) (lf 1826932) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067553) (lf 101162049568824) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 113254932676632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477229061188665352) (lf 136353804124246) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 62129454243881) (lf 8117540244724680163336) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162411) (lf 120960372670546) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 120954064535644) (lf 1138823)) (node (lf 1351843) (lf 117653516222488) (lf 1351843) (lf 1351843)) (node (lf 981897982156300426) (lf 1008905279020466228) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906726059) (lf 8707601870102859120652) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3490145) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 8265042150715703230492) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 8265105227498765598796) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867123) (lf 7969795170742057713700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570207763) (lf 119857706909736) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 963880277192015912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 122606955954218) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 972868786762481702) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 327704) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 131953878499386) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 666607515668217864) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293443) (lf 972886377069330492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 1135043453861691416) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 100061195796534) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 120955675049996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 11677319208) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 1135024762163740756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 108862657576996) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 14362632278) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542185) (lf 138546787287080) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767885) (lf 122610311200828) (lf 53332555767885) (lf 53332555767885)) (node (lf 140754468946156) (lf 11409457194) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 121506840682637) (lf 12482723864) (lf 121506840682637) (lf 121506840682637)) (node (lf 15302459524) (lf 117661166649416) (lf 15302459524) (lf 15302459524)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 118754235842620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 109961632350236) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 9298239979323086733370) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 7969795161945964691476) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3375481) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 819754091852234792) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972287513) (lf 1826879) (lf 48933972287513) (lf 48933972287513)) (node (lf 66528306077785) (lf 972867686445547556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838675991) (lf 123156241842260) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 117659421818926) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890977949) (lf 14496292952) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 120958225186866) (lf 2056431) (lf 2056431))) (node (node (lf 1319067) (lf 1008905279020367896) (lf 1319067) (lf 1319067)) (node (lf 127007083520135) (lf 123159127523406) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 74774575808520) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 115462277578826) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79790579942186610048679940) (lf 3211609) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064422562) (lf 9297969746852769595420) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113170) (lf 1117024657037197376) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13577380161132323242088) (lf 9932963860) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 101167217918116) (lf 1080963973643681832) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794139) (lf 860288694903832612) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 11140562982) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107194376) (lf 9664200720) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311931) (lf 138550545711156) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 122610042962008) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8707755016679445807160) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 123151745286168) (lf 4362346525) (lf 4362346525)) (node (lf 14564270217) (lf 136354072559706) (lf 14564270217) (lf 14564270217)) (node (lf 62129453998121) (lf 990866691792273416) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 120960775323736) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 129757136912476) (lf 155653)) (node (lf 4362346513) (lf 963880277192015896) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 136355548954736) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751488355205487591464) (lf 6789068428839538032652) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110510650499207) (lf 3539291) (lf 110510650499207) (lf 110510650499207)) (node (lf 25841409253391) (lf 8855274910680699322396) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 1117002666804412488) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541484) (lf 972858890352525332) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1224996691971784712) (lf 10940022812) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 1135009369000722472) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 14966620196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 8707773021182350671910) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 7379508356586416799760) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 117659958689846) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 6051162634893771505672) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 118759604551736) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 138546787287064) (lf 55528894308389) (lf 55528894308389)) (node (lf 59929625469003) (lf 918833285667848244) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 7969822179145682452492) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 16107552912) (lf 981870486714220572) (lf 16107552912) (lf 16107552912)) (node (lf 135804250415315) (lf 9298140910026889052236) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 101166076067876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 963882476215304232) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 12819300408) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1062940779310055462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 112155286634520) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 13825065024) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 6789140484234552836104) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 945866977925742652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 900805692213231644) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 918836583665762362) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 972854492306014220) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112710479093899) (lf 3441009) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061900174174208146) (lf 13422362664) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603545) (lf 1135030259721961556) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880247) (lf 111061680865316) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 16644333688) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953443865) (lf 1135026961187029032) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 14966898758) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 7969822200036403380274) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084556) (lf 688152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 47834057990151) (lf 138551887888456) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 97865662087176) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 129749620686908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 119857237147676) (lf 57727112224777) (lf 57727112224777)) (node (lf 102157552558725185994768402) (lf 112155823800384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 9932603412) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 98961684070440) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426767385) (lf 122604942229516) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643491687329514818043960) (lf 1062939679261524004) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642887) (lf 1135039058432458864) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 102266661453876) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890863261) (lf 1826920) (lf 123709890863261) (lf 123709890863261)) (node (lf 2023615) (lf 990889782341763122) (lf 2023615) (lf 2023615))) (node (node (lf 1269911) (lf 1116992771199516696) (lf 1269911) (lf 1269911)) (node (lf 1035945575462789254) (lf 14630469716) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911015) (lf 909801898499457032) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 13556940874) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3309875) (lf 15838642284) (lf 548875)) (node (lf 15100813469) (lf 112155823800344) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 963865983540953134) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255283307) (lf 6272631652368769122316) (lf 8255283307) (lf 8255283307))) (node (node (lf 900799099506311300) (lf 3293533) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 85767544635420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 9150593976835685220424) (lf 64327403610133) (lf 64327403610133)) (node (lf 7718199347) (lf 91270471270436) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 5637668904) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 14966636582) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 11140923430) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 837755296490422296) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696718364) (lf 138550679928886) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 106390194929471084095537184) (lf 7453115184498247565320) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 12348981304) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 1135024762163740696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14832738507) (lf 981883680853753908) (lf 14832738507) (lf 14832738507)) (node (lf 68726792478797) (lf 9395732492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624369291) (lf 3178857) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1008919572671791182) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434676543674628493180980) (lf 891802890870947876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 12215148598) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1135019264605519912) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1004423675531460664) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 11408998442) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 123151745089560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369609417) (lf 15033172032) (lf 15369609417) (lf 15369609417)) (node (lf 106994141370981130044981282) (lf 7969732104954111623176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 14764703804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652258) (lf 1008892084880736284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 918836584202731578) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 7969732111551181389844) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 702640716170477700) (lf 3539313) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579237) (lf 14362001448) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882121) (lf 9150593984532266614870) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 118758262374436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703378) (lf 119857706909760) (lf 98966516703378) (lf 98966516703378)) (node (lf 136901614297269) (lf 1135039055815114792) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718491165) (lf 122608835002438) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 990889780730888242) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 16107044888) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 119860458373196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8117396129536604045320) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8707773038774536716358) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 22541666164743) (lf 22541666164743)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 117653516222528) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299797) (lf 1080962874132037672) (lf 64325524299797) (lf 64325524299797)) (node (lf 136903762043081) (lf 1004392886789505044) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956054201) (lf 8707628905994274553894) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759285257) (lf 1008885487810838544) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 113261777895476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008927827197264028) (lf 950335) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105473) (lf 945857082320977976) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 1135009369000722456) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 16912449620) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 9127657480) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309863) (lf 111058459885642) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 8707854113463434182744) (lf 1138821)) (node (lf 319523) (lf 113255335444504) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 9297996781644673400884) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040960235) (lf 90169349013516) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11745419407) (lf 1116978477548437532) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726248130400632852) (lf 1008918473160163404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315699) (lf 93469494558756) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 1335336) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 138546787123240) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 122606687518758) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 8117540261217354580006) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 981870486713761816) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 113262180548666) (lf 516143) (lf 516143)) (node (lf 123709890961569) (lf 8707493781512778776584) (lf 123709890961569) (lf 123709890961569)) (node (lf 3219847) (lf 1062950674377801784) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 1117015860944044056) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 8265123228703135580212) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 8707754992490189996044) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42332338626571) (lf 3342697) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617462112403) (lf 9298167905236374257692) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191327264458147414166) (lf 1008923970718318676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 90166933291044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 13691543628) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 123151745450024) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605901) (lf 778300) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067180253) (lf 120957688315946) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 11677319192) (lf 121506572230797) (lf 121506572230797)) (node (lf 15302492360) (lf 112163608428616) (lf 15302492360) (lf 15302492360)) (node (lf 1876131) (lf 738665113464373256) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 972892974139195452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 100066027552796) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998018190) (lf 9150566947541339553850) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 6789203541226405904404) (lf 1957999) (lf 1957999))) (node (node (lf 918820095354028164) (lf 3309941) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538661834773) (lf 16643981352) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 9298276025712291807322) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295481) (lf 11006804004) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 109956800512035) (lf 1237015) (lf 1237015)) (node (lf 16644513972) (lf 109962840309806) (lf 16644513972) (lf 16644513972)) (node (lf 105181121531399715324264476) (lf 14093639762) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2105567) (lf 909824989048946738) (lf 2105567) (lf 2105567))) (node (node (lf 516123) (lf 98960341893144) (lf 516123) (lf 516123)) (node (lf 113812943986823) (lf 138552156323916) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676901) (lf 972852292208787464) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 13288505414) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 810733700471226396) (lf 129205167055019) (lf 129205167055019)) (node (lf 119861130453138) (lf 1008923970718318656) (lf 119861130453138) (lf 119861130453138)) (node (lf 62129856946281) (lf 115458653700116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 99517816152213) (lf 927841584031383592) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221000) (lf 14966489108) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315055288) (lf 8707691956389057855526) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210772) (lf 79170474672144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 123157382692916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1004421478253002834) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 1062950674377441336) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 5637668888) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 138552827412566) (lf 14564270279) (lf 14564270279)) (node (lf 66527500754985) (lf 972852293282758664) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195179) (lf 14093713490) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 129750157590632) (lf 1204359)) (node (lf 1368227) (lf 119852807913496) (lf 1368227) (lf 1368227)) (node (lf 1053955576194228362) (lf 1116991671687970868) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943819) (lf 7969741114352389636108) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 918820091528314908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 9150548943038434689100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306159701) (lf 8117369123332002562084) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570256915) (lf 131952334995496) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 1008916274136809512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 122607492366386) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 990883184466690086) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 98959536488472) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806208975238779568160) (lf 136351925076026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564941984) (lf 81372987424776) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 990900775847247932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 10469310492) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906480269) (lf 1116992771199598646) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873101) (lf 9396092940) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 12080021544) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 1008926169741606996) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7969885242734605287460) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 14631067738) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 1008923970718318632) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057749) (lf 12818645052) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468946140) (lf 1062942977796407338) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506572181645) (lf 524312) (lf 121506572181645) (lf 121506572181645)) (node (lf 15302492292) (lf 119860189937736) (lf 15302492292) (lf 15302492292)) (node (lf 1990891) (lf 8117315064743311228936) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1062968266563715132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 112160655638556) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033483997203) (lf 9298276008120105762874) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584210991) (lf 828743699323617300) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 98960341893160) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426865689) (lf 9127583752) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528306077753) (lf 8707836070477622345764) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1008926174237950042) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 123156980039726) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766861) (lf 14967046232) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 11946229810) (lf 2056415) (lf 2056415))) (node (node (lf 1319063) (lf 1116991671687872536) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 131955220676686) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 7453376393276635529224) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 118760812511306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605864921497911300) (lf 3277145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981793255562) (lf 837755296893321244) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133264076883) (lf 1135039055815114816) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723052) (lf 129752305074196) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 101167217918100) (lf 1116992771199516712) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398278219) (lf 105014366797860) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 972868784883204134) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 109960827043856) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 12214337590) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1062972122370768988) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 891813889074315320) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 131948912050200) (lf 6509830173) (lf 6509830173)) (node (lf 118760746303624) (lf 138553095848026) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500509225) (lf 1062924286098735112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 14496366680) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 14764900444) (lf 90119)) (node (lf 6509830161) (lf 1008916274136809496) (lf 6509830161) (lf 6509830161)) (node (lf 58829979607051) (lf 138554572243056) (lf 58829979607051) (lf 58829979607051)) (node (lf 108807751488355205353373736) (lf 81373255860236) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110510650499205) (lf 3178845) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810471) (lf 9150422815860589019164) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 8265105225299742343240) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 972858891157831700) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 837759151358033948) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 109955995140136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 105014367158308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 909818391979180070) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 123157516910646) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 6789032397843495747592) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 120958627840056) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 729663413244969092) (lf 3326269) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10773132748219717271556) (lf 981902372551442456) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 51132458688525) (lf 8043699249423435006004) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 8117396131735627300876) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3260771) (lf 11476787339) (lf 11476787339)) (node (lf 16107552912) (lf 1008892084881096732) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748119) (lf 9150593979034708475980) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434676557187077582389332) (lf 7969822192339821985828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 12080021539) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 981896874993221672) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 12348809272) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 828755793951522858) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 113254932480024) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 688192) (lf 581699) (lf 581699)) (node (lf 942183) (lf 738665109706276872) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 972888576092618812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3162443) (lf 1220741) (lf 1220741)) (node (lf 127005338427527) (lf 918820090991149084) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 1008908577555349562) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 76973599424524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 13690830888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 1117024657037197396) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 7969903257133114802212) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 16912769148) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 1117015860944044072) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556749) (lf 1004418178912763974) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 828760195756130354) (lf 1056887) (lf 1056887))) (node (node (lf 990878240020267148) (lf 14362001432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848834) (lf 113263388508236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 828737102253850632) (lf 7315726437) (lf 7315726437)) (node (lf 3473689) (lf 7785480252) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 123155772080156) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 1117004865827602496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 972858889278554132) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 963869282075574312) (lf 64325255864341) (lf 64325255864341)) (node (lf 103972048137830297584173128) (lf 9396019212) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445145505848) (lf 90167738957860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 9663873040) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 12080119860) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 15838576703) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 97864320352306) (lf 1958111) (lf 1958111))) (node (node (lf 1269903) (lf 102258876825624) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442438) (lf 15033172052) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781959) (lf 115457848393736) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 8117540281008563880010) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3326259) (lf 972892975212986450) (lf 286739)) (node (lf 15100813457) (lf 963882476215304216) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 819754092523339828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 6567779557548658819084) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960357789828) (lf 3342685) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745452199) (lf 981870486714056732) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 9298167929425630068808) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880275) (lf 8117315080136474017828) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 1008895937198424092) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 123151745286184) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1004418176765280294) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 129753513033766) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 85766202163224) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 12482773050) (lf 532543) (lf 532543)) (node (lf 12987084341976450695200) (lf 76974940848136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1157563659344281824) (lf 972878681561825336) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1008926169741606936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906480331) (lf 1008905279020630068) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930637) (lf 972854491232043020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 8265123215508996046876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 1117005965339295822) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 11006345252) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 12483584058) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 1135020364117164072) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 105015709335608) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658419772) (lf 93465468174378) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 131948911853592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758963845) (lf 16107044928) (lf 13758963845) (lf 13758963845)) (node (lf 1892581) (lf 8117306057544056471560) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 852028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 1035923583015338118) (lf 1134992876326158364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 9298077849736501100602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399416012) (lf 91269397528596) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7526974222789667537028) (lf 3178869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 14630469672) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106505241) (lf 9298167937122211463254) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 123156241842240) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416630964) (lf 1135043453861691432) (lf 12416630964) (lf 12416630964)) (node (lf 105181121531399715726983244) (lf 13556596799) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 97864319991858) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 16643981336) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 123158993305676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693605) (lf 828737106011947016) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 118760544075846) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209159) (lf 3408215) (lf 40133852209159) (lf 40133852209159)) (node (lf 10994736874783047434250) (lf 6862999529118679597084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 119852807913536) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 8707754996888236507156) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3506557) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 1135006070465789992) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 122605479100436) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200477912) (lf 801731997163995174) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 48929945329673) (lf 85771570872336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998078634) (lf 12080283700) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135030266232520860) (lf 1564788) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 972878680487854136) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 109955995140120) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642343) (lf 129751499767816) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 1062960570519355466) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1062968266563846232) (lf 1204357)) (node (lf 352291) (lf 963883575726948376) (lf 352291) (lf 352291)) (node (lf 120410282221707) (lf 918833285130879028) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 7969732107153134878732) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3440993) (lf 1812045835) (lf 1812045835)) (node (lf 16040452263) (lf 1134992876326354972) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262711230484) (lf 1117004865827668044) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16309182643) (lf 801730897652367396) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 112161125400616) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 918844280247222312) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 11409285162) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 972868785957175334) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 1008892084880637976) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 12482936890) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942040) (lf 6051198663690790535176) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260675) (lf 1062950674914705464) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1135030259721961496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871693) (lf 9298167918430513791028) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 115458116829196) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143932939) (lf 3178861) (lf 42333143932939) (lf 42333143932939)) (node (lf 133602945179827) (lf 9298239962830412316700) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061571222) (lf 1080981565829988436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 1062939679261163556) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 13825761358) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 131948912214056) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 1826876) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224653533) (lf 11409358890) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223348365) (lf 12080021528) (lf 88521223348365) (lf 88521223348365)) (node (lf 13691846788) (lf 113263120072776) (lf 13691846788) (lf 13691846788)) (node (lf 1925351) (lf 747672308961034248) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 115456506216508) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 102265050841116) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 9298140900131284402234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 801722101559345172) (lf 7584211051) (lf 7584211051))) (node (node (lf 918820095555379332) (lf 3342709) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 64325524299827) (lf 16912449576) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287332377) (lf 9150666047623862812768) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621122665) (lf 7969939285930133831716) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910035) (lf 119852807913507) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 112161863598126) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 14966997074) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105535) (lf 115460666966066) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 900818886352863256) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 13825114190) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 990866690986704904) (lf 1876133) (lf 1876133)) (node (lf 3440927) (lf 972886378143219782) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167022219) (lf 8264952078723155656732) (lf 129205167022219) (lf 129205167022219)) (node (lf 133055269986450) (lf 1135026961187029056) (lf 133055269986450) (lf 133055269986450)) (node (lf 70926084186217) (lf 118757188632596) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3408255) (lf 13892968591) (lf 13892968591)) (node (lf 101716973625493) (lf 100061195714600) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570696) (lf 122605479559188) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140754200232120) (lf 891803990382575654) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 84628054252196339615170568) (lf 1134986279256391696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026805) (lf 131953475846196) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 1004423677276291154) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 101162854875192) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 117653516058648) (lf 2214830105) (lf 2214830105)) (node (lf 13490512009) (lf 123159932829786) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642313) (lf 8707836055084459556872) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 129756465823826) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 123151745450008) (lf 1400995) (lf 1400995)) (node (lf 1053962173263995018) (lf 900818887158333492) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040943787) (lf 828739301277106188) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 16174669969) (lf 8043699236229295472668) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215151126) (lf 9298122895628379537484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 801730900605157412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 138546786926627) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1117002666804314152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 14966734898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558109) (lf 990883185271996454) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537051025429) (lf 100059182333976) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 138550948364346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564909216) (lf 8117233999950018412552) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326211) (lf 108858631045180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 810733698323644444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 8265042165009354391606) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 129751768203276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6863008549520194945170) (lf 12214255656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 1117012562409111636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 891802893152731172) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 15033720928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 1117010363385823272) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767837) (lf 129757338239036) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910172) (lf 93466273841194) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 720662262378037388) (lf 13422362648) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8707610875103090622472) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 118755041148988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 113260167282716) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 963880277192015936) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286629) (lf 900818886352863272) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769417) (lf 14966390792) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528305946681) (lf 972867687250853924) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 1080983768276009050) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 131953073193006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733389981) (lf 14764728412) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 129754318340146) (lf 2056383) (lf 2056383))) (node (node (lf 1319055) (lf 100059853537304) (lf 1319055) (lf 1319055)) (node (lf 1035945575865450695) (lf 136353267253326) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7047274535) (lf 8117459179931387346952) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 120959835799626) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944578863022218) (lf 7527109337371195686940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327403610195) (lf 1135043453861691456) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723048) (lf 9933062164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 10939924496) (lf 18143082815497) (lf 18143082815497)) (node (lf 828761849185206420) (lf 102258876825640) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 50033349713947) (lf 122606552842276) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 91266444918822) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378251) (lf 9664364560) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860085) (lf 109963377180726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 122610311397468) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 111063023042616) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 136347495432216) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 74774576168968) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440943) (lf 129756868477016) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p28930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416e1cc905aa25f016c851512d88721942895c1752253225c3e2c8df0f89093e2f5824e8fe3237c3f84819903221d644e8874902b237c40a5127831606fa148c291014e09f2892c7bf11a9448e2f486f0915f174c45751218c7619042e1511f80c617ac1f3511d84421c2438182c6a23703cc0778026a23315dc3c0858ca22f1e0426b853f0272267c852910ca22b43f434251138e0e158439e51118a7e4152887c21b0076439c2d78234a21b07ec1bc910b830206a2884c19501ce07ca883c7790af6441422d887f110223d4476889310de431c0e6849e8fa720dc3e9505584124152882c1850e02116c28251038e120dba13ac27506dd16462bb8590a20300f41dd50ff89ba13542618a28a1fb198c33085c29343225c46ec8df11b9267e2bb81fd0a7e163219bc33721fa2684199899ea1fb0d2419c8af0866f0d2c19b834713bd36266c490fd034a069c6c150fd9b3e06846c84d899b3636240d18dd6a1f7015c87cc039011143d6147827aa197175c8654afd8d2e43d24f2cafd13c92e765ce8a6aa1ef160c36383d7097143d60988476a0ab15dc3c0858d212e0e8a5cecbb106f22e7261ec04320a90dc61cb83708ff720a43fd4b13885a0ef257ecb13068a0cc457e4b1396260cd461e49ff80920ef24f2c9e513620cbc4ff50f3824e11e2878d0e321cd43be01c814b21db007404450eb8b0615fc27950e9858e009c139819306e5439e02b8250a1cb16042c18472a1c717a42f2876a855f086415750e197e6116c5fd50df824e11da86ec70906e1436e2ea8234916722cc3d3c8910f4d436601c808ea0770c840b1808e8ffb40ec3fe40db81b60a3286bc20b0ad2434a1b9c39706e543561cb870906e5434e0c581c4991b1894057827e8cdf19bc33585c2983b085c04c82708b3f1e342cf4c1189ca321a4eec4d10996133c6464327864e277460e8c0f0692304260ec331067230724eec32713ba274c19989d4a05f0ea4309902f21a3085c04e8270846f175c0248236a19f046c01a82ef090e4144866d04d02811efe44887be8463010411847c190521f02865c049046940a62f59028a1931d7c3ad8759048a0c8c0f6829c848f1d7c3ad82470539431e26a858ca18b1dd41d050c38aee1df42c750c18b9a00bc83350bf8b9a1c9c31b50bd8b9e184410b809920d609bc85dc7f30fb942e6345848d0232050415788070f7542de38287830ed542d60b7848d028142ce04e826e900f239440350b1979e18bc60142f784360bdc0228236a15f03b4089447b826211ea183c393060d424e1c79092a15b017407b83e6849f08740318297049d42ae1859028a153160c3298027030e07ca853c82b03df23d43fe41e183c207bc08950a5912a1f3e47687ce8e0b1c1406bc7030b85034e069801501ad428e10e824ea143029420e5029843a40a284fc7070ac21cfa84ec65d047a0a32229c58501ee114a84dc0a5083d42662bb82092126163c84bc8331137227444d5095808208d2849c2090749424601f8743004d423e380818506c142361cb87110cc21daa845c581072e1c4c3b541c98d2e04c416141c7838e076c0e4506f8b5a41bc31b4c39868a0cd461c50898b9608b2843c5e100a20f32842c0ab0b7616dc1409083831e009a840c25720ff08ac83ec07d0f4b1f7c47387a4a0f704340445079833613ec38b85708def1c243b546f38dee1d44379507791721f8283ac86d11ea1f0a839c265045541c62d6906f916e2394450506d8e4a123c356506b842600cc11750698c1e18ca833c21320cb0bac11750638c2218ca45cc8d911714186175905f8e4e1ab282ec19b0295416e3658167063d416600d80150119415e2d9905588760ef2829c4870236050a828c5d105de08ba827c6cb02ce12da826c7e30f7b23043de4847908e23943d4504b80860ee2408c15b0d6a05e437381538f922274470414d8726056435b83090dce204447a88da8127054c00b814c8123024c00980908c7315fc2cf46358c72168c31a50498e860522823c60f084a18da822c625015e1072821c71106dd41062d28600a07f028c147827c8e87048c09081f288a719c422947418e821d3c3a147ef8b0a114a3d0c7a10fdd21064488840a07b1d3433f88f3207723d4461483991ca211a3c9c793107140e641c88e5115940de21e8ed28fe723943f94863915a233c81947998f32218a81ac5dd079522be21c83bc8f2b1e5445750338c06169c353480b8f32202a41dc795107540c610d82f7046140be206879d8f3a1fe2427c6371013211c47288b68feb086c1184151824a05423cec79d109d1fae3f588e70fe908d610d82348fd323943f447f7901223643fb4239843608e23dac8c90f69194e0b08165004d193e32985b10c9d40b60b1815f004d40ae383818d0a3d40a6031825091d3207447a88e887470e3c1d1432d814e0a441404327864e40a41a1832d13bd40a61938c3d065627fa193c33f064e0cf44f2502789ae135425f8a2aa04b07740f281c4994f284c65384cb19393a860c4818d083d0b360ef81e7038908ae109822a8597409416590271d720b347a741718dc205c450942cb85c20b2c16f8ea0a04f0b441728e96a04b3d0c75282d31ed540860219020a04700fc0a84e03a0464094015802f1c0540968118d970066360a811c02d006200d46c2502188620ef280fc2090741) (ReplayFast.packedGroup 6 0x1a128ebc2611d9d47564408894a3a708342b291aaa3a30e8c0d591cf8fa220ca89fc787227d42a643688930b211a4634886cca13b031c854480b90161e5a3fec65d213a1ff433e51cd830e062401351cb82b205e242ac88110a9230e461867ca393062c86a51c7a25205ea8e2c7af117d470e361876aa38310048dfc65f088d46f6348876a8517197c1454239808a08e28ddc60323731e543ef51b7906646d644d8590a3671c441b951b18f2246be3ee822ea2f30e1c8bc51ad8a8a1dcc2c751ab8f1a16728d4c61b04f5469e3ba91a58746468e39991a191a620b28cfc871094145461049150a283450433e519d8b2244a40bc519b80860eda8c1c77f230546663c385632285465e38084010a0d46561d09193a27a05e28c8d02d0641463e0728448a31b07ec2a29150a3171c4c2915189827205d28c3c6b9230b0574250514d8cb645328c1d15b228a19f23e9c7d311e146060c28506a2ff015c851517d8ba60ed28bdc15b02f145e63ba83a2a2ef17541195175831a14828b9c077020945c62f583e4a2df079c089516d8df6141a8b5c2651bdd45a641488eea2cf173c8999165a0ee18da8b1c20d0aca16728b0c1970e2614828afc3d108a145763b084b8a2b707ec3bf83a2a2b3156c2ce51578cce1a128aac7b7106544fe2b3913ea2a71e041d150a5a14a06aa8a8c7810746453e84b858ea29b0374223514b918e19fa8a4c0a501a9451e32d83c10891451641a88cca287083c2ce5141a212164289fc20d0b3944f63e48832a277060c37d913988b6141289bc58f2213226c46551078cbe0a323dcc1050f7219fa882c6fb0a0943d646988948383032c0e050f18802140a874c20d0c711fee3fd87daa19f014c02a81f2a18f1e6c3ec47b98f722332862c66508a942e600d8088a16b23042d650b38cca1a1284cc3d10971422606e81048feb00ec3fa50818a8a1632836c1310d2e0b12833c6b90611418611090e8a067172481950518d6a441a81dc399207540fe10e90f0a06b086485c502f805e4202408c4d11021218e2e48862a03f00b485a49e58ef2431a0a6c339029923f62e6906c91f7174483048f9871e426247bc581221123d62bc910484eb0e6c13a48ed813a40ba475c21d21e9036e1ca80da866f0cdc4f248e7871e4312472c213219d237e30990b291b30e9c81a48c9806a414244ec5d120cd224610990889107087c81f42278426089a1d2c38f07490a2e1ca828a84e3085c138426f842e09ba208c3a90821163e2bb858e878f0e9c1e343cd874e0f32184c3930611090610a8240847f085411f428d872a0a32206c3a908190d7e1c8835e85130e54144422d842608b2114c213045108be109822e856308641584837871e407a1d0c38f07410e7e1c7839e873b0e3c1ce44678756119a1e4c3a707910f2e1d383ca879f0e9c1e744638756118a235c3ab08d511961d584648a0f15e428344478afa111a281c5790a051f5e41b87d6906b20dc41a481b906e206a402c83710091f2e41b87ca8f7320dc3dc41d9913a07623e8c89d0fa1216e44e885a9053227444147b7913a1eda3e4c89d0f9100464148010904f20a441347e790521f9a3d7c8290f5d203e414880e8f3722443cd488d912222323d6c8910f5921964488864918f2324463485991922162400c8c9100121ae46f886a90e3237c438484591be2112469c8ed11d522064768880903f23b440f48a791ea229a3cfc8f50f3d21fe47a887e90db23d4436485391ea214a40ec8f51039230646088d291172304445487d918221f2411c8c11045222646c888890972364425482191b220823d5c8d90f5521ee473887a91432394450479191ca1e4242ec8e510b91d3647e874c91e723dc3a648ab91f61d32454c8f90e99229e479874c8b5b229c2d648a5914a16b2451c8a30b59228645085ac8fb722ac2d647d9915216b20ecc7d903b11f5e3ed81d88fab1f5c0ec479f8faa0762008c79f00211e6e3cd80108f2f1e5c00847918f220042832c2130b9a419289ac04707790d861c8836086c70e441b145098af21422282c5790a09127e2bd849e893b15ec24e44a18af61282224c57d0891102e1d4840a881f0ea4207440987521022234c3ab08d116362bb858c8b1315dc2c4458b8aee162a148c21f052144661049118a2070e5c881459f8afe167a873c21d21cd43761cb90dca1af032c86b50ab8bd642aa118c21b0461434610390c2a1271e0484942478c264342079c0f3048d11ee34b847aa267173c835508f8722423a843c3a7210d415e0219056a0870e5c821502b8ac240aa818c04520610a761cd829c8467086c11944578b0a115a13cc21f04f109f610f827c84f7087c13d451b8b02146a228c58508a1113e2c2844e88ab161422a431d87320c72190c39906410c8e1cc832286eb0e5c1ba436f872e0dba1b6c39706d9094610e8250849b08741264253843a094a13fc21f04fd0cb610f832c857f088415f42c384420b0a125c21d049512ee2c184ba8973160c25c44b78b0612da18dc39906350c7e1cc831e858f088416342c184420b02162c22105890a0610f82808967160c25944b58b0612d22cdc57f0b35148e2c085228a3f160428f451d8b021472290c5810a4116662bf85988b2f15fc2cb459d8afe1672898c5d52129323610f8c8c846f086c11b504f8b06413a0e4c2210391)) (q (ReplayFast.packedGroup 6 0x171464143c984260f22641ced1096b1a2408d821305de23243ee87e310ba230423386ab09321b3c27a43c7897a11641e383e50932413c6c984b51bfa320c80e4d939c8e364c641c16f190512d608d8db102de12d26d8c11b19063b9c6d88de5a19a44ca6d8c2c905b20b0c7b34c8382361a2423388670f82050416482dd05de0b0c74f43c7878e3afc7ec8de102de23921e3c11b09360f1c1f684b59bfe36c434484578426119c1e4d2b711910f1e24d84bd08b225546408c83140605bc6fe8dff1b62364c21483c70fca23221e3c49b096612d43b081ed078e10745018e7302de37921e3c8651082110c22b83c9078e107c00485a709f611aa980c7590ea21cea925c6cb2495213e04d860f0852213c2064821845e0e2c41087e0a5fb047c16982b125fa08ba97fc02101a94bf640387dca3a307ec8e852fba57a22aa97cc09505014bde00582b0a5eb186432852f38e2e18da978c37b16cd238e41a88e298af315c62c852d15114bbe4208824a5db1dec37188e3106a0e92975c77b07494ba61c38b9ea5cf00fc972c12702954b8e3f4823ea5c3006c06852df802e0084067505f890e1a2482f52db8b6616f432852b38dba1aaa21bc43725654ad627e840e9a174ad4685843d0ed21d5c34292da80070d6400152ad8bae4252685cd0b24ea078495652dd8bba180296dc39b05451f6642087d8a5b316dc32852d7802608d2966c7a725994b5645a87e704514b4e08f8790a5a316bc2db864ca59f0494163527782b6491c0a9817495b749dc56d52cd809e01fa965c013003a053a964c09901794b1e1cb839b258b18940578280a56b342c1cc839b256a16bc12651ffa3fe180a920d1b90c01326e30888a09423284464d9241141d329e00b83bc9423126465384c909a2284295ad2b51a154b0e892901ea583172c8dd8890a57f1e0429488f88f4b1e9411552bd8afa03940ec52bb8fba1f943c887bf016e050a95cc7dd0f26236295bc8650fc94ad61cc839b077a004c125504d806a0b8c0b6904ca567186484d52b18ba60ef2957c3f722014ab61cd82a0a557016404751cfa39e06a2954c09b254f1f943d680bea54b17741e352a380b20f92950c09d0c26103a94fc09b017d4a7636d848d0d554a6e1c08b8ea5331f8c46086a8a52f10f41de529582621a5c16346498c321922949c03d07714a4602183bc900b22e4318474d8f5602f2002c43d0771000e001800504e21fdc15842898cba0a24402874c84f709ec13c85b1002a08d2947c2a322621a12946c397073646a2945c141224a1aaa60ac37918294a2604c80bea0470d6460ec61118391eae3d587e094f706f481148199032495a537ca7114de0dec53d504d8282413444852878ba610e41da528587de177402783cca507128c86f5281824e053a93fc3fb220149f6117927b8d5623043f152798d161aaa93bd277065e0cd44ea5277933a0cc456e527587320e6c939c057049549c632e867ca4ab134492a526f87221bf445351bd88de12ea34ac69523791cce37e8732a4db397c7c682ef1d4949ae3c69142a4d31d4425c5219841e167a8dfc0e5237d081e10380dd24321642933c0cb04160712932c1970e26147a931c0e701d2009a930c78b0b3545568aa83a4a4bf060437e8360a4bb1b24191525b88023f7a2cdc20d0b3549661078638a4af1ae40ae8308a4ab056c35a849ea4a71f9c3ed42b5a05a009c15a831ea163196c33e50918146087c84850a5a1622ffa7cbc1fd030614b4852858c98230ce40ac86b7061128a65148f950dbe4072514c6db0dc23e5a503c4d109ba32d24eec9dd146a281c2668a2893bb27746088ccca4a330045df84e5139548e691c8a2309a62822515c8970b2128165158a049c1306940d38e08a49f493c5fe852d14d9493e295854514c949362fb8b4e94571384515524b82ce12ea8cec2032339492629589989913080c0bc4a05a49232242718a04a49313242658a08a2f7080c8bd4a2b89be131c51552478d6a1b8a922c15902b62e12921c187037d49062718ca6a47f04bc09581f2a47b18bc604523b838a434c0c4827e990b138426b8c84a473137c26a8a02a46f1de410184e3233948d61cb818b03e50f5607a866507a948ce0c58372a39701d48e552318a7a135c82a522f8ce203dc22a430782ba0c1a909c2c924260b2a916c047029d48ae05192298c3609f28a9c20922a5489e3809180a44b062c86e522383ce0a441b948c3914e230a910c0370199487e0268240a43b01d40bc521b8072022a90cc447242f216444c521582b6076287ac53d040643d2909c125057d48460b384b8a1eb135c2c690f50e61483e40d874ca41b075c08243078d720c1a905c417032a1482903c413240d467e8cf8856a41306440f952078e9e1d4c29081e70fdd315637e86fb18a9481602685df218d480e01f80cca403079c29051ff8f2a228a8fcc1c7059a07148fc8112a3fb135c88c51fb841a46aa8fcc039010a47328fbc0ed0cca0f4422a51f5a3260e928f9c043115d47c63a1814ea3df00e48678026a3db00e48f5d0cf011147a601e83b6a3cf1f1441783a4a3b31e1432291d8a38f07f426b8139238e267a8f2c6450d09478e01c814ea3c3374c75782651f5d477e438889687ab0f5422a51dd9bda36ac12c8dbaa3b739f480684871fee010c82b83b709d211ca8ecc73f0eb6) (ReplayFast.packedGroup 6 0x126404d84f51fd117d6132802904561f7441c80131fca02d47ea844307c501ee13280290b8a08ac3f088b90fca1eb43d387bf0fba21743c98487090212142d885af002a004c20f841d088605ac03d86010b0213ec08d90071ade40047ea851107ca113424c84ab08d607cc2d485950c5a04fc17185f48c5b066c05c92f30ae501ee2d88015083a107c08d848709021214014801300f6180409f81a11f6518062d7816d0beb16048038d6f20023f547c685110a1e0f94226844b095612a40f9876b0b2a17d203dc13b027a01ec00380ba823b16c42d7901d1dce391c6ff8db102390d8e04d842901790476009836322661f7442e87e90426046c014801507560474791804d0f22026404d8f3f1fda107c27d8601050608fc2d385e108d63f6424c83e48c03005413e411d802604721b1c2571e4604768518283051e42f479f406f80de39ea04bc3ab023a025c3c8406f9b3a1714703806f1cfa39fc2d885c50b5e0d8c72545f58dda13e21b1c3631ce117c62b5818d0ae510362b58573079306342914363883e1074132822b0fba1e4c221816b090611fc34483631cd90f1e27c86bf09e10d8e132822b0b021f8c46083e5089a33c473c8e770a2212ac0f985951cca13e417587270d9e1aa2184c78309f101be73e8e4b0852183c04d826504561f743f287e110721eb445c840f017e18dc27d853103361c5c2b88e7880d700a400a8013078e01ac0378e071cfa16c42e285af1c9639fc132822b0fc222e43ee821307561a241848e710c1e10a445086330be23202184c68904ca08ac3ee885d0f26107c20e84fb088611a4231800909320f9446c8e6c81c30b6c72c40b58136183c206406f9b42365c6d18d830d1201bc89987e3118223ec6cd406f85d6366a035c5b10b8a16bc0148017002a004c05a806b00de36cc6c280b78c56369a037c68902360eac10982ef00de36541e4846708d2126427d83e5083e362c6c685dd0c1e13f42d68d9111821ef435690530e2e066c2b8406f9bde0bbc344811b096a44cc3ee87e50fc621743df88c108d2414c356929d11fa13ec0cd87170ae237ca035c689023616cc2d885c50b5e0eac407806f016e084c1778265045a1f743f287e310ba1efc3d688c108ce11a480f90530d5a1aac24c84fb0336068c38b86cf09ea107c2b8901500d63f9a05bc689023616c42e285af07563a6410c82dd01c21efc43290531c2e0fbc0278c81016e1e6a0b5c5dd07de013c1e540e191aa1a2494e86ab0d9e03843dd885d1c01038646a86890d561b4436e86cf1da61ab438c929d0c56046c1d59053028206740b58d930f323a644068219055e0ac407085f50bfa16b43168c8081c30d5c3f680e10bbe013411f85ad050618441408e9481c31fe41848813102e207c40083630c2202642d6826f0f2e1764070828c80df17142d7806f0c02099c12f87a11d56384c74847a184be099c2e2862b1c3216bc1288e888c570bb482f81a111aa1efc82946018b5e17140378689023616cc2d883ab1c1e0b2417682e705861e844218867116a119c234849909f60f9420f8ead0bba0fbc02783cb0c02255464084010fb618ac76447a1860a1e846ed8e199d120c2c7514e1788ce12641f28eba9c1f16bc2e2806f0d12046c70788cf11aa21743df846720a612640d08b1907ca0fbc7564e0f8b5e171403786890b624a7435586cf1c02219c3e090531c1706847574e018d12046c6c9c46708d2126427d83e5083e13d476e8ec71d7a10a41f78c8080df046c1d5821305de0994037480f8d12046c4078d931c02099411687dd0fca1f8c42e87bf1182119c234901f20a61ab4355849909f6066c38b85390d9e15c427a8e429c03364c70d8e0f1c02099c12f8e111c16384e18582509c1f235c82f8e129c03386c3448d9302361f043d0901f20a6050470b819b02da384470082c71c26417c0d288cf1c3221742338469093213ec27885710b263836384873a9c030c141858e0b1bb7177c90f4d9385de0bb4709480f901e0b741778e0e901f1a2408d83ab1b26097c1328e0b1c1e386c12890a304320c1414782af1c1a201c4078611119e1f6c2fa86aa9b271a2408d8b1907de364c233849907ca38ca6c9c8670fce224470a40b5816a3902232c5dd07de180a05ac11b0b8a00a41d580b51dd23804132846505d23f22232cee904263804037c06f045902d601480b51b6a119408d8db522661f943df81430342376a232c2e91bb501ae04d84290f2202f40358c80816b16cc2d885c50b5e3b5408d8029002e005400983ab04260994115904d0fba1f9441c885d0f4e01bc16482d905d202d4003804d009e39cc1f183e50886126423384650b5213ec20f8d93081b10a42064e739efa3d446418f029b273e047aa8f0719070c2c16140b590ba1fa43c98029002e005400983ab0f22026c64182c3060a02d41f78fa107ca126423384650b4e13ec120841f1e0e0c2c7c040b5990202d403e4c83802a004c7aa841f083a13ec221846509320f947a888d987de2362037c7e50f7e0504641806f1631320e95d8b22878f16cc2d885af0052005c00a80131cf60f1c641901d1dce391c6c98db185d23f1a6c9c11b005244cc3f287bf028606847e34c838236171401486891906405c76d821305de0f2446484690fca1f8c27d87bf1182414c35688fd03361c5c2b890129907))) (q (q (ReplayFast.packedGroup 6 0x171c64d471f8eba1d5445f8739117e1c7c4c48d811afe1cac6a0498993121c943948d3e931335f43938d3a8e3f33d46b287550ec640c4378871f1afe34b436e8c088e3f1d543b190310de235942bf89891b0a34a45a2871f19b2149c6644b459aca35cc36e848319912626818858119aa31dc6c2871f131234c42418cc0931316041a38b44917f025c2ba913119c102de0228234812f025c4c480b68767008400a814a816f33d41d980b71a0922f629c8545197902de6b580b7012d17fe31485fe816f36146ed80b31aca1d743aa857f03c607ac2c08da301c61ce4211823705920bd41b981c5016e346410b8611117a34e46bb8d210e4e0d6462b48bd8b8e0eac3448d37217e1c9c45d906f1182344c24186ac816f346c6bc8d411a461a3408f80b6876732041d98d6a8f5f013481743b399ea32ac04b83b30b02161420d8021002a35943d7842b1b4635823d7c0330f5e1f943d692890336343469b47af8c2200cc2e580b303c607ac89982c90f5e18dc38b8d9b1a911ebe45e87ad2512066c0a443b3995618440198d650b96108c1d9819b25121ea43d787ad0fe622fc3f28c1d0c6e44cc1bf8d36876732ac69b8423013200cc6b28d0d076635ca686c6110b9615fc2c081a71a1a18dc6d08d609a1b22dc45f87f30fce30741be91329957025c6ed8d189903025c4c4c42f19011f5608f82b0812f025c3ea8d6b1aa610a4307809b195635942e38d0d131235cc8328d369a1b15fc2c087e50fc21eb46864d2b807243b40a74d0d917202fc31b8cf18336368205bc359016d336e2ef804d04be08fa655c0331313432c68249578b9641ca431c5cb04551f5604b8e0119e91c7e6bc86dd1a5518b630d827e8aeb011486d43c584121e041d290972231025e67a8d851aae358404b84831ae507c62bf858309e1025e6b08d5309fa33c468684bd016635943ae81f10eaa15fc2c181e30aea1d8c2c08585197e18b465e8cb31956255c3788441064a174c2788a1d24fe0fa41fa820302b6044c0ba89890f8a037444b8d731a8a336c66f87d50b220f140158073012e1c7c4314d0d9b0a1d543b185810dde34346ab84fd08fa32fa686c5811af635d42418f8099e335846a98d8519e215fc2c185811a1a35ec6bc847d1a9934366b286db1aea120c6864fe79b0a355a6a4c1c5029134462c185851a22447c6a44fc980723e8602b808e9a9b13f465e84c9196534562c185851a2a447c6a64f8189fa32fa6a5c1250589344e2c185850bbe1774689911f1a953df630d864a9ecf442433e4d0d89fa16042c18cb31aca16146ae849b1a8a447c7078d0d19be097c5994f558b9641aa791cf550afe160c7918cb89eab15fc2c18a0695ef2c341988af69ea31a2451790529e7f010c2e992969c33010c4578e189e47132c6614f078afe160c1fd84f09d93080c75fc7790b1a3a7e4d086e6940f138c5034e7782b6080c26587731ce744ac2c64e1b8696204270cc75d0eaa15fc2c0843b0e7615aa707c5830b0a383a70bc5af25b1383e02c83f707c1380621c8dff8ba644d26f2c57f0b022aac660852d1989376e2c085851b6302bc31284209b4710b40714da18e2e15ba6cdc57f0b0215aa071c5810b0a106c20c80150b620ef206fc0df01c61e4223dc5830b0211ea51bc125029d28c60a08a2fa24a1ab2409c813146e28bc2a28a30946f14b429c8a369b27272429589d0851703941454d8d9b1a0e926c8d1090cfd36368a588309b1746843984d8986160d3a6c2c5830b02360e09384749adf00ec86d4cf18d9e43aa11cc5d5047132062c0858513cf186420c49e580b20f824cac6b502b61dec1a483a5105e1f1443888dd02f212841f786e692ab14ac55248e58e26065c1b948d9870e0e044f348b58eea1bec8d2486580c645c240fc5770a7a1a7c4f289a10dc5204e4ca9249132d202e3c486f48def1e1437b47db83b645ba3e0c78b228517d62e4929c896b026c21392b4816f0ac43fb8c1c80f716a42344029807a37c4405807b075e00f40248029016e10e46d5821305de17d42e882ef090e1a2408d84b510ce235c23386ab11ca1b3c24c84d109ea37ca25ac7c10fb6375a05bc80b00f60ebc01e8049016e36cc6fe85d105de121c344811b0c021f743f1885d1182119c355929d09321b3c27a8df6816f202c2438689023601ec1d7803d0052173405b82ef096a44cc6f287dd0fc6217446084670d5613446f440b7807a012401485cd016e202a03dc03d008e01ec6ce480f8f121bbc406c7610d0918b622c85250c59202e01e80471b390ece2e882eb254e08ba03dc03d009201ec1d98daa8fb70bb40d090528c5b146c27e842719250ece014821305de0ecc3168043007a011c6c447bd8c361942316c213005218b446447a18c361932316c5d105de121c344811b0c591e5e30c841c8c671a9c31785fe8c5b1f743f287e310ba1efc460846920a641e43564601842623222fac1a30767414c3de87e311910ec6312841e80f700f46f8406fa37208aa035c043007a01240238029002a004c2e983b3076201ac03784871be2004c00a802900de01ec2438e4080f7004c00a802900de121c76a8013002a00a4037848700f6403208ec80b056101ee0098015005201bc2408487023a0994109811b0b8a16bc1d5822b0fba1f7c3c9879500f617d42ee83ef009e11941e687910d9e) (ReplayFast.packedGroup 6 0x1a8c3508b3aa6eb14ec29e8bd4a6e7150429d8bec8f9712e43e584b2a6e3029c13e519f88ee148a42ad14b10aa45627f4c1591fd10576072815d233d1f4e39887d303514dbe0ad9194a6db1a945bc536b8d421a7c572519f87821ae48cf433fa6d60d2419f89b6a6d726f41a18b66a6d30e1c533417b82721a7c0bd50f58406207c34f874921e906b609c81aca6cf15848ba53658172296a9b1c021003a03e29b0c4e90b3d4d7e895858aa6bb0acc82d535b82ce0c8a554c15d093d29e69ad8aa914f14d6e09b813918612aa609d8aa8a6a71d4c3b09352a57b4d6c95e8a52a6b704dc09c8b6ea6b3038476a8e4b05ba3a62907ce3d0dba39021c9c3930d72483c92b53578ee614f42c6519fa33e11229aac45b093d4d4e27786eea567056c9a49147a0ea05e243bc545070e4462439c4e9205d21663bb92b28f97058423c41cf82b20f0435c84a110e621dc42c87cb228e073c0bc534989ca056c9a45351856643729a7c2b321ba4d360f28322a29f148428d819108ed20de3c0914f106d4d2e89e8d38a6930f049a3c6b509414d163be8590a68705640ba45898efa16229a0c5dd25814cfe3a18168a67b2fb42a08bc8a677135c2718bea8fd71e043f55339825a07ca0a9c15302f11c6638c88a6a66f065c0c78478a66b00bc4ab83ef009e41f2999c4e30ef205e40a986e2a663059c190532f89d61bd2971d2e30fb9365601780331b294cb626c869f0dd14cae6f7900907de3f4a402c8050fc14ca60ee84b8829b13940a65327910220b23d5d23f08f1072e01992c90f5608aa0d7c13702e506b60d681cb035d07363ad87530e7505ee37488e10f9205de0bd81cd02ed4c960e881a8a6471dec8ca53218efa3e5a4fec34b13f94c7e02f825095f726bc588833115f546561009194a63b10ec1db531ba0da0c8a96cc0550975335e3bc92d8998f157439c4a21944228e466384d719ad4c4e03190a29467017c9894a21a63628cc26a8a20a473018425583e4990b321491c531b89c62ffa98cc0150036023a98bc05700aa0c8a98ac7790406138c2c84841867a2b0a3f5c4e1233908fe3f5823e8fdb1fb44209086a6270c4412853118852111a97ec20925f94c3e417930d902a495a985cac9158a0f04566530996f618bc5b55307a2561642982c3c109414c0e09282c2a233446484b8836a5fb1e048db8836a5e734dc5b852d989be3a7e74f8590a57b04ec53052bb95a2266c2658acc973f29b41bc8b9ea56f0bcc0df52b589c226f24d0c9a10b214ace33c86e711ba231294ec6a1067e3dda94bd297070a0ddc5cf5297971e0dfc5d9527795862b5c1bd8ac0a4bf028c068524986f62e8a90fc1290585484610581bea413056c8ce52078506336a8fec05907c547e60a1800b017d472e56b8a3d070e2b0a8e0d0a3003609f28dec0ab04f946b62d985af0616384c00e82c69ea3121c7a851a58d1a4bf28cbc4d124ed41ae361906aa2f317249594fe989c23fa240cc15d103134362428d0c932b13344ca505f85da417a40fc76f103d18ae2e6862aa1eb1dcc87a50ff83fe472a828c4c920a140fe93a903ea06b0b7481a4a35a1fe28d2670c5cb19c134de2648d36a2e300cc11546f7872e1bda8b7c395257932162718c84a2b303948e0514b830a465a89dc5332275255e0178956a24b1b0c8de51098702497a866c20d22b142a60fd9178a05707f48d642758e2209d246fc21711bd20de3c088368e3f04d438f495381da43124a5c5812055241e4a9890712960de4489490786f60e1c48349539292254c1c08908a0f7010c2189148a0f30264308826ea0e7142c20f506b8b82194c01383d90971419629391fca09b082c8fc502f8d96484240fc4d5103d409e2ad91faa03f063428f5015841a16626dac2e305ce36d27f4c079066a32227c0c7610eb61a6487e4f2380c20f826edc55f08f1368e2f183e29b4301740f94d9b841603a40f94d81869a09326bfcdc31b1e37bc85e8daa9afb177c11f40e181c20b641778f6081c3038473f4d7b9a16096412a8d2e9af31a541624d778b0a03b40f94d39840205d2666c21d0bd61c12444c4c91a712186444886094e329c46668c19026e27d2666c13d02722752538c98f14e204ec5464a35a04e28d481384c5199919a633485c29aeb155c20992070b3a076c0ef85210eb61fba47cc78111f1353606e865b089114460568511083d3526051827e9a8f1e0c3774d3f8b02482269dc1fd035134e63bc9246994f11d42d98ca693ff175c4ff4d2d87f634b269bc779040642a492a4d3190da236a25ac5bd0c9501ee27e807b096934b62c1858121ca11d42d980170775232610988c92176237a694c16b1a3721043f24d198e7615ba686c2ed1a19345621c86849313175c02489889033206424e4d11807608d266ac30b058600747094cab8bba177c66a8d11195607c2689c3fb1a1f00f47d04d0d834a1ca47a84ce184ca08b266acce10bba177c68a86db097a1d8c3aa86ef19aa288a670c763097a1d543778cd51e4533660de809299ab17742ef8d150bba177c23f848d19aa361467a4cd58b061614687911f1a8d32ae2ee83f51a8928de1798a369937028c13e4c8180ae00dc83d40058ba6010c0024c7780860eea5a2ccf50e3f1c7c5a281bd0afe16042b6871f08762d1262bc5dd20dd2d1604b8ce893130fd41dd48bf842e)) (q (ReplayFast.packedGroup 6 0x50c67668f0904b23ff233dc2010cf550b61e8902ea81f3eec77e82591d6131be6388a8d0a5a31ba9afcefb26be3aba9f9c03d115d4d7e12c8faea27b05e480dd13d07393d9e29b854319793c7e3f287ad017536fe80d8ee304b23c7a58fd40f163d07366df868103993c7617883229d1f083c85745898efa3d9c2c44dbd9b7a3a3c13282571e3917962f2824c8cf719ec9ff47fb8c261fec46f51378efa44dc33e5325a8624ffa808c2b322053c862e583ef009e41f2579c9a516120cc45794ee582724c926fecac313360d2456a4dbfa02207326d9cdb31e423b9412b8dfc9b674d7c6d982591b7d4d7e132942ca28b080c9af4b4ba7e62eb233dd1450cf52c460758112935f2d2c5888349135d50d603c8178932b08044ca5431a28a45a2808d4312805122e240848b20213a06246848908fe3a02a19d3eb175d2e5e5d38a6106f22e5a6decdbd1b5e09646fd543188723b862e9866c9d1f3b8412f8e8ea84f509c1a9542f934a2cac1a48b08a85b3a4412f8ee4a8570c0c9fe82faa8530c0ca13c30b060150962f290a2a847179414b90a2a5ff005c97f54218d121ab26dbd4211bb2369c12c8db6a843508475a825f1d11508612b82651dfd507e0cb90dca83b172c3d7541b82960c02a0cc75b0e75505e6f482651d99504e6f48ecd04ae3c226ddcdbb282550565689055158536eea0a8dbb1b55505612d82611d19504e7798ea504ae3722a08cf891de6097c6e44dbb84aa36eaa07d40f09be13844d8540f935a13945a34b1f963e2c6426a8b1ca3bb4774a06d40d04be0994746540d9da2095c786429b8536187a83ec02f20fa08b2a05c6890d514f8634b93e0a813173c1164f47a8122e8262ccc591e8d324e2968c92a813296c1bc8b90a7a308041a493fe9e8f3d1c9e8540786f22e4a471c77b11c60e92a02d23f08e94fae9f58a689b23006401180d492074d142fb8d908f57080448147678ed21d9c3d554038eb61d4c39e5251a4a24152a00c5cb03954946488852d12bd32166429250a7ff1dfc1d251b7a36e424a9fec12502954fee0f7828ca2831df48a053f9819615a43ed9266a7ef079405853f58412425e3c08591212e454a9f9ca1f14cd4fc621f81128cf71dfc33d53ef8ea61d8437853ed9972132c51153eb86f22e6a50fc3791731286e50d8a1e8193030c064902ca7d307740f68112a2d31dfc33e4c5d86f226ea62ccf47040207ec4cb4a8398b20dec1c38a8298b331641bc8ab4957314d48a54a87858e0c024d0c9a106f60e1c54349a195720de462e48898ef213244d08888a2971dd41bd914b22d21cca471c8e30dc943fe27290fe84830144120415382b6054c92350818ede138c84041378686138c09b50f7a1ee170a54bc37d06fe2a5a40bc55b22e92006400881691b7229c46d53e785d239fa9f2cf890db63e329f1cf8520021b747fe4f419cba3d0416c8ea2892b04ec35284949d3f1de435a84c91d3d4f860988478a78b0acc9e28370a6534ca431c47a5806e022a03fc7a500fd1a6615b86988fab1a2c3ea53df89ea486295bc18b256e0dc2627c4f91f09311e3bd83a095472a44623838118f129fe6278aa306f629fa627c87706f2313a9eecf6105a63b529edceaf1e920b6c7d953d98bc60f9a9ebc0e900c941fe017907ea7ab00bc83e8226a793017c9e44fcf9bd23f3c1f78ffc9e8f08240fe8203131d31f681789dc9893178c1ef4a9385aa3d1a544cc7d15260e046244a059eee397416e8f4093bb28144ee437786ee0e0c1c28a88a7a7177c78053d193f607dc548529d870a4a729e4c7690eb61d9c3a993c8a79f187420e53cd8142027c0f9405d80ba0f8a30fc61f04f94f2e2a18b22a793438c12953c78362035250dc4c914354f160f2831ea787004c00d80d4a7831dbc27185410b194efe26b858aa77b159c93553bb86924eea9d6d3ad0f8523a64748732a777137447353b988023f8a46dc8db272d4ede1108322a76b135c26989be926724cc2e153b3a3922b02739c7731ce54ec61e084db231e215c42283f2a42f0f042c89217231d4ebe472856ca75b060c3cf532583ee4c941d053ab96da10045b953a9974a2e8c2008baa91cf04e410083870a96239c992c82f10661f143e89324a7130cf45bc533ba676294c1bc8b64a6770e0c1bb8a56a37b0dbc8de83708f9f21dc53041378ee604dc2a287ce8fa7152c3e946e98dd2273c99d8c008dd31ba49c48be6a74f13ac81753a589de4962739c20309ae04ec29e8e72a25344a42c653a38c2a192a9d0c18b273f0acc1b84895843a088418e47cf83ee163444b88950f8a1f3c992d32502e94e762bd913b0df62204479466d8c2a1932334c66d0cd14e6e15d8370a73329a41c38c06a72f1dbc34f86e2a72b15948a1539387122962266c4cd17762f0c2618bb8a7234e445e189cf09b62faa9c8d39109ca13745dc4fef88023fba9c8c9bf09b227129c7c03f02954e3625b84b302ca0f8a9c5c2210d2e170a9c4c6e9267627129c3c9010b8525164a285c2a70b24fc2e15383836a035274dc2dd1d3544ae26b8203027244ac4cf41858e02061428244cda70613342608beaa7072f8c26c8bf2a70313845f3537f8bee17f4569537da57a26dc4e2813d13154dee32984b88dd3137426a89ca8dcb1ba43a386e4a6f3063423c537786f61bf4351c69f0e6115762ae85208d43) (ReplayFast.packedGroup 6 0xd7e1bd88e906bd284e6578cc9197e452c6284a0f9426283c5f184d11389284e91e8c04941f130c26e89c6941b28345078c9d098a284a507c4c309ba283a506ca0d1922134464b4c9f993e116c65154fd853a0a8aa7dd0150aca47a2a2ec21f28b953e682790288cf317e433c54f7a05e4c4c99854f587361e34333876aa6730e640af9339063f1b0418f54f3a39a06faa78c0490bae0ee2a77c031034202fa4b6c201040a25b20aec65f02b953b63088636a9d7085c04c8790a8c70124a3154b1803652c2a74c68908d119262e98648847f53a42d185a1047e09baa74c22b25c61f742d287f304dd539e2e5826512ae46e423252e3a5c608aaa72c18d041a156c0e154e38d7e12ca3a2c7470e8a116c24f850529c3220443753ada75a05d2a6fc55b2029468e3c385590b2d23c60ca91a28e5f23c439754dda0b64f8482754db841e1662623c7312342311aa6cc1970e260dc2478c8f1106a0e8aa6bc04307a60eea84cc6bf09da4262a6ac1dd037d530e0d9814aa8f31d4c3a89478a8eb530c1de51a38322009a1d0d1a307415026a3a85c2a403113c228875b2401462e0cb918a994b1f9ca044c9f993a327c34f8c909947328c34f8ca48e1f1c2c38785c2a9a719943f754d18ba2120c39482eb2841533e383873ca99b03b422a54cb808e0eeaa64c761089612eaa63d3e9097553161479312a98700f41fe54c18f16165aa5fc6db195d52f6340876a813b15f42bc809d0c261042a5dc64f25571e1c92c4d4980764aaa443d0f322c23522204c409110e5292a5cc7890d0952de3c494b58d7e1bbaa50c059294152ce00e814aa8ab0fec048444d807a0fdca2a405d889a0172a58c015011152be42786a52265346e68d92a4a95b029406854ab85de3382a54c03f25be052aa53c03925c9102e2be8579081552962bc8577294921860cd92e488c715e42bd868908c5153e2bc857b0d12120c2a7886108c51e9650d814a8a9f15e42bb87250906153a085d3cd02161e92a52c7250a9d528e43e883e813f027c05287ee881315f42bc860f081152861fb808ea54b15f42bd92a48817026c205549f8076023aa4ec1a30aa1221e41c8886a937049c01350f7875a43daa4cc7932509525e3c68596a92b011c2e9842f07790abe34682aea68b183c20751dfa68a477c25046318e4e1734318544981ca51223fdc2170ff520de1048836a9270e64360876a9c3707fc0398e1a876302bc1d8548f80c6523aa48c6bf0de125ce4b98075133926164eb80731309523e2f583e2a17742ec117496980f201dc4b4548d8d8e12e293ec5d124f94db634f936ca9171a4c347876aa9131b0c3b586930975521e2e983b8a2e708148b95485828a051c88d510781ca441a8dbc781236d41d609c84c502ea41d424f51b7841246daa41c6bd0d76170aa40c3a503ae20bc3e2921ca8ff186c6a4547d877e1282082c205020951ee35a84d10dcd51e61e8909903da1152423c363108e02d28aac20500e604168aa8104a8ef056c35a877b074a20bc3e2887111ba34e492a84870dc54d1e0ad84d1268d48760ff921ca8e31d1c1d2546f8eb213b46a3467f8e9619fa750c3492125140632f83950af220bc419882b10e245bc4538501093d11c63c2866523ca03b4a38895328de016423886650fde1e14342863b1d42436490854758046107aa38c10d28df03b433287ef0416044c33287850d0a10dc2c2c785222511c633287850d0a254c1e983d107aa199407687ef0b0a1e1410586450c76190423884bd28de170c38294710ed60e646a38353066e3492a39c39906a60cdc6bd8cfa88e31e14332820b0c8218ec322895307a60f441ea80ed0fde1614a3785c30e0a51cc08980c1018e10dc0138471129551ce10583f928e235643b554719d421d9434786c503e6252c0b48021083d51be33289530c8a03b43f7863b07a2008c20f894b0b82009423b44b1896201841f2546d8d7e12e2041c4710a4502060418001010151ae3c584ef0b2d31261ef8c4928c3179c3b546a18d425182a34c5b10841519e22094658ba60eeaa31c5d7077551865bc8b390d4a2d3aa2fc5f715d9517610e829ca8b7159480a5459840a0e8aa24c65f237e512414654578b5e16dc325408d811a014c02c8454a5e32d949788b7aa8ab01640465453808e0edaa28c621083105362fe814ca89f185c325544d8eb61d3c34249038eee240a98dc167205e413c989931aa8970a2c8df944990b6200aa23c78b0c7119e6200865b0ee218bc29a86fb0cf2232c414885b0a0e074e0e9844694830dec52045f18be248442b94aff94862c541c08afe956f0dec55b4aa395062a8a547c53f0a4e2a3a82fc5cd20bd18ae018862aa0a3149c82852e7837a4b9a8c7c65f231d33860178ce0a85f173c8b853a58f164e929b3c70726cd4cc63659330a62717ac989512582c24492144c39505111ff61ca87fca5b3016496c4c6780720c0a511c345068e288a51ad42f288e28d46335447868e0d2c4f854459f123bcc12c8ea4a8871de42c653ed831a499a661cf0d04aa3b4251ac3451425286e00b801d011d281e51a8a0727da330a503ca0714354e064e29381177151064e28be709962f8aa1fcb83047a2d62a1ec4bf09ae271a9c2c5c3270e4e14265893aa29310d48a4543b8c3a1062a03cba3280e2972a1cc019003e023aa1bc0591b45)))) (q (q (q (ReplayFast.packedGroup 6 0x24444b28c5112bd244e3bf9539122625840c191d0aa732414628893caa6f08041a28d8caa6b54bca99c9312a6324141bc892e840b08149ff552f8442087c1b6836f03ce1d6ca2e552d924a205c155952b843a087c333829d03be1e3468a859ca9c3007c00c8088902f249449a88171237245448cc01f0436087400c808923b9245e3c5859c902f16fc8b48023083a16d414f80eb28ba19343ad94e11b22043440b913f122e24644a0862f128d246610d821d1b65245e2df8023083a246448d8917277153863a9820f24b228b40895155868a45528b4c0f70ce2517247ad4e111e93f0e32d91689e5f09647974f4d9f863acc16d8f4caa27065ca89466b8cd60a72a94c77b0209549ea8686f30d820d3aa92c1fd0a8a510aa91c3c110a621b4224874b26090af615e8374aa431f6c06391ccaa3f128c432551d86e20db43118c9aa22b1e2488a4d31a8f634c49a3550189965402490c28f054524762ef85cb04b2180a48bc917123a18bc490551b8ec21d4c37755198d7a17b26c5c7751b160e7aa8bc5330a9614fc66955159c5a3eb40d18e64aa27088410f871306e95446291851d0e0e15ca6c6c77f1b19543e3ed81beaa1b1e2437750398d7240e2a85c6c12a131e0c37855078d820c829d6c7730b191b8e2bc813927590cce35b83330dc554163ac873caa07076c3a7859ca18f08049ff4ee58ef60d24772503988b62aa222fd03908c90f0e1e1845f218d4c1e101930686870fbc250417586861f1446e817505da1b8aa80c15b1a714f0610193c0a42f197c90b54ff868e21da0e9c85b105210040e9916ca9f717e4a3d545985660bf2885c38122154bee32f92fa8fef1a343fb518f8782463a8e7d1cf28b153e60fd81830351537e37d87750e61534e0f5876aa9371b0418e47f7823e0ac61ac82b10fee091a929c18b06d946c621f80d498a7084c019809b2361305610985cf0c1e494c1174377982a0dda18dc2b3063a0c6c3ac8c528483178412051d58a52215289dc54503fa1dcc25f913b23aa16321e3c4f1078e12ea3dcc77701ba196c2fc87b8a2830c4c1284e1b89964672481c5f91c351f4e32d9140827b04f435287d289bf137c481543789de33429cdc1e503ba070a9b2c1df05394d6e159831e830f061c0a281c2a67f13b4a5b529da53a2af260ac38714dd0dde537837718290b7e7c68ed505be3eca99ac34d26b94c9e3b5851508cd308639b87350ed5276e61084e509be276a610cc2109c6275a97bc4330fdd4b361598354a517179c36592a2954b14a42a1853b154948f60568420a3cf179c35f92a2a387150429d8b3a9d0f1994a1b4af1841e511a195c33d06562bc230ac6150c2e1daa72dc53d165904de1c481368a074c9c2814e4d9d0e393416d8e5a956f135455b4c5b8f061bd255bc9a909c62ce2544c99b15a22b0c51e8ad515ae138c43b463388a618ca542ca89156e2a141c38c5a956f0de455b5185837a40528a3c6b902b6451c8c251a1996e04c482750e98f1643a28a5c1611fdd03be1cd80ef015a07ca811c6bf0d960d4213cc27d04f2188c1b84fef8d7e12da78fc0ed01ce1072237c3d702c212dc23785c299a31e1c2b1859684e30d6497b827099934e940444cbf8cca4f62035c3b700d60ed265dc0ed29a525f63c584eb24b1259e4be8cbb12e201e44b34cbb80ee01d44cd497d958a25f403989be996f1b2c9ad48ad8a164f82451c3d1299918cea7c911e8c4b4d944be450f8c42143c20f45ff815e189413e4467a91611e2007c49b0bba0e9c36d847f0d12119c0078009079a20fc3c9883b118222b445185ff0d4d119e34485dd0b9a126c36d846710be21743ca88cf0c6532ce96687e4995f142c23c46a185921a8254bc37922b529f6132933494df29bc1bb8a9714f9328e21d9134993f408c16987f30fba44ca64bc5832385324634a82c698f71a2408d928a98ab0a5485146e78072526a33fc777105e20c446e88c70cfe1b9a629c1e506e131463ba81830a724742283c5290802141a2c7c6c506420c8c15b83548a0f163c8ea850684b7096c12f86e695731c349cd48cd901a1bc23fec0e50ff9206e40d88cc947715a43a0459189c216420a6c23d029928e69b58aee945b0fec8f44a2985e60d52513c45b24a928960bb8a1d8402479a157c11f055d285e2e58228942b0acc17d4a138c32107a507c20128ed283699f81f293d716fc2da865086bf405410694df0c721d4401e835f0aca27aa4fed3e105f527d625b81f3024e498a4f5d1e9077a0fdc2d987ca86bf40542b29219227e193c1af49e980663c7c11748e9868e27f2399ca39068a31ea1afc35f07ee53ea1afd4fb007a083431c87570ea61d3c3a8876d202a159490c94df288e44fc2bf94cd010a1494a3a90cb0b6216cc2da91cd083211cc086835f054603ac0f98679146a3e141a9831120023fc4a188c9f159519e67ff8fdd085238e21afc109141a283c0f9835f064a0d541a993a10e6619e447484c309ba28b2474ccbb09a2289233cc8e90cf213444f489f48cf332dc5988cb30cf232a24f4c9e9143a2ae450a48e98986137434f8a271fde285a399ca0d141e2ec450988e913d60dec39991a1073d27ae66884c514750d7e1518a0d141e3e2c5148337176240b4058826d051e09cc18e82ad142623a41af8b4f068a28ea1afcc5506bd23a662984c513d5) (ReplayFast.packedGroup 6 0x13b4405491583d2534a487c4f307f9242e07692f68b23080c2c8490781ba45ca3d5c2030f550af60c782bc920b0d349ad455d8e0e157244ec03311392406104896c8c9315fca7a4191885e1922041c191010523fe35d8d4691970a0c06c911a916b197c9d84817899e4aca0e7c4cf039d1ff626392168f5714ec9df43938af60e4a398c77526ed1abe3b7932c8c530d2499145bb8a923d9a245c2651e410d76246848a850b07dc8404025867243fa011c7590645007e00f8025121e15a401186270e81008e00f891b004a243c2b492670196088410f9103125e008c0c6893d0e02466449f877d0aee409406c865d072a17042da85bf043a16ec33e88c311961abc4148323125a1ae435b893b128a0a1484c89150ffa24da142c221043e0094881892f0e02007c2b4801928ce24e41ff85272301008e00f8025227e246c14280cb0442087c88180d9004616fc4978941126a24fc238841d126e4d9c1ae4285850a24521aed1d512790a16142891b003e009401185bf12821e1423889350c8a15a4220909f08410a164a0801f004a44fc211891b004616fc238841d26ce242c1928931127e4afc49e41fd81da1fba00fc905003e088410f8025220603642e085b50b7e16ec0fe9199125e24d448c926b0a4a1564a04893d1976215449b41fd902e07f41bc893083fb088410f8025220654c44a4401f803e088410f8025220654ca00fc93f120a07f4110821f004a440c4978181003e0a1410e8efa850b24c448a9153050a20ca00fc221043e009488180d905060874498893f122a0a8415195310f023bac3d588ff047a20ac6e0892d03de32dc145801f12a624da112c6291141009648a891b06ba22d4012819b120e251c48c8931125e25343ba90a903f61bf40c0926b106620b429285570fa220a446989390e6206a449e84870a0900964a388b512020d7448d802507fe22d406c8283126224bc15189050eea32ec8e987ab126e24fc41788331056197c07282090f8a08949fd4901a2b624c21aec931004a22d406c8283128e245449782a113d624d41bd821b043a3ec477d8eaf0852095c716810d1ba500961ae894f116a24c44a38905125e0dec110821d01b22454480823d125a32dc49d82830546170401285b50b7e16ec3c691d3219a24e423c9409127a116c7d2490181b20a0c2e085b50b7e08742dd8ef90546474c813940886bb22d406c82830b8208842da85bf043a16ec4988947122a24bc49f877506f608248a9882f106620ac3e281ef12320a841129107126e254c1ae8cb707a224b44998fe9270d0d7610d821d1b6e007e00f85bb07ca170410d85b50b7e08741fc8962844b03ec10d821f124a088410e80d9047a24b465b893b127e15dc2e0821b0b6a16fc2dd828724de1abc35a8323063a25140aa8325050a0d34480938506ba24a40bc8e97044a01e43d747ab8746454c3d5494f916a066c4838947129e2536110821b126224bc49f877521521bf40c08545106620ac41687d1103a234c69d894d2211253e4a388b50336241c06c82830442086c498892f0eea42a437e8833105620b43e8881d11a6442448c82a124d61494886894d8e6204d416e830112510a1606c83950442087411e8285125a32dc49d89010af6485248cc0d905060a8a45ac9470442087c1b6818b120a22d41c38930916b036448c88b5047a245245ac21d04363a241108eef043e3bac1b6818b06de1be4a8983571262245449e8905065e14e40fd8c511b1622d401982db0ba242ec60e4919923224b2492cf2f1d252466110821d043e0dbc1b68759269904f60c0813c9213056c3b9834b0d6a4ccc6448729225123fe10d821d043e3bac12b8e92902f538448a821b043a36da06cc915102e24fc47f8925121224c410e821f0cce0a743c080d922aa17042da85bf0b764e1a47fc92512120a7c47f491389aa4d5a488c78523c92426484890f8b6a00641de490b9216086c10e944504360874661490b84360874a22825d04c63a32484c9191212242c4928911102e243c4988905128e463449f4911aa6a243e2af93ec921b3bd47ca82591d55242e49280eb039a5172484c931124a03aca2e890d1212032c01185bf22d210842da890b0a4a11040e6864a92172494075945d0caa24344a08817127e082489b4909924a03aca2e86552a6a2424485890f03f624444af88b5039a2592488c92501d6517432a9182921f205c8a8890e9217205c4854909902e2544484894d129e14b40fe9136921b205c10d821d12220434065895b1b7a242e485895d1226243a485c959121a149c48549598a5a14fc4ac495b924a03aca2e881712b5244631380230b7e24948b4842108822444075945d102e25842da801907762494075945d0ec217041fb87cb212e15a47cb952f1262251c8adc37b125d3e5e40b8f96a12f249440b95351f2f170410d85b50b7e08742dd8963a70a503a488c627004616fc4929169084216d400c891108820eec1fd892501d6517440b89618226082c4adc1cd0add244625e8925102e02cc06595351222256c928896292b712f440b895b27ea243a4adc77f097a205c0fd915b10661f444ad909712b9256e25e8f97030606ac489c53312b524464a88909129a4c844a74817924a16d440b952b2a5a466410780eb28ba1d4c8a191630c7214942ab953524fe044c05989311226)) (q (ReplayFast.packedGroup 6 0x379625583e09b8332740684da1a39a07ca6cdc10f020e07ca0aec9b9136a26fc4e1815d138d362e6bd87e493b7276c5bc4d858ca612ea28fc8f10a3d35f6387851a9af700c43df87ad23f135e609481689ae70b8c1738ed4844f4a9c113472b8e561ca4806475f8ebe14826b5d4a309cd359635f938c9ac3131c26589a29abb4b24a7587a89aaf0bbc7324d538d2a0b0a6a2cff11eb23ccc7d587f71fb9108628c84209a833b4c767872b1d5d34f63878520968f183c1d485cd0d1241c4834407b8236068c018807b0f76050a452c09b0afd16b62e6860f075213f434488a50b5a212c3cc8b46882f23c420b80b09a77064c0134d2d9c9a0bbc16c8f629a473b3c0d18e149a43105c28e4393847a0e4a68fc193210534762cc859703ba49a268ccc8b278504ce0af8132926324c498a48f591ca4f82070c0e111ea3922684c07303fe0d148c98204811b53340464d0787ea547a682c8cb0539017e02f805b03e533fe0988697190533f608881f299f74cc457e4cf9836207ca67bc039097d33d633287ef08a64dc2677c4dd231133b605581f299d717e41a586e4835f07ec19e81ae99d3107420d86210a3d33963658167263646840139263032607ca0a0c5cf0451003e00781408e27003c3894ce3801e47aa4a7c00f129d178e00785e292b7003c4ad40ef801e03ba30ac00f0c29337e007932688cf003c2334c21801e3082506c00f1419336600791f093eb003c4fa4c91801e3242085c00f0215331e00793389987003ca024cb9801e5222655c00f1af1327600793cc9927003ca454c49801e3122647c00f2925322e0078d9a8def003c37b4695801e1a5263dc00f24692ade00790908ed7003c91f4763801e47ba3aac00f23d91d0e00790ce8d47003c871468f801e40fa2fac00f216d160e007908c897f003c824449b801e1d0a23dc00f0ed507ce00781f283e31dbc35141e393f612fc4fb40e38f1613aca5a40978b721a3c8bf8322801f07c40718d61007a22bc0718d61001e10b423d8d731ad6354c6ae85cd0c1e078c04b8d5688f73c1c0f841e39ae607c47078d45093611fc6b284bd1ae61d542c187630db61bbc65c409783e2383c6a283a7012e361423d8d2d19ea2adc68f8d5d0432359465590b50be9003e0f88e0f0eaa160c3b18d6518f61bbc6458d731a8a35ac0f18d5707d61b6c2e4849b001e32720f1c0e31ac2361470c81e29917357463dca2d03e1317e3a68f54968b00dc086875da17203422bfd13300661d320f8c57f1a0a337c017875d012e3594655826521d62d140f84c5196ce44645ba4b4587d21b3c9604a7b84061ad475f475d8eba3572505c7df0f2a4b723aeca0b0eaa1d8c377471f805e4b022c0cc5f099627ba2bfc71f0afe078c0718e191ac115fe0718d6103d7012445741e383c607ac0df80e31ac21d743aa857f0b02346204bcc1d18a234246a082e9168a348c67b81250592038c6b08a7b012e33aa628cc51168a347460e8cff05de33bc09282c901c6358404b8a7b19c9314660e8b450592038c6b082eb05da33e46768125012e29ec6714c1d859208da5a2c2c9183a0b5416980e31ac22d1467a809719b2338a60ecc1d05ba350260ec2c919de038c6b0809719b23392505c57f0b06281a03dc83910ba01ea353c7170d4d052601c8148917b323c45e8a0a979b00cc93e4b47a68a002ca744ab385d608a43f187e1118222e4356c6ad0b5242fa45ec4cb09c2322a071c7550eba149439e80e3156622f46f24ab38afe1604a8b8ab30a4e14c455a4ab38b0215fca8b8ab10a7a2aba4aac5270a6214cc55a8645156522f6071857f0b0222f44aa8aa6917b15fc2c088bc956f1a1c344868b21ca3482222c0150042053a071c58101c6111424e850997da14ac5f2449d8a7a149c5fe4445888a15fc2c1858117de2fdc22d8be6888b14940f181eb1fce070a071c52503c607ac07181c50eba1d5421e873e83b320bc41988711052076424e84450a11038e2bf80e3179e16040718bc90a4e2f3254fc15b260d2a7654e853f19252a7654f8527153926362de85b30c99038e4c680e31aa6109c79f8ce89553174c32649eb80264b824c6c0e31ad610946a9496d89aa267a4b2c3b7076a004c2d783e292c7159493049618ab2450a48dcd7b1235257e6858d3d04b233f246cc8d9131a0dec4c7495d8d722aa24adc6832979256631e86430b85254631f86472905253e01b91ea929b253455b8b3909ae26c24a6c9ad168e137459a4949a62640ba22fd28504ce117a4a3c2e702da31ea4a2c8e5058d25060e4918a927f1c1c663493d89a24dba49dc78b22c524e63179324901353b440492a08383157c0c681c0926f5104a1e89cb098a2fba389c0611b41065e0cb871324ca2bf41b849358a82430a011d3a1056640b401141c184160702499d13f09e524c644f88351d4123d675c82dd1d2d23be07a80268533031c908414186ea07cc14c912e827b1bf409e4009a626114ca474001800200240a047d98fb20f2a234c11b08d11fb605093c68f2304ec19e84c502b64d2c1ce4607808e4a02302c7ed0481168630385a10c09178e2f194608ee31fa46be879105064be2396c8f52071074e29a865b0c5e1dc437d81d311de1cb2497c15b0f02386a423c031108d24b60e689109253080489e4925a96e0d4a48dcd0b1a0e097467d49198d7e) (ReplayFast.packedGroup 6 0x2aea9c1c4bd09c64e0a9c2c4bd09c24e0e90c8ad0901712f490c880b0d7e4aea853c201220e429c1ce5377a74a24da9b7c23b2626441c4a98ac8a6cf3a9c7c782651b954d3690c820f26c24d3268ad26b0f1a34529a6cad5158612f49a6535b8066317a9a6c99b26970d24507533da67a2ec41a289cea67b0d1c1a589bca6732d848838bde941f2b0c56a899b159a283c565533397422dfc95989be8f4b00e43d24fc79586266c1988abe900320048834c519a161a8a296cb7516e6294c2968c509e471e144a98fc721650f7e79183de91ff1e14a8688ff0d0a1af489050e1a1c22faa21ad26b086a3a3a996cbc5137e2e8452d88e71771242e332890b21650f7e989925d07bd4c9e5e289bf17422efc9188bb8982b0ea460a5323937a01e4561532193822f545d18bcf24622f2298dd31b248a24a298dc38f138a271c4e889b91392262c35c877527394be602c8e8707ca385c34252f79806272c6008be72776299a4a4c949196d4bd625e9219140d43d65d68bb1137a2ecc87a8ba6a5c310bc97a52d7975a272c5f78b7517ce08043c852cda6ea4cf2631c53117ed29ee5038bad17522ec453d89bc979727045e5815b141327044948ba293df318c4f7834714114b263c28e490499469e85c934ea27738f41328d8ea16f0fbc6d54ef19de209647b95091803e07140e38039239931be8fe85b9003e157c38a818b18f602c4908803921212a3e1eb83d9216d2556478851c8ebf07a43af48139d66375c1328fc083eb092c02f81f5097a09342dc801d04760c941a984ed08ee14744aa8813151e31ba03dc48500f53e4e0f280b120593da60568c949d53473450641c3803e54840e14dcd803e082c8268e01037d334e06080c71819333e04f83e6998b3da46e38ea309163dca621c6410c761a0c8464c41832a064c38a4c0d873240b401381f3025a0c8a3cbc6830f2e284c28c89530e0e178a28cc10902221e5c5098953254648e425481f30a32256a605c353058e0be2558cdcd1f26099475449f987a6254a40cc23d10310f761ee8952931f27e44fd89f7140244ec4c748138c4e0e74419889b1886204c4aa8781181641944cf853d1561302e41581ef105e205460692571882441c6054c0d981a441c6544c43873a20bc43883c5234e334c6218ccf20723312959c159125144be438918695f326b4587833115f138663ed81e1215e44ba650c49b029532563a18e18954b08f48834955954a2554a8b8aae954b33149598cbc95432a746508c950a662a8254ecaa515394afe95f8a470a76292295fc53f27954ace295853912aa2a9a953c0c927d14a4e5a789b3162a2cec5a08349141d49f69348713141949a63f687daa4cb32e4a4685c2a4c300f4a5046c78d8e17b2928c65326f652343618958a1cb1b1c872523f8ba64a4a78ec785189350643424769a16631223abc7570ed21a126d1cf1d06a5187e30f801b27b24cfc6d1480d8ea2203291ac5b707cd485e19092cd0645428621890a0a42b010c98e926aa41f0c441a951f989364e3a81dcfa1207547c62d883ba928f00b44a351ef9b3647b6816835298c70d2c1a28c62a3d70f941ef93c3086b10d465d4ef7809e013477b51e5a05e281a8e8c6cb09e547063458ed4a3433b4c70a84291d89354e1cb83651aa54636055802696372c744d184cb163540fe1b3909e9bcb1c4c6f281f286370d5481f427b8d96059c8d0404584f640c4022831b046a16bc8c651a186420bc465b519387be0f842d792d6a31b16c48e0436b8732059c36581f306d611ea6d6cedb04ce36b28c4c9a516522cac4988b08a307059c36582b30645266646c8998a3031e1439d51738d2a0c02724c63b0c821c148944d739c9235cc892c2e51cfd438e02394649ac326b46b089aaa0d742e41914e4d815609fa237d06b08de44921bac3750e1a438a3f6c03f0fd9160e1cb847b0b063932891d4830ddd094e89186f10d82094a8b4c0c12139354e0f981291aa5456e30a8714a2a7327406a51418c8e18fc85c513d8b7e16d43255137861a0b0a630c01b18c144be38983e69a77324c23b4415882a1fba15ec2bd1a7544a685c847a801f0acc007511b8d820d34a84510d8f06323a73bc5451ced31f625e8c7ca1ff1a8c12850eb862611ea74dc6171c9b1c342e14d2d992e1b1c2e14c719c9a34b474d8ede98db13e4a4884f083c7078c4e28c6d099631c2872c3d70bd9078e0f184d7098a31d2707c667050603641cd86411c1d117e36e845ea1c71c442e150cfa01a1b7480450c38ed611da85dcdc91f120fbc7bc50b98d921b142e150b78e1e148647885208c43188423d50b589ba4e5a630c02102d116062c08c60a13f1bac376847aa13307349d150978c2a192c0e68f2ea07f4cc427b4fc78bc64482517d03f145e3f1c36f8fba945f1b743708fbe8b5b08542ef85ac828728bc0a150918ca63c8a06bc0d70ca142066e990811f5d4236a4186f0a1030fbc7cc5049a41e388a81fcf771ee61b6c7b74fe78c2a30843284fa59df23e5e3ac95089ecf1b043784f638bd24502797ce0f0c950c5e11d8d0b0d2a0c5c30a85c29e4302849c14f07894e54442b64ef98f061cea777c251239a40b40f94eeb83ce077c0e14ebf8eb21d3c3784e97837606d40f94e9388864112724cd731c95386ea1383549c3305a40f94d579aae3eca707d4830be9))) (q (q (ReplayFast.packedGroup 6 0x1a0444d90910e7e065a314c08500ce0c941df8cbf0c0a26f45d48203228e2df41a695268c0b0214086811101c2007c3c0909304120f1441985251136424447f81978a4a493c0cb8b97133e4d5c53645138732342c11e8b8689ab12f4a5b937689572d645eb943f220d07464e18aa51371038607081d113350d86065904c83a30384561836115aa07441a48f6a86c307441b080e115860a7c4cd880b09562b1426a8ad11ed64204198921526262afc9f4950689ab03849fa8ac289570384561899b03a2202c9d28ad1282a2b2c29d9231158e2b5c9f78910873f135456541d1864a0d840708ac3133608041ce882b03de20749b7839f15aa0d4c9c1877b03a22b1484089951f562b3436584ab196e485c1568ac1211e2b3c2898ad124d6083c90a8557215e2592289c0e1158608041ce8833113616420e8c32501c2266c1cf835505920d4c18281d1158608041ce882b03de4dbc1b0829f157603ec1f4934d0a26432c1fa89531dee2b249ea91071d5a181424c890e8a270fa4070899b064a0e7c56a9383158608041ce882b03de4dbc1b080fb07fa0104289439f81c22b0c4cd8201064a0d841cf8ac521024e147d58629157e0d3455e887715a213ac5658791159921de0708ac304020e74419889b0ecf1e042c84629877e2b0c100839d105e21c43e28159230e34e456684eb09462b2ca0a8485091e3eda1cfc0e115860c944cd8201073a20ac0f7936f105e1f141b080fb07d24e9456890cb073e505428984ed07ea2b3443b8acb1dee54043c8848f27aa3ae2289cdd51f763bf4a0e8eb0873f03849d28ad104a6266a1b0c0e113360d842898ad486c30d8403380e115860d249c1877b073e24f4959882b159a2afc0f7936f2661144e0708ac313360d843c48f6b06623d9c55f4361864a019c0708ac3133607442898ac524c24e1449492b302b62afc97e8acd274e2b420e8c0e115860c944cd8201073a20ac0f7936f103a2b541a993830ef618a41cc893d02aa074456686cb196e485c1568ac106c21be437e895b23022b5a289c0e115860c944cd8201073a20ac0f7936f105e1f140888067003e0a7c9d28085010e21dc2768767069a144a43bcad113362b3495d917a8ecf2b444cd832515862afc959825389ae2b2a070c0e104a64cf47b5425384a6038443b42538f12038414f87670842015c1294877a19621dc4668eb504c23762466c26304ce369a43bcf731d4609946e34797a19636ea3b3c7891ade2332210c4211d463a2412e8eb488433bc413182551dfd070625e9219190903860708421064a07021cfc77b073d0f565d889cf14d6239c6044163a3ca0d4a070c42101c20a7c9d88163219636dc4af83d3a41e432c1a9835506260f540218d9b0d4649ac279924b0ece032c1e947678fda50a2351c04308763c821ead0cb0fb609ec279924b07aa0ebc351801f053e428c2dc942925ca43cc2af904c87ab432c14f83d500261a8e64583d287ab428c2d783bd008e50a21e9d2e5285109ee14f926b041e1e3402f942521461a1468a847b0e6a385a0b1c29f084203849898db700830a7c989835306aa09ec02083d302c64fa41f385af21290f4e1aa82f1053e4c4c1a9827b1b46497440683e70026436a020c353053e4c4c00f866507a60f5435193e902be010404f80268d4732ec1a9839906aa007c6d1858f0eb2203479189590c321754328451387323392210c0e108420d4c1aa85131a264d7c6b782f1293e203498b451387f6108621080e1053e486428990cb0d4640bc4ee8faa8d4749cc9af451388420424086811101c2007c042808706a60d548658305073240bc16492f51f76503c7178eb11eaa483c18587dd03e63d2c40388f1055e330c7da44218212043408880e1053e4c4c02c86a307f2527c1a983552632286ca398e8725161d9c935878d08f61e5c34286170e6a27948fe8de52452385c65b84210a2631bc15981988f2f32ec485850e8ecf0fe427c46a387ee35241fb9219053e4c4c0708c85281d17c66ec83eb1ba107d64df8bbf09962eea070c3250ece03840e0d3bf053e08ec989895321022edc4df8ba1214e2d52070c7970ece4e343c48325003e0a7c9d284ed03ea0d3c96b83990d46513485986850e76432c6db831106165094009801d029e17c41d68f8108ea0704070881996ce2dec43b8a528be3006c00993cf077a4c842d985f11b363c849b988128be300743ed85f11916467c54e88128d471d9c3cb81f522ee47820fad3a50f12007c14f8673069a4efc11d93131b02092c68589530b5e16e4351801321960ef437c892d222a092c009823b1a1622bc79f904d102610bc3ed81f48f2f1d9c00f829f24324c9a3b3c8190ece0d3468987f526bd146628c87971c2d20669ce8767821204340888067271a1e24192829f24e64f2c9e69333270e513485986850e76195401e83b70ece49ac27591d30aae4c6c5d58ba916fa2d4c5d38ba508b60f0440c47678eae00f404787430f121a14375803d09e20eec96c85b30ece4f6628b850d28cd4f3614f927307f64f2e3c4951b281e35bc342538d803e0a7c25e9219271a4c9a9e3c6c10ddd4c9e9d8951b11fe4efc9899081264d4efe8658db6a7630ff486593131b6d4e3625e938d273b1b04a86538d897a1e2414f92732a361a149c3cd6f26bd28360f28d79141a0c029b7c29f26de) (ReplayFast.packedGroup 6 0xc94070843701ce106c0df83d3219650320dfc3f52431039e24f93e90fb6044c0df8c8b01ce144e0a28147004d127e06080c7036a47ba04fc78d1976199474790b3013e284a21bd2f501c2019c1dc841a886b1e349358399039a1a1472486c91841106e30f820107260e9441787c502f2056c5f98a6317ea4eec5f143b9a4320fe44a98087010a0434033820f25ea007c14f93bd204e53cc09a827b144a0e4e3bd8775181109ee1c789c7136a273c4e189d1139227142bd86b50ef6197c37d88da841304ec97a8325236e076697a829f18022d744e58bef03b21dec10086b5074a20bc415887111ba07bc9a3825b077e441c4a98bda83c331744c541d99802272c5f7877b0402056c8fa413b827608243c481d9175a2e8499192190dd613ac5d483930772254c5d290cb242a07841e08da90fb6378413d82591b710ee614f93130ed210d43cf439383b204ec5d6921909d62ea45d3829f16a608245d0878901c24c6450d858b12a62e9432f83c107720e4c5d989612332106c5d593a908ea116c7e543b99fb2432c6898ec304b23c0a1c9c3250e361a943908b67069a0e4c5be41d98276127c104832501c20ee40ec8513086e13ac5df89cb00f22334a26932b2302300c3abc7271be1144e0ec86bf077204ec24f8789064a038400f829f00ce044408694b709d62d744e585130a32300c624868112b6190437b8c210e0a2d2c84880572a3114661c3877506f6299c5128519173107661dc89530276127c1048789064a038414f81d9086e13c41078791289a1a148c086610eae48543ed81132446244430f8377040201e41a6924502f21f1441783a50eea2e7a488d1d328a606fa3c8c6811a2a45f23abc32516aa26fc5dd8bb7265a2f14100815b219a0e143ba8bbd16d20e94280834d0d722dfa21bd2191f9e2efa0ecc3b912a60e3c09d849f04120c94070829f022210dc278926b0f221d5ca269181145a474c2ab861f040200f4047874302fa07645b18bed14da2f845fa8bfd11ff03940ad86e283b308041c783870eea298c5308a5f14ca0e942bd815b08b61bec0ec47918412127c09d83b9086e13c49f9926a8c3f27441c3898a83d307a448a818b22b510de4a99219177e2fbc5ed83c1219600f47eb8ebd1f42096478043b98276127c1048789064a038414f843724c21e442758bbf16ba272c289807907722334a2686852302187c601838706f6299c9198b98919b0384340917d1222300c1c3877506f6299c5128b990416032c28cc135224d0ee63c48cbb0cca42cc30c83b9213d10de14f93130276127c10487890ed214643c886eb086e1e7e8c991dc886f1a041df87890f3e10d621a84368f3f03844e58bef04021e7c60186f708e22d2a21bccbb24d63a3c21b8961219a385c8f54791a4322efc4e580791bd114663c482090ed21a041df813b093e038414f931923ce279465d950d0b162d744e58bef0a2608043cf85191222300a2c5d2a30b6e279465d926b12164be44b0841e8277127c104829f0f222e844de8b53264623344a98ba50b16432c5d391dd027608ec3e187ab83de441a2c5c2090f222e844668953174a0a7c5a980e50cbe26f41019323093e04345d3813b0f861f144298897088e4d5c3d5858b07fe2ecc5d185250c8a110209dc3251fd205dc5be813b069a2d9a466c29f2626498486591dc8f23127c3c848778416032c089480b978a0e1c52d47698eae1da21dcc5d3085e19441dc8707002a284a3b4d44d0ed118161c2838314d9127e10484bd2432127c5df89cb09b62f9a0f0c757000a078224fc209093d135695a8ba0893f12f490c94b707b707d426384e1138d082614f93a509aa08245ae8513267e4e944e5829f16ba2eb43c4832501c22fbc0ad849f0c0a1bac1ed895317b60394405944d0d0a46043308c03070a0e1c1bd8b7514ce2e64919820b19364ada405cbe7175a08041c780e10d0218a45a58a6721161b8c5fb43db864a181437593a513962fbc24f8bad04021e2407083bf0f3e300c624829f2626038400f868112b6191437b864118421c145a5904d07b6082c0838cd324fa070a3cfc325070a1dd45ba83a5069a20bc8978b868c0b4e944e58bef093e203c34093a5175a007c5f3862914ce239c47f8c02893f056c9d28bad0402038400f829f00ce0214043817917ce1f0c3e2886d105e0e943a38775093e300c22c845b17ee23c43838523129617fc86a8b4a84134cfc10484d5064a0a7c302879f137a2d4c5d48ba70406056c1fa8953174a202ca269181176639cc9ab8b6711260d340f78aa516f9202e14f8b5307ea254c5d280e5072a080c5d383250d023cfc31481e114b2427c89586e30ee62eac3838bb28f3f13543c8c325236d1cfe4e0853b138918a679f87db1b99181610484d521960a7c1fe93132825082699f8085021a0444033857709aa1e2419280e1053e18141fc8953041226f45a98ba9174a2e9c101839502b6039464487c30f8a07bc3cf8897051605f41ad935704da2e3c86a8bb284131e048498209078a20cc292889b2122065c3a0873d0e0e191454e460582120444033857709aa0c94070829f1ab218a44a98605137a2d4c5d48ba504060e540ad80e519121f0c0f7879f220e0a2c0be835b047a09b40f98b8f16fa0c341b64605810a0434088878901c21e048498209078a181441985250eb6)) (q (ReplayFast.packedGroup 6 0x8ec3cb413784022f64a3b8bd681cf30245ef8bd317f6438437d90f0812f010414f8097267a039c5d889bd16a62eb4271820302ea296409b8bb302f6510c0cf889323ee07440f79107174905ee292854302f5067e5d489bd175a080c5d884e3053e2d4ca2181d9112e2e944388953077e4d1a09bc4e3053e2d4c07081372a4a0e040cf8b67112e2e3c5d4881526ba07446088b7c82eb039c4de8bad0406025c5d8877909c60a7c5a98041037e2ecc2388ba502ea074488391b5100505ee8ec8ba282eb039c0208097037e2ecc2388ba5137a2eb41018bb10ef2138c14f8b5301c2007c5d4815b0d6a0764292904d02f62d9c0ba8a2a83b326f45d4815b175a080c5d884e3267a510c53d889711261f140f7817904be441a0dfc9bd175a080c5d8877909c60a7c5a9801f037e47dc5d281d1220e200c44d858d278214941b08ba283a308ec11e933116f906fe4de8bad04062ec499e8ba90d6a06fa073c097267a010407391b7267a0a7c6008b5d139607643bd820123ee0e945ed882b0cbe03940f7828d047608f49988b8682f71e1406380cb018204341058041003e0a7c0e681870d0a4a3c013922b123636ec02f91c9259249a42dc8249181504ee00f813a82ef27442a089c081cf4cf414f84bd140e53dc8fb80e718022d744e58b8717b608f44008c1081cf424c41581ef01ce138c0e889b481cf2d845c5823d2671025e020801f1232025c4de8bad1752056c0bb80e714b205ec0cb8bb282f71dcc8958ba682ef1e2419a8f6716f9039e00f8197176624645d4815b0996080c3c48ba726ae225c3e293ef02f21a140338628812f0104070801f012e05dc073817b032f310c7d2417b98b21e7c48c878121260f14419889b032d05de3c48157868a0cbc7b389b881cf025c02089190f12007c14f80e708e23d9c0ab8b5d17de2e1c5ed823d1002495a0abd093078a20ac29281ef209a12ac065853b16ae2f1c5528b8081cf01043c48f6701cd04ee1e28525209a032c96640e7812e010448c829f01ce2d744e58bef18062e1c1008775047a4c3c1d240e78082246400f829f21260f144178525102a4134065937517c61cfc5c1943f02b6419a04bc041123224da038d1b703c1010609d8353064a007c0208bb1137a01c40e08ba100f217f4073843517661dbc04b8a5902f62e9a04bc09727bd039e09d8041176201c45d085fd137a01e40e0835307320d541928bad0ef2080c4088ba90d96059c0738a5904d22ecc3c281cd125a1a145d18c210a86400a073cbad04062ec43bc8ba1064a007c073817d031a062c0ab8bab171e2ecc380892d08e22e8c2838ba481cf082c6cd81f3038a0424073415780f2080c2fe8779102205f40c68bab0a564eb4764889711261ac43e287f111ba21fc644817704d61abc372910502ae115a038c041137a04ec5d88353064a007c0388bad243210d425e84e917662e9c5d4876f0d3e056c92388e1050b21d43e4925508b62eac8138a59030307dc6774071853e01045a989bd02762ec41a98399064a01c452c818117521b2c0b3826917661e140e6892d0dee228c23d8ba3171e2e9438391d5175509a614f8b53137a2ec407082850702224c5c781ef242e08ec989910704d1060610187790aee0a7c5a983950732007c0ad86b5033e2ecc3c281cd0d0a392436489f90dee11ec5d28b8f0df2060497d419f82b6080c2bb829f16a60e5407082851cee225c44f819f10e21f5c9a380e5077e09a64a98ba480e301044de820302762ec4271877906aa0b2419280e10336162c5d4815b04d20e3441287bf1a6e467454f888900e2414a134cbb10d6a080c19281bf903e2e9a020c13b06a60c94070801f053e06fc3658167008207041e984350726025c996861f00f2080451283a5105e20ac3f888dd03de07a490b823b262609a44a985fd267107a65ce8b970bfa04e43578a6c812f007c1a98355086a1e34107926b02ce1b2c1cc829f219a039c0848a1b03e607a492593e1012e11e20f4d3131d0e163c0f486848a3327441bd89ba87a704ec02081c106a606fc365832501c20a7c1e98519039a1bdc8db8b4a8a33316419287910a311e7e9b48c028a330d4c28c83548f23187c1c980670222043451281e1078a06945358a6d14b617f439488e287a704ec02081c106a606fc3658399064a0f4c3c281cd125a11c423d870728a246dc6008bcf17ee2f6c5df85fd08023f821e9c13b008207041a981bf02ce0e641aa832501c20a7c1c983d30a3313e428c476986f62e6228cd02f12924c4c178941287a7082c033810d021207cc0c681e1078a14946c981c7026a28920f0c9cb0a32300a020c1bf0082083c9b04041827606fc2c583530d960e6419280e100821e140e6892d0dee11ec5a58b9d03c21c1c2718a9d0789010609d81bf0b1631641a981670d960e641aa832501c20a7c1c9861f074a20cc44d87690f2201041fe83d3242e4bdc5cb8b9d12da244c536404182760a7c989804107ea504a3c8c29f01c20d4c1aa861f0ed2059c1cc8325003e04440848085010e07cc47892f7249e0f123b4c4bd12920acc5a584e31739162e1a9816707320d5400f820b0412039c8268107018242741ec83fd07a64f5a104c20b021202140438da0837f04ec10481bf27bd127e531838717e906fe00f813b06a60d541048435041e486493592f50732) (ReplayFast.packedGroup 6 0x22548c843b9825a07ca12fc25f15450aee15d836e87432bdc4d4439593e20cbc4f04393868a0cbc4f1438f803e498a1b5ca4516420e1c583425f94fe097a1b0c36115fe0e1c1bc8b0486c3293c5208a4286b707ec3ba83a0853f3eec7588dd509163e6a146c9fb099e31d2142c997099e2ab213dc3670601096e12d8dd684db324c6be426b88522292134c0ab0501097e6228a8b070231a212dcfc11d66539c7ce4253870a2b5a124c33f139e4e245d8423d8c821e148908705192d07d64e58c0106922eb20f4cd2d08f507860e081be81cf2dec0738b6683b34a5c97841d18a3226f20e0c60527262eca070c9bd1396146407041bf90322dd20cfc05f2145065e06080c7004d05ee5ba8b7925e626da0bbd2cd17cd05d65e98bcf17462f54a7f8a5c82bb43d488c92f682af052ca14414d8c3e26f209dc16522d1025e0fa83db012e272a072c345065e26e2070c177106d01169c093b51396136c5df404181ca010456180e11336011456b8785027628f41bc838315822af4808870926a207340ed81e7221a0dac56a92f5269504ee0208ac3008a2b5c9de8ad10f02080400f813b074a3a84192819715a904ee020804515ae07349de8ad10f0a2b0c10080e5073220cc415889b03de05340ad8acd0d9611ec3838acf20ca2b2a022c0e500822b0c14f8abb01c20e141c3837b157a28f4560820b03164e84159874f0eb61c441b6951d052209b42ff836b224e31ec65d8acd159604d402281551592131414587ff0f8a34e419282fa81cb010455f829f15760e5456180e1133608041988159027649ac90c878d097a055c56b89610ace2b3c51e8acb06f21b8c09c8ac101ca34e40e68ac90f861bdc4a9886d095240e45664157a43212f43c6820f02b2010456183310402038400f83870eea0dec51e83a515824334417839703162b2c56787c510e240e469c8acd026a449c14c80c10ca6366a09dc041157e266c0ac8ac3066208045688781212620cc41581ef0276053451e912b1595053614f8041157603842388ac9051645bc136835b276504ee0208ad1157e266c5618331029a04ec562414d80822b0c56b90931066226c100938526ae2b2a09dc0411586038456b8387147a2b4455f899b0662094c09d413786f24ba2073c38714a5027e1a291b6812f0f6c2678bee8083010400f829f012e055c5a98ba101ce48643c6813714b2027c5d2814d176625848cc8197275213d40e89448829b26f40fb9323053e2d4c070838907022d9c5c7815d267a2ec43b78817029a2ea49ae8b7c82bb486414f8b5309d62e9c45a8ba8813f039c3c6926b012e010465d81e12166242c4b0809e826f039c90c84bd0f1a055c04b8ba126460a7c5a9804123a643340ae93a9174a46fca24885703a221145d483c107e5039e0ab80971742010400f80e7032e4cf409b8bb081cf055c4de8bad0406025c26a8ba126460a7c5a9804101c22ecc3b98175174a254c0739313176205344848b7d26622ea20bac2030ffa16445d4889303a21eaa0abc097008205d4935921902ae4cf40cf8567233213d40bd81bf03b2080493585670f1a258490c84bd071e007c14f8b5514b62edc5dc8bbd01ca1b8c0ac843516fd067e0ab933d02ea486425e80970082038414f83930382187c10083a5105e20ac3e288dd03de07844058079144a05e40ac815b093e067c95e81e90bfa4d744718b8d0d3e12aa0f0c78d041e48649358cbb12a642cc48586190ca2385c28885d52472246c6bb41c182ae0e4c99e81752432025c02080e1053e474c9ef815d037e08041d2882b03de07645aa8bc5176e0e141bd910716d22e4411e935d16fd06fe4e78137137d05763c690cd23a632ec859809f813e4c64509415782ea1e34020815702ea4864275801f01c201040cb84bd012e057430f932d093e080403c815b02f21f0c3e2886d105e0e943a38775260a12845f083bf12a505760ba921909d6007c0708041032e12f493585250f1a025c14f91d3219a06fc0ae82010382076603c8a2d1b9107065dd8bc5176e2ed45dc8bbd0eea116c37d84010a060e920aec9bf13a214644e189c7070a0f040ae89b71ef20acc1ef41bf8f1a43348e9895325f2027a0bdc78501c2007c33283dd2166448432087030d86160c64b8f47173a17f46974175812e039c0e0933d008246dc6008bbf026f17f47c440e78f120104a488097008213c43794097812e49ac90c878d274a12f4274933d01ce2ec44de8ba71752056c35a813711c24e5c5d989610ace2eac52c845b03ee41d209bc15b0509039e04b93a5267a486427484bd0f1a007c14f838f01ce05d44b081bf040207640f0877b02f604dc1d2882b03de441c11e8249086a2e12124c2010ef60e940ad94770d6a14045f241e196c22fcc5ef8a6b17d623fc5fd41d9a3321e344b0921912a60fe404f41bf8f1a258490c84bd003e273c4c589c7138a27243bd81fb08b60e9421a882f137221c44ae417581ce025c9d2933d243213a425e804101c20a7c21b861f0726106c24f820102b60e94417882b0f8a23740f78d39026a4af40ba819f026e05ec35a825b220d067e1ea8bea82eb1e3414f86651d1e4a3c18140e7812e4e9499e921909d212f4935852500820a7c9de91d3204e0ee41c9809f04f608041d28833105620a40f780e7026e05d40bdc20116b651dc5ac4175a20e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10b420c40ef82ae0d541a786c101de0fec6a340ef87f6055c1aa93a50212044467b834f0082043405682a3003e021c0429261064a019c8178133004e06fc07789370cf207845e540ef864a03bc186935902e904ce9d28cf702521dac0af9359026634fc5b3818f26761b2429641bf869e0d5400f8027082e15bc22080ef2a360af20bac6c9037d055e02082a3010e044408486fd04be0d4c0ba81cd02ae0a720bac25f0212044437e80ad24c20fec1a98087010a007c0138041021a0a8c0888109056e05d431c8753053a0ecca14417586a60a8c0ba80ef061a058c7ff8fab1e663b3471c8c9f1eb105d61928163151219e40ba42b786a6007c0a5942906020a7415b83ad0cdd097e08481110dfa02b4043834d04be1ff4a0d425f87f60d349d2810902221bf4930810d015a021c042873f02960c0412f86bf138225143e5425f869a007c37e8027064a019c64a89bd0326038449b92450cf2097c504466b8b6e439c335473f803e1bf4013814b0602105c9f0856f29c626f422040ad815a021c0428111021a197c70084aa8c4313b44de42bd86220a72056c087010a0444084804124c2007c05689210c360a8c14982bd07f3007c1a9835512ba257a15ed5190ba63cba056c01f010e0214088810924c20af41a983550dfa009c056816707f2207c47b81e3a7c20c02056c0870212044415e83550dfa0d4c020814b285202b40f184b58082193a1edc5d328e902b6043810902220af41aa86fd06a6052ca1483db07f602b21edc04103c70734a7e40ad815a10e4a6d40ad821249840438085003e044415e83550dfa009c1a9814b06020c340f980ad08a22bf415994290c4e043419289bb03c50d767278e7b04b2392a1adcff31e6a3f7c3fb8f5a857b007c3138087010a0444084810d008249849d283fb0ba61fc4a8d84550c4222bc1de842f096a0d3c67b8c8f221a3e4c3b681f311e2330c15e834f064a019c0f1830b26b20d6c1ed835d1f550f6e1bb8a6f07b6471c4c741e383c63eac9af92ba896b174c043926100820434084801f07f61884a8d808502220d3437e802702963254180819319220b1c3c184b483c701041b08a8528622a8c62c81e327fe20cc418889b118e3f0c39f8e810f0214fc6df473f95461cfc8158cb08c431afca36937b0c424fda4e0d4e3205e4b9434b8301069d26f600f834d0dfa3da401349bb803e10cc2b788f1016207cc013902d0dfa0d3a4dcc2a122ae0aaa4dac041054526be0a7865e8dfb126c094830086b730646098c33185e29d41bb86fd0a8a0d6a3b4c1d109ae300c3b48bac934f04a4830499797da2e9c1c38a6092db268454a4961856e0c024afcca1060125761868129231a07ca4acc27b0539254e0f294d4929342b433546058f1618142ce494791e2148a3aec0370eb924f691982c68c6718cc98943b9804e04a609483b887f3413c1fc924a925f010440c864e9253439438246638cc617b248cd4311231130626d84c11355246e1aa834f0f164f1a48ccac526162b549bf8fd6922b2b145e185f9178124262e591bb045517f648485fc92272b748db8aea922341cc2de8cae8c3b2d9c4db8345157917f64ec8345182d107e5bc841f15be17e4611441f8bfa517a1a0c61d083d0cee1a0833b13790ca61a0833b0652277a485c5570f8124261a0833b13e118866a381908c3b187431048419082266a47fc2d705d63a62476cae715d626744978adc80df24742e5806e91d344341a748e3991e43fa2fac01f0be9236e1cc86c10c2923366a3864e9003457493245ff900217fa45ac7832119202e4058ba0915b1e0c39e48a5873244a2451cfad1c76068473c48958566507a422c7cb140d209672181a11d05207e972924a9033073461048178a1e11ea15ac6c1056903960728fc6902b2734408c34515a5200e82d88ad24951cce4d788e90e652006917904481cb03945be8335137909ee311827b04fd1ffe0c582688ffb447477c407180e22b0a3fdc9cd17e213145f447f18eb21d3c37747cf97ce1f3c5f6479f8f3e4b123e4c3b129b24b123d5cbd313822e8c4988bce8f3f53646d8479d878223b23cbc9a715ea0cc458543a186f62c0a1c9c3a1072630ec19a89c48f232c3459d838714910e561ca8af286bb0d747408e6a8f03266426b8a828ee71e0c891473f95022aac1bd8a8c8e3f16cc32547118eb61152381c09918bd1c0615983710eb2485a37cc01721d91bde7df8e67091e3ee21e9d0fb07a51b8e46f879d25411b265ba8b71099626da361c1ed0b1e162a1e9d4b1007202241e98a29262d1abe132871e86ff121c4a3413d86fe04f232fc01f29e5140e10085028c5318ec707461f80824262199c77b06650aee38682ba8c0b010c98e4195832a34822c8c78712c116363bc896c8b17007c4ac40838e16020a2c1c50b085a16c420f80210acf16cc23c454384763142264c4c9121114ae02082a08a3307e48e745078752314a085c01b0215140e26194768a03137477244d587521fea255c01f20990ad644a82b4893f2f3c8db8ba288e306ec0da894e88af43f42f64437893e2ea20dfcc71037d10d699e8dfc883707847b743dd9ae649b21cacc3907290f6e1ed83dd070a0e1c53b43f385d60b5c74e43df96722c341a489a8868f0d1c1a28a1887bb306c1c48a9087b72ad463c8383186d0f563b78c4687a7) (ReplayFast.packedGroup 6 0x167c18b93648c47188c38a419f8a86067a361c20f162119e60de80d28cdf083c02092590f0e166421d864e8cd310fc069462186e20aac30ec1010bcb1e348ab43178d060c5a2ddcd871c52099470843718de60dc421a8f848b5b13f43714321a1720c822bfc67101ed0aa61549366862f007c1fe85d30bd640a498983171c92447c970845281ef03dc14e452d851e040218bc3fd07ae40a418b905a8a2f2c6c6b084e1099e2cf2285c47b0bc61b32266c0132965132608082ab01d60a7225cccfb252912ae22784530bc911d631983fc88e3055421bd38f0766048c0908d9b2405107e105811287f304a416343db814603521e9c07303fe1ee21bbd31f09710dc637986e886d33e246e482651d490d761758f6a8677352c165433596f22bac4ce893115b90cae2d091b919c10ca6194832b13aa0cbc4e9432b868a0cd460742bd8cd207f215bd029263e51b2154cdad04c2098c6fa42a393462c7426b8b1885430cac4cd427b81d64dc2096c12d06e509ce4ed841f1f1d09ae09482c483c3187419d88408047432c01141d786de0dc41399082839f24849a7419992da312c1c08c7e82bf48bc1544023804605561cd8101936a0a82011c023012204440868a1b263250e4930803d076e009c7d0874302020d4c0aa902f099a024402082a3245e24620aac4f5196e492c9ec93e08203008c0488111263250e450d803d004e1d0c88085b100820a8c930922f28ca0edc08681010f0624fc91e84410ad238340cc41018046024408893192872286c01e80270e86015488085b31f4201041518109064a0404360834d0646478c162836506d248cc14e951b097a078401b8b7b16de2d9c0eb89b68203008c0488111263250e450d803d004e1d0c88085b11f4201041518109021a0d3c080951b0fe20a7413f8365256e1e9418041018046024408893192872286c01e80270e86015488085b3076e498408686eb020212ec9ec847882031bb425e834f0592008c0488111263250e450d803d004e1d0c1db84231f420104151926128ca042419284f10f82242c8b1842d0f4a06641ab827b05261e940488041054648bc141810d01f6019c996815502be04020aac437029a073c15b81550e4e3fb4723826b1dcd05560aa8feb0f3a3cf215bc2b70e4e3f547208fe51cfe0f0442341cf971a2f840e78c06856f0adc0aa930b04b23b4a0aace351d823f3473781a10136055215bceed1ca63a4479288c91e0909ee4ac909e84bf145c23c41e183822dec0a68b6f16ce075e4738a5283a316f438f41bf928a4f820bac667003e18f42c590b9048a17b20afcfa31d5e09ac71641019d6e3cc47e28e691c6200d4381402380460d540af83fb2a4d01c617593e6806f355c7574023a4c2008c01b835307f640ba01bc02300e24cfc155402380e20a840ba835300e2057c12f880d07a6513437c94b1003e0c948ab86670c921db43c281bf016600dc640875d2442232c14e8423004611c464683fb22ea281c23a81011f763bf47d38fbd1f7e1bdc7da85ad1f7104060338a0f03a204044bd8bb1175a2ecc5d481ff0991040648083a5105e20cc3e287b702f2075c0ad8101130106fe0af825f289a2034324866702ea0d4c03883d30ce61be4a58801f064a00f41fd8089205a232c02b9317242e0a7464681bf03c2281c33c41e19422127a0dfc423140e2bf47d581bf042a283c0f08ed71d8e3b7476d8edf0bbe2d1a12fc07124c205d40af82a10d020d4c37c94b1003e097c01e85d30112232c02b829d0c3609fc8d3865084bf1a0c34083532962007c321863d0a5642e445283d304f650a414e85ed0d85082612c822883c3503c0df82592032403c80b8e450c563a120dfcf1b1e263c64728862b1c3905d60af817524c20fec1ed880e831f19141554175803e057c3c483fb075a203c31e912282bf01c41554157807206e40d98ce28267400c78582591d9d03be35f81cd0f0651bc23d40e18b762a9a056c4dd135501c6038834f010e007c0888109010a03841aa86c112ba03bc0f9815f021a26bc05640ef83ca0c8c147908522fd02b604280e102120444043801f00e20d3c4ae8cf706aa1b049d2832503e6059c188935900ce0fec6a387f106e223b41ae935f06ee29c2038c0e1003e02b404380850222042408680fb05921bf40138095015602bc0f980ef00e20d4c0b3813307f60d7a099c4f3140e19e40994071821a03bc2558525010e021408880e1003e042437e80270156066c0f99261015e025416480ad01f60c949d2834d141a13b435f89b5051e09cc03886ef0f0651d42e2817502ae19e48d0876913d238b20abcb9317aa492499040718a4a108c2b4806702ae05d43b4943100e105d65d388f917cd058e8e08e9882af3abc716857f1f61055601989e918be174480e40ef822204240708087010a498402080ef07f104ce7ff8ecd0afe38e2077c01f0dfa009c05581f3069a283427694e3054609cc94a941a81c3021c042811102120434077865f0936053c08680ad0212007c042808701de4734088865f0936009c058820902aa0104151926105e60db4099835306220a740e683fb021a12ac2928087010a044432f813500820c941af8163085a03847ff9145214904ce00f8085010e03bc8e6810d0222197c084849b004e02c4255926100820a8c917834d137a188433594e30a16)) (q (ReplayFast.packedGroup 6 0x14e6927853887db17c41f883ed1f3d1c6633a871893c32b5c2a28ad093bf034c0dd8dc08e5b2ea45be8bab0e5a2e3a42acb6d16d62d445b9885516c9276e966854718051f2e069803f0f951476674851c93b313b4a5a46a396ce0f145ba41e982aa07a2056c0ad0d4527461fa84508bdb1d442f649918dc20b7c5bc4369829e4a044c8425d84ba3b42133c36904ce37b41318daa84cf099c1308ed09363475c6fd82631b5d0e5e4e889b105960e5c34a49d59122172c920407b9f723ed47178fa700f6399a301c5cb25aa180a4e1cfd11bd63b3ca73900286770cec1ee43998732270a4e9cd1913d51966393865893a3484c1ee473fa08a1cfa104c5cb0411048e09194c2856b0d3415a45038692140a3c0c78b0f010f0e1d583c2939f010484b4771842a1dc2007c399001d272e10e8eee88df16cc23749c983ca3c1a4e3c3e900091f661d387d893871e1472441c38416070a32cc5cd1565054e26881528caf195c32c88a08a73300c5fb853914cd26ee8b08707241618b2477c8ef0b66437a0a8c3dd02a20b2a4d8c3dd26060b2a49fc54517cd0b0e0f281ed127d06964c981a7034a3812160c53f0a662fda113c033044d04b6161812d0581228e4dd88a2932739747b881a31c3d264609084ba876315940e340f7876203da4bfc0b912fd232e00a922890b3477455e4765a6762d9a310c7870ab2533a1aec765119630ba07bc9e7142619c407b801b04a10b863a8862085bf0d7416f82e105ca3aba370d3e30dc24f921aec2df06ba3a92370c6df0dc2402a261ce9b06e50b8e1719124859f0b3c50240ad815a2cfc26289b0815b130c056475f8bf22162014cd8f0052379a227c44f08a21d4c4c94189802e011c54340b1831202c2136c5b90ebe09b2242d233275d0ca6242848f090639d2142c28506522a64265899093833eac7d786db1f6526f680386db200512ae81484aa81eb114c98980f493770b74a8a49b99c963b2c2438ed4936b12147f984871cf1121673f8ff9090a401a477cd83031a23ba4d7cffb2002120c7f849ab872e3a6c84f4415804e03c420a46918bce1a424d1c68b05b626724d0ceaf034e38524ced299045117d6a8c85f49333077c31c42a98f0e450a0ccc2a909ca06624c9c1df0b3925064a082c085bb06940d38e0685ab0b547328fb305ba3d224c7c1471d5123d647a81e8930f1ddc33e491b85e65362134c35509de246a0e2c1c521a609a240bc593102d260640c87370c4125ee5a48b15169e24c44d9496d928a133240fd06b06a5038654e881f01c103d6228844f01ea5092477d0df1b0616e469e42d585aa39641768f6085ab0b5416b8e7e898f3ebc6e98eaf29ce3e62142c28509c2131c4c940f181e223ba4afc0371a9625624aec129192117b63a985ec857f1d44a82408381060afa4acc3f327b525160dc81b303e524fe05886529253174494c822e923340a412788a492034bbc1c548ff8bbe4b8a47bd02d064514de53a8c250a6e30b233fc67f218d23d63ad892883a72de45778aed15c62b84574936b03a50f8627784eb07c123c664990de91db49345a648d991b2152c2a48b2c91b3293c2a38a4686db0dbca81836c919730b42948c248ecb1d9461385271851038654e80e11541232664c8c6506f63132423ca03163201cc4c347f78ea21fda420c353209e281a1d0cb4907422c3a418c8e527c20dbc1b68693266d207e550852f0a922aba402c18d0a391ff61798d888fef1d643b081e88ecb14ec2978c3485a70b4c7a643f391fe4f72169c3f31dc60b4c7b246218eb21d843b281e88aff48bc814857e80e323d494a4037806e01c476a82ed1c950d1e1a38c6b069618823e5c1b71b81148e38785228d431a8451c8b7885cf232c08042d19652396c59142cf859e0b9c1688e56859f39ac1678f4e8f7314fc1e240a7814e33b231ac63520ee05023cec60f22cd18963128bb48f031afc997437f8dba17241bf476d802e34ea3b5cb09162e2cac4d284e9164a140c59147698ac64762129cabd04a62b0a397cbb3236e300a311c7750e5d0d9e1b386228ebb4fbca5c473fa4662394a2846fd85ae0bb472a46f5808226e22c0cac3236e2b42146c581051a138426389f68d9b526c15046c99b9e0bbc6cc46a3966226a42688b388cdf0ef400b846687bf0f7c51189c5069631ca310c34713e5187617d92cf06050dde817837686e3004c1f24329850a2a6a150c32905422b6a18bc80504550aa646c899914020de44f641999342066211ec317047a0aa41b882ab020203ac107800502250c5e37980410dfa08f61b8823d274a0aac15485d306e208f400f878b0dea520c30d86c9020108f61548371020210d41fe90cb077e0c5c6dd8ac315aa266c3bd8201074a20bc4389347159a08f4155866f0d8508f61b882a907fa0f5c2e98101003e05543648667292e08f430d912c862f0dc4154810102aa0a5c18b82950556083c337811285530dc4366861d0c4201041548ac515aa4dfc56a8435133613947c742a9a1960aa49c8861d803e055486583710c3a040415583fd0d864aaca6d80eb041e496402186a30ea607cc389871f099236ec55b8ac315aa2b5c181929c8e3f40a41228167199e40b238ac5fb18091c0e5698ad70c5e2b1a37ec967086a4e446e546f788523dfa366c78b15e226e2357c5dd0d5d1b260aa83710d02) (ReplayFast.packedGroup 6 0x81c93783ff16ca462c5b9840508060f0a06fc11b005a17743c9885d0cae22840b584690806037c22344518d9e09240208979136e138c3bc920900e62af206ec78901b911264bf8bc883cf4f1c1a7418b83ce062c50744018b6616bc66a43d9838e209400743d5a8ea0ed20eaca8103a90f4e0c19138828706f48fc400f801e262a082c68b0232050a007c00f08a1040e1a283a4801f003c08040dd8de21a1435d86bd0b15003e06e896f14b208040078a6302b628f41a2810314b6133c90e87c30f8e1f1443687b5105e241c1d28a5f0e8e51f4917410381ba25bc51e807314b20d14100800f14c6056c0818d0902f229a43e187c510da20bc1d287470ef6128453583bf09de0ff4a4b93f30bc9040e0078a63098a298206eca590402003c531804114d21dfc51e8345218e20bc3e288dd004a296c9d294fb14d500960ad84cf2869003e00780e314d5003e0078a690f1a0092007c00f14b100960828a5b09d249644b7802503aa297c52c877b01ba455451e400f804a041452d81d514be13a4007810314b9075627483d128f2266422a41038692080432d81d5020629b4955896e801f003c52a86b714b20d24863882f11ba041452d84e919a229b485a8a60801f29641a490c7105a234c419885b105220bc4358201020a296c2748873285a059c82783bf07ae0f6452f84591a9a25bc92c820f0e9e1e1ca6d8a6d0a4a075452e855714c229949f084dd092a1cc48828a0d14a6295c0be800e83ab196c49c410583aa04144b741d589ca010453485f714b2054e1a4867e820b296406dc1ff00ea13943bd834929020412012c65502a6296c0ea8a6b07a629a402086650cce25bc52f8a5101ba262c03a81ff21121ecc3d887c510e207bc012934901b62954531823b26620c94a948a5887a70754535815314b617dc32a898b14b208041a48d8c854f037484495230f6107564c581d514d2054c52d87530ec21bc451e80230bf601e46f641d58ce2299c0a98a5b0caa0104332866712de297c52880dd131601d40ff90890f62214c8c7844914c60efc275946d03ba511a0a9c7530caa262c22882a714be15f43af815314d21ddc53084dd039a29b434f83d312de4964274859714c614940ea8a650aae2974317867d118a23746758a3c83ab1ad437d845b24aa21bc43888811152075488243d3931611441538a5f0ebe054c53483d31479040e06e81ff06924f4499288330f6e216c988810282a729844c584510ebe13742cb83d50ab229b434f815314c613a480041538d3e1dbc020896f03fe28f41a5807302a50f564c58451054e297c1ea8a5d0ebe13743338a5114ca50ec20091591fba215c2748871144e298a1eac98b08a2165c2ab8a650ac6262c2cb85250ebe1374536869f0df62964536804112de07fc33386610eb60d2497683d50d6e0dec0738a5514ae0acc8de45978ebe262c22887530b2e2964274850314c51d7e535898b26a61142153ca81054d11462288a66854f0a9c5338671931611465418a60854f1d4c4c5866514d2298c32a82a714d61ddc35a84d10ce225bc8a180ed14c228f42fc834b28f61d7c69888e1077e21d42289255134a116c52e8a650c5e156453646718eee240a153c6650ce20a9a481c90314792a061e88a80950728f4541834514b12a0e26b91b714b12a063a9876109d24ca2153d3a5054d269633886650ea610b48a182a686a34a0482783512296053a21bc1bd086d17f62fe8b09134a0cf457046cd8d9a09224cec5d1133929fe35f8d848d57174411487e311821aac93c86891ead29ee048823c8b37156c2cd407f805e01fa53bc01f14eb22941a945e18bc24f4c7eb480186a640fc163416185c2200425982c302c2337a126c31304990f8e26683e292632b0c56a899b12622b42459c5b10839119603e88b308c929c64178c87261a30fa4f9d43316961f4c4f94a6f819610da412ca6f1c122092537ce671c5e068c7dc474b8e96335a523c01f1a8e1fc44a88ef8945712f43748a2b126d0af63268619057929165b78b6716f626dc9188b748c0b4e9430249bd887a10ec3a047cf937a3fea245ce4b1cda39ec2458d9c8987515c7be84c282bb057487a8a030f9d0f9e105950e87c70f8c27483e6948307c44dac749272d0ca619489b4947301840b442b980420ae4316495392a631ea515c6bf1a8d28a69cc8bae944b1574a2b8d3c81d303a407692351e3d0df699d837d0ec9288e25390c286cf1a541b3847a94334a6c5d945e18bba178478b4a13984215b42529510942330c4619862f18490e3e1c7894488fb11f42448ff8941f393414e49db8b9e4594a17473b8f0e1cea0bbc9db02ed178e2f183e4941b32dc92e83e681c3038450449ed809e27b2501ca030a7e14f45364a09a00637ac7e8848b1d9d280607393591401281610e8063004d280e601854b14cd2806881876493f73f4c6f78ed309164022261c01f098527e63b28b6f16ea294c8888b6692270bec165891293ef17543d049b193622ac2489c327122527ce5d28a5f06f22e524f8c8a3006e294a4f1c29721d5245617084ba85774edc60641c1a0860aea073c1c101cd1c564f1891526fe1c521becb8f06fa29624f6c5d120fd27a62e585c90b8e3ba24f3c15522a50aee15d85c293cb044c075810093c72b549bf8ac493c3174c3d04555834615522f8c9e11479))) (q (q (ReplayFast.packedGroup 6 0x32c11042b9838a15a43d085d5131a03ac946841728fe031c74b8f2121ba487c15c8597039a200220bc1c5227e1cdc20b80eb083d105e018802318d907160e2820b0c36193c0e89457019648ec06580eb0416087c2b293f1086600c42299319143613e427891fd0c5a376c53f803912a50716105861b2456105c0e2864f0c360a449f84417919600c4a324413802a519a1cac5fd146a446c1ca41af84020e0c80d81ae811700f41fd808a880f003c501893f17d90f662e992e0877300bc01a8d9c871f1e1c610859c86bf06342098d3d0882535c90041c989fa1094404407f84ca013c017807f045641fca73849503fe1f743bb91972931020e0e489412316020a1acc4eb28d90c1e2ef89d485fb228c00742dd85ba071c00742f58c86115c2c542f184324b4a15ec1bd0e810a1e15581010cce0a720abc15502ad092e24e8c63180508ce2ea82fd046508fe7b58faf0dba3eca110c04113c1072e02082bc829b0c4c1a94087839a1322018c023006101464c78ca0806300c43308f4300a235bc0a686610082021c10f861b07f6174c125864b0ee651144a68f84814f18642ac40878cc23ca43308f6b00a235bc0a6866106b25114018814d008209441b78ac080a30534330810d07f649840288f7b21963e4477a8e2b1f2a0fa44868eab0b9609648b886cf0fba1e4c84384990159014693083fb029a198408683e91c46021c07d8ef31f123de42e3805121963a94a22823f0066072c47f942f0136512c95c408788463bcc7c486e104b227fc75240858c2241c48314031a4c21984086811102120214043804100620884053842313c20be2053c031029a19840868085010e029c7118f8b0212044411080fb1efe026c865823f9d4a5114019874d285d088611092c7015e0ee2053c3fb0062021c11080850212044433081550252009c05580af0c3601042e9824b1efa1e842ae93e105e2029c85c8c5b08b23e12018c3e9021a19840a682ad0062189c6b7823e84b300cc12c806e84830f745bc423f9d4a3bcca228f791c463e2479485cb0066014404c822b047e1f743ef82870f261fa43ca90870482247496e83071036261a018c14d0cc204341f483fb00623a9477994451c463e242e591710fbe1e54370891c806300c421189fe80630534330810d0222042407d83e906be3e2c7798f791a4a388c7c48f290b8e08542ef83a700a202643088031017a35743d487931142421c34384610932430c7c140318062397c11bc2f5046d0d7e0a68661021a03ec75294451c463e24a008f2884a31d6c26441619f16388c7b58f8d1cbe18ac7c1414d808224840a6401196f22dd40088b70829b05340b0838f0cc20fec930902f080d092e02083fb03af4aac23394da829b49d433081110212021c0eb83fb06be05320ecd42b01cd05367b5800f1942265c0a681391cbd075e1fd92aa82c3021412885e9049640a4887838f24ea0874330810d0222042404383fb03ae0584010849b02524dec0ec804125a210e450383d882c3021c042810902220434330821d24ea0e3c125910f04a20fec0eb85e90b7240a4020802702c24b4421c8417212250ac42284bf07b105860438085021204440868661043a49d41c7824b221e09441fd81d70b7205844d381d98dd23dbc7c88f2b1d4e389464f8f4482c304340ec8087010a042410e9275071e092c12883fb0b5e19ac81494230e9e058432f42f99f161bdc71141d9810e02140848111021a198410e9275071e092c887825107f6075c2dc85af0cd640a4a1180410f1e1a3c0ec80271882058464a41d9893604a492186e905f2106a0ebc5b9050601041af863925561d3ca2b89a703ae19c4013849b05f2076470f8f271d463dd47a090bc8ce30ecc17c89908cbf19841fd92ab080f281c7c2438fa4ea04340888109010a021c32f85b90b66094466384071a220e3a32fd0cb080e021ca1584070082248493a810d0222042404280870cbe126c75f82fb071e24f2203c0852846021c664867d0ce249d408681110212021c66c840701ce2912338d2750ce119f608892750212021c16487f519b20f722c4c53b0b11198633084348ce31e0c7cb88e28cc30c941fd86f2871f0bec181942b062a0e3c8484543800e012c13782832145029e63080a6849b1d643a88543049902fe89987e50f5a1f7441c80330c1e026c2079167017e13ec678459786060bec01f81bd27f9161e217917c89671db41de42f18fee12ca06bc61701ad08c617882308aeb10ec4ff42618ba200bc1728261045915662e9842f0c99138e2e9927e892b172c132895707de282a234c2830201119e21c864e85fb15d417e4389821233f21c3c46707120e1c56e4467947e0e1452143418682008423342cf859e1bf45498e6288b312f4a6e8a0688a303c48af444787ce101e1058087010a197a202d0f3096d100e1aa935106a50f0e1248c85189d0dc650384f31f090c5e2e78316867f0ed41db85af06e1081e51181f282ff3afc39c413b803e04ec812417b80664aa48b840dfa5124714a764011936e138c10187790b0e1b3c495892709321ad40ad845116ee0cfc98a817b23be22249048e9f260e224c2ee85c9090e1a241f7804f0bf200b408d885310fe037c3d187bb119e01f482994210a8a081c0b587d9108620fc008879902fe11a4203916c840f11642bb89270cb6) (ReplayFast.packedGroup 6 0x2d645f48acb138a1dfc0818345040220bc41987c51136044c5dc85fb004a1d9c5f18be712fa4e440a98bea822701045f4877f138a2b2c08188330fa220bc46e8201068a03ac0188293041e4e940898beb016617e4a3d8be30f1213a43d887870b320d4c29281670e621a64007899702fa06aa149c04117d21dfc4e281031066226c100834501d62f9c289829317d9144e5f38a2b236d0a4e49a8bc90526265c20388368533082c2898299060204a401347b1806213a411e478989d249623bdc5cf22ca08aa3b4c76923320aaa3bccce1005e32ca1c4c3fb247d098e011825da88a095612e825504c63c3212ec25d1d1905560aa838887a705541e9432382aa0c8a1fcc15507f101460aa80508eef0554650414382aa050a259c15509651dbe0aa8a6e868305541a0413b82aa04ea337c1550cdd178e0aa85e28edb05548fc476382aa284a1b3c15506cd1d860aa89e28ebf0554478475582aa25b23a6c15513011d2e0aa88168e8f05544a2474382aa257239cc15511e91cc60aa8e968e3f05546e0419f82aa067a285c1550a151c4e0aa8d3a84d70554135412982aa04a2077c15501dd08ce0aa82328e03055440c46fd82aa238a37dc15522e51bde0aa90fe8dd7055484f46e982aa3cba02fc15500bd1b360aa8fe68d8b05544e946b582aa272a356c155139d1a660aa8d9a8d2f0554389469582aa253a347c15512b518560aa86148d0f0554610467f82aa336233ec15513e919c60aa8cb88cd7055464e466182aa324a32fc1551aed187e0aa86948c0b05543aa45fd82aa1d0a24dc155093511ee0aa847a83e705540f945f5999a09ea103c155040d16f60aa81b10a2606dc389459787fa31da09bc00f026e28622c1cf87200e270c36e90028abb07dc9a144df89be17dc3a542ad855a0c022acc0931cc912fe174803510410c068658300895b10c4a56449d8bae3442237c03127d11126224800e84af00bc12b83f100dd1196a6585b32505118650e8d3881e310b40784459823204fa22bc0571f9200c487c44378f12455a1b2c429086d00b6246816f005a0d9221bc60f013642fc8e294ee884b23b4590441f9baa37e43938df6883707ec97544178e4e1734356441380620222201c3ef009e11921e9cf211b36277a1e7c7270b9a1844a7688b704e31fcc403868b04e10f0e21687c8877329cc4eb8139183d0e6e1dc8e4b005a36aa1c7cfb105d239f21c4c0c1036240b46cd40f18b060ef400a8017122102a605480f108390e1e3ee87e30f2623041e785a711f90d9608c868b14610bb62b093e085630bb408c868b056106fe08d82ed2586417a098c13106161a5c0df43238376288c74b43218e9e251a0f1c5bd03c50bc61d582f0863b055421b41038402040a18dc53307a50c660aa87ca86131b1434c42b9841e1812085c1550215016e02d8c54852700c443b407b808201ea066c03f019a06dc0aa8cf884fb087438f4189920a1c02056c0ad25250126024818884f7087448c42738592257a0bac64302e908ce1059168843f007c92841e38b8211ba0e7c4e9139107162e889a2829301cc9069236828f3b4485b8eba815f51fc64684130c5902ae155807b8c36071403d820f015e09ec05593f129b502be03d81c527e6536a055c07b038a52ea03dc1c500f6051c37980af1efa00c494689e12632286c6b781110c5a435c055814904920f741394147804601ea057c1c500f602bc01180310de60f0a057c5d500f600c430d827b251a2784057820b019648ec0118303028e251402a808e815f01ec2ea80ab80624a3401193191436044418181490c5901ee2e9861b13c2071410f8f7d0c3e09f4523807b0e6a1cdc53a407b9efa278415f81cf0156499c4f08f7d057e073c05789bb038a291c13e80c30156100c119861f03fa432c164862718b20ecc0f1884113e601ea0e7c1c51efa2784523827d046618b40e7835284fb071411e4233846607141a7823c8467278410f827d0c8e45049538101251a186c10f8293051e0c8419183550f064434384862d004232aa0e2c9e104fa46640e282b909f1071613e864723320ae40e28101051e0a4c30d821f06320c2411982e109e508ce8cc84bd06360c741198912863700c43239199271613cc4de83f5298d0c268cc8308863300c432391990c36087c1a992a70b1e0c242e142b984fa186c10f82b913c2191c45a42b984fa040414782930736427c37587090e6a27843168015191a51fc32385f507ea519a0e2c31b020212f40e283190c4e3164149828f191a07f44f9862d002a436c15c8db68637040418c947f05721b0a18cc10107360a4c147827d05721c2418c861b043e427c6dd85d511690c66080827d05723cfc3ed84030e120a3c6dd9177273e0cdca084309a1ca13ca15cc03102024c643168a1b1ade0444011827d051e0a4c075839b038a052418182b90712437418c831b0612354a18dd50b06350c663c3838f0632354a15ccd6f0062040498c862d004607141cd811114360524181828f06ca1b34a224149843e052417d83650ec509f62e98f7c84430e1c58a8aef0706293a0d2c1a51326389c0d08e60838b186c10f820b038a4a34110922b0ffe09f48d49371242207cc00a801b21ae48948698445125e0acc256805084430714946913f0572088439a8293184244348e842b985720886105861b2476)) (q (ReplayFast.packedGroup 6 0x87483d80d10466043c07486b4833f06940074177826e039c0c98ab90b8609dc8d940a982ee27fc18191350b6616c425583f51bfe011c5168435015105de4ff83031bfe513489a85b3008e01040de925f23f648cc279861d02ce0c62054d44d23020fa41818145097a007c0cf84f3036602a4862873f0c3a200c0bb41b385f2127a0cfd44d101a1e3410691ab219a192434290b3036650ec0cf8dbb05f21daa0bbd1fb0f5605dc2c144ab89f2474ca294395a00a1c9c8034393a26a516c503417f82b64d5207bc435064a542435e86f3097a4fbc75f950b02fe1e0c89f8101072a0aac1c9803b1df22bec57c91130c4e01ec07b8589099212ac32d879682ff05fc323863f086a0c9400f88b482ff15a421a8783064a05fa153c1b5018e0304816869883ff056c0ff8075054d0d0628a834089cf0734a664343806208f210ad4830d0d05e6267815b04020cc435c90c7105e1f14438834302f1082630783a90b92177c10a88a120de1f7435282088963014c02a8754856b2ffc9fa8bae8487090c15a447391ee0d3a085c7590d7e178a066d0590216486c02980cc88cb3ec47578e2d017e3e8a231c7a9253d117e3c1911288a3132404e81008467041c1194419803e43f2079c0f3020110461a782450991016602c871888170164461440980b240f2144c05905110e1e02c88a886bf01643eb42ef80b223ca150c0591155086e02c88a683ab4eac5b5412b87f6514a085c055243502d68719453077651a4220409d8ec20d4a045c4bd0de6321202ccd71016a339c02c808b008610ec2ba83b71a06358c085809d19e5042e2be848d1ab628b41fa8cdd1a8634a4a55409d816a339c04580591ae202749738d54813b121c18e8cf28117016405a8ce7013a35a46b8808b1aaa118c42e88cf0d1210ec4ff8d0311f634d2045c059016a339c21d80430afa15e42bd857701e20ef41db85b5011632b465e8cb508da1142045c059016a339c21d80431ac60edc6b8857d0af6022c65484e901c652fc6ad408ba0ae10ec02183b703aa128423b82a10a1a04ac107865e80b3357c10d809d1ad235c439280b519ce15f42bd804300b233cc04589ff076e340c1778d630216356c51683f519ba350ca55804f070d042e208835f1a860fdc66e408b884610c40854059816a339c6af821b013a35a46b8808b1ab61c9420485d71ac6340c208835f00b2350c66e8d5507ee47a4211854e8813010c1de90210846042e2048d5080b310446a1835f19ba0fdc95780590b5e16d437384b102150d7e36d857b0aee0fc413284e710fa21ec45888d12065022e10d809d1ad235c439280b519ce358c1af808b1aa90d7e2bd854f08c6108c42f8a2d00d620ec66e83f5250a350a10dc09d1ad235c439280b519ce120c244848f1aaa356c679808ba196340c10d8cdd294e28b406581b1036e17f4045421b9ac60994017821b28a60fa41fa8d43254a181c42182c91949086e0178d6304ca108c2188d510c1e1dea05ac09d1ae215ec6b485cd016a357c2058d030bae1064679821b0912356c4c4927f1ac6350c66e845f05ee349a10dcd71013a35a405a8d5f0e4a1064679840b1a06175c89a821b0afa15e469a8741034e32c4660835f155510662058d03183a123c392842b0aee155444588bb111a235447e85a90a25102e215840b19e6123c0d1860105de362a205c40b1ab611cc6aa84191a86109e1fa846488171224205888f0fce13da20cc4731aaa1c942be84271ac6106466e40b59ae202746b484731aaa15f40788d510c1e10a405a8839116e144e85f8d3488e711cc6a885511abe144c6ad847f08c6219c3f3842d13fe13dc68145518856153a289c42d0a2511ce2be80b5109a21243cc883b08c611fc2398d5b1a06518c6b183e907ea4a946a14513945a27fc6b1806b19ba340c1f483f512ae346c6a14473816a21443f385cd295d109e093842b0af215dca5391e303360b242a98473226510666948956882315ec2bb83eb0db635ac952440b885652920abc15721dd027628983e91e7e35c404e83fb07ea339c6b18cdd1a864a94421883d0fce212c2058dff19e652ac4ff8d028817108c217840b1aa102762898f3f1ae215e42bb8ce71ab60274211842f08720ebc6a88d5f0816122442687991116118c21385511aaa2184679409d9ab63cfc67385d30a2635c420c8d510136161c04e86db1ac502761f4857d0af215ec2bb84e710f221ec41c88d1013a104468b85a30b521a9c3de4587891a37fc67944199ab6174c2898d710af215ec2bb8619014e0f643c2801f1ac6448c36d83d51802468c20c83d119950f562e983d4884f15e42bb84272939144e2c38f3f1ae2174c6738d510a264a1c6af45138af215dc213840b109a222ca658cf3091e527227bc89d1a6911ce3f3888e863f0c04181834d07f10a8623984770ab64b7a12ac2a1063e092201dc03b0a2600c436094f104a900ee072851300620104192803b0e6627bc2fd86c126621ec427b89dd1ff91ec601884f528b51b0628980311a1d00ee289832501ca078401886c1207600ec633477f8f164e523adc98d0c39144e289820b13c9147e9848b768a270c9495682668943329c23942938eb6143c3f741ab8506040a0bec20b0062032c4f24113804e11b428f40258402056c01284cf0f861f14436882f28e21282081c041174e) (ReplayFast.packedGroup 6 0xb840bb913f06e105de0bb8645030e068486581b4834301040498e5f001e06847bb8f6d090e11220c3c63b0c82007c39a868f05c21a043228737096505de02081770cd2061c0dd81eb1c2106ee11181b59c020c0a0c3c12f02ef05dc31d8641003e1cd434782e1188624ca0bbd28700c63e1431d8641003e1cd434782e11886281a0b4c3e9250d057e9f787830e6a01ec08080eb053a1bf400988ae825f4df40498e5e8257024c9be82491cbd04a69b68e7e820f16a4494410589d6258a070c13702ee070413a8d1f04f1034653c8558819f25a44b940a9824a0bcc91640a1821a1a52035c12f26f1016e021806b014202a4a2a806500b64e6c89a85af146607b492f828680b7016c02180a924be1c7c0ef828680b702a405089ff00d64a4406885af00b6033c0db830113d6384a067c1f318f606c406740a9821a0194050804300d603040878107003e27fc02e929101a2061c01380a90d324f5c63d87ed019f46b418040a9a52216bc08689ff0086034402e806500d63cfc3a080a1018203ec00f8a3301520ae48f640a9859247740eb8a08814327fc0508a2d01a102864ff82df00d601741818dff0256514c15e826707d202843818f8b1fa63b4c8048def219e1aba050c75d015101ae4ff80430142033c03583fb20b10286086806b80d6010c1ed80d3021a043c050919b00ca13bc2ce8753020e043c3b680412856386c26440a185920194050805d01f6038207cc2670669034603280a12336010c02e92911e7e16c42d9909b00d603440db810501f2048e4ac8a3705bd03e60db82bd21e6048c1ae84ef259647ec22784450cfe041c07c829523ba074a091cfad0b0628dc1ad4105852219fa068c06b01424a442d980650086041423c8021003a070c068410581424a442d8909b233601940358eeb13a200dc1948c25185a30ac92d8c2d184a0d7429a913f186501ae04980651e7e02840358037065214dc0b0900480d74a442d984a108f2129c96f812f0d310196050804300ba27fc61e91f320ae04142b681230ae216542c980d3008603ec03289e725fe01ac9be848a80cb041c02181cd26021cec18183010e1204a43a191ad0cd6019415d4105808605a4082415186be2212082c04300ba466c05089ff23e6415c61e85af0b6216d40a8925f037a00dc1cd81b50376066c84d85c50e620c8c4e8815f0ad61c5c86a812904d6081c0ea81cf020907560ea8fe4840f075473841cf806e121c0ea8fda82bf497c0de80370a4a13a40af81cf0bca51349198854839f44fc0de81cf0a3e476a0e7cc25185628449dc8c2c82bf1cc40de830306020c344f58d7882a306f401b81b5037603ec020810701821a644fd865302a244fc28f829900be47743814151837a00dc0dd856b09e64c0477c95090e1204a451988588143017405089ff187a47cc82b85b10b6a05440de81bb036a15840af80fb0082041c15386990646073c8c5812904e6147c4fd41cf818201040dd81bd0a1e17fc20e923308aa48bc1fc812927924d6428f8db31579057e050804302be05a60f683d282bf057c05089ff02a206f402190570376497c472873102520c8c2b091f302d20f22094c303060204a418682c682d309cca26826b02d1057e0508c3d0b620174052841d218a057a0b4c51f1f623d7c79c8e7d201a0ac47f1415181a6010c0508f21014227fc0218c3d02464bfc087810700820f6c2da905723e6466c34c820704a2017c01380a52a22073c2c8816906220c5417f81511402147c7d842518142043c82b8107040e010402183db187a16d48a493c304a2251a091c14b024652a4090869883af0b4406ad1c31692151c59a40a1814201749488f3f0b66035424f9175289a0aaa06ac18d020e043c0608207203e1c4428e40a18086364406980d5278641ec083810f014214844aa8693040d05867d68ff31d9e401c34482c4820b3d440828f5680d74d6489b83dc80bb0fd48be816100ba3fdc1fa806a82c30fd4251833e80bb0fd41da85af076e004c1f284a300d63fe41fa806b076a16bc1db801307ca128c7d483f500d6514c1da85af076e004c1f284a31cea0fd4a78919b00d6514c1da85af076e004c1f284a31d961c9c2549239002e00542d985c512ca189c71b836503423f6c25f805d08960d5c1cc8ff305261d2c27c86eb02c20c0c0eb43998c4e1494215848f0e822322162c8fb11ae1f9c86086011b3d0956474835483af0b1412a40638956525c9f981d70ba60ff425594970b3e1e34340843903be1b3408085e70d02174c00f823d07321ef414380631ec50e661cc862906a512ae15581d78082075a11ac2350956040211ac01f0c860ebc11a84ad08723eb40118dbd239512b621784390c7a190c29c85f122c204dc34186811b6e09b493085c305ea1b1c3ac914e895710e4a35949723560d4c1fa81dd0b1e05d21bac2ab23a610e400f85d3095616e48d581db0d061a0430f8375026e10bc13686612196008c8f08fad1f463ea427e8ace895710e41558681292e0fd431e868328d6174c00f85c309561d6417a83530a560c2c86444aba8d629da125c24b0a122f9a23ec47d1fe611fc803449f808612b218ccfb105f31c947d642e38b9e05ea13bc65307a5087610e82e30d9108766d28db51b2d06ce01f849b1409069621785d3014e035c34740e98862010c05280630bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x53c0478f3f29720d54051c041036206dc302803f146e031479f91850146203c50340a3857a0b2400f81bd024e16f405280a311de3512093c0411f9e0ff45e28967083d03160de80c51e7e049c8fd84f30dda1bd2093c2ab037a06c4933805a818b007c01f81270ca6031402d4127836206dc01f81f304c2049c173426183621a640db81f3003e098425d8f3f04d6521440682a484d7098481184ba84c300fc0d88a37036e19ac00f85bd03e6098465b834e84c30a549894259a3f60aaa128c6e115a90906477880484730e9c2e48c56842340347f28ed503c63902103c2d7079d07fe14a805f0d6907ae1c1800e80cb10ec03241e388520b8a0bfc4c502fd075626781fe8277077409d41cf8b82073a047c041011d0146028867e810b085c04240bf885202fa030c06104f9074e29282dc80b319dc02c41af867a06ba09dc1ed0275073e2d9826c81bb4fbc06e41cb896243620e1c10102ea0cda0e0c4a50d1d06ee4d98977165e07fc5a041b58b0a0aaa067c0cf130a2b7a0c8c5fd01c105de27780628217042c37741698bd64c4c81480d70ec105360b4814d0c761a0c2e9819102ee09ec0da417782ee0f520dac1690d02174c341801f029a18ec0c888a503d21a3c0bb877321960104226850b0d22477439e895915c2380437d4191829a05a400f85d30c761a040bb877322fa018c86580410d061d6406b87090e0e064439c8663089a47745958b2516022c9c5949051164506460a6817702d218ec8be86830ba617d4a3a4177829a016c6ff81770e6a061a0bbc1b502d21a0437585d30d06007c0a6863b14e905360da90cb02d21a0c34085d30ca2185c30a819107121bac0a6817683232b1c8be81690d06174c32886150c2e0f64340819102d2010486581b50d06174c32886150382185c6ff83d90376070c8ba82fc83871a0c2e986810cdd07064f58b451ec647720ddc329179106d686585d3077a00f41338ac68357071c4f841918ba60ef401e806307fa103425784b2830f071c17e4177a3ba2b1a0b4c2ab003e174c33689e1099205a40c38ac725a2035c86581771bfe099c3758e1a82ef061c0bb823c830f00c491f41778c9e008c3ed89e521aa082ca0391e082d3174c948415f9c0202ca0aec02f2349039e35e8662819b1e0c4a8847a8197039c02940b583560402047c6670cca4d8a046cefb1f563abc7d78f991c5a0fac12c408982563eca029c0230112175c02940899a22008c029406b80ae0382029c05307ee0fec01883e9007a022402b8421011a0b2451786f3060650ac0358157202a2532046c05300620fec6958a2f0de60902035c5e11f76180c75840558c063aba029c05328c60154048803d28c651941db8053021a108c0e383b1085a00dc23240559cca4df4011830280a71e9401e83b700a6032c0664053807a51941db8a3b077616cc930808f0036015402987470122499c035818d088202d404687532992458c278893704963ee2097c85b054104b62e882e50dbe49ec130412b85ca1b749a040f78bb2176c20540e18826023a05cc5bf0b6a1932059c0b9016637fc07082ab0d02008c1fe812b23a604b43ac80f6825b1bac27940f7816637fc07b82ab0257011c08082350a5a0a541ba82110eed03de07080b31bfe02e481883d9003e23bc40280f700c60aaca868a0704963fea07bc2ab07f60f648e9890f0d9e201412589c281c302cc6ff80b91e7e011c2e9801f055618f43408683267e0b840f4836905e6031c48a867121e6162c17a891b11d604048648352818f07740f690250eed02e60598dff1e7e011c2e983d9003e0fd405c8a8f07ae031c99f86bf1efa07441618404818f018c06386830f1d031e02385d3003e031c31e82aa818f192c17085c30d0219840f184b7204a0eca05ccdff07ea018c1fb8f3f2062174c00f83e9017219cc31e8683018e53148918a0728260d5417980e10be2409440f40e185a6390c76c90131be63c540158306818f02e434080b31bfe1a0c3af83f507b2007c3198101046a0a1ca42952706a902e605983f50ba60f647be81d128ae192c86f863312920a92059c0410c9e1dbc00f80310082064425a83af0ba61f6c03d832503a2515c4f293a30c96513c264817d144a43cc10787fd08ea024c26684bd0dd603840ae40ab8172003a045c3430156007c045863f0c8e22d43a684f2811702ac0188041011603dc00f87370ada4b4479f85d3014e3b843ed85230ec612ca055d3a50ac6010404580f71c0227fc181812a811710e40b480b3018e022c31286691c45022e06380ab1f0a4aac04540c7815605dc1a182aa816702ac3798f8502ee02cc15580311e7e38041f340b3a27e3212055c737015644fc63680ab003e04b40598933025e031c0608276825f04b409780aa8167057c09640ab81563cfc71481691c02138c4ff805d1cbe361c70883dd060616ec71092bd0ef102ae94381770156061c155803109d202cc3ed80a71dc21d8a0d0c5d30395061e39b80b3227e04b4636812f9c02111a096c177055502ae0978187097a05dc05593ef2a1604b40bb91c913fe1d6a096d13f02ee1cdc39a85250d4626341cb823913ee04b4167412f825e38044ff8302830f02cc0bb82ab02ee24cc96880fb00f613d427980310b2a1f6c70c90d51c0227fc1ee83030eca33120bbc01f0e6a1904621863b0d1e) (ReplayFast.packedGroup 6 0x4949164025855600ec5f889cd013e2fa45d78073010a13149d28bc115a60d1401288e7077e0f0460384e717b901ce0398bd1013e2fa42a4819b01562ffa042cbe9139a00ec5f880851809027e5d78815139a0804007807317a200ec5f8815b013e301c3ba80d1016a0e945ff882f10d62fa43fd854708c204d4a728bf908b6124204fc00f00e62f4489f8bff013e04ea05ac9cd04020354602800f00762fc40ad8775074a20bc4198871105203445ff80b517d21fec292855b0d4a11845fc8b77026a121c0c2903917362e241a6945881a301cc5e88541027502d606a8c05001e083448b407397d201cc4e6803b17e202162818bae80e730145d7808517fe27340398811027501ce05a808517fe03445fc845f00e5034604280d117fd01ce0398c06816b02145ff800f015614fc5f440ab975e00ec5f889cd0996415405a813a810b02145e080db180e0354602893b28d6003c5148baf0aae02ac5fc40d5975e00ec5f880d51399036e0428bc1139a00ec5f89437180a2ebc06ac50317d1021601d8bf1139a056c26780db001e02148cc87870ac6260c5d781d500ea2f740d78d7516ee16745fc8be903ba060c09c85330e8a118428c80d52865036e4e6803b17e224ec6028995175d021660389cd00762fc40078baf1452265460280ab17f235d4485808481571dd44e681f7074620cc414882f10e200ec5f8812117d102164c181d517b900ee01d89cc80e714f45f4403b8076260c0428c0500e62ffc101931511321ed4569834b0291027e29d8be8807701cc04280ab14422ebc5ff8ad3007646da042c07317fe02145e084e115a6027c5d740d18a4e2fa2042cbe90d7e01cc5ff84d713b21d3c3c18c07175e0ad48db838506f60c94198814480e72ebc10080ab227e301c5f48073070a0dec5bb8b9b010a30141a484dd0d3e4bb435b8b890566460c4909252810b02ac106815480e702ac89f8c070eea08041d1882f105a1f1446e88d3010a034406d8c050f16166c5fc94df0d4a1e045bb8325069a2e24569815900e64654246817280e701e40398bc10f12260a06dc34903e213744da40d1810a02ac89f8c070eea08041d1882d11a620bc46e84bd09d630141a48a40810b02ac89f8c070eea08041d1882b03de20bc46e820d128614c42a38bf917a206346ba810517ba30141a484dd0d3e4e5c37283330e921ac43598b890c46059c2e381f3010a0a2c5af80eb1306516c27480db178102ae007814f180e2ebc51490a910661f440688b89066204f45ff8be92776239c60284bd09b61e2c5e087891306152c0078139035a53e45fc80ab0aae530209ec545027503460bf8c05029e301c0078baf215220ac40e88330fa228a45f4813d266a03420bfc14f180e003c5d793bb17d105562759446829f003c0a78155175e2ddc0bf8bff17d2135c3dc9117064a0cc45cd935d171105fe4be82aa82ab2fa4602800f027213740aa8b89067205fc3e2882f08362eba0aac18117fe1e1c6028155029e2ddc0078193175e06c4299819717f106c69f5850083271c249a8934f202211ec0c9829a832f06045ff878702aa1c1c0e6847a830330140078be90b1a227c41a8ea1175d05fe19c855c82ab003c36586bf171230140ac8339175e106c41787c503022fa20a7c14f03d62eba0a7c2c901a104f60078c070a962ebc3ba81fb1736442c09e9109026a0ab45bb414597122ddc9e28b9a82770f145f484d7139902d65d781eb16ee50cc51480b503ca273406ac349066230144828b88816b4d445c4832f15a502ae0558bd0815b04ec056913f01aa2cd42948b33016a06d206ac13b015a44fc292853b0a5e2d0c383818d129606d4105810101d607cc45689ad161e2b544a68503167a129c0b380a2815b04ec06a80ad0a4a0962056c42303ae04ec2928145029e02b42a380b4815b0104212901509d202b20a2c5250276082c0a2891715a9053e09d820b0a4a245a0a2c0410d9e05142a38103166e26a458683df0cba18bc33d414580822cec5a689b3162a13740a9413b884604ec46c8a490a9a2cea09dc13b0a922b2a09dc13b149a29242978621149504ee21192be80af1be4a58803d00ae009a062c0c5001e2b442928ac322a223e41bc91cb03c22b0444a80e4818b003c56780c512e2266c5658ad100822b4c3be84d7133e225c449889f10e221fc41a8121159a01045698ac30b022a5c0f0843501ca4cd456040c58ade003c56885250ada0314569877d21a2226444f88c7106a04ec5618205152e2b043848ef9086904ee313843324e242c455d84531591048618d874902fd03162b7892d0ad900de16a8231006d030601880a5841e2792051c33706a63e12050c3191f65023e8008ecd05d63eaa02fc0a5011e00fc51b80c5003e06c40db80a30b5e16dc35e91230182017c33580a10b7a17ac23940a18b5e06dc0d880a10b2d017e0f681210cfe0d340288a3900be17b2060c6bd037a06c40db803f0181028e06280a5011e06f40d881b7007e028c35f80c18556007c09d867c814706c401f80a5018a06f4a8d81b7003e028c93380c102020a0c0758103093607cc0aa81ff147234142ff88ef024f11f44d740a586aa007c0de81b1007e051405192670182065c8f686c481470aac047c0c5007e023c1a880c5011e249400f81b7205e059c33585bc811f06dc01f80a30cfe)) (q (ReplayFast.packedGroup 6 0x1e34340809d020246ac0ee80232196474c32180150036001421794cb0776002400b807906a60d64389832900ea00a203cc64502ea1c3409b94290156399484083b8802b011403184ef2196015c00a876923a6057c70d8234802b011402b801500f246aa00ac1df008a018c277835300ae1e3400a85d30036007c3408101050e091406b809c802b174c02280150f421da47be40158c36011403185d3219613bc00f878d06aa0d4c85c807b23f600543b4852d046900562e983bd0f7a00540c9862c80f7174c21c91350d9a258420c4079808a018c21c85d3226a13bc1a983550f1a1a04366830f0601015e00d82aa808b006c155801b219601ec04b804523ba138c04883f7296200f4a18821f126d011605c80970c861914056807b00f2432c00d801f008a0f6402b840704960ff405b9174808b024402280d08173035405c80970c8a02b400d8967004612f4192872f0e5237c206ac07b0046432c8f040b980f6008c04b8645015a432c0af843d0171033676282651fc102e60e991e0812f01e404b80b380b637fc0c3409d88f61bac04e824c812f0404865807b01661a0c8ee80b9012e1d8437b8013290d025e865807b01660344066868323ba02e43ac8097205e0ddc1a98d471c2d0346a0b8ffc819b1a0c059807b2196477405c8681262621948148009209e0c4c1a087608173007c2e9816907f902ce01e92b0815b01ec03c90cb0036007c76790030266099402b8dea80f702e419285810166033401186cf059201e4865867300f605340568deb1d9e400c1f8832a80f701ec02240cd80f22b543e780ad231219144bd894d20021ca44e040b3a196006c05980910172033458f8de9011e033a066c0b90d06079a05cc4bd064a1602059c07921963cfc0d58dff0c8a02ca03cc68101a201e434183d90ba610e405c86cd0c2e1afc06640d180f21a0c1a983d90ba610e405c86cd0c2e1b2c066c4b3081902e62e9912c80f31a0c00f863b0c821cd4340807914e901ee322815f009310e421e8186803b017c049401b80360124020807b017213242f4870128ad006e02480410172006c34384668037010403d80b9099228cc02480cd020203ac01187510eb23d8c18984510026006c00e834f0d7646c43ed8373058e1d541804049801e02e4020807b099201241a9831302020914068948f003e06940fe40d1808201ec00780b9099201241a98311020203ac07d80232196033406882c9048a035406d820f03e6386c23887da81b70c9462c8c7d01b613e414f40dba8662d2c7a384df17390356185801f00f60dbc2e98e9a8093034416480cd008201ec00780b9099208ec865802301f60c941a69029009222b43759457056e1f0406a813710160dcc4e387da81ab316414f83ed0a2e0a3414288bd10260e742a28a70809303441a68041001e03542dc94570e120124a3240d58e9e1d6400f85d30d590346020807b017213241a7831306aa432c06880d5119a10f40d540d5808201ec05c810108220d5400f86eb0c2e174c37440d181260336105800f004600144f240b9820203ac0118041017221dc77040b9a196040414b802323ba195402083250c4e02e462c8025264a2b0a05cc753020203ac01180411dc2083c9f8914280f3190431d821480ef016c1fe4075908e01d403c807712d501d64ba8075135102de2f5870e816b374c7d783f11f5502ae9ac86830d02187c641409fa6b22af2045d42f12ae4022043c4b12435021622b825c801f0104042808b003e021c31f8647001e22d2045c08b0156021a045c00f006208f4007808b055213cc00f80b7016a007c2798087001e027c1d7905b25ca0c0419340b7816e007c007808b055213cc82d80b5013f021c018809f27c102de25e800f01160aa4043807b016e20c494a83af25ca0b3c18089f8816f003c04582a909e6007c05ac3f5010e18fc3238915087a11ba053c4ed0de5021e0078031047a003c020864f011602e40438783057e1bc2043c041131a193c007808b0552068449880410c9e003c04384bd01160aa40538dff0605029e02086270baa44c405b81c718b2029c39981f50fa60d1a053c1c7033d021e8bb80410c9e003c04582a9131a00c403d80f906760f748e48092801f034421c8f3f014e500c05a80d12332191c00f803121960c9403d80410fb6040426490d50506021c3838705199a09141fe8353097a1b3c0778103019a003c396825b078a287a066c2c1001d021e02080a7280601ec264810101a218fc323801f016a432c066825506a6021c12285c306120ebc97240d1814e034403d80b501aa036c88d90cb1bfe021a06dc26906aa22b4049848506fa4df473240d580824b4400f80d5014d034602092d1003e029c1a7835301a203562e9870481a305dc0538041131a01ec45684850ba601241de40878082021a05ac031041602d402f89e4816b029c865807b008202d4043ce1b010d02d6053810101d60104055898d00f6472410590cb0f060c7c1a788db155102ae01893f8814f0104042c64f02fa3cfc05380850ba602ac8e58fac8157010401887db014e02148658813098604da053c0a70082193c2b7843f0181029e020864f227a00c404fc0410ba63cfc0538439013d0216020864f227a00c429280850ba63cfc053809f8fb62892042c5391e7e0302039cf991f66374c4f68eae8077) (ReplayFast.packedGroup 6 0x3ebc67087e111721f943d687dd107200bca328fb11f6634cca298423299616cc2e281350e4a3eb421d842d08ca38b47d1855703c60d8c04d934520d243cc0fc8fa909fe1a240d48c150f9a176c02c409d9c7e3f8c769817b033650aa047c99d0d1238dc4ce80330b521a243bd8ff6811b40347208fe50f3a3b5201cc03900d50216805900329a23fd201cc013010a011c865808d00722b541db8b1f1382108c0478f0920023b347fe8fff0cb21c9c34e8635041219cc7ee8425085a1d0204ac72b072900e600987f11df21b3c04690cb0072025404e808f20023b347fd8729038a2bbc1798f58813b011c1dd85b3013a049c30390f312360a8c26983a0813b004c1928b0d16762cd439588f8812b014c7d58fb3016a3eb42448b188073011c1dd85b30b5e0edc36790cb010a10ec01c80531ba63abc7d58faf04ae3bea01cc01308461fc477c951b003e00e42af802321e602547f78d652296059420a4039802600e40a592e522960252046d0cb0026021404e86cf298243a401180e30f161fc4a29843b099a042c77c8423012a023204ecad52196004c04289c1013a514c2b284230ed208841b58791059213648008ecd1ffa3ffc34f85f70c69027600987410b3240540ed81dd06a60d540c48360810b01ac02383bb0b5e021404e8865076e291c367842308ae432c00984c7012a017c21d89c3298217c204ac6cf012a145c874836b09821e4204eca331fde0adc1a68606812b023c8008de91d9a3ffc71c802f0e4e041c4ed4085808e0edc211806b2196004c11d8ad51382021404a8b1f011e40047668ffd1ffe38e436b86d10e4e276c31a86110c1a17dc7998289051e2b6204ad45b0ed2472a042c06b008e0eec00983b715aa27042d8805f087610c4441876f137a024c3e780f500120bcc39585f1164234741b68199037501e66e98eaf1ed63eac7d98fa90d1204b203bcdf11faa3b5403c900a80e3172493d8a1680d71bcc128406988fe1aaa016c02d00d2008c86591e100d202a403490cb00d6256400980711b5637b46f78dc50b9601dc04e8dc280ef14b48ee4071a19601ac4ac91dd002601c476890091eba43043ee80770a5a02b203bc61104e101c6865806b12b24774009826513d23b4c74c81630e4e14b474a861104e222dc46786310bf21aa2036c0131da61c9c74c8015040e3a5414794c5028e3aec02785dd0472182430788831d8a4b141e1879f06ae3b3c22189a112020f2a035ced5201609946f84069a1960214133405780ae181a02ecdef0eae374a016d0cb000200f403582630003099c08080951b560e6c14191dd051e3a54000805d005a3b2c16493592156100403b8423087610c476785ad1d89017674a821700263b4c7258e1520f202643fc87ad005a3b2c1d5811b0f3601a470580ba805b0b2467f9358800347741478e95042e3b446d580131da6392c1cd8283005a385483c80990ff21efc03880011d9601b402e811902623a6202ec7ad0f7e01743cd406da3ba36ac1d383a91d763b1468390ab01e2034474c8d2302de116202ece1500da01a409f83631a4603c476240018f7e36ac1d5811b0f3601b402780011d76120402e80d080e3385483c87f3116e1fe43d68099042e171c680842320c602f494485f301fe01a407e819d0346348c2168ec507521b8c26a879b0dfe045c08d81510a0900b674a80131da63b442e3802d087610c47678ec511be1fcc45b8d41208d00b676891dd00b603447578dab1c9605bc0098ed30b8e0e6c76a80ab015e1c9c038802c812b004c1cd81010506477414780ad0166173c30880b70172099406a822f217a1f7489d87f311be09bc04a80cc81ab0b2416c834f06163d7205cc01301720b2416c834f0616371205cc28f050608bc6bf87dd0fe6237c1378de3012b025421880e9245e22cc03b40b79b3a099473d40b3a2d64022057c305061640d474c40ad9e6e09946e140ab9c9617341cd8ecb137206fc686862b02c23b340328e14813b1844001402d9c9600b474c407780ee412a001c68b000609c48d7409780820092048c6d30db21b74204407b8ace0eea00cc5d324fe37c400b807b087200646ce848f1bd5006600b843d00f6380c009821d1b56006421c84231b3a174411687e51bd6068c6bd407b9b56004c6e480190ba6532c1fa83e9002e10e421784231be200cc2e882e5045a1f743f18839118201ec6f08ddf1bba1b7404d92c10b4a169c20791790a621aa203dc033025637b2014c4991b05006600b843d1b1d005e02d8389003202cc4578017005100664ff80131bfe006400b8ed11daa3b2c752837f1c95006600c82230712004c1334019802e00646ff8acb20163fd42438e7a803337fc02e801322fa0fa400780190ce60aaa00cc265005e172c11183dd11221f7c3ca92dd0b423de436e8fd4802f174c1de8017003201ec04892db1c2e11dc06b81c0812301ec2e983bd0032005c3c2863b0d0219bc389870703d101ee8be800f055501e61f7877880eb1bcc37082cb16f100e601c84cd01c1015e57e82fa8023413c008404581da083c0a1877700723a3a00dc4e929b5005610982191d31004e02b8013002a45f2009c439002a01148d581df003601d414380af0d0207743c694970c8618f4322801f085e0eec67a9161002601e41a983e101ce26aa03cd0b906ce41aa03ac045292e))) (q (q (ReplayFast.packedGroup 6 0xfa4390871b0db6242407b85a0801700b400180072196380400f8717002a00a403383fd007200342e383e9008e01540228b13085a03c42d88511009e06e434b800b0e4e3b547fc8e41005e022c3ee87df100e1e540288a370de61b847c685a10c5e05c2028ced507e63d8464f91a5055e3cec1ab8305208a0cb41e88050801727047168eaf1f663ea423f868900f2002c5e6404f808e15c404993fd29b20b241b0804e80ab0034023819b25ca024c9fe82c9009e1c9c1c08ed51ff205747b0404f93823abc7d980691f51011610887271c5a3e8c0f18eae807715cc2b892e5099a0c8492c4039808e10ec65181bd0b6215cc2b8867924b2011497384cd0e9e42844a340299c0201740188156802b38048048faf0e4e402a006cfab0e4e4002005ca3712b1001e016800300160054393800d07ea0fec700804700ba402c7ea85c7005244d46518b13084639047f2800721963b52014c02d0006002c00a87272016171c1fa8fd51ada0fec700805d0e461c7400684bd0a4a0fa409a85d7075a3b54017934100fe125436a862f0cea086c5e48869092d0056006800b07ea0fec1f48dd31f5e3e642e383a70bba3ecc00a85d71d5e084c0178ce126821f7434d8225092900567d7804719462c4c7d1860f002a3d24054823f046e015200ace2d1f663ebc2e382190d1622848ff87dd047e44cc17b8eae801b011c8658122801738047d8800b059200ec7af82d72019002e1fa8e011fa60e9c1fd8def2012359c1f4800b084627fc02d8ed3201a27a410982291b2a4d0424a871b0e421a6c36887dd0cae102a005c3f51c023f4c80483fb07d2011c0058fe3162610b42eb805b17923b4c8068d950d3e4d02005ce012012002c2e4900c80170fd47008fd307f637bc023800b13fe016c76980071c7d002e1fa8e011fa60fec6f79009008e10ec71f80071da6002c11b8f5e8017026c015804f074e002c0cd855f253e1ea43c982f1250a00a47fb400b81364b940058ff707020bc4231400b84324b940a58ff7022a1a3408e4007809e141c0bd811520b9000e023802d2996514ca3294630b8a16c42d98423024601640018095087610b4003900d1c7e3b4c8048fe30452026c0bd87dd26b6066c1c087f30fd2201c07d8247010e3ce46f7800b001a3d7ca6c87d50169003602380a9013a00ea003c0950e4e3b547208fe5042200cc05f819b0702155c8798ff9234a4ff47b04003805a016401c804728c6048ca298423299616cc2e285af28ca001c21d842d011a000c0068e151da23b141d4884f0c1e026c22190bf116e22ec41c88c1081e13ec8798ecb0d12502ca1086cf0dba117475280a90046005427c8dab047215941f1802b240a01b4745400d805a00e4023946302460164003946528a610ec0018423085a023429294cb0b8a12f409a81410cb21f743f0880710ba22e431b85a90c16183c306899d1a9e3f8436786d70dba1b447bf838705de02a443588811ea613d4249811f09321f54913846a8007011ca3294530876518c211842d011a532c2d985b10b8a38fc76990091fc608a40bd809b0fba066c9ad87930fd2201c07d80871bde000c79c800b06ae003421390df1fa61264942400d811e3fdc86787d51f1602a47af400384521f7441c861300064a847af84fb015243cc7c590cf011d002e804800b05060a3c66d8f0e80170ecc140400780b200e402394630246514c21194cb0b6616c42e29465015a11040578085201a40147699009113a069c01987dd0fc6089c41180070016003404c838b1e720d5c9628771051e3c3a042c03928c6011ca3280ad0e82016409194530846532c2d985c5003e021476a8ecf1da2268404883570716208c41388bb11ae18dc20b85a909061aa476586dd0c0e43cc48d8ea4812300e4a31801f008e048c02c94650e8202b40428ecf13423b54a2994cb0b8a16cc05784410846323474a8bed040e037c2418e9900563b2c0548dab1a1e12e2042d453008e5194a3194cb0b8a16cc0578441084616c4a17916700661f743f185ab0c22208c042900720163cec0d382270716001c00583570ee24b141478f10810b50bc3f1882311821f9444687dd0f26514c21186350ce6459c306860b0b521694a6585b3133a1b3c04884250109024621184bd008e109c86f90f3093213ec28a920b0226012c04890031fa217dc1e64091834e0e2c1c68553072202448db40af8846390471d8e151c7a38fc32c814109061f743f08e370f2622e421390df0c6e38cc24c85a9250a26746c78023209102b602c804728c6048ca298423299616cc2e29465086202b48069037200a3f8c0578f3904521f743f1883911824a84a6884fb016b43cc7fb40af808e5194802945328c640dc806843100b2048ca6585b30b62171411487e3118253444438ff6815b514c218804728ca1d0402c94630246108ca6585b30b6217140568ed508623b147678423208e22ec46080af1d2a02d47658483284102d62188886815f081c0e488091d323b2c27d80a913fa00ea056c1410c6a1f8445c86370b52183c7f280ad1fc1016602394630246514c21194cb0b8a51940298dd31f663ebc7578fb119c21f8445c805901561d047d680af1c5a10c48238fa2815f3ebc7d891670b5218d4056c99d0ce61b3c21240ab884610ec2168e2d0f3a3e8a02cd4631d5e011c09180531ba6) (ReplayFast.packedGroup 6 0xfc40404009800e004c0068def005e02cc80485cb045a1f743f480fb044627ec00c8007002600346f7805b07ea10c40048101240e3c3a00cc02d0023003400f801107ce0062008c02d0021007e0168011030d003e98980eb049e043c01f81b300c219aa003c007001a08f402d8043003e003c061810103c2039421a80c90486541a003c007005a00343ed9211030e006605280c4800f00b4003800f086a2b5ca8580e4801f432c7528019001e3e2c7c485c707d200346e480fb0f5e008200cc00d047a12f404b801921963e2413390bb0016008c77988650f021602011c00d2196099c7528dc9005e3e2443187dd0fd211a466d4019a196006456240219de6006c367800d1b9203ec1338ea514fa00bc43185cb20fe3de448487dd0bd616943f980411242150c794401b805a10d4020802515aa24c4561899b0036083c10081531b1a12f427284d10cb618e45628acd28f22b2200dc02100821c54080828315aa24c44cd802300362b3428181028047040400686c3001e0104032803b08761c0c7ff402180821c5400780250016007c080800d097a00b400b89311336536c36192ab02de10ec38180391cf90066133800d80460064010803114364984088800d004e079401e810d28ca44048f486f30b66110412f83c6804f079401e86f3078e143403d4019804200c400c91e90efe032c010820f122e00c40e590cb06050086010803109f200ac010c20f00521274124810102120084013402b805600c404b802d00162c7c7fe402b80ce005a014c067012e3e240058016804f00f43bb83028043044401e80e10bfa00c468780210ea6458c1db4021a3e2062a00cc031233247a200bc02d002b005400c8dc9004237bc0208dd3086a3e9400b87028043003c5624019803200446ce40199ba6432c6d58035026a004c6f785cf05d22af41168ac50fc623046f8805d0602417c56b8de70e820bb401d80c4802f2b140be91ca802b00c456240118006001c56b400580be11c2000c101000217940028011000a10d2008c02d15aa2b441cf8580800b10dc000c00100261bcc370802d15a90006271800107d2174c00292872996061a000c013047a000400880168003432c2e994cb00022b12008c01100261bcc1fd8177087a10e4322802d2196061c01580288023191400883fb0042432c01683af087200cc00a4011887a10e432283d90c7a007c03180270042458424e8053002204dc8ba902504821c2c87b401187b24584009830307ba0064041906d0021009e010805307f60fdc24e86450d061a0421e84390c7a190c00f8013005a472c1299277038e011450a8393014500863418681004218f43218027087a10e4009823d07ea007c022890e804f432c0098645004210e429c89b115aa472c11f40218d0210e432283d90d06073c2c59161075e10f431e801f002608f486583f50042011c8ba8805121e11b416680b101e6009a010c8eb04fe1b1c01084770329011e1fa801304ce17c42c14045838e409448a867121e5006600982ff009200641fd80748033011c024801305fe011411e83f5002e004c06e826700262bbc00c8ae50d4204a47c6816d00ed0126023804900260bfc0228041005a033c00c40498082004c53d40478092193a022c0130595003601e8190801717dc2fd8ad4800700b400180070016003498095091e3a1d0456a86e102020fec18e82ab0d8624c2006c325001a00ec515858080771da4060805b2555003678e82aa8017174c005800d2269002e865801300160fec035400b808e002c7008033002600ac11e4033801e004c15591fb03b100ae00983f51e7e174c89a83d9001e380400f804700560aac31e80c709e62454170836913fa458493b402b87b2380400980a71d7e015c28d8032801b003c0c7400b8016004c11f8ad5002600a4379400b80162b544e0802b21963abc7d885cf00a6374c017822b0fba1e4c0058ad5001a248c48f8d3307d20fd40548faf16763e647d9895900e6125434e85dd02d61b5c3688675182a22848a6860d025d00ae029823d1ed6014c6e983e907ea3ebc7cc90cb1d5e00bc044400d8016003411f8ad4801b3ec47d785c700a6374c1f48135064a40c4757800d1f560fd40548f991e920e9c2ee895700fe00ac3ee868b117e3cb2015c5dd00a6374c0178fb10b8e255c03f87dd0d160b6c3c98741182a05ac0558e931f45003675783e900a6374c7d8800b1f5e00bc25e89570fbe1e54006802b13822422015c5ef15a900362e39041062d002e56b8faf0d9e014c6e983e921963abc017800b07fa01bc77d8783278e40a2005c05307ea1b3c2634007800600b4003800b001a0284014d0cb002b0fec6e98f3f1c5a00ac0098f6b07ea3e647d783e901123aba006c00300160fd41fd80070e2e003427684ef002a00a46ff949501ba3afc0e8914f219600ce12585828053001c04a400d800e003400ac01301290036005802d0006001c86583f5012a37fc00782ab001a2b5456581c30d3e3e32006c6810d061c5c30f82fb04a5002e003802d001a002c04a82f91f650036009806a801702547d84007800600b4003800b219638047ff8fb1002a3b4c0068fe301e23fdc806847f0d121b6c1758070801b38047698fff1f62005438b801f008e0ffc0068e3f087606f401d80d2801b380480685cb22e21f7c3ca80331ace)) (q (ReplayFast.packedGroup 3 0x41f402581010506036400c8007064a006c56193a50b022b4495d88f901de08cc2f8400b805a005c0058019000e0c9404b899b00364c8c863883311361d9c15c8ad0802f2b140058101001a00241118007012e4774132828f174226fc00d9537069a196c2bf8bb68017005c0038009012e00346f6800b069a17ec192899b157e2b0c0ac81790fd62b344be8ad08013001c1a78007003a0c2c00c8009044600b404f401d803200240038037001a088c42c4005800e004c002801905920e3c004c01d000d001600c80070026002473e8005000d00260038013001a37bc01780b32012172c11687e50f4e03ec0048fff02de) (q (ReplayFast.packedGroup 2 0x241cd800300be472c7574009a196040414180050022002c7468009000e00346d5801b064a3b441f882b90b01002e002800d219636ac00d86cf000e004c07d8ed113d2100c75d9029001e42ac1a6809e801300140068dab01f6013403e87a30fd2336c768400580120b2407d800b07d200b400a80050b9e) (ReplayFast.packedGroup 0 0x4155802d0022001400690cb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28930 : (runProg 6 (evenMask 217) (s28930,get4 s28930 0) p28930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R (R Z7826 u40 40) u104 104) u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z5011 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,(R (R Z5413 u22 22) u86 86),Z1873,Z1873⟩,⟨Z2670,(R Z6883 u122 122),Z2670,Z2670⟩⟩,⟨⟨Z166,Z3735,Z166,Z166⟩,⟨Z1075,(R Z5131 u106 106),Z1075,Z1075⟩,⟨Z2140,(R Z5754 u106 106),Z2140,Z2140⟩,⟨(R u88 Z2889 88),Z7159,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5249 u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2314,(R (R Z6205 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u63 Z3140 63),Z7365,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4793 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5343 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6712 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7666 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3601,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5039 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1923 u97 97),Z5547,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2743 113),Z6973,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5161,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨Z2978,(R Z7226 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),(R Z4250 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5276 u84 84),Z1392,Z1392⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3190,(R Z7395 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z688,(R (R (R Z4926 u76 76) u84 84) u96 96),Z688,Z688⟩,⟨Z1629,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6746,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R (R Z7704 u94 94) u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5061 u84 84),Z941,Z941⟩,⟨(R Z1974 u104 104),(R Z5625 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2790,(R (R (R Z7021 u40 40) u104 104) u122 122),Z2790,Z2790⟩⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,⟨Z1283,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1283,Z1283⟩,⟨Z2244,(R Z5846 u106 106),Z2244,Z2244⟩,⟨(R u127 Z3051 127),Z7263,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z483,(R (R Z4302 u22 22) u86 86),Z483,Z483⟩,⟨Z1408,(R Z5302 u84 84),Z1408,Z1408⟩,⟨Z2362,(R (R Z6532 u94 94) u122 122),Z2362,Z2362⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7567 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z719,(R (R (R Z4943 u22 22) u76 76) u86 86),Z719,Z719⟩,⟨Z1770,(R (R Z5379 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2538 113),(R Z6782 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R Z7727 u94 94) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z984,(R (R (R Z5081 u22 22) u86 86) u106 106),Z984,Z984⟩,⟨Z2099,(R Z5713 u96 96),Z2099,Z2099⟩,⟨(R u127 Z2834 127),Z7114,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1301,(R Z5226 u84 84),Z1301,Z1301⟩,⟨Z2260,Z6032,Z2260,Z2260⟩,⟨Z3091,(R Z7287 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5325 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2384,(R (R Z6640 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R (R (R Z7617 u40 40) u104 104) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4982 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u97 97),(R (R Z5396 u22 22) u86 86),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2610 49),(R Z6853 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3557,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z5019 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1892,(R (R Z5417 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2700,Z6896,Z2700,Z2700⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3745,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),Z5137,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2148,Z5777,Z2148,Z2148⟩,⟨(R u49 Z2920 49),(R Z7177 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4146 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1366,(R (R Z5259 u84 84) u96 96),Z1366,Z1366⟩,⟨Z2321,(R Z6232 u122 122),Z2321,Z2321⟩,⟨(R u127 Z3154 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4884 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R (R Z5349 u22 22) u86 86),Z1519,Z1519⟩,⟨(R Z2475 u40 40),(R Z6720 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3295 127),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R Z886 u22 22),(R Z5043 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1934,Z5555,Z1934,Z1934⟩,⟨Z2755,(R Z6979 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5175 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2223,(R Z5817 u106 106),Z2223,Z2223⟩,⟨Z2987,Z7234,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4258 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R Z5281 u84 84),Z1396,Z1396⟩,⟨Z2350,(R (R Z6468 u40 40) u104 104),Z2350,Z2350⟩,⟨Z3196,(R (R Z7427 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z694,(R (R (R Z4930 u76 76) u84 84) u106 106),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6755,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3663,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z963,(R (R Z5066 u84 84) u106 106),Z963,Z963⟩,⟨(R Z2002 u40 40),(R Z5660 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2800,(R Z7042 u94 94),Z2800,Z2800⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨Z1288,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1288,Z1288⟩,⟨Z2248,(R Z5852 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3062 127),Z7270,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4470 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1413,(R Z5309 u84 84),Z1413,Z1413⟩,⟨Z2366,Z6584,Z2366,Z2366⟩,⟨(R u63 Z3237 63),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1787,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2543 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,(R (R Z7732 u94 94) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z147,Z3707,Z147,Z147⟩,⟨(R Z995 u24 24),(R (R Z5085 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2108,(R Z5724 u96 96),Z2108,Z2108⟩,⟨(R u127 Z2846 127),(R Z7126 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1305,(R Z5230 u84 84),Z1305,Z1305⟩,⟨Z2273,(R (R Z6076 u40 40) u104 104),Z2273,Z2273⟩,⟨Z3097,(R Z7292 u122 122),Z3097,Z3097⟩⟩,⟨⟨(R Z562 u76 76),(R Z4737 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R (R Z5330 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2394,(R (R Z6647 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3261 127),(R Z7634 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4995 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7811 u122 122),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7839 u122 122),(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5025 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6905,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z5144 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2157 u34 34),(R Z5796 u106 106),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2953 113),Z7186,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4178,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1375,(R (R Z5265 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2330,Z6276,Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4911 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5353 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u40 40),Z6727,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3317,Z7680,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5050 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u98 Z1957 98),(R Z5569 u106 106),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2775 u22 22),(R Z6990 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z244,Z3797,Z244,Z244⟩,⟨Z1260,Z5186,Z1260,Z1260⟩,⟨Z2230,(R Z5822 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3019 63),(R Z7243 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5292 u84 84) u106 106),Z1400,Z1400⟩,⟨Z2354,(R Z6492 u122 122),Z2354,Z2354⟩,⟨Z3200,(R Z7442 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z702,(R (R Z4935 u76 76) u84 84),Z702,Z702⟩,⟨(R u98 Z1754 98),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2526 113),(R Z6761 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z967 u84 84),(R (R Z5073 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),(R Z5691 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2804 u86 86),Z7063,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z296 u86 86),Z3843,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1292,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2252,Z5862,Z2252,Z2252⟩,⟨Z3073,(R (R (R Z7275 u40 40) u104 104) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z510 u106 106),(R Z4542 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5313 u22 22) u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2370,(R (R Z6603 u40 40) u104 104),Z2370,Z2370⟩,⟨(R u127 Z3249 127),(R Z7604 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R (R Z5387 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2550 49),(R Z6830 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R (R Z7778 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z155,Z3719,Z155,Z155⟩,⟨(R Z1048 u22 22),(R Z5104 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2128,(R (R Z5734 u96 96) u106 106),Z2128,Z2128⟩,⟨(R u127 Z2852 127),(R (R Z7145 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1316,(R (R Z5236 u84 84) u96 96),Z1316,Z1316⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6142 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7332 u94 94),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z585,(R (R (R Z4768 u22 22) u84 84) u86 86),Z585,Z585⟩,⟨(R Z1496 u94 94),(R (R Z5334 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2399 u106 106),(R (R (R Z6651 u40 40) u104 104) u122 122),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7639 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5003 u76 76) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1838,(R (R Z5405 u22 22) u86 86),Z1838,Z1838⟩,⟨Z2653,(R (R (R Z6868 u40 40) u104 104) u122 122),Z2653,Z2653⟩,⟨Z3510,(R (R Z7818 u40 40) u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R (R Z7847 u116 116) u122 122),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5034 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u97 97),(R (R Z5535 u96 96) u106 106),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2732 113),Z6913,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5151,Z1167,Z1167⟩,⟨Z2189,(R Z5801 u106 106),Z2189,Z2189⟩,⟨(R Z2961 u122 122),(R (R Z7220 u40 40) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4222 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,(R (R Z5270 u84 84) u106 106),Z1383,Z1383⟩,⟨Z2341,(R (R Z6324 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3182,Z7390,Z3182,Z3182⟩⟩,⟨⟨Z669,(R Z4920 u76 76),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5359 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u104 104),Z6736,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3324,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u86 86),(R Z5054 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u98 Z1967 98),(R Z5599 u96 96),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2779 u22 22),(R (R Z7017 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z262,Z3813,Z262,Z262⟩,⟨Z1267,Z5192,Z1267,Z1267⟩,⟨Z2240,(R Z5841 u106 106),Z2240,Z2240⟩,⟨(R u63 Z3037 63),(R (R Z7247 u94 94) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R (R (R Z4286 u22 22) u86 86) u106 106),Z472,Z472⟩,⟨Z1404,(R (R Z5296 u84 84) u106 106),Z1404,Z1404⟩,⟨Z2358,(R Z6512 u94 94),Z2358,Z2358⟩,⟨(R Z3224 u122 122),(R (R Z7472 u40 40) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z710,(R (R (R Z4939 u22 22) u76 76) u86 86),Z710,Z710⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2531 113),Z6770,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z7723 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,(R (R (R Z5077 u22 22) u86 86) u96 96),Z974,Z974⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R (R Z7100 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1296,(R Z5212 u84 84),Z1296,Z1296⟩,⟨Z2256,Z5871,Z2256,Z2256⟩,⟨Z3084,Z7283,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z518 15),(R Z4654 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1452,Z1452⟩,⟨Z2377,(R (R Z6634 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z7613 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4970 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,(R (R Z5391 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R (R Z7795 u116 116) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z161,Z3725,Z161,Z161⟩,⟨(R Z1070 u86 86),Z5112,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5749 u96 96),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R Z2880 u40 40),(R (R Z7154 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨(R Z1335 u94 94),(R Z5243 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6184,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3124,(R Z7345 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z590,(R (R Z4785 u22 22) u86 86),Z590,Z590⟩,⟨Z1503,(R (R Z5338 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6672 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7653 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5007 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1853,(R (R Z5409 u22 22) u86 86),Z1853,Z1853⟩,⟨Z2665,(R Z6877 u122 122),Z2665,Z2665⟩,⟨Z3524,(R (R (R Z7822 u40 40) u104 104) u122 122),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R (R Z5014 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R (R Z5414 u22 22) u86 86),Z1885,Z1885⟩,⟨Z2671,Z6884,Z2671,Z2671⟩⟩,⟨⟨Z167,Z3739,Z167,Z167⟩,⟨Z1129,Z5134,Z1129,Z1129⟩,⟨Z2142,(R Z5768 u106 106),Z2142,Z2142⟩,⟨(R u88 Z2900 88),Z7163,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4106 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5254 u84 84),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2316,(R (R Z6207 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3151 127),(R Z7369 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4796 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6713,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5040 u76 76) u106 106),Z864,Z864⟩,⟨Z1924,Z5548,Z1924,Z1924⟩,⟨(R u113 Z2744 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5164,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2217,Z5809,Z2217,Z2217⟩,⟨Z2981,(R Z7227 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4251 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z5278 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2347,(R Z6448 u122 122),Z2347,Z2347⟩,⟨Z3192,(R (R Z7396 u116 116) u122 122),Z3192,Z3192⟩⟩,⟨⟨Z689,(R (R Z4927 u76 76) u84 84),Z689,Z689⟩,⟨(R Z1630 u24 24),(R (R (R Z5364 u22 22) u86 86) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6747 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3651,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z960,(R (R Z5062 u84 84) u96 96),Z960,Z960⟩,⟨Z1977,Z5649,Z1977,Z1977⟩,⟨Z2791,Z7027,Z2791,Z2791⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨Z1285,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1285,Z1285⟩,⟨Z2245,(R Z5848 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3056 127),(R Z7264 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,(R (R Z4303 u22 22) u86 86),Z484,Z484⟩,⟨Z1410,(R Z5303 u84 84),Z1410,Z1410⟩,⟨Z2363,(R (R Z6575 u40 40) u104 104),Z2363,Z2363⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7571 u40 40) u104 104),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1782,(R (R Z5380 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z6786 u40 40) u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3432,(R (R Z7729 u94 94) u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z985,(R (R Z5082 u22 22) u86 86),Z985,Z985⟩,⟨Z2104,(R Z5715 u96 96),Z2104,Z2104⟩,⟨(R u127 Z2837 127),(R Z7117 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1302,(R Z5227 u84 84),Z1302,Z1302⟩,⟨Z2261,Z6036,Z2261,Z2261⟩,⟨Z3094,(R Z7289 u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),Z4710,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5326 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2388,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2388,Z2388⟩,⟨(R u127 Z3258 127),(R Z7626 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4984 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u97 97),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2632 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R (R Z7801 u40 40) u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z5020 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1893,(R Z5436 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2701 49),Z6901,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3746,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),(R Z5139 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2149,Z5778,Z2149,Z2149⟩,⟨(R u49 Z2921 49),Z7179,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R Z4162 u106 106),Z390,Z390⟩,⟨Z1369,(R (R Z5260 u84 84) u96 96),Z1369,Z1369⟩,⟨Z2326,(R (R Z6266 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),(R (R Z5350 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2476 u40 40),Z6722,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3296 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R Z5045 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1944,(R Z5559 u106 106),Z1944,Z1944⟩,⟨Z2756,Z6980,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5177 u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2224,(R Z5818 u106 106),Z2224,Z2224⟩,⟨Z2989,Z7236,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4259 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,(R Z5283 u84 84),Z1397,Z1397⟩,⟨Z2351,Z6472,Z2351,Z2351⟩,⟨Z3197,Z7429,Z3197,Z3197⟩⟩,⟨⟨Z695,(R (R Z4931 u76 76) u84 84),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2519 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3375,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R Z964 u84 84),(R Z5068 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,(R Z5661 u96 96),Z2015,Z2015⟩,⟨(R Z2801 u86 86),(R (R Z7046 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z288,Z3831,Z288,Z288⟩,⟨Z1289,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1289,Z1289⟩,⟨Z2249,Z5855,Z2249,Z2249⟩,⟨(R u127 Z3063 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4510,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1414,(R Z5310 u84 84),Z1414,Z1414⟩,⟨Z2367,Z6588,Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R Z7583 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,(R (R Z5384 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2545 49),Z6824,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,Z7770,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z148,Z3710,Z148,Z148⟩,⟨(R Z996 u24 24),(R (R Z5086 u22 22) u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2109,(R Z5730 u96 96),Z2109,Z2109⟩,⟨(R u127 Z2847 127),(R (R Z7127 u94 94) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1306,(R Z5231 u84 84),Z1306,Z1306⟩,⟨Z2274,(R Z6100 u122 122),Z2274,Z2274⟩,⟨Z3107,(R Z7296 u94 94),Z3107,Z3107⟩⟩,⟨⟨Z567,(R (R Z4744 u76 76) u106 106),Z567,Z567⟩,⟨Z1493,(R (R Z5331 u22 22) u86 86),Z1493,Z1493⟩,⟨(R Z2395 u106 106),(R (R Z6648 u40 40) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3263 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5000 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7815 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7843 u116 116),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5027 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,(R Z5525 u106 106),Z1899,Z1899⟩,⟨(R u49 Z2719 49),(R Z6906 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R Z5145 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2158 u34 34),(R Z5797 u106 106),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2955 113),(R Z7191 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4186,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R (R Z5266 u84 84) u96 96),Z1376,Z1376⟩,⟨Z2331,Z6280,Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z7383,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4915 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5354 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2492,(R Z6728 u116 116),Z2492,Z2492⟩,⟨Z3318,(R Z7682 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5051 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1958,(R Z5571 u106 106),Z1958,Z1958⟩,⟨(R Z2776 u22 22),(R (R Z7002 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1262,Z5187,Z1262,Z1262⟩,⟨Z2236,(R Z5838 u106 106),Z2236,Z2236⟩,⟨(R u63 Z3023 63),(R Z7244 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,(R (R Z4274 u22 22) u86 86),Z455,Z455⟩,⟨Z1401,(R (R Z5293 u84 84) u106 106),Z1401,Z1401⟩,⟨Z2355,(R (R (R Z6505 u40 40) u94 94) u104 104),Z2355,Z2355⟩,⟨Z3201,(R (R Z7469 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z704,(R (R Z4936 u76 76) u84 84),Z704,Z704⟩,⟨(R u98 Z1757 98),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2527 113),Z6762,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,(R (R Z5074 u22 22) u86 86),Z969,Z969⟩,⟨(R Z2027 u104 104),Z5696,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2805 u86 86),Z7066,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z297 u86 86),Z3847,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1293,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1293,Z1293⟩,⟨Z2253,Z5865,Z2253,Z2253⟩,⟨Z3075,(R (R Z7276 u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4550 u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2372,(R (R Z6604 u40 40) u104 104),Z2372,Z2372⟩,⟨(R u127 Z3250 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4966 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R (R Z5388 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u113 (R u98 Z2573 98) 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3458,(R (R Z7780 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3721,Z158,Z158⟩,⟨Z1063,Z5105,Z1063,Z1063⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z5736 u96 96) u106 106),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2859,(R Z7149 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,(R Z5238 u84 84),Z1317,Z1317⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6143 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z7336 u40 40) u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z586,(R Z4770 u84 84),Z586,Z586⟩,⟨(R Z1497 u94 94),(R (R Z5335 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2400 u106 106),(R (R (R Z6652 u40 40) u104 104) u122 122),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5004 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1840 u34 34) u40 40),(R (R Z5406 u22 22) u86 86),(R (R Z1840 u34 34) u40 40),(R (R Z1840 u34 34) u40 40)⟩,⟨Z2654,Z6874,Z2654,Z2654⟩,⟨Z3517,(R (R Z7819 u40 40) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R (R Z7850 u116 116) u122 122),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1919 u97 97),(R Z5538 u96 96),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2733 113),Z6915,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z5153,Z1168,Z1168⟩,⟨Z2191,Z5803,Z2191,Z2191⟩,⟨Z2966,Z7222,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z415 1),(R Z4234 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z5271 u84 84),Z1388,Z1388⟩,⟨Z2342,(R Z6348 u122 122),Z2342,Z2342⟩,⟨Z3184,(R Z7391 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z671,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5360 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,(R Z6737 u94 94),Z2503,Z2503⟩,⟨Z3325,(R Z7700 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5056 u76 76),Z917,Z917⟩,⟨(R u98 Z1968 98),(R (R Z5601 u96 96) u106 106),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2781,(R (R Z7018 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3814,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1268,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1268,Z1268⟩,⟨Z2241,(R Z5842 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R (R Z7258 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R (R Z4290 u22 22) u86 86),Z475,Z475⟩,⟨Z1405,(R (R Z5297 u84 84) u106 106),Z1405,Z1405⟩,⟨Z2359,(R Z6520 u94 94),Z2359,Z2359⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R (R Z7473 u40 40) u104 104) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z712,(R (R (R Z4940 u22 22) u76 76) u86 86),Z712,Z712⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R Z5376 u22 22) u86 86),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u113 Z2533 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R (R Z7724 u94 94) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z978,(R (R Z5078 u22 22) u86 86),Z978,Z978⟩,⟨Z2084,Z5706,Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z7102,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1297,(R Z5222 u84 84),Z1297,Z1297⟩,⟨Z2257,(R (R Z5926 u40 40) u104 104),Z2257,Z2257⟩,⟨Z3085,(R Z7284 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z519 15),(R Z4658 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1455,(R (R Z5321 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2378,(R (R Z6635 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4975 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1801,(R (R Z5393 u22 22) u86 86),Z1801,Z1801⟩,⟨(R u49 Z2596 49),(R (R Z6838 u94 94) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z7797 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z162,Z3726,Z162,Z162⟩,⟨(R Z1071 u86 86),Z5114,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2135 u97 97),(R Z5750 u96 96),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2881 u24 24),(R (R (R Z7155 u40 40) u104 104) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5244 u84 84),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z591,(R (R (R Z4788 u22 22) u86 86) u96 96),Z591,Z591⟩,⟨Z1504,(R (R Z5339 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6688 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7658,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5008 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u98 Z1859 98),(R (R Z5410 u22 22) u86 86),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2666,(R Z6878 u116 116),Z2666,Z2666⟩,⟨Z3525,(R (R Z7823 u40 40) u104 104),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R (R Z7828 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z5015 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R Z5415 u22 22) u86 86),Z1886,Z1886⟩,⟨Z2672,Z6889,Z2672,Z2672⟩⟩,⟨⟨Z174,Z3741,Z174,Z174⟩,⟨Z1141,Z5135,Z1141,Z1141⟩,⟨Z2143,(R Z5772 u106 106),Z2143,Z2143⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7164 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4126 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z5257 u84 84),Z1341,Z1341⟩,⟨Z2318,(R (R Z6208 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7375,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4816,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,(R (R Z5346 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6714,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7668 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R (R Z5041 u76 76) u106 106),Z879,Z879⟩,⟨Z1932,(R Z5552 u106 106),Z1932,Z1932⟩,⟨(R u113 Z2745 113),Z6977,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5173 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2218,Z5810,Z2218,Z2218⟩,⟨Z2984,(R (R Z7231 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4254 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5279 u84 84),Z1394,Z1394⟩,⟨Z2348,(R (R Z6466 u40 40) u104 104),Z2348,Z2348⟩,⟨Z3194,(R Z7397 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z690,(R (R Z4928 u76 76) u84 84),Z690,Z690⟩,⟨(R Z1631 u24 24),(R (R (R Z5365 u22 22) u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),Z6752,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z7706 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨Z1990,(R Z5654 u96 96),Z1990,Z1990⟩,⟨Z2793,(R Z7028 u116 116),Z2793,Z2793⟩⟩,⟨⟨Z282,Z3828,Z282,Z282⟩,⟨Z1286,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1286,Z1286⟩,⟨Z2246,(R Z5849 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3057 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z491,(R (R Z4306 u22 22) u86 86),Z491,Z491⟩,⟨Z1411,(R Z5306 u84 84),Z1411,Z1411⟩,⟨Z2364,(R (R Z6576 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z7573,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1783,(R (R Z5381 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2541,(R (R Z6811 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3434,(R (R Z7730 u94 94) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3704,Z139,Z139⟩,⟨Z986,(R (R Z5083 u22 22) u86 86),Z986,Z986⟩,⟨Z2105,(R (R Z5718 u96 96) u106 106),Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5228 u84 84) u106 106),Z1303,Z1303⟩,⟨Z2262,(R Z6060 u94 94),Z2262,Z2262⟩,⟨Z3095,(R Z7290 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z556 79),Z4726,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5328 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2389,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2389,Z2389⟩,⟨(R u127 Z3259 127),(R Z7629 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4989 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u97 97),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2633 113),(R Z6860 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3560,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u1 Z14 1)⟩,⟨(R u79 Z788 79),(R (R Z5022 u76 76) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R Z5488 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2705 49),Z6902,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3747,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z5141 u96 96) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2152,Z5784,Z2152,Z2152⟩,⟨(R u49 Z2932 49),(R (R Z7181 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4170,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1370,Z1370⟩,⟨Z2328,(R (R Z6268 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4909 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1526 u22 22),(R (R Z5351 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2477,Z6723,Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z888,(R Z5046 u76 76),Z888,Z888⟩,⟨(R u98 Z1955 98),(R Z5567 u106 106),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2761,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z238 65),Z3793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2225,(R Z5819 u106 106),Z2225,Z2225⟩,⟨Z2990,(R Z7239 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4262 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R Z5284 u84 84),Z1398,Z1398⟩,⟨Z2352,Z6480,Z2352,Z2352⟩,⟨Z3198,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z696,(R (R Z4933 u76 76) u84 84),Z696,Z696⟩,⟨(R u98 Z1750 98),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2524 49),Z6759,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z965 u84 84),(R Z5069 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,(R Z5673 u106 106),Z2016,Z2016⟩,⟨(R Z2802 u86 86),Z7048,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z294 u86 86),Z3832,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1290,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1290,Z1290⟩,⟨Z2250,Z5858,Z2250,Z2250⟩,⟨Z3068,(R (R Z7273 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4534 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1424,(R Z5311 u84 84),Z1424,Z1424⟩,⟨Z2368,(R Z6600 u122 122),Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R Z7584 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,(R (R Z5385 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2546 49),Z6825,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z7774,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z149,Z3716,Z149,Z149⟩,⟨Z1023,(R (R Z5087 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2122,(R (R Z5732 u96 96) u106 106),Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1307,(R Z5232 u84 84),Z1307,Z1307⟩,⟨Z2276,Z6104,Z2276,Z2276⟩,⟨Z3116,Z7305,Z3116,Z3116⟩⟩,⟨⟨Z579,(R Z4747 u76 76),Z579,Z579⟩,⟨(R Z1494 u94 94),(R (R Z5332 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2396 u106 106),(R (R (R Z6649 u40 40) u104 104) u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3264,(R Z7637 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z5001 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1827,Z1827⟩,⟨(R Z2645 u116 116),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3505,(R (R Z7816 u116 116) u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z7844,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,Z5531,Z1901,Z1901⟩,⟨(R u113 Z2727 113),(R (R Z6910 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u88 Z1161 88),(R Z5146 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2159,(R Z5798 u106 106),Z2159,Z2159⟩,⟨(R u113 Z2956 113),(R (R Z7195 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,(R (R (R Z4190 u22 22) u84 84) u86 86),Z406,Z406⟩,⟨Z1381,(R (R Z5267 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2338,(R Z6292 u122 122),Z2338,Z2338⟩,⟨Z3175,Z7388,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4916 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5355 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2493,Z6729,Z2493,Z2493⟩,⟨Z3320,(R Z7685 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5052 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1959,Z5577,Z1959,Z1959⟩,⟨(R Z2777 u22 22),Z7007,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z251,Z3800,Z251,Z251⟩,⟨Z1264,Z5189,Z1264,Z1264⟩,⟨Z2237,(R Z5839 u106 106),Z2237,Z2237⟩,⟨(R u63 Z3024 63),(R (R Z7245 u94 94) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R (R Z4278 u22 22) u86 86),Z459,Z459⟩,⟨Z1402,(R (R Z5294 u84 84) u106 106),Z1402,Z1402⟩,⟨Z2356,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2356,Z2356⟩,⟨Z3211,(R (R Z7470 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R (R Z4937 u22 22) u76 76) u86 86),Z706,Z706⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R Z5373 u22 22) u86 86),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u113 Z2529 113),(R Z6763 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7718 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R Z5075 u22 22) u86 86),Z972,Z972⟩,⟨(R Z2028 u104 104),Z5700,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,Z7095,Z2806,Z2806⟩⟩,⟨⟨(R Z298 u86 86),Z3848,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1294,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1294,Z1294⟩,⟨Z2254,Z5868,Z2254,Z2254⟩,⟨Z3080,(R (R (R Z7277 u40 40) u104 104) u122 122),Z3080,Z3080⟩⟩,⟨⟨Z512,(R Z4561 u106 106),Z512,Z512⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5317 u22 22) u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2374,(R (R Z6631 u40 40) u104 104),Z2374,Z2374⟩,⟨(R u127 Z3251 127),(R Z7611 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4968 u76 76) u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1798,(R (R Z5389 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2574 113),(R Z6834 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3460,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,⟨Z1064,(R Z5108 u106 106),Z1064,Z1064⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5739 u96 96),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2860,(R (R Z7152 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1322,(R Z5239 u84 84),Z1322,Z1322⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6144 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3122 u116 116),Z7341,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z588,(R (R Z4777 u84 84) u106 106),Z588,Z588⟩,⟨Z1499,(R (R Z5336 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2401,Z6656,Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R Z7641 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,(R (R (R Z5005 u76 76) u96 96) u106 106),Z758,Z758⟩,⟨(R u98 Z1846 98),(R (R Z5407 u22 22) u86 86),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2656,(R Z6875 u116 116),Z2656,Z2656⟩,⟨Z3519,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7852 u116 116) u122 122),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1920 u97 97),(R Z5540 u96 96),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2738 113),Z6927,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z5158 u106 106),Z1181,Z1181⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨Z2968,Z7223,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z424 1),(R Z4242 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R Z5273 u84 84),Z1389,Z1389⟩,⟨Z2343,(R Z6408 u94 94),Z2343,Z2343⟩,⟨Z3186,(R Z7392 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z676,(R (R Z4923 u76 76) u84 84),Z676,Z676⟩,⟨(R Z1627 u24 24),(R (R Z5361 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2504 u104 104),(R (R Z6741 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3326,(R Z7701 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z922,(R (R (R Z5057 u22 22) u84 84) u86 86),Z922,Z922⟩,⟨(R u98 Z1969 98),(R Z5606 u96 96),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2782,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2782,Z2782⟩⟩,⟨⟨(R Z270 u22 22),Z3816,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1273,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1273,Z1273⟩,⟨Z2242,(R Z5843 u106 106),Z2242,Z2242⟩,⟨(R u127 Z3049 127),Z7260,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,(R (R Z4294 u22 22) u86 86),Z478,Z478⟩,⟨Z1406,(R Z5299 u84 84),Z1406,Z1406⟩,⟨Z2360,(R (R Z6522 u94 94) u116 116),Z2360,Z2360⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7486 u116 116),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z715,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),Z715,Z715⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R Z5377 u22 22) u86 86),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u113 Z2534 113),Z6775,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R Z7725 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R (R Z5079 u22 22) u86 86),Z979,Z979⟩,⟨Z2090,Z5707,Z2090,Z2090⟩,⟨(R u63 Z2815 63),(R Z7107 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,(R (R Z5224 u84 84) u96 96),Z1298,Z1298⟩,⟨Z2258,(R (R Z6003 u40 40) u104 104),Z2258,Z2258⟩,⟨Z3086,Z7285,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4694,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5323 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2382,(R (R Z6636 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4977 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z5394 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6848,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R (R Z7798 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z164,Z3729,Z164,Z164⟩,⟨(R Z1072 u86 86),(R Z5127 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2137,(R Z5751 u96 96),Z2137,Z2137⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7156 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5245 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2300,(R Z6190 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7348 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,(R (R Z4789 u22 22) u86 86),Z618,Z618⟩,⟨Z1506,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6696,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7659 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5009 u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5411 u22 22) u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2667,(R Z6881 u116 116),Z2667,Z2667⟩,⟨Z3536,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R (R (R Z7829 u40 40) u104 104) u122 122),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z5017 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1891,(R (R Z5416 u22 22) u86 86),Z1891,Z1891⟩,⟨Z2673,(R (R Z6894 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z180,Z3742,Z180,Z180⟩,⟨Z1142,Z5136,Z1142,Z1142⟩,⟨Z2146,Z5775,Z2146,Z2146⟩,⟨Z2912,(R Z7166 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),Z4142,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5258 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2319,(R Z6222 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7376 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5348 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3604,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z885 u22 22),(R Z5042 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1933,Z5554,Z1933,Z1933⟩,⟨Z2753,Z6978,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5174 u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2219,Z5812,Z2219,Z2219⟩,⟨Z2986,Z7233,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4257 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R Z5280 u84 84),Z1395,Z1395⟩,⟨Z2349,(R (R Z6467 u40 40) u104 104),Z2349,Z2349⟩,⟨Z3195,(R Z7423 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z691,(R (R Z4929 u76 76) u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6753 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z7707 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3661,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z962,(R Z5064 u84 84),Z962,Z962⟩,⟨(R Z2001 u40 40),(R Z5659 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2796,(R (R Z7035 u116 116) u122 122),Z2796,Z2796⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨Z1287,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1287,Z1287⟩,⟨Z2247,(R Z5850 u106 106),Z2247,Z2247⟩,⟨(R u127 Z3061 127),Z7267,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,(R (R Z4310 u22 22) u86 86),Z502,Z502⟩,⟨Z1412,(R Z5308 u84 84),Z1412,Z1412⟩,⟨Z2365,Z6580,Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R Z7577 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1786,(R (R Z5382 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u49 Z2542 49),(R Z6818 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3436,(R (R (R Z7731 u94 94) u116 116) u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z990,(R (R Z5084 u22 22) u86 86),Z990,Z990⟩,⟨Z2107,(R Z5723 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R Z7123 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R Z5229 u84 84),Z1304,Z1304⟩,⟨Z2263,(R (R Z6075 u40 40) u104 104),Z2263,Z2263⟩,⟨Z3096,(R (R Z7291 u116 116) u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1491,Z1491⟩,⟨Z2390,(R (R Z6645 u40 40) u104 104),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R (R Z7631 u116 116) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4991 u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u97 97),(R (R (R Z5399 u22 22) u86 86) u106 106),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2634 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z7808,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3561,(R Z7834 u116 116),(R u1 Z15 1)⟩,⟨(R u79 Z793 79),(R Z5023 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,(R Z5510 u96 96),Z1896,Z1896⟩,⟨(R u49 Z2706 49),Z6904,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3749,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R Z5143 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z5785,Z2155,Z2155⟩,⟨(R u113 Z2952 113),Z7184,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4174,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,(R (R Z5264 u84 84) u96 96),Z1371,Z1371⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4910 u76 76) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2478 u40 40),(R (R Z6724 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3316 u96 96),(R Z7679 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z889 u22 22),(R Z5047 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u98 Z1956 98),(R Z5568 u106 106),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2767,(R Z6987 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,Z5183,Z1259,Z1259⟩,⟨Z2229,(R Z5821 u106 106),Z2229,Z2229⟩,⟨Z3018,(R (R (R Z7241 u40 40) u94 94) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4266 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R Z5291 u84 84),Z1399,Z1399⟩,⟨Z2353,(R Z6482 u116 116),Z2353,Z2353⟩,⟨Z3199,(R (R Z7441 u94 94) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z697,(R (R Z4934 u76 76) u84 84),Z697,Z697⟩,⟨(R u98 Z1751 98),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2525 113),Z6760,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z966 u84 84),(R Z5072 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),Z5679,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2803 u86 86),(R (R Z7061 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z295,Z3842,Z295,Z295⟩,⟨Z1291,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1291,Z1291⟩,⟨Z2251,Z5859,Z2251,Z2251⟩,⟨Z3071,(R (R Z7274 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4538 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5312 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2369,(R (R Z6601 u40 40) u104 104),Z2369,Z2369⟩,⟨(R u127 Z3248 127),(R (R Z7587 u94 94) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R (R Z5386 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2548 49),(R Z6828 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z7777 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z150,Z3718,Z150,Z150⟩,⟨(R Z1046 u22 22),Z5103,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R (R Z5733 u96 96) u106 106),Z2125,Z2125⟩,⟨(R u127 Z2850 127),Z7143,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1308,(R Z5234 u84 84),Z1308,Z1308⟩,⟨Z2285,(R Z6128 u94 94),Z2285,Z2285⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7321 u94 94),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z580,(R (R Z4752 u22 22) u86 86),Z580,Z580⟩,⟨(R Z1495 u94 94),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2397 u106 106),(R (R (R Z6650 u40 40) u104 104) u122 122),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3265 63),(R Z7638 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5002 u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R (R Z5404 u22 22) u86 86),Z1828,Z1828⟩,⟨Z2652,(R (R Z6867 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3506,(R Z7817 u122 122),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7846 u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5533 u96 96),Z1906,Z1906⟩,⟨(R u113 Z2731 113),Z6912,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3760,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R Z5147 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u34 34),(R Z5800 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2958 113),(R Z7216 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4218 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R Z5268 u84 84),Z1382,Z1382⟩,⟨Z2339,(R (R Z6323 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3177,(R Z7389 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R Z4917 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u104 104),Z6731,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3323,(R Z7687 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z914 u84 84),(R Z5053 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1960,Z5583,Z1960,Z1960⟩,⟨(R Z2778 u22 22),(R (R Z7016 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z256,Z3810,Z256,Z256⟩,⟨Z1265,Z5191,Z1265,Z1265⟩,⟨Z2238,(R Z5840 u106 106),Z2238,Z2238⟩,⟨(R u63 Z3025 63),(R Z7246 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R (R Z4282 u22 22) u86 86),Z471,Z471⟩,⟨Z1403,(R (R Z5295 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2357,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2357,Z2357⟩,⟨Z3217,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3217,Z3217⟩⟩,⟨⟨Z708,(R (R (R Z4938 u22 22) u76 76) u86 86),Z708,Z708⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z5374 u22 22) u86 86),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2530 113),(R Z6768 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7722 u94 94) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,(R (R Z5076 u22 22) u86 86),Z973,Z973⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R Z7096 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z299 u86 86),Z3849,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1295,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1295,Z1295⟩,⟨Z2255,Z5869,Z2255,Z2255⟩,⟨Z3082,Z7278,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z513 15),(R Z4653 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,(R (R Z5318 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2376,(R (R Z6632 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u127 Z3252 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4969 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1799,Z1799⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6835 u94 94),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3463,(R Z7788 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z160,Z3724,Z160,Z160⟩,⟨Z1069,Z5111,Z1069,Z1069⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5746 u96 96),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2870,(R (R Z7153 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1328,(R (R Z5240 u84 84) u106 106),Z1328,Z1328⟩,⟨(R Z2293 u76 76),(R Z6168 u122 122),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7344 u94 94),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z589,(R Z4783 u84 84),Z589,Z589⟩,⟨Z1501,(R (R Z5337 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6660,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7642 u94 94) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5006 u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1848 98),(R (R Z5408 u22 22) u86 86),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2664,Z6876,Z2664,Z2664⟩,⟨Z3521,(R (R Z7821 u40 40) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5038 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1922 u97 97),(R Z5544 u106 106),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2739 113),(R Z6971 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),Z5160,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨Z2977,(R Z7224 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),(R Z4249 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z5275 u84 84),Z1390,Z1390⟩,⟨Z2344,(R (R Z6424 u40 40) u104 104),Z2344,Z2344⟩,⟨Z3189,(R Z7394 u122 122),Z3189,Z3189⟩⟩,⟨⟨Z677,(R (R Z4924 u76 76) u84 84),Z677,Z677⟩,⟨(R Z1628 u24 24),(R (R Z5362 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2505 u104 104),Z6744,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3327,(R (R Z7702 u94 94) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5059 u84 84),Z940,Z940⟩,⟨Z1970,Z5613,Z1970,Z1970⟩,⟨Z2787,(R (R Z7020 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R Z272 u22 22),Z3817,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1282,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1282,Z1282⟩,⟨Z2243,(R Z5845 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3050 127),(R Z7262 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,(R (R Z4298 u22 22) u86 86),Z480,Z480⟩,⟨Z1407,(R Z5301 u84 84),Z1407,Z1407⟩,⟨Z2361,(R Z6528 u94 94),Z2361,Z2361⟩,⟨(R Z3227 u94 94),(R (R Z7487 u116 116) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1765,(R (R Z5378 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2536 113),Z6777,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R Z7726 u94 94) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,(R (R Z5080 u22 22) u86 86),Z980,Z980⟩,⟨Z2096,(R Z5711 u96 96),Z2096,Z2096⟩,⟨(R u63 Z2826 63),(R (R Z7111 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1299,(R Z5225 u84 84),Z1299,Z1299⟩,⟨Z2259,(R (R Z6004 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3087,(R Z7286 u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),Z4698,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R (R Z5324 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2383,(R (R Z6639 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4980 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u97 97),(R (R Z5395 u22 22) u86 86),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2598 49),Z6852,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R (R Z7799 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R Z1074 u86 86),Z5129,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2139,(R Z5752 u96 96),Z2139,Z2139⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7157 u40 40) u104 104) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,(R (R Z3986 u22 22) u86 86),Z364,Z364⟩,⟨(R Z1338 u122 122),(R (R Z5247 u84 84) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2313,(R Z6192 u94 94),Z2313,Z2313⟩,⟨(R u63 Z3136 63),(R (R Z7350 u94 94) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1507,(R (R Z5342 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6700 u122 122),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5010 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5412 u22 22) u86 86),Z1871,Z1871⟩,⟨Z2668,(R (R Z6882 u116 116) u122 122),Z2668,Z2668⟩,⟨Z3539,(R (R Z7825 u40 40) u104 104),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28930 ok28930)
