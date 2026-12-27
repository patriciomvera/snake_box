import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35644 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 882798990016725028) (lf 90117)) (node (lf 10477894764999764770828) (lf 5756068777307456864272) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 860278797419986952) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 860261) (lf 1004423676470984774) (lf 860261) (lf 860261))) (node (node (lf 79791760533807327459983364) (lf 3473729) (lf 846777896424374314) (lf 79791760533807327459983364)) (node (lf 864779649611399312) (lf 1134990677303263256) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13490512009) (lf 1044912086343999500) (lf 13490512009) (lf 13490512009)) (node (lf 925797) (lf 6272640657369000624136) (lf 925797) (lf 925797))) (node (node (lf 11745222795) (lf 3285391) (lf 1044943977818423366) (lf 11745222795)) (node (lf 96218744414351) (lf 113255335444532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 120959097602084) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 1098955282677268492) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237015) (lf 5637570595) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 131954818023496) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 1004418177570586674) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 1044916484390027284) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1335435) (lf 3359007) (lf 990893079265738788) (lf 1335435)) (node (lf 121508719763613) (lf 102264245534736) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 909801897895477256) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3162443) (lf 846777896961245234) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 113260167282716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081278475) (lf 828743701672427540) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 846777894142672904) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 3187075) (lf 8117513256112264724548) (lf 1187983)) (node (lf 32439284424723) (lf 9150449851752004452406) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970954113218) (lf 122608164323366) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 6789203536828359393292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 16107044940) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 1004418177973239864) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 846774596413046804) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 990900775847247908) (lf 9463472261)) (node (lf 221199) (lf 7379400274593406222360) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 76972189581324) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6124949611188743929864) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3277139) (lf 9002902918560800620594) (lf 13624369291)) (node (lf 1908921) (lf 109962840309806) (lf 1908921) (lf 1908921)) (node (lf 42336231399437) (lf 990896931314827284) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 8117450172732132589576) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 878304191582781456) (lf 9003056064037875679324) (lf 12013707411)) (node (lf 29140480991253) (lf 102260219150394) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509764628) (lf 1044957720237375526) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17249018101) (lf 945859285236727820) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893321) (lf 13423370312) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 122609104027722) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 945859285773598740) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 1564823) (lf 100065759117336) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 882810539720867852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 7305577260705321746440) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 702640716170477700) (lf 3277149) (lf 7748515317645549535288) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 864793387331960884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 105015708942372) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 7453151215494289850380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509573) (lf 107212853313564) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669491) (lf 119859653066816) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430052505) (lf 990896932791222314) (lf 14430052505) (lf 14430052505)) (node (lf 16980599019) (lf 8117513225325939146764) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 688195) (lf 6107127827) (lf 6107127827)) (node (lf 1135012671898730652) (lf 105014501302310) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 990899682979577924) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8117513229723985657876) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 1044928579017981988) (lf 155659)) (node (lf 10478164982626875768844) (lf 702640710196887568) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17248559293) (lf 1004396184519131144) (lf 17248559293) (lf 17248559293)) (node (lf 958565) (lf 1098987168514957382) (lf 958565) (lf 958565))) (node (node (lf 84122371432583) (lf 3178821) (lf 9002839863767970807850) (lf 84122371432583)) (node (lf 417827) (lf 95667980976156) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1099000914021089292) (lf 15638012101) (lf 15638012101)) (node (lf 1024077) (lf 7231889363602151653384) (lf 1024077) (lf 1024077))) (node (node (lf 13892968591) (lf 3539313) (lf 990907379359645778) (lf 13892968591)) (node (lf 1581231) (lf 131948912214068) (lf 1581231) (lf 1581231)) (node (lf 63228026200147) (lf 127550328922148) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147447) (lf 846767998806310924) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 119859854393396) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023605) (lf 981897974504865868) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 1044957721042681906) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 7231871355800711905300) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 108864268189732) (lf 7158066364012550996100)) (node (lf 121508719730829) (lf 109960827043856) (lf 121508719730829) (lf 121508719730829)) (node (lf 46734412128261) (lf 1004418174752014344) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1098993770618060882) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3293515) (lf 909830490767835186) (lf 5033271307)) (node (lf 15503581351) (lf 119857237147676) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 122608164175892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 8117396129536604045320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 3441021) (lf 9003002007648207601732) (lf 10805715085)) (node (lf 92487031301390908245950482) (lf 12214435894) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 891817740720455718) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 8117369110137863028748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143619751945) (lf 102265520750650) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 963883575726997582) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725718605853) (lf 1044936275599810616) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 8117369114535909539860) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 990902974870536228) (lf 13221601413)) (node (lf 778255) (lf 783709901536215064) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 1004393985764278284) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820872) (lf 7231754255613330292744) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1140957195) (lf 3490133) (lf 8560235103986494619698) (lf 1140957195)) (node (lf 3959808043) (lf 11677630510) (lf 3959808043) (lf 3959808043)) (node (lf 6241755205) (lf 1044916484390510612) (lf 6241755205) (lf 6241755205)) (node (lf 7718199347) (lf 9002956938666584981512) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 9663963152) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 131953878499386) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 860288695306485802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 7305793435686459179020) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780629) (lf 119859854393420) (lf 10805780629) (lf 10805780629)) (node (lf 7010609527555859234970) (lf 136353804124246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 122610311987292) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 7305793449980110340134) (lf 13355835527)) (node (lf 2214830105) (lf 105563317338136) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 891789698409218060) (lf 1646665) (lf 1646665)) (node (lf 876587) (lf 9002677715489687502856) (lf 876587) (lf 876587))) (node (node (lf 85771571798148) (lf 3162467) (lf 8560181064089500958776) (lf 85771571798148)) (node (lf 303117) (lf 900825483422728244) (lf 303117) (lf 303117)) (node (lf 113813078204559) (lf 107764957872164) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 9002677717688710758412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371656237074) (lf 1135014318951071772) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 109956800544840) (lf 135801968418983) (lf 135801968418983)) (node (lf 14362935448) (lf 1098983323848310826) (lf 14362935448) (lf 14362935448)) (node (lf 16846315707) (lf 9003001976861882023948) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 122610311200831) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 1044942872669577284) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 9003001981259928535060) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 882803388063301668) (lf 1138821)) (node (lf 103914386186381) (lf 85771570872336) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 103363220594696) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 990902975072010314) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432581) (lf 3293509) (lf 1044938479052324906) (lf 84122371432581)) (node (lf 6778429477) (lf 100066027552796) (lf 6778429477) (lf 6778429477)) (node (lf 15638012041) (lf 860278798225293332) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 846774595607740424) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 3342709) (lf 1098999267974873180) (lf 18143082815497)) (node (lf 1974465) (lf 16107044916) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 134155384815652) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 6567806579146423091212) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 138549404860468) (lf 12282175639) (lf 12282175639)) (node (lf 11511308765289750364184) (lf 119852807913548) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138003407790235) (lf 122608164470840) (lf 138003407790235) (lf 138003407790235)) (node (lf 1139548161054572732) (lf 9002758786880050085908) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 127555966140452) (lf 2483101701)) (node (lf 8117414157133615939724) (lf 1116971880478769168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926681115941660810297348) (lf 1044909887320743944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1044957723861254236) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3408207) (lf 7305793456577180106802) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 819750793317351470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 891817739512496148) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 891816089439748104) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187977) (lf 3408255) (lf 9003056051943247773766) (lf 1187977)) (node (lf 837769598262853778) (lf 1116992771199762486) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158341) (lf 945860936248999974) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7231952416195958210572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330320810210796666888) (lf 12885426211) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11584834533905444192282) (lf 131955220676686) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68725718491165) (lf 1099000916973879352) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 1098993765584617508) (lf 1006706695)) (node (lf 1319055) (lf 864774695634239512) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 801717705861644300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 8117197971152999383048) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 42333143965709) (lf 3490135) (lf 9003056040948131495986) (lf 42333143965709)) (node (lf 32438747488267) (lf 9298276001523035996206) (lf 32438747488267) (lf 32438747488267)) (node (lf 12249052438445024641036) (lf 91263693275172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 666609713080860684) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150485886046581620800) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 882798991828877354) (lf 14430134423) (lf 14430134423)) (node (lf 9445854497302812360888) (lf 8560172032700990390284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458905) (lf 113262784577614) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 136355548954736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 891820491177246788) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 8560172037099036901396) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 9002956955159259398182) (lf 7305658333200028598407)) (node (lf 4362346521) (lf 109961363914776) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 1004413776973873164) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 828737101985251336) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3309923) (lf 9003002001051137835064) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 1116998268757737524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932113) (lf 108858027065380) (lf 16174932113) (lf 16174932113)) (node (lf 112434676543674628493180980) (lf 828739301008506892) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86321931657363) (lf 107214061338670) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 1135017065582264392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644636824) (lf 122608164421682) (lf 16644636824) (lf 16644636824)) (node (lf 9298289549712696230074) (lf 801722100888141844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 14631329882) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 630578720997998600) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1099000917779185732) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 103365233393700) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1044932977064558628) (lf 1138823)) (node (lf 103914654638229) (lf 79170474770448) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 1004410478170505224) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1044957722653294666) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 3227975) (lf 8560181056392919564330) (lf 10268844169)) (node (lf 56628540203047) (lf 8043681221830785957916) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174317131) (lf 1004396185324437524) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 7748434226463977652232) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 7748542345840383574084) (lf 1224996691971768328)) (node (lf 32439284441139) (lf 7379562420672666271798) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 1004400584578973734) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 7305676342096147333132) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 900819991971561526) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 138546787287116) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 891813887665029176) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 8117333085738890510356) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 945863679390810148) (lf 4630618117)) (node (lf 270359) (lf 119856431841296) (lf 270359) (lf 270359)) (node (lf 109964384813188) (lf 860268902083624972) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 1099005860212703327) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3539279) (lf 7453376416366379712562) (lf 13624254603)) (node (lf 12416508041) (lf 11677368366) (lf 12416508041) (lf 12416508041)) (node (lf 1053962173196812426) (lf 1004413777510744084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974505) (lf 1044938476770623496) (lf 1974505) (lf 1974505))) (node (node (lf 5570207763) (lf 3539327) (lf 9003002010946742485066) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 136351656640566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 990883183862710310) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554745) (lf 8560117989505461846028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345582600) (lf 1116998271643877440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648923) (lf 14630469716) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 108864470483014) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 8560117993903508357140) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 846770199574429734) (lf 2617368583)) (node (lf 1269903) (lf 1080947480969248792) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 1004403881369075724) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803301) (lf 6567707497755597504520) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 1044938479991849016) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 100061195714612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339913230) (lf 105014769303588) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 6789068428839538032652) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801122323) (lf 13087473688) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 12885590080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1004413778987139114) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 7748542315054057996300) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378251) (lf 13826023502) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472861) (lf 122605479125012) (lf 139101174472861) (lf 139101174472861)) (node (lf 843843) (lf 1004413780731969604) (lf 843843) (lf 843843)) (node (lf 17248952513) (lf 9002902902068126203924) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133852209159) (lf 3350935) (lf 7231925411090868355114) (lf 40133852209159)) (node (lf 12953329821) (lf 1116976278525280280) (lf 12953329821) (lf 12953329821)) (node (lf 1646791) (lf 990896930777956364) (lf 1646791) (lf 1646791)) (node (lf 1126030764498567338) (lf 909801896485879816) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301985295) (lf 3309929) (lf 990899682778251332) (lf 5301985295)) (node (lf 16040452267) (lf 13422362676) (lf 16040452267) (lf 16040452267)) (node (lf 131955221397648) (lf 122609103093796) (lf 131955221397648) (lf 131955221397648)) (node (lf 1135043461982863588) (lf 909804095509135372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85772108734610) (lf 1135014320159031342) (lf 85772108734610) (lf 85772108734610)) (node (lf 1515577) (lf 13422461000) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 891810589130145842) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389566557) (lf 891794094777729044) (lf 8389566557) (lf 8389566557))) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1004384089891045384) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 945864786217418822) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 1098969576328445988) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 891806189405683748) (lf 155653)) (node (lf 10478164982626875818004) (lf 684626311687372816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953559225) (lf 747672311309844488) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 1044943978019749958) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205138888510980100) (lf 3506497) (lf 7231952432688632627242) (lf 9740205138888510980100)) (node (lf 1335331) (lf 131951596797976) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 1044957718492545036) (lf 1646789) (lf 1646789)) (node (lf 1024113) (lf 6567806576947399835656) (lf 1024113) (lf 1024113))) (node (node (lf 13892706443) (lf 3441009) (lf 990902981313134666) (lf 13892706443)) (node (lf 131403384971431) (lf 13825065012) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 120952655151140) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105316) (lf 6272640659568023879692) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1677910035) (lf 10939433012) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 990889780932476978) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 1098959680723779604) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1044936275599491108) (lf 1597579)) (node (lf 103914386137229) (lf 7379562399781945344016) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1004413776705437704) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1044950575089516626) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3195211) (lf 8560118010396182773810) (lf 1138699)) (node (lf 10847144912192639614982) (lf 10469670940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174300683) (lf 1004403881905946644) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3219847) (lf 8560235113882099269700) (lf 88520417976457)) (node (lf 63225878470707) (lf 109963377180726) (lf 63225878470707) (lf 63225878470707)) (node (lf 981902380672499858) (lf 882810541465698342) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 846774595876175884) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1080971125167358006) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 16643981388) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 990893079467360312) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 1044943972181000228) (lf 10000343173)) (node (lf 778267) (lf 702645109854011416) (lf 778267) (lf 778267)) (node (lf 47834058006599) (lf 122604942032908) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 6272523563778688778248) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624500363) (lf 3293523) (lf 7748542335944778924082) (lf 13624500363)) (node (lf 1908873) (lf 11677564974) (lf 1908873) (lf 1908873)) (node (lf 6241755211) (lf 990873288258060308) (lf 6241755211) (lf 6241755211)) (node (lf 7986896947) (lf 9002893888271801679880) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 900827137522073616) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 12482871354) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1098983323579875366) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 990895281510514700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416393367) (lf 5637767203) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109995) (lf 1135039055815114836) (lf 138001260109995) (lf 138001260109995)) (node (lf 16913244316) (lf 115461338161234) (lf 16913244316) (lf 16913244316)) (node (lf 2105473) (lf 990895282047385620) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 882808892198256678) (lf 11208302727)) (node (lf 1826967) (lf 9150404799263056248856) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 882782499154460684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 7748299118475156291592) (lf 1925227) (lf 1925227))) (node (node (lf 79174300680324) (lf 3293533) (lf 8117450199120411656248) (lf 79174300680324)) (node (lf 2885984269) (lf 900822184887795764) (lf 2885984269) (lf 2885984269)) (node (lf 13893165199) (lf 122607894986788) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 7748299120674179547148) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 107212853379100) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711868569) (lf 1004423674591936554) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 8560235083095773691916) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1597524) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 107764958093380) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 8560235087493820203028) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 1098971775351734308) (lf 286739)) (node (lf 86322065875085) (lf 7084252365015470014480) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 801715506838388744) (lf 12953526433) (lf 12953526433)) (node (lf 827461) (lf 1099000917913403462) (lf 827461) (lf 827461))) (node (node (lf 9731907719) (lf 3195205) (lf 882808892466692138) (lf 9731907719)) (node (lf 1368227) (lf 900805692213329948) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 105013292859412) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594113032268) (lf 7305676339897124077576) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 7600842263877932630150) (lf 3178869) (lf 1044950574888190034) (lf 7600842263877932630150)) (node (lf 1433745) (lf 981902372551442484) (lf 1433745) (lf 1433745)) (node (lf 50033483997203) (lf 127558314950692) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986798679) (lf 7231871351402665394188) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 1335348) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119897) (lf 13825065036) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 1098983324385181746) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 7305658332095684329492) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3522847) (lf 111063291478052) (lf 1089541)) (node (lf 6936696433977169445004) (lf 9150485859658302554128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926681115943860034904130) (lf 990866691188293640) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 1098993765584724050) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3342667) (lf 990895284060651570) (lf 2885804043)) (node (lf 12282290311) (lf 131951865233436) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233316286277107722) (lf 882810540257738772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 3539325) (lf 9003056050843736145988) (lf 10805715085)) (node (lf 92487031319405306755432466) (lf 1116992771199696950) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 1004411579695415334) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621024313) (lf 8560090967907697573900) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31338296188949) (lf 12483584058) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 13825114190) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 1044957721445335096) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 1044946171204288548) (lf 13221666949)) (node (lf 86441664369572614215221262) (lf 95667712540696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 860280996711710732) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 7305541231908302716936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1946263563) (lf 3408215) (lf 9002956961756329164850) (lf 1946263563)) (node (lf 3154468875) (lf 131953073193006) (lf 3154468875) (lf 3154468875)) (node (lf 51132458639373) (lf 1044957719029415956) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 8560280116893024223240) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 10939924496) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 136351925076026) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248573974) (lf 1004403883382341674) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 7453367388276404027404) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268876937) (lf 1335372) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029098) (lf 138552827412566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 127558315638888) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 7453367392674450538516) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 7748515307749944885286) (lf 11208417415)) (node (lf 2214830097) (lf 9150449835259330035736) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 1004411577950584844) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 747672307484622856) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 3195235) (lf 8117477220718175928376) (lf 1171471)) (node (lf 164929563033612) (lf 105558217064500) (lf 164929563033612) (lf 164929563033612)) (node (lf 8781650092016033906830) (lf 107758515421220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 747674506507878412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840614172431630340) (lf 95662008336430) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 981894675969966152) (lf 135801968418967) (lf 135801968418967)) (node (lf 16644751512) (lf 1098971775352168490) (lf 16644751512) (lf 16644751512)) (node (lf 16846250203) (lf 9003056020057410568204) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 127558314950719) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1044957722250641476) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 9003056024455457079316) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 891810587452260388) (lf 1204357)) (node (lf 121506572230797) (lf 95667175669776) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 122608164077576) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1004423676739420234) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3342661) (lf 7305793452179133595690) (lf 9731907717)) (node (lf 10773348927598900822020) (lf 105563585773596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012041) (lf 747678908379611156) (lf 15638012041) (lf 15638012041)) (node (lf 7449960527) (lf 7231925392399170682888) (lf 7449960527) (lf 7449960527))) (node (node (lf 1224988445433233416) (lf 3252619) (lf 1099005865044639848) (lf 1224988445433233416)) (node (lf 1974417) (lf 16643981364) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 1004396186532397094) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 6789167508031340363788) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 138551552344116) (lf 14429659287) (lf 14429659287)) (node (lf 11511308769138242387992) (lf 688204) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9224371956933029675210) (lf 882810542673657912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 6567806583544469602324) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 134153036005412) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 113259361976336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 1098983321566609416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1098999263142862940) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3440975) (lf 8117450195821876772914) (lf 9597722763)) (node (lf 1515687) (lf 837765192095268910) (lf 1515687) (lf 1515687)) (node (lf 1053962173398212802) (lf 891794096455729172) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 909830487949262856) (lf 16175194345) (lf 16175194345))) (node (node (lf 1319057) (lf 3441023) (lf 8117513259410799607882) (lf 1319057)) (node (lf 1089973376620322978) (lf 117659958689846) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 46734814781461) (lf 945847187588923430) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 7305739392490930634764) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 12886237248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11585104751532957909018) (lf 136353267253326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492372788973043788) (lf 107764958855236) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056415) (lf 7305739396888977145876) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1543577607) (lf 3162419) (lf 1044956066809085988) (lf 1543577607)) (node (lf 1564833) (lf 900803493190074392) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 1004400582834143244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 8559919828922833928200) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5167521805) (lf 3539287) (lf 882808893406216248) (lf 5167521805)) (node (lf 102816082649227) (lf 837769590141796404) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 105014500835364) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 6124985642184786214924) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029715) (lf 1135014318145765392) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772796967) (lf 12885524544) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 1004410480452206634) (lf 16577650887) (lf 16577650887)) (node (lf 2056315) (lf 9002893890470824935436) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 13825064995) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187741) (lf 138554572243056) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 891820484734795844) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 9002893894868871446548) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1122313) (lf 3473723) (lf 9003001991155533185062) (lf 1122313)) (node (lf 4362346513) (lf 83568521478168) (lf 4362346513) (lf 4362346513)) (node (lf 13490512069) (lf 945860934504169484) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 103363220111368) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3342691) (lf 891820490975920196) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 1135012667535654964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174882961) (lf 122608834625572) (lf 16174882961) (lf 16174882961)) (node (lf 112434676557187076642734132) (lf 103363488546828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 86321931657349) (lf 11678277678) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 927851480038883400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 828743699055018004) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 1135026963804553306) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1004379691844468744) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 909835989198389318) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 882796790993436708) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1098976173398310948) (lf 1204359)) (node (lf 121506840682645) (lf 9664102416) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 891787499385962504) (lf 1614019) (lf 1614019)) (node (lf 134155989721284) (lf 1098989367538212938) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 110511187435657) (lf 3260743) (lf 9002920928561263624234) (lf 110511187435657)) (node (lf 56628540137479) (lf 109961632350236) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979623499) (lf 801722103908155412) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 8117369107938839773192) (lf 16175194319) (lf 16175194319))) (node (node (lf 79724190736521) (lf 3449251) (lf 8117477227315245695044) (lf 79724190736521)) (node (lf 30240126951443) (lf 864791189114060854) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438020456222074355730) (lf 860288695038050342) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 8117333081340843999244) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 900827140072210486) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 981902372551442508) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 1004411580903374904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 8560054943508725055508) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 990899676335603748) (lf 2483200005)) (node (lf 270351) (lf 131951059927056) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 666609717040283660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1099005867393450088) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3162451) (lf 7748524321546269409330) (lf 11476787339)) (node (lf 15637880999) (lf 100067235512366) (lf 15637880999) (lf 15637880999)) (node (lf 8634058124478159274122) (lf 945860935041040404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 1098981672299167752) (lf 2105585) (lf 2105585))) (node (node (lf 5570453523) (lf 878297594512916496) (lf 8560280157574954451026) (lf 5570453523)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 1004423674323501094) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130793) (lf 9002839847275296391180) (lf 16712130793) (lf 16712130793))) (node (node (lf 84122774184073) (lf 109956263641123) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393267) (lf 1135026961187029076) (lf 138001394393267) (lf 138001394393267)) (node (lf 16913244378) (lf 108864268394566) (lf 16913244378) (lf 16913244378)) (node (lf 2023615) (lf 9002839851673342902292) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 7231889380094826070054) (lf 4764917767)) (node (lf 1564827) (lf 1116976278525083672) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 105015978065932) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 6789068426640514777096) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720907) (lf 3539291) (lf 1098981675520393272) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 12214255668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893198023) (lf 122606955348004) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 846758103201513484) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 1116982327987077144) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 1116998268757901376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 945860936517435434) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 8117477196528920117260) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 117660831105108) (lf 3959660571) (lf 3959660571)) (node (lf 105565801365660) (lf 14965792804) (lf 105565801365660) (lf 105565801365660)) (node (lf 843811) (lf 945863686705791044) (lf 843811) (lf 843811)) (node (lf 1157563659344281792) (lf 7748542319452104507412) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 7305712387385840779306) (lf 13745036271621)) (node (lf 10805780625) (lf 113259898847256) (lf 10805780625) (lf 10805780625)) (node (lf 15638012103) (lf 990868890211549196) (lf 15638012103) (lf 15638012103)) (node (lf 7584178253) (lf 990866690986508296) (lf 7584178253) (lf 7584178253))) (node (node (lf 9731956875) (lf 3342697) (lf 1044942878306795588) (lf 9731956875)) (node (lf 11745419407) (lf 5637767220) (lf 11745419407) (lf 11745419407)) (node (lf 16107815056) (lf 115461539381284) (lf 16107815056) (lf 16107815056)) (node (lf 1135043461982863588) (lf 945832893064970252) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83572884127876) (lf 107214597963828) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558581) (lf 8043744296414825070664) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694811) (lf 1004411580500721714) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227619420) (lf 909808493555646484) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 16644595832) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047669792) (lf 105012487553032) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990819) (lf 945864779774967878) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 801734195516096548) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 945849385739436068) (lf 155655)) (node (lf 10478164982626875817996) (lf 684626313834856464) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197728441) (lf 1004393985495842824) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1044943972181205062) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143286557491204) (lf 3522881) (lf 7748461266753439596586) (lf 9740205143286557491204)) (node (lf 303139) (lf 136349643374616) (lf 303139) (lf 303139)) (node (lf 15638012101) (lf 1098983321835044876) (lf 15638012101) (lf 15638012101)) (node (lf 925773) (lf 6789167505832317108232) (lf 925773) (lf 925773))) (node (node (lf 11745222791) (lf 3457393) (lf 1044946176841678922) (lf 11745222791)) (node (lf 131403384971407) (lf 119852807913524) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227757764691) (lf 122610311200804) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 6567788564747913576460) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 117660831105076) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 138551887888456) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1004423675128807474) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 6789149498030877360148) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1098979471933243428) (lf 1335443)) (node (lf 121506572181645) (lf 105562780467216) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 945860934235734024) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1044950569250971730) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3244363) (lf 9002839868166017318962) (lf 1006739467)) (node (lf 12282355879) (lf 1080949679992766492) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918146) (lf 105015978131476) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 3391869) (lf 9002956971651933814852) (lf 9731940489)) (node (lf 92484965266054652776169490) (lf 9150485880549023481910) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089988771729391762) (lf 882796792805621798) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 7231925394598193938444) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301653) (lf 1116992774085738550) (lf 31337759301653) (lf 31337759301653)) (node (lf 136902151184537) (lf 16912449612) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605901) (lf 1004423675531460664) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 1098987168514752548) (lf 13221568645)) (node (lf 188431) (lf 85772107743256) (lf 188431) (lf 188431)) (node (lf 56630687899719) (lf 860278797688422412) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 6789032397843495747592) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 8560199075189475590194) (lf 7453250302387237781643)) (node (lf 127555698213000) (lf 1116988373153185838) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132458688525) (lf 1004423673115541524) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332435) (lf 8117459179931387346952) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 107212048072720) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 113262180548666) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1099000915765919782) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114409) (lf 1044938477039058956) (lf 16712114409) (lf 16712114409))) (node (node (lf 88520954912905) (lf 13086916684) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 122609640898642) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 1044938477575929876) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1044938478783889446) (lf 13355786375)) (node (lf 1564815) (lf 102264782405656) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 1004410478438940684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 8117233999950018412552) (lf 909419) (lf 909419))) (node (node (lf 85771571798154) (lf 3318163) (lf 8560172056890246201400) (lf 85771571798154)) (node (lf 352293) (lf 102260219002932) (lf 352293) (lf 352293)) (node (lf 16040714383) (lf 12819333156) (lf 16040714383) (lf 16040714383)) (node (lf 66528305913909) (lf 8117234002149041668108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83417800140907063963435012) (lf 10940022812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 136352327729216) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711753881) (lf 1044940128319766570) (lf 16711753881) (lf 16711753881)) (node (lf 16980598971) (lf 9002956940865608237068) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 138549404860500) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550108) (lf 122608834625599) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990885) (lf 1004423676336767044) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9002956945263654748180) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 828760191729549348) (lf 77978150488493595035746308)) (node (lf 103914386186389) (lf 7379400270195359711248) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559289) (lf 828737104602660872) (lf 17248559289) (lf 17248559289)) (node (lf 827429) (lf 945866978798223434) (lf 827429) (lf 827429))) (node (node (lf 10268778631) (lf 3227973) (lf 945859287249993770) (lf 10268778631)) (node (lf 1400995) (lf 10469408796) (lf 1400995) (lf 1400995)) (node (lf 1908937) (lf 81370236092436) (lf 1908937) (lf 1908937)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3277173) (lf 1098993770416734290) (lf 1187857)) (node (lf 1974447) (lf 14362001460) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 134153237332004) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 7305658327697637818380) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 1597492) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 1117005965339246668) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 1099000916571226162) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 7748380189865518874644) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 872488965) (lf 3178789) (lf 115461338054692) (lf 872488965)) (node (lf 8117288054694580748428) (lf 79170474967056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926090784102505085681668) (lf 1004423672310235144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1099000918718709842) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 3490125) (lf 1044938479589195826) (lf 5033287691)) (node (lf 15503646887) (lf 136349911810076) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 882786897200971796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211049) (lf 9002839845076273135624) (lf 7584211049) (lf 7584211049))) (node (node (lf 1187981) (lf 3359103) (lf 8560280150977884684358) (lf 1187981)) (node (lf 102816619585683) (lf 113261912113206) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 909818390569893926) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 9002812825677532119052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 32439015923739) (lf 117661569302606) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 1098983324787834936) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535)))) (node (node (node (lf 882786900221427845) (lf 3457327) (lf 1098989367538040868) (lf 882786900221427845)) (node (lf 1319067) (lf 819738698689445912) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 1004396184787566604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 7453115184498247565320) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932939) (lf 3424599) (lf 8560280139982768406578) (lf 42333143932939)) (node (lf 7181033515) (lf 136351119769646) (lf 7181033515) (lf 7181033515)) (node (lf 5167947789) (lf 1098983322371915796) (lf 5167947789) (lf 5167947789)) (node (lf 16846332147) (lf 9003001974662858768392) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 9664225296) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 138550948364346) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 105015978311722) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 7748515293456293724172) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 1597516) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 136354072559706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 134153036005471) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 7748515297854340235284) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 9002893904764476096550) (lf 13355901063)) (node (lf 4362346525) (lf 900803493458673688) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 909832137485139980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 765686706262540296) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3228003) (lf 8117513249515194957880) (lf 1140973579)) (node (lf 1433647) (lf 105558753935412) (lf 1433647) (lf 1433647)) (node (lf 16174932169) (lf 122608700391460) (lf 16174932169) (lf 16174932169)) (node (lf 112434676557187077582258228) (lf 765688905285795852) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980840616371454885892) (lf 107214061076526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 13422395464) (lf 135801968320663) (lf 135801968320663)) (node (lf 136353804779672) (lf 1099000916034355242) (lf 136353804779672) (lf 136353804779672)) (node (lf 16846250171) (lf 747678904554389524) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 127556167467103) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1098986074036666436) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 765703198936973348) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 909824986230177828) (lf 1335429)) (node (lf 121508719730843) (lf 819734300642934800) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 882810539452432392) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1044946177043005514) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778629) (lf 3162439) (lf 8117450191423830261802) (lf 10268778629)) (node (lf 1368103) (lf 900805692481929244) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1004393986301149204) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7305712368694143107080) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 8117459212916736180292) (lf 1224996691971784716)) (node (lf 131954281660560) (lf 16912449588) (lf 131954281660560) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 860285396503117862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 846770197829599244) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 131948912214092) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 882806688410271800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 6789167512429386874900) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 891820483057057828) (lf 1409392645)) (node (lf 8117414157133615890572) (lf 9664364560) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125907571875973) (lf 1098953083654496264) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1099000919389798492) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3457359) (lf 8560172053591711318066) (lf 10403029131)) (node (lf 1368201) (lf 864786790262145070) (lf 1368201) (lf 1368201)) (node (lf 981897982089117834) (lf 1004411578487455764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 945859284968292360) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 3473791) (lf 9002956974950468698186) (lf 1204243)) (node (lf 1089971177395601554) (lf 119858981978166) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 1004418176765280294) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 7453313345080875483148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957843482) (lf 9298276019115222040654) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839352759550854397980) (lf 107764756766788) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 2056383) (lf 7748461254658811691028) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 1098999263142838308) (lf 2617319431)) (node (lf 1826977) (lf 83567984410648) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 860288693293219852) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 9002641686692668473352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263557) (lf 3391835) (lf 909830491170488376) (lf 1946263557)) (node (lf 129205167055019) (lf 864791188308672564) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 91265840758820) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 6272559594774731063308) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 819744752580083736) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772796951) (lf 1116998268757835840) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430036119) (lf 891817740988891178) (lf 14430036119) (lf 14430036119)) (node (lf 8389615731) (lf 8560181039900245147660) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 13825761358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 1004411581708681284) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 8117459186528457113620) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 6789203553321033809962) (lf 13745036271623)) (node (lf 10805813401) (lf 981868287690899480) (lf 10805813401) (lf 10805813401)) (node (lf 13490512069) (lf 945832893937762316) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 882780298319003656) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3178857) (lf 909834889485434948) (lf 5301723147)) (node (lf 11745452199) (lf 109956263641140) (lf 11745452199) (lf 11745452199)) (node (lf 16107815112) (lf 111063492804644) (lf 16107815112) (lf 16107815112)) (node (lf 139104933028083) (lf 882782497342259212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702645114753925252) (lf 13087653934) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 963880277192114248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 882803389875388466) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615733) (lf 103364025417748) (lf 8389615733) (lf 8389615733))) (node (node (lf 14698373275) (lf 1135026965952036954) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 860268901815189512) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 909835982755938374) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 990883183660941348) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 103366441500708) (lf 1597575)) (node (lf 103914654638221) (lf 7896026197850478526480) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 1004411577682149384) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1099000918181838922) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 3293511) (lf 8560280135584721895466) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 85767544733724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060747) (lf 1004400583371014164) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194287) (lf 8560090965708674318344) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 3506553) (lf 8560199085085080240196) (lf 9731956877)) (node (lf 63225610018867) (lf 864791189650931766) (lf 63225610018867) (lf 63225610018867)) (node (lf 120410953375891) (lf 1004403883113906214) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 8560054939110678544396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 107214598209590) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 14362001484) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 909828286174543928) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 9002776801278559600660) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 1044942872669356068) (lf 4630683653)) (node (lf 778273) (lf 136349106503696) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 1004384090159480844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 5460866824533992112136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3195219) (lf 8117459203021131530290) (lf 13624270987)) (node (lf 15637733513) (lf 105564793733166) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 945837291984273428) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 107212047810576) (lf 9003002015344788996178) (lf 10134659219)) (node (lf 31339638579221) (lf 105565599039546) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1044940128051331110) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130745) (lf 882808890453426188) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715094462613) (lf 109956800512035) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916399583387) (lf 16107044948) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832844956) (lf 122608835592262) (lf 14832844956) (lf 14832844956)) (node (lf 1958111) (lf 882808890990297108) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 7305676356389798494246) (lf 4765048839)) (node (lf 1826971) (lf 7084369463003828371480) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 103363489030156) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081641) (lf 846758102933078024) (lf 16712081641) (lf 16712081641))) (node (node (lf 86321394720901) (lf 3178845) (lf 7305793459875714990136) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 1116992771199516724) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 105015306240036) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 107212853116956) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 1135012667535818816) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 945849386612178986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8560199054298754662412) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 688163) (lf 6107144219) (lf 6107144219)) (node (lf 138551351550138) (lf 12818571300) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 8117477200926966628372) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 8117369126630537445418) (lf 40133852274697)) (node (lf 12953329817) (lf 10201235480) (lf 12953329817) (lf 12953329817)) (node (lf 13490512009) (lf 1004423672578670604) (lf 13490512009) (lf 13490512009)) (node (lf 925803) (lf 1044909887320260616) (lf 925803) (lf 925803))) (node (node (lf 9731956871) (lf 3244397) (lf 1098986073835339844) (lf 9731956871)) (node (lf 16040452263) (lf 622644) (lf 16040452263) (lf 16040452263)) (node (lf 131955221397648) (lf 115455096930340) (lf 131955221397648) (lf 131955221397648)) (node (lf 138555110105330) (lf 990868890009763852) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 85771907383428) (lf 107214866432052) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772813337) (lf 117661166649416) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 1004413779524010034) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 945837291111481364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521677) (lf 16912769148) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441222253865320504) (lf 74773166325768) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8929278100447367282850) (lf 1004418178912763974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 828755793682972708) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 990885382684229668) (lf 286727)) (node (lf 10478164980977407000588) (lf 83572547584016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559201) (lf 860280996443275272) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 1044957722384859206) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143287027277828) (lf 3547567) (lf 8117396148228301717546) (lf 9740205143287027277828)) (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 1098955282677751820) (lf 13490495625) (lf 13490495625)) (node (lf 1024101) (lf 846770197561163784) (lf 1024101) (lf 1024101))) (node (node (lf 13892706439) (lf 3482023) (lf 1098989372370223178) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 688180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834460741651) (lf 127556167467044) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 119852807651363) (lf 5838675991) (lf 5838675991)) (node (lf 35737953542169) (lf 9298239987019668127816) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 1044932977064927282) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 846767999343181844) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3473695) (lf 107764756545572) (lf 1597587)) (node (lf 121508719730837) (lf 900799095412162576) (lf 121508719730837) (lf 121508719730837)) (node (lf 55531042086981) (lf 945830694914506760) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 1044957723190165586) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 3260747) (lf 882808893003563058) (lf 2885787659)) (node (lf 11745419399) (lf 117658213859356) (lf 11745419399) (lf 11745419399)) (node (lf 99739700883462732043010058) (lf 103364025901076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 7748461248061741924360) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 3416479) (lf 8560280149878373056580) (lf 9731940489)) (node (lf 92487031319406406334308386) (lf 100061195894838) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 1004410480183771174) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 7748434228663000907788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759301641) (lf 1135014320695902262) (lf 31337759301641) (lf 31337759301641)) (node (lf 16711622809) (lf 1135043453861691468) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 1044940129259290680) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 7748434233061047418900) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 945866977925742628) (lf 10000375941)) (node (lf 778263) (lf 8855139800492854706200) (lf 778263) (lf 778263)) (node (lf 47833655336967) (lf 747674510333100044) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642313) (lf 846753704886501384) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3424597) (lf 9002920932959310135346) (lf 1155085)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1044940126843371540) (lf 5167996941) (lf 5167996941)) (node (lf 8255332403) (lf 9002902895471056437256) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 12482936890) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672326) (lf 860285396771553322) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641238713) (lf 1098981672567603212) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715631349909) (lf 117660831105100) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 120958896300124) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 1098981673104474132) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 1098981674312433702) (lf 11208351879)) (node (lf 8191210140627507527822) (lf 864774696439644184) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 891817738975625228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 876619) (lf 8559955857719852957704) (lf 876619) (lf 876619))) (node (node (lf 85771370446980) (lf 3514795) (lf 9002893914660080746552) (lf 85771370446980)) (node (lf 352269) (lf 12482723892) (lf 352269) (lf 352269)) (node (lf 131405532717255) (lf 14966816804) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 8559955859918876213260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980732527781374738436) (lf 13087506460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644751560) (lf 1044957720505810986) (lf 16644751560) (lf 16644751560)) (node (lf 16846315739) (lf 8560280119092047478796) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 138551552344148) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 122609640030271) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1044942878508122180) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8560280123490093989908) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 103366038798372) (lf 1106053)) (node (lf 121506572230805) (lf 702640712344371216) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 1004403881100640264) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 1004418179181199434) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004103) (lf 3260741) (lf 990895283523780650) (lf 13490004103)) (node (lf 1466531) (lf 1080949679992504348) (lf 1466531) (lf 1466531)) (node (lf 1646729) (lf 122605478903828) (lf 1646729) (lf 1646729)) (node (lf 7584211023) (lf 6789203534629336137736) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3309941) (lf 1044956072446328924) (lf 9346855575561)) (node (lf 1581201) (lf 14630469684) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 134148203995172) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 9002758782482003574796) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 131954482479156) (lf 10268893319) (lf 10268893319)) (node (lf 11511308769138242404404) (lf 117653516222540) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003407855771) (lf 105015978426424) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 8117315071340380995604) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 120958896275492) (lf 1409359877)) (node (lf 8117414157133615939732) (lf 9664299024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681079912863791333380) (lf 1044940126038065160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 1044956066809110620) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033385995) (lf 3359055) (lf 1098981675117740082) (lf 5033385995)) (node (lf 15503515783) (lf 138548935098396) (lf 15503515783) (lf 15503515783)) (node (lf 129207314800843) (lf 1004410478975811604) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969257) (lf 882808890184990728) (lf 8657969257) (lf 8657969257))) (node (node (lf 10805715081) (lf 3383707) (lf 9003002008747719229510) (lf 10805715081)) (node (lf 133603213631667) (lf 12214501430) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 1004413778718703654) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 846777894411108364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31338296188937) (lf 900825489529700416) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 119860592590926) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 1098979471933562936) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 846777894947979284) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3506479) (lf 990907372917112868) (lf 1105927)) (node (lf 1319063) (lf 837753097467363352) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 860285394758287372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 7748263089678137262088) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1946296333) (lf 3473751) (lf 9003001997752602951730) (lf 1946296333)) (node (lf 7181131819) (lf 138550143057966) (lf 7181131819) (lf 7181131819)) (node (lf 6241755149) (lf 1099000914557960212) (lf 6241755149) (lf 6241755149)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 109964048269376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650899) (lf 882810541734133802) (lf 16577650899) (lf 16577650899)) (node (lf 16712016057) (lf 8117450174931155845132) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780617) (lf 138551552344140) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150619963546) (lf 138553095848026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 134155385405556) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 8117450179329202356244) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 8117459196424061763622) (lf 13356032135)) (node (lf 2214797329) (lf 900803493995544600) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 909804096918732812) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 801715503818375176) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3260771) (lf 9002956965054864048184) (lf 1140973575)) (node (lf 11142112669538808283150) (lf 12885426228) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893181585) (lf 108864469516324) (lf 13893181585) (lf 13893181585)) (node (lf 112434528969722038816768052) (lf 801717702841630732) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371656237060) (lf 878301994572759086) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7010591510958326464662) (lf 1080973869248512072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136353804779672) (lf 1004403883919212594) (lf 136353804779672) (lf 136353804779672)) (node (lf 16846119099) (lf 765693303332306964) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 14631067738) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 860264503768612872) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1098986069003329604) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 801731996492808228) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 990889780730806308) (lf 1597573)) (node (lf 88521223348365) (lf 864770297587728400) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 882780300131205128) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1044946171204460618) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3211591) (lf 8560172049193664806954) (lf 13490004101)) (node (lf 30239724199943) (lf 900805693018800156) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081294923) (lf 860280997248581652) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 7453286321284087955464) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784712) (lf 3408249) (lf 9002902928456405270596) (lf 1224996691971784712)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 801731999512805414) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 864791194952532022) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 136347495596108) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675162) (lf 1004410481391730744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 846770198366470164) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 909834881834975268) (lf 2483134469)) (node (lf 270363) (lf 117657408552976) (lf 270363) (lf 270363)) (node (lf 125357748953282) (lf 1099000913752653832) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 1099005865245966440) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3490127) (lf 9002893911361545863218) (lf 11476770955)) (node (lf 1908903) (lf 95663149187118) (lf 1908903) (lf 1908903)) (node (lf 1053955576127045770) (lf 909808494965243924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 990895281242079240) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 3506559) (lf 8560280153176907939914) (lf 3422724115)) (node (lf 1089973376418857106) (lf 131953610063926) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 990896932522786854) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130805) (lf 8117396131735627300876) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428900450345598984) (lf 13087801408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648939) (lf 14362001492) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 122608701374532) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 8117396136133673811988) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 1099005860212703268) (lf 4764803079)) (node (lf 1269911) (lf 10200973336) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 828739303625916428) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 666607514057605128) (lf 16712016103) (lf 16712016103))) (node (node (lf 5167620109) (lf 3440987) (lf 990895284463304760) (lf 5167620109)) (node (lf 129204361715851) (lf 900819985864507444) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339945998) (lf 122606686879780) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 6567707499954620760076) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004465171) (lf 864780748853870616) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 113262583201856) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650839) (lf 1004411579963850794) (lf 16577650839) (lf 16577650839)) (node (lf 8389615707) (lf 9002902897670079692812) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 13825065027) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 105012756471820) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 8560181044298291658772) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133315338247) (lf 3522875) (lf 846774597889441834) (lf 40133315338247)) (node (lf 10805813393) (lf 10201169944) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147973) (lf 1004418175020449804) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 891787497707962376) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3211625) (lf 945863686504464452) (lf 5301723143)) (node (lf 11745452175) (lf 109956800512052) (lf 11745452175) (lf 11745452175)) (node (lf 13826064528) (lf 111057050353700) (lf 13826064528) (lf 13826064528)) (node (lf 139104933028069) (lf 891789696731217932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702645114753925252) (lf 1080971124630487086) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 981894675970031688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 1004410480989077554) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067573) (lf 882786895388770324) (lf 8658067573) (lf 8658067573))) (node (node (lf 8043618171440365453450) (lf 16107462768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 666607518017028104) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1004413780866187334) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1044926379994693668) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 882806686598234148) (lf 1204363)) (node (lf 121506840682637) (lf 100065222246416) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 909832137216704520) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 990907373118521426) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3342663) (lf 9003001993354556440618) (lf 13490135177)) (node (lf 10847144912193109418018) (lf 10469605404) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 860288693830090772) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 9002812823478508863496) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3539321) (lf 9002920942854914785348) (lf 9731956873)) (node (lf 63225475784723) (lf 105565330604086) (lf 63225475784723) (lf 63225475784723)) (node (lf 133605361344659) (lf 105015978278950) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 9002776796880513089548) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 12215148598) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 14630469708) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398294605) (lf 945860937456959544) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 6789203541226405904404) (lf 974943) (lf 974943)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 1098986069003108388) (lf 4630814725)) (node (lf 221207) (lf 138548129792016) (lf 221207) (lf 221207)) (node (lf 125357547602052) (lf 105012755988492) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 630578717038575624) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3227987) (lf 8560181060790966075442) (lf 11476885643)) (node (lf 1515657) (lf 900815588086579246) (lf 1515657) (lf 1515657)) (node (lf 5167996997) (lf 1004418175557320724) (lf 5167996997) (lf 5167996997)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 9003056058540317540434) (lf 10403094675)) (node (lf 64325255864371) (lf 900822185156345914) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879364) (lf 1044926379995160614) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956283625) (lf 909830488217698316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893333) (lf 109962102210632) (lf 10268893333) (lf 10268893333)) (node (lf 138001394393259) (lf 16643981396) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553297944732) (lf 111063291650122) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958079) (lf 909830488754569236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9002812839971183280166) (lf 9597689991)) (node (lf 1237135) (lf 819738700165857304) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 122608164110348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 7231790284410349322248) (lf 16712016073) (lf 16712016073))) (node (node (lf 702640716170477700) (lf 3244381) (lf 7453367412465659838520) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 1135007169977434164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197967) (lf 122607492284452) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159669) (lf 7305577262904345001996) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711868617) (lf 1004418177033715754) (lf 16711868617) (lf 16711868617)) (node (lf 16980599027) (lf 9002920912068589207564) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1335380) (lf 3959644179) (lf 3959644179)) (node (lf 1135012671898730652) (lf 122606687084582) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 1004418178778546244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 9002920916466635718676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 9002812842170206535722) (lf 9739988966106397196292)) (node (lf 12953329809) (lf 1080947480969510936) (lf 12953329809) (lf 12953329809)) (node (lf 15638012103) (lf 1044940126306500620) (lf 15638012103) (lf 15638012103)) (node (lf 8389484621) (lf 1098953083654012936) (lf 8389484621) (lf 8389484621))) (node (node (lf 13892722831) (lf 3309933) (lf 990900782289879110) (lf 13892722831)) (node (lf 16040452239) (lf 138546787221556) (lf 16040452239) (lf 16040452239)) (node (lf 16107765904) (lf 122609640030244) (lf 16107765904) (lf 16107765904)) (node (lf 136355885498596) (lf 1044912086343516172) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 85772108734596) (lf 109964249595956) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524279136309) (lf 119860189937736) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 945860937054306354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 990873288056274964) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 16913031292) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 122604673597448) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 103365501861924) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p35644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108429445238842148a232c41d08c915762e7855c86df0fd41b7437387ea0dca19cc28f06710cce1478332866f0a3c19b42e1851a0b82233c41d08cd118e20e846288bf107422f4461883a118225bc41f096d12e620f84b88a4f1084293440f87e2103a2cdc5cd0b35165e2e685968b2b17342ca45998b9a16628acc41f22b141ae20e906a9f1b0e7c7c6522588424892902c28d2409471e14791c6a3430fd48d0526b809245b2934c04b22d5499e1138178901f246c407526584820802411c8230495498e1068266a4c300f4218525f82da49768fc8430a4b717b437d48d191ce2342430c91b10c149660338266a4af07a411552558dde494e21892519016243a836c13720e13e267c4906ca49f0bdc05d82dca49b1adc48746318c7218c43a8506b80de18ec2334105820a04040144431882610c27c6c3f50e2a06441b94525884214927c4cf891f1a14f48354f898a6a14c47c4524b8a6a4482924c53d0a6a448a40fc887103d491e0f1875d0a0615f204dc09b248b09ec0ea521ba43640e47bb852f207510f6022843ca487173c2b352418d321a5c2fe523f87ea06441b749199236246291ec2f505b53d7e25f84cd1ebd48ee7f491290a6644f291cc7a70f5e1e2a838c413007a05ac8fc84308a4b1b6c292506d9f2241c4299906ca46f333c71685331be144367e3910d0a6643f2292c14d0a4948d67a08edb0a663cf2919c04723110f361f983cca463093412b81d4a45f1584290522d84aa098c0ea522ba44209d412b822ea453050c29352278b9e15aa912c5cd0b9e1482911c6390c6a1f02194c2890651488613a81d4a43f10840a18524a21314cc884521d8eca0f3290dd21b1efa14ac7bf521b8a7214cc82751cb8fa2472a90cc7d3081d485e2108524a42b188c02b864f24270214908c8f90feb23943fa520f883a11fc3178462a41b03c4179520b8bbe0a8c3f788f2879f0fcc1e7520987e61d941e7520783d208c2902c67701860b7a901c7c50dc61dea900c6050c9d47fe35286a10bf910b6209842c9eb7289c0678a9495e328f40678aac95ab2b5457884bf1e9d3d2e238860508612bc62618ad495bb137425d4ad59eb613247a54a5b94ba296c5788ad5071a2b72578c381070a2bc252dca5d14b629341c18a50a3fb00e4448c60b0865202e47288908d6f239440546b38d6e1acc3e051fb8f121bf28fcc893101b21e440651f78bd617b43b851f582c6080a8f9c7d30f1d47c634883ef01e20bc28f7c7c707fd47b68ec87cf0f8147ae20e85d10b9e119a429c92110a547a634186851749479e3068609207d47960a6852886b30fb41ac51e38fe6222a8f0c033085d477e05c84b4a3bb07ac0f384b4a3b721ec423c92f108d205e4938816a3b31d843af85fc81d319bc35440e581ca004407451d7817212da8eac2410229474e3b185b90f1d47460ee857ea39f02e425c51cd8eba078c1d951cb8d2e1f028e4c5cd07e61dbc3e0443b809610ea8e3c6db029a0cd211ac6cb0bfa1c4437f42338466093411a51c5868a14f409b816ca387181c14951c18c52017422951bf810646f641787f392461fca8ddc12701c146e60a091b7808e088c0be51b580ae46ce0d080848b8307e42e051b1825a038a8d7c7650f8146b63e8878aa3571f7c44451a98ef214ec37851a38082468a8d3c0df0416085c13351a5877a099a47ec91311f9468e09280e2a3431c7c0ce8372a33b02d48ce48a191422484444519f8046004421e519d8032004405981270142466e0e281bb04cd4666307803d0a7a10ca21fc5f90bca10fa8cbc6d90ede0cda8cac535027205b28c9c8331013240440451918e6a1cfc3e0518f809210ea8c6c1870e0e06dc399918b9022239c48e417f8ec6165a0bcc17f002605e28c4c0b701bd461e2468661230b1cec3a587c0a303107c8c05183a306071c0ba5183a2ee099c0de8174a30319dc06184b6a2f702dc17a82dca2ef04fc09e8266a2eb193c41cd17b10712106086917722ea21023c9c5d10d4e13aa3c8c7910f4a1e4a8aec28f22b921060198031005e3ddc01580e90446409a3f7c7ef108145fe41f889d91ca227221cc41b0871225649088a08fbf1f7c44a517d912a45ee49088f4a2f3007c0be5177805a00c40198ef522eb106c0158439890610e2460c19304cd1f9e3f388c091ef188c22847e38fc623da42ac7e710a9225e3f18896a2e7106c21c5171883610f28b7c41b087d20ee491883aa2db185c20d8485087545ae20d8619087d22a60a0817c8fd71fac4545169839a05d28b3cef50c2e3bfa8b2c9211071458e0a1817c9003241c4005161832e066c0144b21833206540144a6b831e06340144a638ec607ac2cb440187d21002381c0bb05ee0b82049c1410669022e045809300511bf638185e50df929765318a6b07160dfc52e4a6b94c62c841be8a6a94c70e241bd838714c5457e145830105b145760a086d10669456e1278257046145660f381eb0971455e26384cd21bd455626690f4a2a71eb43d5820f0436099a8a8c5370a5643ba7a1c4cd09923d0a8a5c28b0bda0cbc1585149a29645228a7cf231de60d0c7a3514ba29640cc19d90aea29b1eb43d281e90799452e19f8349201d452680e90a10686436a8a3c06700d6099a8a2c04702f9450e8a19145005a00c47685145a286395c01b8e3ca28700bc01a803b1c7d) (ReplayFast.packedGroup 6 0x99a9a1c4eb09e94d0624392faa67f0fcc0f48266a5bf07a41e7514ba2964b7a99ec2a5060d4c2e0c5930aa6770b2494753398cc20b1299bc21922ed4cd69889148a667012c0bd5331876a1004437887ca65f4c0c21752db87ae4b6a996c75d25194cae0f4921ca6531b4437f5327839a072c16251f583ba168c8fa532584b2493c1e751d584d6200c40e91d4a6474b7408a53218082037a98bd31703de0cc298fc05505454c7603e81b6a62f471c98b8332a63719d416f531982b609a410153178db2165a8cbc7af232e0dca98ac04301414c4e18c91cca61f062c987531182820cc2987c5c907d61c3418c835910ce24c2986c421083e1652985c70d06b14ad600d817491674ad445948b9904a22e2984c1ef04cd4c1e0e68178a60b207c3bd52c789b2135c31192c709554c0e32793018fc6222a97fc7b50f1d4bf602191cb00514bee0229172a5f3203c43f83fea5ef18dc23252f5839605e2979c5e30be61bfa495c2dd05b219dc49552f1a41a135a977c6150dfd4bb62008205103a220a975c0f302294ba69558430811707940f3808aa5cf07940f38028a5cb06140db52e383d608c2970c6cf243d4b7e1b38334a5bb200441348b191aa22c296dc1e924114b663d387af0f1d4b5e3e392baa5ab22bc26b47178e2e1f02969c49725a31a5426b46d58daa1f02967c69505e14b3632792cb8fc620ba964d15909d54b1e3f58828a58b19d417052c38eda0f3a906d20d02294b060788114a57f076c3ac83b4a57b18648b848c18b9e230295dc27301a64a4295cc17302e200a295bc2c907694ad6466854aa56701f408b52a9819e4aa2958c04922e54abe40787fea55b0a4c955c83711254aa607882c9022a47c4953c8470ff54a9612f81d4a5471d7424b857ea5432c841ba529f81f2136294ec76f0b354a6e4008114a5331c340c5854aa52f06441b952478d1e491a94ac0f125214a4e02380e0a523100493a8114925707d42cc4823902e208a40fc81f12554a3e0f1875d07694a360f1857ea5170cb41b7528983220dd28ead1d504094a1e93a8400a50b1f1c20052838aa60064232528183d6166293fc63b08c949f60fa876f0b3149ee0ae82029027204c46d527984da49de3e68400a4eb200c441524781e6135a91ec9050d6148be0ed8204a42b1d8c2cc4909910a2422408c8111105483645787faa3fb1a5417951ef8fce223a8f0c013242d47460c381b2a397017c0308266a38b1fa441451c3849623ca8d4c60f24a9469e72b85351cfd45ee0a686db066d3d2e007801b02f92b7602391a69273107c56e4937884248ba49ac46f242924ce30491a8925f171c9234927899a47f2492c0331e95248e3b091ca92430a2c91e491b87de4832489c3e923dd22462098890920f104c8f048f78b8e4742473c41511ed239614291c291b300f48e24887851a45ea192c28906490bc61f782f0895b105c256444d882a1132229c41508a50d6e1f6835a85470a1c151429f850e0a7a150c28705410a76143829c85e70fbc17942ef87de0bba254c41709510a4e142829286570a24195432785120c9a1ffc3e907fd0ff61f483fc87f70fa41fd442f882610ba215c413085510ce20984328a2f106428b444f882a113a228c41508a1115620a84548a271064289451b8832146a28ac4190a2915fe2e3857e89af172c26b4825910e2092442c887110921de443887690cf221c4334851910e2142409c8871025092e473824a9193239c464481d91ce2072456c8e7115922de47388b690f3239c46c480391ce200a408c8e71021003643c800c906f21e441b47f990f21fe23fbc8790fed216643c88588fd323943f448e391ca238a461c8e5118524164838904916b241c45a484d920e2132422c9071089231e48d88c690b7246c42d48cd92362332486c9271249235649388d490df249c4374843924e210a477c92f11dd1fb649787ec915f24bc457486d925e21b242ec92f10b92406480890c91c32404470486b920221aa46fc91311bd229648988a490d3248c43448e9924223a23eec9210fb922ee49088ba8f4724d43d1493192721e8a496c9310f4523ce49b87a291e324cc3d148ef925a1e8a2efc8ef0bbd23b647685de91d723ac2ef48e991d2177a415c8f30bbd20a647885de849720a41254827904e092a412c82b04952086412824a8fdb2084125400d8fda00323f4c7e900191f963f2800c8fc31f8400647dd8fba0032939c04b22dd0ec61f583b087670fac1d943b587d60ed22bec5c70af9151e2e485468a9317242a4454b8b92152a26cc5cb09b1129e20b84a68957105c25544a5882e129228cc4190a31493e146924e887b106c21e417f8b9a05fa90cc3f1243148761f9921ca453108491451dd883e47728efc41f23bd479636d91e4a39f107c8e75199882646628cbc28f232d47361f591cca3af107c8eb51c1882a4702938c049087d10ee20d843aa31f106c8c7526f809245ba531c5b914c549b60258438860f0fdc18344eb8ba213aa16cc28d05b10b7614682dc85b70a3416d45938b9a164a21bc41b086d12ee20f84ba896b107c25a44b3883e12ca049c28f01250dc61fa837086eb0fd41ba437787ea0dda290c4210a410f461f983d087970fcc1e543c987e60f22158c28b05610b7e14682dea2bf02ec8af4703851a1c0a198c28f06610cd614783348a53)) (q (ReplayFast.packedGroup 6 0x133425f92f111ca0d041728c971a9a311462552f18c4611bc02b882d106a20bc3ef87f50fc6239c04280830c9a09bc07986ad25e14efe0d087230ad54ef61f983f7277719dc06182e0a773133425f93b9016e030c63653b987e60fdc16c53b78fc6239c22986c90d8e1b0c042864d0c9e1a3c9aa87c9276b234447953ad89064eb29d9c29327634e5428b53af80620d0c47253ad86424de41fb83f50bc20ac40079172a757003c8b853a994f24e7e9cf8b2aa74f004c8b753a58fba4e8e4168292a74317ac25b539f87020e145aa52cd8c0e4b34472539d8c220d0c149539b912e1f829ccc2d91a8d4e5e16d8d46a6d704dc1a0936aa72b230c41a539387ea0fdc9c8c63b00de0ac29c7c03b068e06b49b5538d87ea0fdc25984b5271717ac00c82b0a71302849c3c01901c14e1641b8292a7071c8c2b853818d7213d29bfc4db23011136311844ca6f716048e75379890610da9b9c54d26df0194232522f84520f828b6c78907c1350e30c926e9a7b213c40181169a6f1b3c37c4d318912348e30b84369a3f0fcc1fa814d0db60ce268dc04b22d934561fb83f10d720c52428c8511261334e1f983f726d932460b5924d0ddd311611183da98031b441994be187e60fc41ed432199a64dbc68a83210682324419d8d1b0686350c571c3f507e207341d6c74907510c861d682c1064129269b9829286430eb49b78d1507ea0fc469e860717c2348c01f88e5106a20cc41786b70fea202c48087e3188a0c842388c0103a60ea439187491a861b04377853d0a6232445248d3086430fcc1fa83f1086210bc5748ad715c60c849178d430a7a14dc6488d37260e089c68f522f86f20fd41f886dd0e922c4c1d487cb0e1206840e981cd0e623004648891d010e059429c881d04e603449174d29844a4512622cd2307ea0fc42348d290752068404f8c01010a015c6224d299a7a1c8c96e8c4588f234a25f0c3ad188a2f842348d3d0c0e0eb41fa83f10062239441a882f0fea1f8c9bc8723075206849bd537988d2193c3119378a6f7021402b937988e634a29b6c0b705b14dae0b5919311c94c9e39183a897c30eb45f08c45857e30025f0c3ad07e20fd462283a91a7a181c9b78d150062239441688330fbe240439193271a6234f45f08568a64f0fcc1f886c9086e18646a186ef0dd614d429687731a3e32449b58d36988b34f41d681a1074e074c600803111ca20b441a87df0d6e4c9c6a186190dfa1bfc8b886cf009601246988c91188a04e40b281ff1a3e1e2469b53279a7a0e9c0e98c0103420734648936d02d614d4698856717c3150c2a68d2914a311bc311843d80ae114a1d6cd1b075a29446918be116264c9c69e82c50e52027c6a1861908794c9e2449326a6eb00ec9b4c16b26c3464c1494be197c2197c993c61704c2094c9b44be18f5a1eec3a88ad3942a0b12528c3ad034209841298613007e0a4c41a882f0d6e1f8c5288c9103aa4db404f8099011a05ac29e8d4315a61c8c2b187451a7a2f8435584fea5bb11ac311920097c3194c325846b0c3a11946944ad394a2324401f8613052620d435b83ad03424db40b5853d1a8614e45694ae187ee0fc418a4a51807e184c149882d10a60eb468d936f1a2a0fc49938a511a861d1430a8b130dfe1af43678d3102760ca41c18aed0a562b4e69b91fb1a3d29461d6936f1a2a184c01f8293105a20d440581cb18024c9c3fa88530342346c528846908da34a435c862f15a6158c232804f00fe043427f4ad38c5e2c4c33085e50d820fc45588d31027614c4194838315d92ac62a6921e94a300fc309843126c214c402780571a6234a4527c54d08fe29363178464875b346c1fa83f114b64dd43a283ac9493010c50bc14302f50eb61fa83f11a36296c9ba93790e464dbc68a8d3d058a181c472882d106a20bc42986b70fc64dec1d68c90942b18643adc48b08790eb69b6807307ea0fc452d872317c20fcc1f383f702620eb45288a4d149e2924501816506aa03c4139811703b64b721d6c3f307ce0fd41fb81a503560eb41c08ad315620ca450a85d70eb61b0c07881170c961fec34887cd11dd0eb61f983e707ee0fc455a8ae1142e03c408b87fb108e1fb41d682eea6f7010c0bd801b26ee348c9bd937d826202829bdc469090248043118d28a6ef010c9bb5379805600c401f8c011a464dde30c848b22e14dd61fa83f11a36296c3d687bb0ea24dd4015803f22da348a9bacd1b1a860fd41f88a5b26de345436086110e460a4c41989010dd61dcc1f983f107ba347a9b7c3f307ea0fc41998331238e4c4436881351a6232446a18535069a00ec3088293106a20cc35b890102d64dbc0d087230752296c68d53738dde240441953718d821bba9b7c3f307ea0ccc35e86d10dde350a9b6c3f307ea04d409b83311a294dae11383dea6d345c49b4804b03a94da630b843ca6cf1b3c914536590ba21ea9b1c7cd252309cc94846d58db21b52968c0f925a14d86018861106924d7e042935da37a0a4a9adc055006602148f1842c81f707d43b78596812303ec07e80288113079c0f28091011200a29acd27507fd4d5e386818b06b54d560c387070a914d4e4308870a6a321bc496534f8c2610c29a6c385030a1c241ad51e9a3d22f4c3448ba0a69706742ae53498e0e1cc29a3c1e504554d1656a84c7099a446a0a3c14b028e) (q (ReplayFast.packedGroup 6 0xfcc1fa8c0106f232ec01f8ccd27c614c41498835101610cc07284c904523302619cd5b186604b461c4c3386424fdc0868de7007e126c68f8347052620d441986b70fea24048dd93f927fa30cc2998125184930ce190803f021a0d1c14988350fea46ec35b8c32a7c304d49f04c33868e00fc0928d1f07e60fd46128c3302721b440b6833903f24ffa9fecd1f0a7a049461281390d7e4fee0b586ef07ea0fc41c2838d16394fe6190803f021a0d1c14988350fea46ec63f82c317dd4fde6f3803f1ab6126c68f812d17ae31cc61c857f231b37e4642457f869a15fa6fcc3f307ea30026f3cd5b0936347c18b8de717c6376c655803b1bf234549fc93f70aff0a4c35f853502721064190828707ce20b441a883311761adc48085170a3246540b586ef0de21c1c0c387570b52077413487c50e66463448e805510f2092c3ee80ad0afd4fde086803b18c24fdc19053f9862e307a9fbc293106a1fd48dd8125182946ee02a81ad00fd37e61a68c1e9ab70fcc1fa931099630c8414a82c497eb1ae433048f780aa021224dc3f307ea4c4424d48138a621bba24dd3fb1a3e0fcc1fa849b197630e4409853111ed204e01f8413064218941fa83f110262fd402a8471124a2224449888b22ca1fdc41b87e305460214472920106fe068439183a9193d204e1f983f5102623de6008ccc9027347c65d803f064218941f983f50d7e23dc9f183310036204c218888b0fc64fdc3264813808211a4093881291ef010401f88e5106a20cc405890108621bbc234846b0e5232c464f812700ca204e0e980a089374fec01f84130642189468f828707e60fd49fe88e5105a20d441986b7101624046ad853d23322494218846908d646ec24d8c251bf201040938065014206840e9816b1b3e04d439483390d7a1bba24dc8bb02721afc8ca816b11d2145c28c86ef0de209a40c3849b0eae169c47b8729102606da8ddc8bb06420a1c6398bef18ce04e435f806511d2145c28c85430936118426d8c6c9ab700fc472883510161adc2098d1f07e60fd46ad8c73190a04e429986d1124a10c40b5833917de11a40d0801300364df26adc03f11ca20d440586b727f2334c2098d1f07e60fd46ad8d69027214cc368816d124a0ce40fc8c070026007c8dd53f9807e239468f83f307ea4fe46008e28a7f320d435b83210c4a0fcc1fa81390a6605b40fc93f906724ffe009801f025a03829fcc6bd27f14ff61f983f507ee0d341988333003e17cc36882e105ca35a29fcc41306420a1c9fc53fb862e0fcc1fa93fb2622307c1a68caaa7f7347c6ed84190642189414383f307ea0fdc19893110666007c65586bd0be600ec17088e51a9e4fe6416866911d14fde35583f707e2049418a53f5825a2b829f9c83711c94fc62ba84aaa7df11bc9e253ed8106484432653eb815212a29f4d3e9006600b463053e9982a00e45f753bd98964ef463653e78c461932031c06327994f963679216a7c70d241a68c9e8d870a4c955842e86430c8415b86c2a7c304e41f983f51a3e0ce43688e28a7bf04dc09c8cdd1a3e33ea9eed1e308614f6e11280e0a7b30d2414953d7806610c48f18082a7ab00cc449888b0fee1f8c042838524014eb61f983f507ee4e2e16d938b05b11b0e9d686c327a74f4c303860519d14f4e6f386131a0d1b0e9d686c30641233e2389200916b22d446753d187e60fd40a08338a79f049c9e6c0430396123c050518ba31606ca9e5c6ab0c994f2648086eea78f1604290506d8a7a41b2701c03f1c060a4a9e2c05701094f0e0d0856aa7731ca458953b783420eb29ccc03b035a4d7a9cbc5f30df54e360d09326a597003c00d817a9c2b4b2c3254e03905e1f8c96e4db9a5d20a4a361c6c31b7137ce02b81ad010936e61f983f71b7233746f985eb05ca4e5a6f9c3f307ea0fdc158801905ca4e626dcc3f307ea0fdc19983310bda369e00d82b0983f0fcc1fa8ded180235ca361c6c31bce341c15a8c2f2726380c236803f183e385425f8907112620dc15982930676369a6aac0b705c1307e9de82e51ac92f762f5861d23ae134c22846c38d862f746aa8db9056a307a6dcd3bd056a0b946034d55892a1ed41f987bf07ea0fdc6aa85eb0cf20ac400c82d89aab0fcc1fb82e505b60ad46034bdd8d860ad45fd46c3a7260fcc1f886c31ba233bc01f847117ba37cc25f842f112620dc472834105d232c46dc8c4518cd2f769c993bd05ca3552361c3e7277233a45ee938d0d8633d29c6c0330c4611bc02b8415051212fc333842f1112224c44587df11d21fdc9db46c380662f74311846f00ae105414483e7277a3364334938d11f220a4326864f0d7a1b2436386c30f921ab467d88f311a24f0c217888911261f7c3fb845326aa02129e1c3f507ee13242668d01187e160405c85270972006c9e0c5eb05614e369de8cd90cd200cc311846f00ae1054144889d0fea202c4738453010a241c2698543034213249c68d010b0233ec2b586c90e4623a447a92dca5e300cc23788351016241c26684bf25e14ee6311846f00ae4e4c3df826500624ee49e082e5106a20bc6a787f50fc64ef4041864d09d6043435584faa7830fcc1f888e5068232ac6d983db05d2088c63053b9a78211bc9dc8906a78300c4311846f00ae0fdc1f8889311161fdc3f180830c9a04343558314a77300c41f983f12772) (ReplayFast.packedGroup 6 0xedc6b4c2e51e3d359641d87e09ac3145c2a18568994b32946a7c2e91cfd329609c85e50bc6178401580130022003c20c82e9194a131c82684b9096e2adc2b984d3208a188c237805708a226f444f889b101a00343f380cd0a2a059c2a18cab834215a2652c13916d211bc822846308ca136c2698543209a02a433384a9114e1f9c28b86c920360cdc81983b718f30b9c8054c15898e12a2222cbed088a127682b82e91ed5111601580130022003c35f81390bca178c2ff85e1083230548b38e53050a0d346558c79194a145c28c85430ae6119425c8f551eba12745b484450ace1c8c33393c90bbd32961a68ca4995704e402b8f5508ca150c9d94ca5a70a231263cc34d050a1afc09c84190fba0034402890b118a30e60b586ef0a2e068461c4c1585d230541a2901920620cdc1db8c7385ce402260ac2e91cfa1afc09c8c150a2e231445d880d12164654378893303f21dcc2e19052982b0ba435f81390832150c232904300ae31cc5b489c3088a305428c85730972412c05486672389305646288bb101a242c0b586ef03423052639c139098e412c25c85730ad214640d088c518db20340b54c398a863056391856c97db3e045f1c2e91dcd2f862a18566960b13342174ae58e3e4d2a55bc5e30bc2136c2318ab5803212da4b5c0370062392214bcc4f052e0cec4b54ab3a3de10ca191c32305250a5e62d8ab318f2184c01f8321156a4ef414b8c730d9e2b8c5588c5518ce0d4c314805d05260a8c41d882e852f14ac09d8296956b31e43da825b092a16649b38c730a562c12559c3f307e2089c8b6496b95c631521d7c6cf0b0248a2168c613007e0a4a14ccc1f0936388c14c8d7318c232ac01d8341026e0b441d7882d0c4f183414943af8642459442983290bae1af436482a31bb6015402e8c151ba20104092854d194a485a1abc6110d820a4c194832390a620b2168cc1f05a231846698d4f093635cc1a0803b17c60c8414383f307ce0fdc1f8835306ae364c55b8ae51bda1d244b58ab3156a2c4c1d783230f961cc43068669122a0a4c477882d0c4e23a2572c53b17c2378255bc49b1ae60c841a98d9318c2334c6a78137183e0d0401d8ab71bda18443608293105a214c164832a956f00ec1f983f507e21d241ed83a903f20684160816527a64d82168c49b1ae60d0463082d1093635cc1a083f7156d0b466698d4f07e60b2457242999c46307c24d8321007e184c5f68c4f18720d0409b82d118960a6462a8353052620b48b288530652175c35e86c9054631cc027805500ba2fbc63383f307ee12042a68465242e17ac00f82e085330a6429c853d18f20c9464242998936313c1688c4b026e0d04309803f08260fcc1fa83f715b22b9455b8323052620b441b829885a304dc1a082d1052d301e3f6887a852f0c841f983f507ee2b645728297156d0b4609b83410c2600fc29985390a7a31cc63c8c850d9e0b4462a83258e9247ea168c32106a60a4c416916510a6225419483250bba175c14f82a305a2013c02a805d17de319c240854d08c2148426985730b0212b46364bed97da0b946034d498c2a1b3c3a286fe97c308a45f04d4784da4bb264bc12d01c9301e66983f307e2325c29c853d1ac2458c6b44bed99a6184c01f841305ca351c64b8341026e35249b58293034220d435b880b02da10c449281f908d22fb46034d4999a6351c6b293971a92334c1608d64a72f04dc1a08613007e0a4c41a86b7058605ac0d68c06852f0b4414b522f8c2600fc95642978c2600fc2098287052e4e928c6d36102d938de09d8e36a2c708a48b64e378d921462711cc1f18b60b946698d4c85330c8414383f307ee0a6414b882b0fba198c05182e09bcf1d2437e4885910a247a60fcc1f19c9367e391864e9ab70cac42c882a9a031f2c619c731123e22141ff4c258f960ffa60fc49b19ba33a460f8ce1187e0fcc1f883dd07b6088c1148c2519152c162ba8b04984b1ed43d6878b007a04dc61283f307ea0fc41ee83db186607e4449880d276e059a619c7891a0202ae264889080b30a1c05580590019309661985330a62322c5718d0c983f30fc6128ce51ab60fcc1f88d9f191614e460f4d9f87e60fc411183e09ab733946ad8c3399f60fcc1f88c331a0208a41ed4c338a72322c0238c329ab714c42958d0d0f12340264fc5e3272d30ce1119162985f15d428c4c25987e309464583f307e231146724c2599ba0c841a983f5067a2b625f6c1271b59126e24d8bed187d307e9178d0097db0fcc1fa83f106661b4467283dd0f6a0fcc3d683f107b608a43c5457f835a15fa5ebd165054115fe238907089370c5c24d86130c22307a24dc49b1ab6379c6198bed231a379c6ad849b18662fb461c8d1f18e614cc09c8bd7007e0d3435f82930afe20d441986b712024fea5f6cd1f193e30947118d9f069a14cc09c8bed007e0a4c2bf88350d6e202c0b5816d086206840d681f908d236b46174d9f9bf238da652c01f01c5309668f8c250a6614f46fc8e28984b00fc68f82c1194a0d3414988350d6e202c218846901ca07e48ca816f1b3e06840d68c25008202849f0c01901c5329601f93e1194a0a4c41a86b702da4e260fc80e49b5b01049c44cc78026330600f80e0994b0fcc1fa834706661b446d64c9f998e32941608c9e994b330465251bb803e004c0714cc19a3e)))) (q (q (ReplayFast.packedGroup 6 0x4e969d28d0aa7671c8c91353a5a74a332c7188a57068236249d88e270a5e29f29d8c5cf0b9a3b7a9d2d3a502f14ebe1db83daa74b342c6e5822305d2320a9cdc4cb08654e5e0a0817aa49b493437853858b9a17448ef918119060b9c6b352cf81f24b3a9c1c4811cdd4d863d987ab044e49a43c65351807e342a9a5c1390d7e4712976c5cf0b9a17445d68bc5173a125c70c84b3096a49fc2f1801122de37aa93fc5cd0ba2477c2668c82a47b14f42998e3b2082389a905c7cd0d1e09cc8d783fea3671d749a89312a35f48f444051a788c2117c8b6c00f0bc245c28b3c5cf0b9a400a8b1c1a1244d41063679224a05308ac2de50038286148a76fc42123c93b5e11385be9cf30d341494c6b98d641ac6244e6f80ca118272cc76f03ea0f3a363c6c70eb20caa728c06f24fd37b63e891ae9bc30e6c1ba4ddba60219326e8c147242d35861d582de994b01741504c39815213149f84c1590de0eca5f6cbed06860d1472b4bed9cb20d347374be1866e230e2f982de90af230c42b49bb8a0216744dd49bd8ec6164a4ddc5930aea13145c844358cee12e203cc049008a012c01580130022003c2118619086a185c00680790a6a0c8c8d382e91ca90c8e0078011002600ac03c89bb0a6a17fc78085e302720b9478f8f4705be0eac1db83231e5926ee0078011002600ac03c8535093a04e42f1841905d20b9c805903305be0b741d583b705da0bd480d8ff905121b243128055054220fc41e87f50fd22154064832b02be01fa403c6ab09e90c8e364834106460caa03cc07917d911162b8850b0faa1f0203cc44500f1111e0e881c304cd11162f285e30bfe17842228447100d23b61748f82900f178c1748f7b096e134c40384d311ea1f7c41584db1ef1201e2ff8ab71ef211bc02b882b1b26227c39187f7236615c23f7c5bb03d6170a33fc5bb0b8617060f5859a8a1715c43898568888f106433384c705d23e0c35f852d1efe142c45387eb114a1f9c2e08f7908ca150c3338419088e20a43128f6d05ce3dbc17a82dc888f002c144851b1ee215cc2238f748b83188c23789bb11d9142e26386670152106406684ab09a6140c28584631ef2188c237805708a626ec9cd44458bc63b4477487ef105a4594403400d8bca178c2ff85e1002600440078419088a003403c85c11da23ba414286bf0fde20b43ef88bb1db626f4770866711d2188c76f84650a8619fc2898ed70ae615d42238ee4937b12e425b857309a6144c415854308ca3b7a403c2e51daa0b7417682f51da62016312805505411fbe2f293af1db63b5c172867b1da919fe35f813b27624eba33dc3b7066d17062f185ff0bc210641748f830d7e17047bc846308ca2adc26985431ef6199c26380cd16d2270c45387eb12021f9c41485130c8615cc2ba86e91efe177e3b985ba8b831afc20c862308de26f45b484c71ef612e425b857309a620ac44d889712021f9c47585130cfe150c37487230acd111e2dd85bd07ae0cda066c0a90cce305203cce5705d238f2006c5e50bc617fc2f0802b002600440078139194a1afc00680791c7e39cc06688c5117620344858447068a39bc19b83b705ce39b2223c6bf232a1bc449981f90ee6170c73d40cd8832145c28c85430ae6119425c8e771cf2188c0548667098e2da44e18447238901e635f813908320a141a682e900f2145c28c85430ae6119425c8e4b1c9a188c33385750bbe394448088090de246543b985c080f30d349f988c4801b1afc09c85e50bfe1784403800d18721afc09c85ff0bc210643f78289068a19ec35b88c3232a07e40ff807908de015c5b480cd0fd11fbe2f185e10fde22f445f8897114a20142639015096e136c26990131057188c237805708a120162f08b6908de404c2318ab709a64054054866709511fbe28b85190a8615cc23284b92026374480a467b921e1afc37787230cf6201445d8be08cf7243c35f86ef0e4a1ca439186f10eea1dcc4998139083246540b581f903f606840d187ef0fce19ec2e190168cf7215c14483290cf60caa3f7c5170a8615b233dc67b0c4a177c33f8b928cf70d6c42f886f05ce0ed2006c5e10bfe358435f81390bca1064006834b066a0cdc3f788c511f6145c2a184651bb6188c237864d137a2da433d882a9bb740a41db898185ce400a3f7c3510fde35cc4c0835d203a0b9c1db8ffc93030b9c7f883b71fd901e628b85190a8615cc23285bd2081003609c841900f2243c48886b7001901e62ff86bf02721064377872317c22314406800da32a05ac6ed807915f62604066800c9bb7035c5b44be18d7e04e45f085169ba3131c2378b689ac31afc09c8c39869a30e2403c6bf027210644038d611ba230e6149882d106a20cc45d86b7120230e26e8c4190d7e35846e886bf0272231428b854308ca3bdc2378af69ba3106435f8d61027220343f7816b035a3bc419a835106ba3bac6b9c625263d35861a6834b066a0cdc7798ef106a20d741db8eeb1dda0a1c31280550cd2482a403c807068a0d3477748078d7e04e46b0816b100a201c40488bb0fe620cc28b88e50a8611949f78ef69ac3068435f81391ac222ec48593830ddd329609c85e50bfe17840158013001e32947808e551ae63cb4364834126d60a4c0d0882d105e22ec3f185170a8611942b68f570e46364e311846f0c9d35ce78083371e8e) (ReplayFast.packedGroup 6 0x114623893d48017114400582e90b9a23ca4ddc5cd27f923ce9fe8ce68ff318943264725826213da335c6250c4615e666b906b19e515de2e78547891e074c2b744498b9a11243c485ba893f4eac230445185d2323a02dc5cf0ba211a4238846100ca2fe2005c0591376002c6628cb90af2333c6628caf00b6333c6628caf0a6e131453a405b917214dc30180392736223c48088890fbe105c5ec85cf0b8a17342ba8577197e10848f28c9d05121b043fc87250e4e23a4335849f11e623445f385470a9211ac02d845097cf173c2e88bac9173173c2e886250c4632548358cb48ff31b043778343191d15e626285cf0b9a1744a058cbf0aea120c2bc8cb517362e242218b6a8af3173c2e891a68a1f45b423044d58fc2225c41541fd8f56173c3dc9243190615a2005c9bb1996002a06cc1cd244d002e28789bb00b2459c00584130c0a00e426588b901b2383c70e852b0d7e10cc444810f11d20a1467c410f8b9e174431286231a5e41ac6fb40d9899600e402c86050826459c2e785c50ba202a461c8be71c5a40a429b8471124a043c444889311161f7c8b288950fee1fe43f184ab095203642bb81fd1bfa41ac69a862500aa35cc150935b0c9e19343848691030a1c9c2bc41fd8c46015c26a81fc9873132c01c852b18722284219502980b218148b385cf1c5a30a429b81cb1c7610cc6fe888b0fc6123c2b78ed78e464b7245cd1671dae199c70741fd88a6193c04287250e4e4ed49aa410f88e21814028810f27ad044645c84d681b3132c01c81fd0222036276bc9bb0a1e002c265852b172538ee2e785d12705229e0e68ce28017459c02c8dd91be2377c30186bf0a5a38c43338575082e30e445387eb0fce20a400585189c63173c2e886250c46349c8358dd48af315e42bb91c29b97173c2e88d4520d6382a287c9bb0a1d270e09884fc8a1f143c01b8d048a1f384c05484171c6a016426391671c42180c2e785cd24da389c6f28c2d0a6211c44838b8f1722270c287888899971eac3dc84830afa490c641c1cd0ea126ee02c8dcb24d226ec641450f8a1e1f746658e0100ae389c6164ccb809e173c2e8906b08c234ec23e80551859320e1748d049377332c3d98e311376320a71bc5cd0b462e7a641d041007218142628e27185211c42178c83111926ee29589ba9c63131482085cd1bbe15d45cf4e278b9e072c2478568990722946414e1985ea0ac2703ca15280e15f26e5ccb9198a410465f8575098a17345cf4dab8aea38da6b3c7e30c91342e0a0833699970ba467c4c838cce30e41748cfe917f17342e891de8893350c12a825d0b9a49a481440599ace01648208e270b9a112491e852b199638c46e587891dad112645f9351089122fe3098d0a8893320c21884491111143602e862908a1112602c85cf117e06842b587491b564104713841904c61ee42e685d117722edc5d589dd0a1e14342248e0720d60dd4597837d160d11262e685d1089611243ee88e90146128433184bb1c3137ae2e78568990722fc0d080f78b9e11a42b4405980b2320c07b8dea9b131afc926919480b301646b3cdeb190722fc0d0857c97d71744241812d09ed15f62e7857c91b3173c2e68523244a006c2f691ea91af13dc3f2c31309e91b1e3f288a5019915f6241856880b338ec9e49351117e06849d98e3b00b21afc3078433111e240437487790ee64e94718405994ea38ec3078433111e24044448853112622fc5f585cf0b8a1734713842123ca3624a0186c1101a183c209834511b204dc37886ef04d20774363832b065216a42be818511ae236c4308877104a4d3402c92be904323344104a758b9a2e4245fd3851c32199c6418deb097e4bb471894091c4e15d429588bf14ea38ec35f85190012000c25588a1112129d653a8d0a917f12fc33388bf0fce229444784ab0002224253aca751996320c6f592ed1c625024713852b270a38642ba84bf0cce00fc4488889112a22ec2558e37016236246b386d102820cdc1db8dca94eb320c6f592ed1c625024713852b270a38642ba84bf0cce29d401e8139112222244498895117620342558e370a32059c0b580b11b121af40fc8d671b960edc1ed83331a160e5c1a38daaa8134bb471893851c32320c6f584bf0b9e173421091e51b12459c665803d0a7204dc4488893101a05ac1a08d0aa7c701948f553c98a7a14c49f18ccaa5db17342de8c831bd64e1470c84bf1b96089c665923d1725320e9c28e1925da5024a058e27281a4f24281940f190650462638b92a81f1ecc3d585cd0b7616f4114878ca7935034a058e27281238ec53a87ab0f724f2429a8ccb039a1d44a0253c98b9a4f245c8540da816389ca048e3b270a38643d987ab0b9a38c43c5852d177715d43bc8bbaa817173c2e68523244a10fe009843ea813186453a875b24d2501e9168749280b120c9215403a2ce332aa00c5cf0b9a174425a84b3003e17cc2944c6d98da224a9fec2270b794fee2e685d1018619dc25d53f982824fde3688336a7e71e242df53f18b9a16f29f1d1671c4d4e962e685ba94eb4e9497685cf0b9a4f2453a8a730a06389c912852522ce1b3c6c48ccb1c760d1452a53c98b9a16ec2de87b30f5603dc6f5927f1c32131c64182291a861e3293fc5cd0ba212d425980110bc645ba07bd27f097e386207ac0f501ee1f729dbc3b707b9)) (q (ReplayFast.packedGroup 6 0x54c524939a82a74f8c1c940ef8c4a188c0288c1d01de34ac335834705724e6a028c0ef0c46189431f86b71172372c028800b00b631ac33581cd008e0d0c07a814102ea088c9d58dbc80a3188c31288b91b9615fc7188471006603bc40486210ba6175c2e2853d068a10c44448893117620343fb80f52762069402881391041014631286231172372c077834501ea4ec40d2857f1c6211c401985d30a7a10c444488bb0bae054c28c81a90c4618942bf8e311172372c077853d02a6014440481a30b8a18842eb84710066174c218888911760d1407a93b1034a145c2a588d3104a233444587e30c3e15ec47887270d5e194a07ac5cf0ba203d2028c4710066174c21888890bb2176c02887dd01da4f5a45cc6230c4a1adc8b688b90e9215fc71884710066202431085d30bae173c2e290410ad606940d08533027210c44448893117620343fb88218a2e14640b381dd010e0214135805300a220842a546b78c46189407782630b9e1ee42e8863f27361adc6e58bdf00b619ac19d8a4920d60dd45f2d15d1a312f7e3118625273601cc0a8922d035a188c31286b71b9615fc7189041034a14cc53e457f8c46189430e86430afe4e6c35b8dcb14922c060a88e06949303bc31186250c7e002c02d8c6b0cd60cec6bd91b91b791ade07783490cd515fe31f857f00b6120c8b681fc8aff187432180ef0c4618942bf8dcb0e92186437f86d11af60d04335457f81de0d3433540ef8c46189430e857f1c62190c69582b301dd190e2e785d108ea117a2bfc6230c4a1adc321853d0a6615fc6e546438d6e00f42e980ef0c4618943218dcb0e9229242188893106e0a4c3354a498c46189407784710aee3072321c6b7007a190c33548098b9e17445f2906b17bd190e2e986428d6f188c31280ef0ba618fc02d866b22ce45b401f81a51b9614c4321cdb90ba6175c3218a488aff41040d24393857234aa1aacdbd20d634820d5c8fd0d15043e11285bc81eb35ec8358d1881df1894311939b0ba603bc9d880f5183a043c0a8922d034a06ac2be8e30835704e4299857e834b173c2e88d3520d637f2087c10f0c4a188c9cd80f5183a03bc2e987b30f5618fc005805b18d619ac9bb814122ba011c01881a106a205f41498223044a20cc43583910e461e3c37e410f8c4a188c07a8c1d0c7e0694005805b18d619ac018810f03f906963d587b90c7e1d4407a816b8b9e0544916856a81eb05ac0778623072622e4312939b0c7e4dac71893b10c4638ec6fe86b706aa04e45f286210ba6175c2ec85db0b8a37ac234843120e2222444981ab034a22ec40685190a2e05b42a581dd11a6209407a85d1160105ae07793b10c4638ec6fe839311721adc1aa81390ba6174431f81a102d62024447936b1c6210c4234809909ed4dae24587ab0f7228543a892428d6f188c31285330a6a38c450a8dca8727072c9bb40efa7aa22e40778355807619aa077c66b27aa22e431286232736174c30e85cf0ba20a4c41a87f501de41ac71d8c05035a4f22077c6250c464e6c2e98293105e1f8c419886b106a1fd435b882d10a64f549b588b90bae173c2e28be51af604dc195832906aa501c60e81ad02ca489c2b481db0e4611a43298393010e4e643e6826d01de301c20054078c4a188ca01c2b51a554dae45c87b90c461eac31f81a1245a38ec6bd809f0cd64dac9218751208228546fe85331c614f5613187b906e6189431185d30c3a18fc0a8800b0cd631ac9bb81a1039630740188293106a1fd49e48d2b2806501c23893d4a80f17440428087009e0434158830d09f9500e31286230c3a18fc0a8866b0342072c60e80312792002c6358469010e04346de93f1844603929e4c5cf0ba2117c8f58469009e021260ec5cf0ba230748358c04a6ef1894311863f02a219ac0058c6b0b9e4f242b4810f007e00c4718847526ee3072087c4690ba60a4c41a880b021e4f565f58e30821f174c2e685d1085e12fc8ef810ea79318fc3d585cf0f724ed63a8856aa757173c2e8906b236e34829cdc5cf0ba2366c8358d1c98d7173c2e88c6aa70b45943f8535f808e05ea9a8c03f1b714c0602a864f10720a82335c5cf0ba219aa976c0b705b948f68b3916d1b420cec6c091b91b8945b63a480d89933173c2e88e6e992b364419d8d70987b1fdc44f482988f2159a14fc03100aa4d7a02dc00b187a4c0402c800b187a0a7c02d8beb195d0a7e647828526a20a7c667923d00b222e430384171052202c64a8caf007e12fc2174c9580162fac61e429f801630f402c829f00b64bb430c8cae853f4d4402c8c8f0c0e0a1445c800b187a45b42f18619195e104c01f935b197212fc217888911264594474883705ca32646548887192a0a4c05b82df05ba0bb41db8c9d063a0a7a9adc5cd0ba202e425d53518cce19a465c93fb19314bb6234805b231e32ba8b6d16d191e002c61e805925da49bc65752eda5da4c0645f8cb8a5db0a1430388b9083200fc25f842f111223a435e888b0fc6480439186fea49b04b427d523d8b9e173435f86c1197e3b7c64e51c3844a4fc28d3cc4d27f631c28cac1cb244d45b68208cbe80170ba400593fb20530b9c66d4d6d85ce35b26fbd3012401359e00f817480b7016c2358cb499970c541598306990705040ba4c399ace222a5f3c471120d2f66086846909ed29d611385cd27e5) (q (ReplayFast.packedGroup 6 0x1c8c8b193c48857001c820835518ee127c31f800b006a03d4235860502b210c44498837006a14fa003c0f508d6181482080070856056401e8431112620dc282853f99fe14261a382928a0b001c1aa9041093f0acc6d0442b8c0a173c31f805b22ce33fc01f923d0526380c97887231852072c2b54007800e0acc1aa410f9ae20d04673400781ea11ac30283550ba218fc003810f00b600f421888930fee20dc2158ce3025a13dc2478df317fd10ae149834706820b946b78d4b1b220edc05b839385ea0b62087c46b0c0a043c9a883930066389c5ff439388d6181402884311126222c3fb87e30c9e1c8c9138e2703424f145ff410f88d61814028810f19c61414264842b1126222c3fb87e30c9e0e2c7138bff00664f12087c04708d6181402887b30f5600fc28484311126222c3fb87e30c9e0b9439192270dfa06840e5878f278a127c604400781ea18fc0ac852b00b6011c08780070a0a14246d2833b1b0a0e4c6e44509808e29d411288a9192914166828a7519cd043e019803f17fe34140e5822502f1001e295846b0c0a105402885cd0a7e043c3ef850511d2001c2298503130d14162e785cd0a0a1424585410f8b9a20b4149810f1a0914fe30286630cce4d6c67c8e0305261c8c978919518450d5607a841500a2098c3dc863f0c42002c02d8c4919ae459c14286071a6a192c41088b922da0dd48ae8d190d9219ac693853f052620b41aa88e88cd718fc310805b001631248b38d35104219ac45ccd450a5a503c69d48218c7e188402d800b189220846a291671a6a1ecc3d585cd117e503c6978d3b0f162eea410c63f0c42016c0058c4919ae192c30380f51042349c235853f1b71208631f862100b619ae8b68ad28c97011c3258d4506860d2468c8d211a3a050411191688c97098c3dc916d1a3a0dd419d8be48c4303d40ac86210cd6349c302846b0a7e10c444987f70c963514410907119ae0d1c68e8547119120860ac80f50cd6349c235853f0c0a10c444587e303423b5c913464b82b203d43358d2708d614fc3028431111e24043258d350c421afc41088b891934f1460248b9a0e21bbc0d093b290430d3466b4809876e0f8a335c1511c0e1eac2e787b90c7e15f42418567074e1d42325c64b0cd6120c693466b8c9611a42e785cd0842479468c862102b2181429f9041244a351435e834524aa4efc838464b82b203d43258d270c0a14fc235864b1a4e173c2e6842123ca34642b39041244a1c8c6a286bd068a4952325c5cf0b9a489429185e5002645c2310c5cf0b9a04e409b8d351dbe346229fc03f19ad128e6a1940e82b303d40ac866b094614fc1a3815f0c96365c2a386208c97410429c85331c4237141928da08c43410401d86071bbe30646db852f126a379439191fa8a7f128c335803b0c0e056407a85cf0c9614fc60c846f052620d431087f50e921c9e9e193c48a7f410401d86070b9e14cc2358c290a7e0a4c3a488350ad61fd48da464b8cd600ec30382930c961c8c393464b905e1f8c30380510ba2193c32584690d56270a393c5cf0d6f15ac04f85668a8f173c3a48546894719ac01d815901ea01442e785cd0ba21adc6938df1069a14d46ef8523244a04d400f86bd0be612ec6ec84a318320ae46f887ab0f7218fc3a893b91b2d1ade335803b0c0e05640a880f500a2173c2e685d10a7a48dc21091e50a4648946c68135003e1af42f983410976387470187230ad6159c251809f186d128e3038285082a015c149882d0fbe1f7447484a3105519ae0ac866b19da14f4688466b8cd6410467f453f9b420544614922d0a7d19ae0ac853319d918863008c19005e05449168d970a7f489c0d687231269056607a853f0bca489430c86b7281e4d040ac453f8eb603d42e785cd0cd649bc310815982a2056461485351c0e30da0acc151228649fc211815919fe14d47038d1082b3015c237859d082a014414286070e4e4f1449a87f10fee1fcc39187df11f620bc41584530c9a0a4c38387c9069a0d1c0ac87310fba2474464853f0a0a23a42518e1d23f63702393c60700a206840af8293105e1f8c9d9864e8cd705443358e070d6f1adc71a85351c411ade29d852f1c5919ae2e785cd0c434e9c29145db805e37ca2ecc7ab0b9e1ee491693b481eb03d42bcc5cf0ba215e21aac6630cce4d6c69740f581ea18fc0058c6b00b6173c2e885d920d60d5417282231aae04b491945d98c7e03d402d800b18d6011c1728d1306aa127e096822323110e4e11188a881eb173c2e880f50726069429a85330a5e372c2ec906b1a4e11d430c849e8bb337542248e008727173c2e690410a4648946e5801b0bda14f48f58dd524e20ba463540f581ea176c60e8621271e0e4c159939a81eb04e409b85d9034a1b6c07a43939a5610742ed8c1d0062181c149882f0fc620cc48088351016173c9c793692736068433584690ade1c8c3a48dcb07261bba335c0510b9e10c43278d270e4611d42b74621869a0d1c1a08dcb273603d43688355056634ac17482e518d6344c05b83b705be0cdc2f5801b23d50d562e785d106a9187e3038347271e00149cc45db9c76500a2ecc5cf0b9a04d409c8529034915fe11192928727173c2e686bf0d8206948f280f4851300ec73c415390a60a24474832b0cc63582077c22302f1014630e86250c46014460e93e301de) (ReplayFast.packedGroup 6 0x50ba822c26907fe21fc441880f103a4112a1cc1850e12462aa1bc387162535ee994837287970f2c6bd83cc840716bc101543588f21572a19c28b051e0dc2a18c67125d9411682281b2a85f235449648258d462092a14c19d28522b92a16c6e502c60344774542b82be1b948c554298db60ddaa13c04702ed509614784210db617f2821d04308da40f2a11c29526ad508636786fea83f003c158541d83d608b23bdc7590dc21deaa0dc10b04cd50661eb878ca82f02ec16e5415a42e166aa09cba70dca2bfa458c1e3116234aa40fc59b04ae1572221c0f90316110a101c77b103e080a459c6e71625110e221870d1165503e2dc9280a317462c398540d876e0b6a1f6c5c707d9502600f801b021546ce0ce837696132b4c580846f04112a960c58548951f2c245528a8e9613056c0ae8b08954b057c55243ed87da46ca7bcc59d037139fe1cc875095a72b4c7bc940720ad30f602b8a51187a020a104c2091cfd501e1a2834d2031500e1ea8336a7e7465465248b3916613629f1c27713854f5e40b81b8a7ab10942d68f4e9777007c0f38bbaa79306141ac53b981064ed63f987e0a76716642c981ef242d4eae40889869f03167c5b04f7995a63e02580cb011ef14e9e430835aa73711c42379034a6bb4d7403f53998c464b329c7c03f08654e1e8bb819ea6ef1c241c28732a2af05241334f35a2ae3cc425f8f34a6d718a422a5369897e22429b2c1f503da149a9adc8f522ca3292984c19d06e94bc600d80a0a52b0f5c3c74ca58c5232925f6c14925290f8e0a3852684132fb473483411d3d081e1f185988373081c11b8208836b06e411c81b4a08b08fc1015013868a3dba7bcd0451ef20d1480951e5816a47925cacb950d062e625b8c6830d0a2dc2974c1f507a1021e8f18086a5a7015477c48398c4a201441c864c9cff2fb473f51638f9609c48b14ecf87fe22143994ec79d8e3b3c2358ec287c707d40f583e2a54701b42aa8464a52b0ee419b527390b62062938c80f10c224641ac81b3068a1cc292acfd116163faa91ec7c50dc61cc28f5c00f270d479610880dea38312fc4834cc1808e33028cac83f113a47028c6c4c709ad37f60088dfca2d3015c9eb5163a69a4d941ff514b805e39d2881c3bd05bd412611480e4a06f48440414cc1844633040ba4d1d854a34727d2c7490ae13cfe79f903b098640da79fc4bf0992412277cc03301063b5e8f189069c6f07a41e64e3186061aa2713cf3f097e3cf270ece1d206e131c77a4e1d899a12fc77c4e03816e038a6fec019014137ce1af8ded828a0cd26f0c055100a4e140414ddb84ee08aa6e8c4dd23ad36f63608137065536e66ed842e9b1304dc2bd4d7b817e0b726b0c30305b5356e0f2814e9aaf14d46c44d53a082374249cc66f12710a5e24d829686af0d0c1ab4d458c164bc26a0c06b229534d613992948a1300ec284453f8a5e14fa2a2c6050a8934be1f98dec9a5703e496941e383c64a8a693c2732581344e3098d1297b706645ed4d218b5a38da68ec1911bc125ae01f896a9a3309b494249278826249a492c4131249298e2e68a6286ab0d546a04d13807e10ba635c3dd07ca07a41e84be78c0a2f9a629c58109713136113817c989345dc0be462d8086072c0bd462b8c5618b43e043598e120d62095c01f002604ac10f80e0985f07ac2cb4c1d868e0d2c73f4c0980da1182602c257049e08b25f2c63308c52f7e034826697b70aac1ba4bbb82f608b2585c5370a7a3f9a0d4c13703512c06580834306823f62580cfa5069a4302569cad321a20d347d54ad386860d047f54297852e3182524c6d5066d270e2e880ff04cd261e13881b2923f0a2c20e863b23b12476136827304e22802478c8f1099212fc88148f1a1f2130c87a48ef959a03c451e48d38a06168c7f048c986320d3a45cc677018616e425c48258d3e17f2410c0f30d1e1362406c0c10b1212e237dc0b705bd1b163d487b10f1519ae2e693088c9709e4207462187060e04542457b8d820ca22a3c34d068a337a2a2c46b24c114fe09c8c2e8a0b174409684fc893f04e49ba442b8da21bea0d4c03b2319001e00381a919da181c8208ddf06aa03d420a8051085604e414282e905ca31946a98db7016e0bd444382d90cc60eac1db8d770d920d046ad442b8c7e002c02d8c65025a0b946a98db7044648ca0d4cb010c3218fc939805a82cf159437f400782ce06a4003863f0856002c62f442b81ea11ac3028159007a10c444988370a12339a0b3c1a9000e18fc29f85050a8a06a4215800701ea11ac302805102b200f409c84311126222c40688370fc61424327849f02cd1516713805a8a7f03d4302863f006614fc005805b18864bc4149833b05ca314c62683b727f114fe01980f508d618140ac93dd1be5141607a846b0c0a18fc5f98bff001600d4284815925d1059e0b3838b02d9127e2e681f927e6310c0ff8d048353001c0d4849f05d2316224fc1a9000e0d5424f82e905722fca24fc1a9007e181407a846b0c7e45b402d8159093d06a600381a91885127e218889311161fdc3f1849e8353338c07a846b00a2181431f800b006a0564218888b0fc6193c32687c911261fdc44488bb0fbe10ac09c86dd0b8a2f6c2a38bff00ae20ac9e2845327ae1a3c0d181a90a8a4d240798915123e2094477857b0d8a146224fc0510c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c014552380ae113aa90c6c9065112ae33384aaaa3f00b4041551d88e62ada98fc7df11ea1a149f344518c4a0154444845122ca4c7a179c0f905e5546e37a86f7104954661fa87150f8110d60618434aa2f01bca8d46598cb219542fe539b8e261d428a3c0150042038a84bd1470561424ea8b834d06863e8a744d093212e11bc7444f299dfa0d0c7945043aa324e6c821551b8c76118aa8cce7d1cea11ac73b531b877e4c6aa8bcf77068a4042a8ac6d5066522ce37088b28da71b5c36987c0aa2714b481c55118a62413a5cbcb9915f61b8c5cb550f8d9a1b2c3e047478e8e47ea442c2730f9622141ff550d84d6033c102550b8eca0f428fec0f923f921f640b887d07f54c761ff824510fe203c98e411784e6045a9acc39f2511045e9ac8116aa131c5468e531d84de4c72a83c81128f112c625884eaaa0b1f3c3c5479d8f3a1ac2a81ced1068a3bba809d0131ff5540601084b88a3f147c2cd530f86f64c3aa7fc45f28d253f631b87c0a9f718ac33054758bc617cca3a54f994c61d8c970878aa9ef05cc0b883f7020a099c0f392b8a8eb1d84a3a54f585160c1aa79d205060d538615994e0a9e301a423054ef84e610023dec7c90f7953b616494dc85e71a54968849f05e521462e583ef0d2a214417954eba6b204528c9c19103a9059601d829323260592a74c2c30582075299cd127224714bc89145f1851617c42f49338a9cf185433085ed25dd53963678520a9c717b4330513fa27e44aa943d28702314d8e07993629263012c8b942398ce612ca11bc239046e24c2a70c2b503a9537e32c865523b14cc616487cd0d22537c178823b04824cc2a6fc849108e21bc43d83b5046e49daa6ed2cf25a2127e45b884e800f001c02c416f8c2614cc24f416982de000c0b454db8a7214cc7b04ddb8fde376c2e154d989ba46026a0c1451a8138c63388e30a96b0894a5a4a0b84de282aa37c7c928dd4f261c293c8a8531c7ca14529f8d2a4a7a6b0c6711ac1535e01888e4a81f1d8ca0753098e3e4c226e8c66f1ba14cae1eb932a8223172c0884f339e723ccc2358f3097cb13845f2500185d23ff278bcf1705d20b9c8004f179e2e0b9477a4fff8cde12ca78acfff1de60b9478a4fff85d23ffaa6ac81107f5534e21985b311bf237c44654d18b4e2ee2361c613007e1b0a7a6c5351e9944fe89f85331fd540ae8158ef2a9735344a5c8f82a9a314c429e8f7ca99f183c01e853d24a61bca599c185030e2cca718c6351c6153367fe82e71de152b6303846f00ae46fa7ffc2e71ffd39b6a5682e705d239b2a65c63309c21aa2a64c5370865531e725846b1ca544c6238846d226140ae81384c1205553160ce856aa98701748e254c1a09e3dfc29a9054a48b29ac92254bf9f623eec2988fb4a0e304e42999070a97b14c48d454bb806646a2764cec90a7a14cc8774ec9a1ce14d48704ec380ba0a1c05891c49d7f04dc09c8e989cc73afc72f8e630a6239a275fcebf0a7a14cc7644ebf9d8614d475f54b98a664142a5bc6c10de152d60239476a9671afc37854b1a0723ddc29a903ea95f15c42b381930ab952b672182e51c7d52ae02a94aa86070c0ca2654ab8c1a46fe01891bf0525139e27380e8810f241c0198086a95300f429e91a8a9131b6ca4454a78076397a8f3c60b23cd3a1674282e51ce1420e84182e5203d52961c68a76a9470b2478b51af8f9a46bc93c54a1891a0b12767c26d1d9d527e0ea81930acd52761749022a8730e14a1c549b9e8a52661749030a92f051c291549585924b3a3dec6470d610f8e3df87bd07c53f867f085311f9d516e383945a94bf0e0c1c68a5ea92711b47aa549185160b12619c6252599242648492768c431f2c39187090c4230caa47cb4305922b0a8abc7b103da455c1e848c990b62322a46c4e502154d1612b825f018a29aa60ac66f09ba12ca498cc1506b1219e1f5870906fe0c64498886710ee0ece1ac823f07652b5656a84cf2689522e8bd8ae4a4f7017415150d58b5e49ea60acc1510bd434e86984bf21a951f63e5947ca8db03cc0788ac690c72134431542f8b3e50ba489c6e30f8a09cc1c48913110b22149a44a0b84e209a450550a19f5e42841a0901ca4b31efc3de946d24b20ac2a44c14d0a4d513ea27855ca90f0644a364ecf8e120e0c767536b80ba4daaa42c0410141520e22e8070943b1c1c50e481f8f621edc40f548188d64f9aa3fc46b160151f63e28b66a2af1efc3de814522ad51ee79c84cd21c951e63e683fea8ef050c0bb54758dfe1e2aa39c63308cd51c63688334a8df1f2c5b14ecf8f963b3a07ec0fd00e151b60359446a8d7168c5b054698c66117aa33d0db1f5e0d14850546594e20e345c154638f965172a30d30b06322cf2592c3891649517e3709128a8bb1f1c5ea545b8e122ccaa2cc5b10b522e7aa2bc60b1df1511e3df87b10f7a1ea4a23512da25a11b48935455816a02cc13354538092037a8d2c7bf0f7a50fca0b91a4a8a305241dc8330a89f01a4231544d8ce20b72a25c3192615512605f8266a88f488c15854458bf6149aa21ca4502c6295a073c0471ace039a822c7cb071a4112a20c01908c550fe33882daa08b05742d69044a8570e2ca15527383b61b940b188c924e6080257fc6830d0a2bfaa1ec3e5079949c60c2870924e150ee2f685f30d5150be2e581e30eba) (ReplayFast.packedGroup 6 0x1e4e084879293b7267457289da93a327443c98970aacb0c3416e555ba7ee45ec0a4817e8daf1b5c290552584ea4cfaa0ec275283954862d78a9eaa3b1d043ed54f58f82162c861541b83220e5c1ba86370e3e4dba849c6370e264dba254c4d3095131168498c4494b35154a0d4a47951e291c0b18a58a9871b3c29354bf8c1a182c300903ca94b1bd437b85fca9170b7416c8675079951261119426a4a7494c3785445807a10baa09c6050c4a36e29a8c61326a149768b98079086d22d638381870d1e03cc26b88b50a910ca6360833f065105a692e8168a3671c7c8d94df788e237dc5f34c45988a40fa9d1c58129114d4e18c931326a64c2a98fc1470b02525c74c85510be64c7a9d0c63b056646841585387825e073c6fe5383a422193a808c7370acd003600684cd20214c7e4068266a19b19cc2c384b8a193136ca8b50c5818619dc16e50c38da6149a85ec0bd09be12d285dc5e317e940461749010a17317b42f286609d2f162410785bc801b0034241893105d23dc255bcab709b645c400780112742118a191c4db08c500360068013087100369c38e9700e6054426384cd099e031c1918d312172120c21b955922e6003485d90c286474e1c74b84c7099e42e474b8151098e031c698832326f242ee2f184832a3a45cc0088079096e432485d84d308de4e0a191c0732186120c21b9559064645ca85cd2170a9a42e485e8e991a62431285ecd31219942e698f846f217a3a6485c531f8c02485c2a1931f1d324e8a98fc601263e42e29d1d0bd263f4c7c52853878bca4de29c1c60121764c7c415535989a620aa74bc4c7099e120c74b53238d9e3a662c085269d2f10dc97d91730bc63a6c74b801100f2314c74c52f986860d347d052ad9f8e0d0485752a9a22214f487c52878a5e1522931c71526b1493613980cf250d432e93a81129c6b1f5caad4e21a9164682709c5e30be61c02703c38125c90a6e42982870d8204dc47487dd053615ea700c5f30a4d1c5e2e787169bcb1b5419c43b183b60ec2648c19d0e3e0a941bb479d8d7e04e4648423ba2ee05ec0be81bf24c5046602195248227044c11d81188e671f2443f8881123224143ce87329b9311e42754db38eca47ca6d2c5e10bda1c021ccc7d70731361616c80bb289134f607886911a7a246a6b2c26b2551358e76494be972f2e5c45994129a7752245724d05856a4c2253cd4a5286e29e2674c27125f1331609d95209933195c32d85fc852f0a5c61f4c7da70e099a2fbc5f7097131860a5944525cd311684990b706823f4a5e1c6850d122f0a616c5eb0bc619825f4c28d29e9245638a837291234b9c11545c59aca0a8223bc5c508ee0a620d9c811036517161f983f108ee36cc6228c6088ef0ba46744443a2ca0a721c9c27104e6281a195c69508850ca631283530c9e23d48b288530546001419440ad815a34120d1c2872985054e2e8924c815f49a470340ad86560e4c7098c7d185a224423b8de50c2600fc2098153050a2fa42e280c7238212fc6e4888911261fdc64c812d010a515c0d0826f1982331448a81a30fba02bc05693229933015400382b71a750e4e9fd839298fb174463e8e010b9e4e0a63ec39302a63264003805d00b2014444884771bca184c63e8d130d86222444591650fc60a8c327837f057e369263ed3fb1c26130463e80b72345326624885d105d231f409386b909f9224623b8de508d222446168c991c0211ac1618058912311a42e785d108e211b402c95551c0111de1958d4302a7054c1c9c2e51ac5054e0a9832b85d231f20a9ce3521960d3448a8dc927f6384c20b8e210c2202dc44892ad1b0a4e8c42981530656187423b83ab072634ea9d1c34d007618449d152ad816e0d3401d93fb1c26105c7108611050a0edc16f82d90cc617ac17a8d3b08ee23a49d144778b9e1744028862900b2380423b845e912338d4865834d00764fec70986111bca14f425f92ad1121432e6e48cc505d231f47d3c0b7044604b49494915827204dc48a4e218d821afc48acd852762388242ec1390a6a1afc28c47598eb23eb42988fa68eb314f429990ca87670dfc18c87090eb20ecc48a923c846f0dfc18c82368767217443683b291932324438556380fa06c2465c8d511955556317845e83e707ccaaa5533808254ca653cdc71b6a14e4653556188ea5562aafc15b160d0e661cc864aaabb07d43b783ccaab70e9413e840ea60b17a42fd86f8a1ab16bc98290d4aab3186421b555788ee10daaaac1ef00515406a8085fcaaa7097c2ae555184b2166aaa7c7630b354a760fa929caa9b1d9c3b585fcaa97153465951ef8c1e47baaa4c015004a05da6b3c0111acd551e18980e4aa8b172c5d540018b96171c0005543a5da0bb49f9552d807254b4450842eaa83503c5cf537389024dca058c5cb0b8e02c433684acaa4f1294a939530aa7f1534706553d8086072c050553b8172011c07155398172038a253c34d29ad000644c87df114a22242538001085d54b62e585c72a591b7e36f88e8aa6f14dca98c5c72a6147be298843123de54d62e385c90d7e144aa99c0b9005154be2e385c90a621afca978890aa631de42d9552fa3de144a252c5cb0b8e199c252444d8b9617242264daf858214246d7552d8152129a216c03d0a6610b4a95d1ef2a53171c2e481390a29549e44a88dcaa4b)) (q (ReplayFast.packedGroup 6 0xcfc4094869868e14241c78869105d24ee2389098883b1074210893b15ca32aa49dc02302ea17d4170801d002e068405083790bf2009c20d85ef083a0ce41588945136e24fc4a98941128624ec164894712ba0d4c82d846d20b9257620d841d20f611b483c495386f205d44a289b7127e0df44b6837902ea25144db893f06fa00742f782b1004e17e419c8017034202844a9807d12fd254e01185f505c2251c164897c928f3a0c1a98e80927f007401185f505c2005c0d080a1132a266c49f896f128e257c06f82c9019e390a4a3d571134e0c4434189a2928b0e041c3897a82eb05d4411c38713190eae38a837482eb0de44db81d70fae25c44ae89630842107c94e841d0a0e26dc1bc892903ae1f5c4b8895d131e2b944f4801700460684013817504d2208c0ad830f01be25140ee83ab13da25e44a983ef01e2033c3f68815902a08024a2c0230bea0b744a380cf127b3b441728ed4875709a40ee85a9263220544ed83ab128a27443f6482384d2108420f929d083a2b944f489b71252141c4c9898912da36ac4c285a903ba061c411830f1279208e07888232a19263e4ce837d062255e44c7497187a6192a4aec1a106f224a40eb89b70fae10842fc85e7083a1c044ae8ae50e2a1d440eb89698cbe15a24aec5f906f224a42f38701004e068400b81770a0e007420d85ef08420cd41588f8912d20df41a9895d0eb205747d149698bf2009c19a83791252179c38081a1002e05dc4d3895f12f61b9c0ae8fad06763e0a494c1d7136e1f5c28380230bea1d941ea840f049a0b741e7477b8dca0e24442466d84fa1f4c1ea840e892f00cc76b4427aada13f2208c3d50629075e0eb89cc87570fbc4b841d793c60eac0eb89e30bf2179c20d841f08421bfc20884272232447c29a8fcb189a43d2213c9e303ae179c2fc86ff0822107c2108497226a14f47ed84272b25125e20d841f0a6214cc7ef84270851104620d841f0842446c89985312271075e4f181d7075716741d5956f0821075e0eb841f084256644f8877b092e13b4ab689e303ae008c2fa89ad13821094494866d2af616f2336c4ed1382107427880230836005c210912113d62b94336896701c256449ea492993c627ec2fc85e708361be42dd945f13fd1e8e38483830e6119b62fc80270cd9125e4f8849713b11dee34289f88cdb0cd49954427825a4f6a208c7a30b56273c4b443ab8b3e27c20ebc9e3139a27142fc85e703ae1be41d589fb004e007401185f50822106c2f7841d083e108437085ab0ef60ce428382e10562109c4e681d70b8627144fd86e10bf2179c37c841b083e24a4214cf5f223e131c7a94427a27244f4894912f219e427c83986c90276109c21486290cda3b0a494c027083610841148d2922191dee4f3841d08422b944e689c50b5627ec37087c503ae009cad4856b03221dec4f5892912324d241bc919693cf27344e285ab13f61b842fc85e703ae1be420d841f13ce44e425f912893cf075c2dd49cf8b3a4c344fa49c583ae27fa3d1c7a30b6216b44f347a3939e16bc4e241d7a76a2a943d1956f0b3a553c0eb8313061e55cc4db8d4701ae27329dac7a30842298c4b34aa58f4610845318aa512cd4a369da8084954b27344f180230f46005c2108a6301c227ec2fc80270bce1bfc0be894f285a26324bbc27128f124162ab87208f471e8c4f848b18f6e15723d1c7a313c6141c4ba8023075617d417089cd0b3e106c00b88b113b213c4276894f1382109407180d3294523562818aa48f4725dc4e689f9285e2764ab6957307d627ec4f885c70eba55d44f189752b2e253c3d1892d0b3e03c4400890511aa1ef4946892f098e27044f581150ac209bc4ac542f89a613ea4bbd5a713b22734283942f0d1e1a544bb542faae627c41f589fb2aea50bc4f155a7883a108427795a70f6e52baad4c41f0842166c3f785929d9745f46c94ec59d823b142358eca9337266c03e893eab4f107420f959aab4b3dbc7c983431f39568e1e9958ca0fb41f41a1909eab43100c7e3559f88063c52abac41d08421c1c384957493d317242e389e893db10742108187030a27b2acec0f32521566e07f84ea93a303ac4e85599a53a26b2358c7cd0d61565e347869113b255b44ba559587aa38d2883c4c1220d564e2668f58ab2313c44a780d11399563e812908905c63cea6d5c3ef0a0e25b2559c0cf1a8d244612e87c090b300fc30984bd156636aa409c60f0d82331442c891110250dc638a837092e3141c4b8558d83d20f2228dc5c90b8e146a9edc023002e4f6aac5c8031a4d11462288be6989b009c00b8c4cab13088c06f55878a624d42ac2c7890e01470630591c09daf3b5c042527b8c5249eaac1c7512b031ebc3c649ed934e2b944f6557f862226daabec30f136d55ee16e92daaa9f107c210954ea5f319743a845078616141a956d2f9255955e63418992aaef27e434189feaaeb268457289eaaae727ec3e489f8aae309e41ec92189e533ca47b4556f883e10844de4507861a55b427d41898312141c2a441139006044aab6c6a7083a107c08484eaaad7095c127822ea27744ec2998fe6a243106c2108503224210944e6508fa11e0b9481755698e8a4bba986c1eb261927d62d5859f13e944562379114aacf106c20f8ad51389274620e841f01e203cc4e849db883a10840c2818713b5) (q (ReplayFast.packedGroup 6 0xc7c4cac99f1329255e1a68f9e92ab255c1bd8954935726941bd89b8863f451c147828d063e0d2419f8eef0fd30b9c7fd431f92ca0c7c1738965051e3cb44b2833d06763e0c0108f00863f0a3c146907f0676402a18dc31f1ae60c6c18e91c4863f20fc41d87e9063e23aa4d4c7e31ae60d4449f402192a6008400a9588933f25944cf8953051e008400a82e306860d347909589083d267e147828d20ea3ff41a19088932346cc1d449658bf617a437f8965062220f41b8894b1366267c4e5827306f6034c1fd9275258125962f485fb0dfe13fc32f883d05da0a2c18a83a312b3123c162495188060c52208c28f12a63e0c7d6833b08063eea102c411040a1a0c4fe44118822254c4a883d912c9254641e82050d562562208c94b040a1044135883d01e2033c08a87fb108e47c4342883d059226a249fc64f271a0212208c205127e2544135883d064e1aac06792c10ffa205c20889f3132247d44f2441192a620f4176841092a31aac4a9883d05da10444a8493f8d0608164a589d513ee20f44d58965019e0c9c13592c113de1ff40ee8817127e08124eac94b13ee20f44ea8965059209ac06792cf254e4b024fbcdab062227da6d5c94b12a620f46d589fd13aa0f5c4d582c929ba4b3c24a8849281e21bc99d89ee9b5720f44d989d50f8e34d4a77887b108e0b9c9674bdf80da2f7a6a9c0cf252132ae4f3822c993304543ca92d50ff5318625c86730f1d313613a9231045523264649312987b41dc172900e97d340cc1a2900e9643041c01441b7848a06da56ec0db01ba268a28cc1390a312ade3b1878c954b3884a8b930894d71edc3d487508cc317f4491866093ff057c1c3818727560fea329d19524f5194632985d30ca127ee31994fc93f345fc65246938d26109a00bc017294927d600b8c608233005c08c49f1802e32624f6c0172a6527ae00b950093d3005caa641f3802e07ca448c0171121279e00b92e693c7005ca6f49db802e53da4ecc0172541274600b951a8cb3005c32c49cf802e49124e6c0172689022e00b808a904b005c4124089802e0222048c0170121272600b92b8938f005c8ff49c5802e4bf24e0c017248126de00b91ec846b005c11a49ad802e47624d3c0171641268e00b8a6a9343005c8b04029802e00a22fec0170bf9265ea818f00804b009400a817a92bf0a3c145895f132d267617282e91e05266e77582e71fd9265614694cc9223096c48848598a562162358c6910d61264e03793a0931f1304a96497985f225e24c6c48f270d262630385088c2f185caab451f83de147a4c2c0b7263525fe2398ab6820b005c176883d020925f61bf927292f70dfc93849798ce246924bac46f187925ce3678d5292df16b4a68496d8c6a49624b3c26d23e9258e1c09162801b0034792496193720dc44cb495fa47e255a4aec83d12b30bb418a4953851a3c54096914686e30a3c145839d06e1253e13c92e29253451c494494784fa486241ec973061625cc41e830d09f52516a8583da92871f1ca77494181e6045a49fc9ef12ca168c4ef4929851a39b2465c27328f121568d9856c907b04243538be88d27232c497457ba22240bc1a190aa82cf17ec2f4816689330b8c796441f851e3e7c1a18f72864f07d420f41df8d420c1a0d7c01729be1aca0d3c3d923e50446360846d0c52183c019841300aa0a1c19f835324f620fc41e883b113a1fd4405885511d614349e28083085e15ec1938693093203cc0d781a703be044248ec54d1ca10f261e683c911ab19d497648d383d2568c1e786d90f4a0cd41ca864a90d31cdc3a087c0904702e494945f9a79e049c8ce806100be2b722facb85153616a45bf45ef8a7214cc87644f38c4a181c32744f18e2218f20d1c62903451086136826b1449107e147828d0ede0f4220ec59b0b2a1d8c2e1441b923a0fea195c32b1d5e11bc87d432b88da11ac75c41d784e2541c4c341b38c1e10c200bc0170d0a2732013c3a52ae1007623790dc802f005c00e802700fa253c18989f8804f10842fa89a1002e09c4411880f10fe17e2011cc4528fe2b4a00bc1d712b2158c1d389f9002e00742fa89a113d60cac20e4017802e276200ec0271381005e00e841b0046005c20f84f10bdd009e4fc81d70aca009c2fa801d09e60c444db89a113d625641c989e3131a062c2fc815f0365208e00e92e48beb075c1ce85f48bf300741fd45f593f20c4c00e80230836005c20f85ef81c63cd44e645e79d4a11ac755450788da11c487444278e1a235220ec30d12e9007620e89f9003a0c4c4a7401d821a00742348023002e038c4e684ff003a008c2fa841b061a0b7428389e2883b179c08686ab083a0fe400e8469084e0c522f3c94f0616008c2fa82dd13c60074096841b139a141e2128f16884355fc4fc441daafe26dc1878379136e141c49f89292aed00764e081d70aca256400e88232af905de3ea92f882eb4e6c2b440278abe075a00ec41d091e0de40eb841d0cbe009c00e85ef0a0e0ac4162402783ae107432f83790bf2179c38a8823136e1f5c3a8870103ae107432f871506f226dc3eb875106a2157c0ba81a10e4617e401380230836005c20f84212ae205dc06f8337122a095c127954f081e1e24a5f8ad52ace486c43489611392234c4e3493f935a253c4ba89f91aca1a0c4b3957113fd1076283841c9027) (ReplayFast.packedGroup 6 0x2fac62f805906aa333c47992370a8a224c3fb888b0fc615e461b846b00a2229c90087230aed15e61aa846b00a22fac667803b0b9e233c9df93c486ab23cc5f5810f114e173c2e88579193a41ac4fb8e3b06aa016402d8c7100a20d342878c5f246e249423888f71112222c0d091650fc635cc467840306a24c9a287c5cf0ba2143a2bccbeb12aa10642e785d11a2226e46798579191e27dc71d853500b22ffc4af8ca911122494676850f8c8611d42874ca980a20a1c4f788e8993b2fac65a834d1c1531c65f58c37069a2fe262fcbeb1be20d3465748f7806223dc9a74beb821e229c0a98325015923de8f188f6937746f447b410f914e0afc08745478e464c0c218410f9826317c5f5800700b2229c64e854717d623cc453810f0b9e37143a492430ad626ec23481a10c3223dc6388db6993b01645f580f511e6229c08785cf19be33fc2a3802f0e92490c2b5932908d2068430c808519da31c63fb8533112624925f5cdcf17d6317e16088a691ef00c447b4beb821e35c4673834d195205040a980ad001634a462f48f38a0241048b38954914f23cc6c888f317d6352c0878d6f114e36c4671834d194605040a980ad1a520b9c62c4beb91e6229c6d88ce3069a328c0878d6f04c61ee41db93111a160dd42f9892093fb007c16f48a791e6043c6b782630f721b444538007052a0dd48ae833317d6338c1db82e51a95229e30a88f3021e35bc3a3c7452651151e8b6805a821f0c5c3a3810f0e8e151c47983451b62054c05687892749151e3a38151062e054c05683250a8d1d1e18b88f302a602b44fe88a71946016c3a38546914f054c0568c71044e229a64ac00f256931c61a18153015a29d411388f3260e36c2453c8f3114e05e24fecc7113fa339a638c8f31b2245b46544aeb986e37c42368e0a9377054c05691fb0dfe1b446b848f382a602b42e68aeb192a23cc5758c950692373c0a989bb01592bae575837904c61ee400386150e8a26546bd8c7095d70de43dc8263052a0dd4575837917d6054c0568c950f1217348fd87450b7e016c1148347067a310c66f86d106660edc8144c95992a34441a58c8e992b0d1c1a48cce95d7054c05683790f72098c14a837518e22bac64a8cdf02824c446738d29076e40a46214c9586f21ee4131829506ea054c05683491b1a373c0a093111a520edc6b68c8898e30de40a980ad22ba29d464a8ce698db0d148364c07980e00f40198bf8980f32bc0178c1897d7339c65483471b212d5619d8cc495d70cfc19d8d1093ab184c1a389d494f30df458f49fd93fa373a0b4c03d02d127f61a18d708927124c0e989fc92ab17342e785471dbe255465f49fd8b9e1d3c2b749f78b9e174423f955493e718441a194b693731afc36089b919fd27be333866919f24fec66d49e58b9e17346be8edf1c1d2756917938e93734ec466f49b38c0a00f421949afa33200f463649ab85a2184c955938e934b285430c82630b9e09548b885670ad2012c3a481d4933f00ec966499584c609543a292272486124c0ea494b8d7a1afc36092251b0124a61f480f3128609cc60347b38e8a15d6246924282a7252c0a98afc8a070e0459441538b9a173c2818edf12962e7c0a985d1133e477c4ca82e5125215d46e087b31ab124a62e685cf1dbe37146af87b3876e02dc18682d88a0716743d987ab12521e2c28149298b9a173ca7285cd12962e7c494899f933e26949fd82e9205126961748994925324a42e6894b173e17448ef8995134a15d46e28d8104460d0465f49a59b8235f411183411971267e6218c7705ca15d48d3499986220f724caccf90aea33fa453c8a7191d259653c8b5514ce0e2c575495b82a2002a0a9c1530a07252c2e681a792b62e7a0a9c929034e054c4a58ba116a6140c57e8a7704e2173c5ce89ff1725140e3e685d117161a3c2e68b9f0b9e2e743dc916717262bf42818dc507ae2d0c3ae930f26622ca468e8ac2834f252c2e68b9f034e256e5d285a11725069e2ce87b3034d16a65d28b9f0b522a7a0a9c59d04ba09540a9822d12512556716834d19fd151e2a38ccf191e0d0c64e45478a8e36341a08d109297252c4aa8beb12b503d602a805701e9258600793e092bf180c3038d1092bb1afc3608ddf276235da4adc4c9098637624aac4cf098631c24a5c5cd0ba2477c93f84c9099e3192494c5cd12522a8c54f859f155124a62e68d2112de2e4a32ed173086e003c2f084628a2f08748c4441fa65205048ae926302f510467658a50879b04e429985168637184c01f853124a50b360fa876f1cb20f3486282cba38e4a72010c02113150a0e16480f1109e220c178879529dd08161788799256d00860108965051e0a2c102837906220a0c16582cd12be0e244ad923f13490b361a8837f13550b2e1418379051e17a414580150cba0dc40bb82c512aa027c84981cb16022b4c8b88c4508d626bc1bd899885070e2c1be838712c108160108411040a25942f4828d002a451c4a582bf058224a42769171297e3c5c2098033083e20f416582cd05ca0a3c141828b1dd63bbc77f80550c4a0c6a4a5c965132a3cea20fc28f051a3c4478f83431dd910464a580d313950c7e7788f3b06863c82010c31f12ca254c147895d0806107c852902513660d040108410883f0c7c147899f0042107c1a2834d201926ce146958e933f)))) (q (q (ReplayFast.packedGroup 6 0x306400580af01b2043c36193510982177ca008c2280a30144003807f06f2054c05685cf0946159c9138bf30912256c916400b815e001c02d81510f66002a028c0af000e054c056805100b629d4609405180a21c8c057800700fe0de408787ab0f7230dc3a88489183201648b393b117f2252ca544059800e30dc0578c290bbe1afc3f940518b9e15a439180af000e036403f8379245a459c61480510e8a346c61b8c190bbe1afc1aa40518e4602bc00380d900fe0de408787ab0f7201643a88051134a4b3401f8c18815f001c03f83790b9e11a405780f70ace48b43a281510017002c07ac50517e502be23485d1015e4e040fe40af88d201fc1bc82630b9e09540ea8568800f02bc234800700fe03640188379021e1eac2e787b90ace15a43918751034248b44fb8d1b15d618441498833120221ac1c8835101b2184403f8379245a043c0a980ad0b9a16ec2de877302e21bac35e8335129502be003807f06f2054c05685cd0b7616f40578d3126c21762057c00700fe03640188379021e03d416888350fea02bc0aa81a1278a15da0aac7ab0f720562057c10f00fe03649a885cd02a602b42dd8773000e0de43d587b9015e14f40aa81a102b3489c321875082ab043c16888350fea184c018829f278a06948b388d9196903d62e68153015a16ec3b9800700fe0364018810f0b9e37c44ae8611052620d441987f512021bac39187290ad601640d089f7278a3752057c6bf0635001e06c8007015e054407a87b300b2002c4038c64800f01fc1bc8153015a098c12a81d501ee1124003405b84aa098c03f837903aa03640878995244e016402d872300a2267a003c153015a01fc06c810f04aa09742e680070c261b0c2dd85bd0f1207e411588bf094206b428c8164800f036403f8379195e26540d6800681b32ffc03f837904c609540aa80d902a206b40ea857d0e46043c67686e900b227dc3a28cf31a2211b44dc94a881b305543918bff021e323c39380d900b227dc3a28d1b19e6344467689b90a6211b4a5d41558f72055402c89f702b2323c8b3848d295d056603f837902d5055603f837904c6173c12a80d903aa15aa06cc63f02a2002c07a8c4280ff229c06c8ced280a229c2a380d919da15e402c850f19e601fc6218bff001618044f7927f19f202a420a802d0e461d2468889b90aea05640d18155126915d620a8051021e1bbc48589dd11d1036603f88a718862ffc2a3810f01b21c8c3a7874900b2002c6888471137214f4a5d40d9914e2ffc2a380d90aea016206cc0d9191e108c2e793c30dd1229e2a388a711e623dc403805891ef15d4018810f0e461d3c02c805108e24b32479c8a70062151c08788f712aa016402d805122da073491388f303f925563a7857901b232ba47bc07f0a8e229c0a88153015a095412e85cd0b7616f43b981f904560c9447b82e918c923de018810f0af2502c02c860705d232246ab8c76914f01fc1748bf280ff01fc282c153015a17342de8229182501fe2a3850500b201440a980ad0946043c2e7807f01ea301c02d88a70ad215ac479c4690e464b32453cced08e2043c0a980ad0b9e17342b585bb0e461d243b994cf1a2103d60a991c3015901fe02c80f50a8e043c2e881a1039a301c02d86e929ae20d43fa808517b201fa374c10f19da1814238907119fe41049d88d110dd2337a282c48d0a09201e309810f01ea11c48df810d0c26043c2e8805129ae20bc3f193cb09f51fce5ff8c1906ab00fc1aa472799fe459c6474577821e372c6f88613053d141635c85048a8f098c12a872702a2075407b825504c61c9c0a881d51bd60954131872702a2075408785cf0b9a120c6cb8547132a36c491387230aed151e0a880590a8e1762393cce3181e00c42e78ca30e4e159c2b584690342229c6cb88071b62001c4fb8d9b278a043c3f9882f05a1001e0878059000e26eca6b48a79946054c0568d1b0946002c62c4807a2ce3684234810f2b0d1c9e65191671b4200c408787230e4e1d144fb8d1b1b62366c6cb86bf08da52f2393c031021e054c05680590016014462c92cd094611c46cb46e98c1e31b2321c5cf12d1177e61b8c290a6230622bbd4a90d7a1afc2908da08a8f095413181d500a241042e7803d0c0a15dc61485330ad215ac23485468aef00f412a826303aa01442e780f508e215ac391920111f21fd44058085124a06b42998da08a3304dc09c84bf13c9128665784bf1971124e2f686fe86ab043c60c91a9186d043e08788a702a602b41aa8419844e4c1a1aacbeb114e25541aa84931a22323c29a84190e461d3c02c895f0942146492e8cec8a3301442e8854508d6222c3f188070c91128639184a1090633b2250c5351372054c05685cd0a8a223c48085df0dd11066453857709262ffc3218469191e2fac4aa8d110a6a26e41aa88a70b9e0acc66b841927861c9a20cc287005e015c09c84190b9a17443f887df11761f7428685190146128425a8cf88e4f0d542498c8f17fe00bc02b84690109190e1aa844111e61ee4a5744938926229c1a682c100b5124e1aa844111e62fac45385cf0f72333c01d84930af201644af8643295e15a439181a103a624d463846438906124a2bcc5cf0e9e12242b3449397d6333c01d8355088223cc45385cf18be48dc30985790e9e124c6388aeb0862224c3fb87268af3) (ReplayFast.packedGroup 6 0x3b7e01e8ed08e371c6c31e4ed787e602b276ac953002e1e32765d03105ca4242761c03126b93b067f882e520b13aae3038a189d4b4204172901c9d1b00fca094e8b85ca0ba478e4e879ce60b94743455b8afa02fc2ad4e898bc2496a741c7730d153a0633a82da9cff0b9c1748cd89ccf19d40574e459c8a0ba47384e279b221112639ce671c4d29666398efe800f001c52c80ac9ccf131c8aa4e6185ce420272fcd2f05ce24ea721c5bd156e170a434c3f5033a21a48d04e3b9c760b9c8004e3b9de20b947894e2d85b60b642f1919e9c43064c3904a679b22299c1f986b314ce0ef402c4e0fa086382e1748d2e94cf0b6c16c85eb2881297e3e8878c936f4ea44db8a5f14cd26de4db939e9be309bc5084deb817e440a6f2c53b1d81377e1db83330be61bea4d7c53d135d37661be8b389bab0e141c58ada9b9f19e42fe4dcb84a609840ea4dc5817e0b7a6e0cbed01591db630a877f0a310f461e887690ed936e605c84ea9b6f2c04622820922d2369e5808c4508da08220b7c1ad02dd32a63098ef882471ebc6d340898236048c020808901b632a2638cc710af936c65048dfc9b5718c43a887150561364633a8d909b4f19e438e4da18ede4ba263ec01918f9366e2a9856e9b2f0844282862b001e038a6c8c3bf05b52a3e251921694ff2bbc3718b64948f2a3c5238a7e8e4b1f5c3924d8d9ca24d0a6c4c00708c9361625086ff0bc21c826c0c277045935f63c0876304722b526bdc15508911b5636a8ad49aef369c19a4b1b8f022c6a6b7d3ad04a235ba6b8d3b30a4135bea0b85eb089135b638e80ae9abf1ebc1dd83729ab3409480683451ee534be69794c708e2524a6abc21515a9352e3e784449a5f3d247a8846f1c91348629c87aa9a3b1eac29e923a94f32bbc53c8a688e2f1c5c38d85fc93cb27945b24d1182ea15c267fc5a116c133e69c2808499e7005c5354ced8c061ca4208476d8eda17f2673c5690f9e4e6a671c5330a7a3d9266fc4a319b7051c90b4cd79dba3ba42988ee296371e1c05749b7936e2c6a667cedd097e3b8258dc385163532fe65f85390a76439a65fd0e30a7a43c265cc5371f6d32d63598462995f32bc7e88e6708da3f5a657ccaf08e211ac7304caf9cbe11bc7e4471d8e3a1c642fe4ca9934602b2651ce8d05ca39f219cc5f30671327633980ae991f1ce43a180ae99133114104847115a531f600f819e97d307f410c820d17d131de1de83da98e30ef40564c6d8aae067a632c44707522d4639e874d015d2c6658c837f16a12cae7a28b2b1e79071603681c498bf02ec0854c5984ea08aa624c039149124ee7448c4912763a2a624c46b08da3a32506c0d701a62832621c1bf039202b25efc32b17be43ca194c7290c060ca261bc63d135930a605b83c905b1308e20e85bc98331f3c3c64c1384b209441174c0f8f5e1e943a84c07843e084c0564bff8aae18e41b6819f0aca1c825fcc263239216ea5ebc03300aa020c77c87f10ba62f5a5f9c34726e92fae0248e0297d3067c0564bdfa20211c47584bd98a7a0d349a84b8784ea23025b8d0db069a3eba595c4711c8d2bae3118a4894eb12842fe4a598aaa1182524c6051b71286602a862527d928260e081cf015928161a59032940714140714a0193ce02b24fdc141005104a6094811d015927de4fb89fb1406058c50049fb82ba057c50449f7940a28640ad8a0e93eb18343008efe93df26b43c549e586fe2c7a2cbc1f30b2d276e12d825304590a263088288938b2d3c1c18b229377095419a498193020b941748f188b1f163c48849b9878e0b7a170c3c705c126064c08ef692ab401c1738efc8ab707b401441c58ab64bda0ddc04703760714282895501c2082c0b549b787020e3459549a583d627d24cfc3d5218a39624cac251254925a61fa81910159259e13b81a492bf4ab45f48f7492bb12bc3b5955109d5256e1db917a92ab00842828047139203824a5c0af000e2f92491c613271d23de082830691e70bd486248d988f2247245fc06b00ce02b2453c47126a121f602b846f035a00bc0424869878202b2403c60f24c11fce1a28d888f83007c0bd47b987221ece10580ac8f571eac3d98fe50a6e3f323d9c52b0a5a3f4a3d5cfe11fd11c9e05f80ac8e4b1c5473f46eb84f207a41e9822a8dd32dc45b78689170d1b5625b84b50ce6165a369c8370a111b2e57783d515cd099e37c86d30d961b3413346d3a9c61be2003c00717bd1ace00389fa8cc3001c33045f9800e17e20d7c007035d19ee00388688c87001ca8a462b800e29622efc00729e9176600390c28ba3001ca9245cf800e31f211dc007047517360039184888f001c223457d800e36122bcc0071bc915de003931e8aeb001ca4b4547800e292228cc00729f5143e00389da8a0b001ca2a44a3800e1b4a250c0072a1d122600394fe8893001c84b4445800e54621c8c00718910d56003919a8637001c3154267800e1aca131c0071a5d0976003844484ab001c36a41fd800e4cda0d2c007267d051e00381468347001c4e2416b800e472a0acc00712450556003922282a7001c4db410f800e464207bc007230d03d6003918281b3001c8bb40af800e1f02056c00704cd01fe136887d12cd016e1d0957080b3001c5ef846280a3431493e400b8da219ea003c007091e001c2e88724800f001c07a800700a2)) (q (ReplayFast.packedGroup 6 0x167c58751f3a91239648bd51ed8a6e14ac828517fa2fe49ea8f1c7af0f6e1eec38b4ed79dae0cd289fd02f1eea07fc77946738ce6475a898d02f068e3f0a88bc21714053d3610f82130c553b1e106923099c744fc9248fe30a623f4266bcec72262445c237912a937302fc4dc49fd8cea0f0c4fe8578966327a42cd4b1d844e48e256ccb1d15b20e241bd8b309227244c5db4b5b99c6335a58ecad9163a0dfc5ad4ce399c63d347a951df8bda50528ecc2db218a0b642f9801f28292e0e5c18389169d458e02a862522c5472e1768838a38b28bc8e1c0cf153d46fea908ba4a37b27945898aef07062b6a8d4ca1b15db28941c48a3c95b32c4c576838315b1469e8d3834b067e3e828d3cfc7067a42ba8d2c0bb1885016627180589eb703c496b4ae98d121bc253cc9ad0f1927964f2837b07122ce238ec71d251120c653c883095af02ec393483196262b5c1c18ae8835706ac4184ab5837e283628292928bcf3684862929c8a0f28347ad446188be11842f58ab4803b007428385e6a33f153c2ef4cb58ad232d42ae519d8036042c7f2519b92760b9482151358e2244d28cbc69704c5465626f80ac99e7485c6b146998efe19ea34bc31300421a5c34c8cf2a32342642e1445988b2116c2b445038a062d4a3b8c3c30ee14626aae85baa2e332748e741078336041a6dcd3090ad132fe0598db8820f041ca4149f993f2143265cccbf1f6232e47dd4e6799a6399c37d50e5a8ca2d3a00ed0e5003a3a8a86fc6b905893bf612f8efc9e6f45c479b90df14d13cde1c5838716c93cc679884cd09923cda8c3c0d301ae28428c2c76507b5460e11386c484734b7c72c82389e873d0c79e84cf21f145de984856aa2e32c4c577838d14ad437e1c48a849fdb437c2648feca2db1ebc31e516984d6281a8b3c0d31a4d31ae8628c6a80e309640385163a426193286fd0e30986437a070c50501c13cc687184cf1e614496756834d1cb52a762518520945b006c8924a0f945a035c0698a0e945b2a740678a2c8ee319d43b85161a93a3ce28afc12d20913026a8b8c08a2ab3f9419a4d858efe361405747d984fa1f64207507d838a13aa171c2e320f9451e3c485c295bb088c4a98adca28310246c880ae9b1318bc6c4513d85ca24ea802d00505ce3bea16bc2d7060d44e63538793021253ca2c7c58f01593026984845f181218dc1ba512f8d4e44ba89ac71308c944be0848306a25302bc3598720a24b00640fb88be98f331e4780408180660202890c12d17d5447e3388675021d04fea138d67027e04f409492928de710242038d91271650fc8af80af06da31c2376c6f30baa1bb288dd5710df9446641080f32419440e05b90f785f2513280ec149079d2dc65b8901ca1eb3f9419b427f84fe0394879c7d70c9543ae79782e9203909fe13f87d7081d43a6a3c83ff28de2f4286ec341214d402ead2900b06820d3483f50d59ea2430e174903ca16714bc87b50a3a97252c261bc6c5186d427e84f903a92df25bc55143bf877e0f7284fd129068642ca521c16302be290a820d04120612ffe12b8bfea133088410a80aca12f254c1119548a127087410880ac82471edc09150919a7615aa844c3372876151a840c03d24bd41364d084810ab93f960a28fe49a3b12045724b2581b205ea3d5cd1d0f5614ec59250238f761eb43a850139c3a0d1c667500ba026402a80acfb920460d048514ccf999e131c2668fca9ef73dec8268345202912ce64e84b29d332c8c5724c5398a617cc74c458f8b1e04ba83dd4710da23b5e0a481451dae0cca82ccc9d09712c2e3e7875095ef4954585905894df29bc57b815b152d16fe00b85be9e4b1f4c7924c9d8cde327283cc15b036941de337867316a141ce1c69436a0e31bdc0a9506d8cea19c46474037807e00da585d255161614e48a04d6d87ea35b282ed1a127462b9276fc0391dbd00de01b803b1db9416e21a955d27754166895853b224d410685683411f8930e63028c390861171609b85c497ff093c115406b80d62ffa494c5cb125117e624785f89123254c448450f84ea143a6b7c3011add1e8e3e587a29f931b647e4495d8d3e2572814c1952515401e01f934e8a3f1d9c28f40978b02178c25c801f0bca149a047c097011e0274010802882ab0a540aa45c5850e1712800c26921a91e7629a879c91a70f4c4694ffd8b7253e27fdc5ab155d373e2d88aa29a430c4c0108dce934f0dcca1989a6964b14bc690912496471b6c9b2917a963329fc5b349d9a866276253ccb1906f62c92530cba315fa0e245a9438194f20e0452b837b14c10e061c0838715b5140e2818a7694e32c8c5388381169d3fb625f90ea9fcb05240564fe192a60242767caef15b62c4c7678a8c8b6316b42d88bc09fb71e4455b85bc9b9f27046e74e4d899a12fc7264d1da476347492587aa825f051c2ec411f825e047c05647178e2e02ba7ebc7d10f1d3f261dd83329f3f030425a4f8981b60374014496787ca259c1ee4f5f8b0616ea7a4c4a125dd297e3b28a5e9e4b1d8c0574f218f621e3a78fc7cb07f925164a283e49e3b03ec2928da082ab0c840aa4f198d6636226abd1dd1aad3c4e2c385ba93ff09c44ff4f1183e6165277ec257018a269a730ce611e5d0a5e14b829890a303e44284e159c2a2392635c33518d53bb65cf8b930b462a7a770c4a10df1) (q (ReplayFast.packedGroup 6 0xc3c6ed8e8b0cae158c1898d1b0c7e3d2c23292b725413a2e6ed88c306160c3c0f68f4b058a36ac3e783e51e29376e461830b061e07b42b38ddb056e4c241898c2d1a36159c7a58f1525be0f6c1f983e50626483c2a994cb09b62c6c95a4ddb83da230c185830f024206fc13d8f15152f159c1ed83f3047602b402583b9058a46849c892de939b170c07d48c383da09eca4f830b061e04841898f151b9648c40ea9193128a0f941478ed70f9e179412a915526f2137402689cc8b5702fc1e088c321e9156ea358a9283e7478c2ae41ed85660c2c0e681c304f653a41d3839b02424bc40f6855b0b7a376c3b182cd12a6073402681c304f60c4c2d584790ac203f40f9898ba3b23c522d5c9530ace13d408381f3015a0a642cbc2e919c9156e0f681cd038609eca74830b02424bc402682b3074e0e841cd8313131611e42b080fd12a607342ad85251dae41ec3d586d90f222c1c2cb85a11f85156e4a981cd0b561bf486e8f150386156c22345ab8f22257c2d59213160d262e767907b0ace3a2c0e68f15218a2b545b68bdf0a9a2a5a0f6c12107420f6c1f9844703ea16f40f642e39d2a322496a41ed87420f6c09083f3088e07d40f6839b28a207c413d81c30616488c0e694e925e2013415983a712de4b9c23c80fd0052262c0b382e2a5cf0c4c2b384f5020e00a42f485fb0dfe4b9a978c3a707420e6c24192f1086e45cc2f1801105ba3c528aacfe522a94bc60e1827b07b6488c1f9844728a207d42de8483039a5564973c5670a86450c189810d25ce4ba4745820915a6402c4ba8b010a9a0b94802852d18f14ba652c82e316262be43238b109d173a2c57c52e7977e2c1c5de8ad30c8e2de2972c2292126259c3d687b50f154b8e79a8afca5bf38ec95b8830a1bb1eb497f509fa1ba409a040c08100664f7274dce9b010e427a96acc45010e08228aad155287626ea95cd0eb1e2a29848628ad4a5434a845c052b79cda3c5c2368980a56b2b545308e3aa55b0074821834919ad4aae2c48f9ea5272a7c5d08b5325262b0a911c3db07e631c282dce51060e44bca344a979e2a416c56a8b6d24462a5c54f52a994b239b423789809ef739441624339876e0ce4a0644c5a0160b8ca4782e5132e13147bd50578c02182482b4f2981f6481416f876b0b250b8e79482e312a94a9e55c8aef16224a4c5464ecf8f2247a2745cb131d9e2c4252cce8b14b13b3e3238ecea54b1ed43c6501da2aa505c80e52a195362b045a792938d2246ba845c393211609bc5124a1d8e1228728b4c26922d147ae16d8f14a2db0d14006508b872629a27eec2e521153f063c6916d14f13e8626484bf1fb93af675e84c71c912f2e072821f14052a5e8f5913f1f7a3f047df88591f411dee3bd8bca93772a5c4dd45a5978216945dc511781ca011c88b528b8d4e13ea93fc0b3021501c60268c05045a01c4655527586c24722766c52f21c13a6e73d8ecd06863a6a69bc5c90b962eb262fc155056116a62b286fc8b4f3a2469b8b308b43169c2d0457b815e18f44f444c18af613042d445ab960e2c542d58afc86030c0462f51eba3d644fc0ff83411e4547ae817834121553bf677e83aa979f05e47a59297288d167e2cf85ab179d27b699a8b708e3747ac4f64239a30208e2351c6a30e353c961f88f2485af040416b4d6f84b235ba182c671060927ee14789fa85370d1414d4d578422355a3b6c7850ed91ee602387b884cf18541334c618172318276ac7cf1da93e067c08b588b4316845515273a1ee27f2938d4ad1d6d49867728f690a6a3d8292fc9e70461496e1548306a4b3123ca505255856644bc18a5253a1ee02ba80ec335203a0cca797cfaf21ae07fc79750e7a2a2439a925cefd06e527f64fe80aea41314843d54149866a0ccc0a49208a4930a9418a5245856646ca182c305282d0bfe17f8314a487011c8dd817a9ddb1a4c573ceed160d1a4e5838ae7161e2c343498adaa4830e6c8c9523b9a16024c0c885d0a44f14c4a594b7196e228169138a051ee9478e3d391e2a44f0d1c1a48fc6a41b096420e4ea79d5a3a8c2988ea6a34f507c162514fa34e519a888cfe50661169ea2c85a69f873f0c817834d222144ae71f8e3d069a3952884cbed045943f681584eaa07f0864106816aa07b004c9784e95a256182c81f86032079163e2a8854f0b1d2dae1b083bb015d2a667de834d21f92a5e1f9833093db008466389ec880b10143ed45ad88d63a522d3cba50b4e2f3a165c2cb066501a605d80690215168e2d68a9516d2168c5b545ad8b5a2ddc2d38a968b5b167c2d68a98a20f00cc01e8e56992b48b464a50f98dfe1eaa854d10921f125be906896e932326442b54dc99b9213ea815c25904a208aa1bbc25707720dda260d02b229e489c2609107068642a2590c103164148de7f285788e37116c38d5195901a4652917c1cd18b1441e8838f46a45b086c10780ac8f8300443e049f3920227ca913d027214e0d0c87e51f58db24b7a1e2c0ad078a43d28f6c54d15391b5e3b186d68e671ccc4bb512b8c161844303912aa0ab41548f691f4a44b128c90f52239d6e43e4238910ea3eb544c81f5055a0aa544481d4eeda3ea2bf24b7c96f1dd9484e9548fc29f033e045a9520d9dda167c2d68aa88b2b07ac2ca4cff99fe2d9a2d0caaf0b422aa26e7cdcf172547fe3b28642a3eb) (ReplayFast.packedGroup 6 0x31604c808101120c8414a81cd0589021e044808101320c8414a8313039a0b1492c869f011202043d687b5002a089c132826107e21e2c4b34081802a022412d808118b2031c74582988103026404480150236022413080152442096c6c08325010209941fa83f103f209ec0d083a712ce16e4043937922e649742ff85e500263b5c2938d7f197638a467d8137068a0592043c089002a098491082c10f7e1eb41fa84770532021c00f89bb1d3613345b64087809a02241908295002a159c18984f5020e098491082c107e61efc3d683f507ee068408682d9029e059c04389bb005217dc062416787222de20a7c39115f1021e23b826104b61eec0a78d1f295e338c73184db08e2021a0a7c5670a86450c0a78ad3041215344ba89808103022400a80810237031c06e811b0112098413283f125ca005208dd16b0531020600a8561011209943d6826124420fcc3df825b07ea0fc40d0810d1b021234241832508ee259c14c85b91dda020400f89bb099a0b8a040c08908ee182c277846906420fcc1fb81a1021a0b6425a8087010239b2043c29908ee031468f8937010e14c421440c594ea0b8a044c01504f6031406e85d10e96005406280db01ba046c4a98089139d046e06280150422059c08d8a0882cf0054062822904221d2c0b383271a46036c06e827b062604344ca9221139e23040c7828f0bf617c45268cdb0e8a1eac8f389828e970b040b3469f8e8a539a062c0c50d3e005413d830b0c73456c9038638818b03140908015037e48b234fc27b002a0484062817304750c9e2468166818b059c04c827b29d2005416092311b0234c46268313091a064c2b387450e961cec0268d89132a0c3c18587b9134a277c1ee85bb064e47244e7869f09ba0314a068da715cf2bfc58849df87ae2c6ca1f92b6934b2e043428b6c8f73059c24687e482cf02640b345d182e21ee20b3c12d002a059c0b981bf04f60c2c090823b1c991666995918882cf059c00a89a5061e174413d830b002a48c46c09193132a059c2b1859912e61e242dd907b0bce0f722ccc5d102ce303c13d830b03aa063c0c69193132a0c4c16288c31b5616642f687cf18d526961d38c4c8ba30e9c0b3c16704f61744a4f45e98f521ec43c645d18386005413d830b0ba231640f486388ba309ec920830b0386059c00a81210ba202b484c8c71222217a400a81eb086e55642f19159134a131457349a586264ba22f4c27b024200540e19099015a0acc026801502ce0c4c27a8567020e279c4d285e90bf643e44ef41678aca059a56ec3b722211ee656e87b9236e3f820b3c27b002a04b4090830b02ce05cc11d81bf1c9b174431cc57d1e29059e0b3830b061e04b413d8015062648c49208c4d1b024964461896d0c722c6c3ed85bb23920f720b3c4ef0736005413d856108f2120c0e681c3025a048418582b30ba2111c07e804d0afa44440f591dd1122279c776909902ce131253ac429199e14f48b647438c321d0c8368a748c6f1acc232445f88be51a431b80be9b6f254c30d8a78930736dc4c1408180aa0202488ce4d1d79204e3c384048f3b0d2c3ce449386a6204a170c4dd018303042498910817f02fc488867505c13a6e6448b07084a2bf274cc0a90955147628e841c802b026400a4d3b9a764682745c4832561005609680149c6307d49024dcb8f061df44884d8da0760b9484a4d418a7242ca54bc2c92015130687f910f24e240ba21dd08705ca40821e3d05305ca42720f6c6190875021e7368f1723ce021a00ac121002a130424681ed10d209ec18583c707e60b640089178926f0ba467d43c7837e310c2be80bf078e43dc2e64869862630b418582db05ba0fcc05f8c4283db13042468015051a07b413d831303aa48c46e5949f032636243a28d2309ea01344e780c3061e1e4c691863f2526387479a842906924a9a393d0e30bde3eda260c0150616431409081ed04f60c4c16293ad0982158c2b28e5109ea13aca43872721ed13060f68121002a0c3c18582c509820b149d6827b1d160b1413d83b9118513068628313098216662b1856514d63632260d3ad218a09ec1898869090613bc2b08e310b32170c3ed8ad5126e06fc62192250afa31c41e080fb09822bf249bca971b224ae22ccc561275a43142cc85bd0ec635040ea9231118606348ef4599a75a431456a879118e236445c98257032206fc22485990f5617b449b4e8b837e310c2be8c7107820f1c97983ca9a8306fc62181f50af921a69d6949f0ace06fc621857d18e20f0443483c707963d2c9e04a97a3260754918938b1a8250f2461c2950642464c91884488b231e2c8c287908927164425c43919cda3c5c2388a5881374c249318566802b04840f6830f01360054241848d0722496414a832118861594277846903420434a5f8f1523f60f6c0fa8f9f15aa39b40438f168723005404d827b03da12341858dcb2462464c2b2839107731784249439188920b1200ac1ed02420c3c185809b1e2a09ec18984f507ca0f6c1f983b9037e0e4400a88c30eda2a5a461c9d10d310ee68c9923120f625120f8c7632765026e461830b061e04840f68f1507b60fcc24684ef090611a40d0810d24b252fc04d8c43077207c40fa84b50b7a25bc56a8e9b15f9026e1ed809b246235044a24ddb9726035c5514d1b9d324682461c8c30616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0968ec28647406c761901b1d7a42dc01f8355106a202c49f800f0022004c02080471d3e3eb419190c726d214e48679049215d0c8e80d8ebd216e00fc3068355106a202c191842f086213243ac8c53219d0c8e238846d21a20c8c860493fa036380c714449988e64ac21aad01b1d860d54868901b025a49ac85b8613215e0b9483f80b70afe3eb428482c121490d5680d8ebd216e0b447268f2d127e0d5474f90af025a412424c84c9219d0d5609682bf0082406c6c590a5229226248f28fad198215fc0598354927f04b480d846908d611c48608e9f00ca52146de81d31312429224cd01b007e181c217888b0fc6224c3fb888922ca126482f862500aa11446b990a506a2100c49f4ebda0363af4761c2e91e593af680d812d17d638a6172907e9b83010c0e594768933126415b90d08933370417a907f203612646e0830b0566429415a8e9f1c523eb46e490ae9c53406c0d68347271238a255ac1c915693a6e23c90c89b8337047968e4d85d2406a6e0cdc1215d38de38a8b0a9c53406c01d860729ae059441a80050fea02142348471256242da707c01502e2331a6e0cdc11b93088c64b4dc18566429415a8e9f056e434480d8fad131220d43fa887d1b82430255ac0151569370631d806f132611e42324dbd9f5a369e09893cc8cd319a4333909a80b3087402c90928bb3416400f85d8846b02bc33d92f30469366e86588ca9b13372427f4d858a6642026bfc13109fd356e3c8922d22a64a9253cc9530f9e195c32d8a789a3f422c08a4cbb82e2356a635c39307fd30de37a89f097871e9cac04b9b8042004c00d91bb19552e5657391bb066d2bfe3b2929495cf44241194add8aa63c62565c4832ab12a662f585e325e627ba54bcfa11f9e130c7e54a4d8b92171c5cd49fd854e0c524f6c31513d70bec16249df8f16260c4c549cf938e0c5207ec0fd0159237e46f8432934b0acc278499185be0b642f5867107ee054a4c5cc0f0f15260e3b0875f13e125d692c856c92cf0c541d195709213097c83e47e585821f92434d1c701f64c5a42ac01509fd0a2e14a8321051641c2409c6a706291f9615b90de8f7f1b9468047b984e21c1c1c68d008ee3361437e4733871a1cca3b4c26f00fa1f2c1c6931d022d1d2e4418803116e463408a46e9a636494a358c0371dbd18e648486b08c672d4c1388a768c2f2c441c38a828bf72d4c53b85f7870e2bf22f8c7a91e4111eead08fba864718bc23d83228ba314ac49145cf8a7213244d54599815e0d84321456f82e605c4146802913ce4692133c745091a099a27ac3451b7901b62aa806c898315c4a1a856a859b15542b74071858213041ce8071002a166413b84f512a6174416685e90f221f3c10792cb0566048430d922d0b9e15547e042cd80e213041ce812d061613d42f880150f8216ec16682d91e2917c62cc812d04ee0c2c31c84f58b3209dc096830b09820e7403880150626089c10685d10bf61f3ca8292390d8a1d843af87630566048430d85f709ea17c456a89eb09b613c22fdc07109820e742cc812d0ba21d3439e830f07ba0834113827706160054189861b056604842fb84f50be22b5483b84dd09b62d448e484f10ed227aa2f8cb6d0be236441c845f78abe4b2c5f445f196da252c70745d1a4da01c2041c0832422364a2ccc071002a05e2260c12d00e200540bc827706161f042e8830f02420ea478a820905b2166426045d180e200540bc8277041a0c3c09083a9298a02b2273c2dd05b219d471b44c58cea0b72260d15b240e15f225ac6e3177d01c6160807086ef1f3c2f491ff18310b8e54c902684f717842f28d7684cb18cc273406d80da067a0e2cbc3172901c618782b302420c2c096813300e20714132839d08f23c543a6873d062613d427089fd16a202fc4af8e81243a2b9a132c4791e2a00541d482650add0716038847900e204cc096830b02420c3c130839d062609ec3e787e509c2136c0e2873d16a22c6c7e48765098a041c5888acb152e2d2213dc31312ce01b45f2827b1b222d4213dd2a30bc24de41c886e8838b364463881c5015d01c6099812d0616048403882e3073a0ddc27783130e9a455413d432797fe0c9c2be43779e2a4314189810d09ea566c2f4943f059a0c9c2d085c31f861302193cbff03490b8e0388133025a0484187801507523c5413d820986be082213dc31312be046a132d1b3033a08262d580ac80e304b4099830b02420acc1878015062608241ce807110aa0d7c0568bed285215ba038c4ef04f60a3c1af836104ca02b4409837707b6120c038427b802a2642132c35f1fca42241978dc0841304b48a1813302420c3c00a8313021a0ea4391826515ba082408d4265a552260452c82651cd90826580820915a62c24132c62300ae020c300938284c300542b8416797164b3c561405180a236820a7c4830ae1046e58881078d0a2bf207ec55119b503165a88d9a813309543b880ae8113105402b93b8810f1e2c91c8c36810340dc3274015818a0054189848d0d3d0056043895301320054040817101120c8414a826107e60fd40d0810d018a041c0638cd31f12013c07e861723ce307c08d89ed1d863a1a08dc2c10189041e062808907e6021c083856304f6005412d82310f6a1eb41fb878d131616ea083c089010e0b04190829524b2099404088691e29) (ReplayFast.packedGroup 6 0x150c144882d10661f7c48084550bae24ca6c7c8f314b11d0e6c784bf098e36f47148e0f1ea21a2452c8f4524da3b9c9a08e5300621d0c79c83470c4e20d43fa8ebd22e610dc00885e315a60b7275ec46908e6176c7aa4743851a31fc75e8f6b22d61e248fd80111b4a43dc3a14ebda4da3b9c63f834d090649748b98437162a3d8c00880130bca1e1c90b854f0dd13a7e9368ee69c1f363c25f8e8b1c1e38a2734c689296539361a882b09c53363c26384bf0986449c7458f669b7b363c26190531b7a363c25f84c71ea2383e8af90fa9bb316e4a444dbd9b1e131c7458efe9b1f412c6c782e91eb936ce3c185c29b571ad427f4d8f825a0394745911d099244dc11491049aff123c5934ae98b861e0c3be850b015d1afe1a686090d7e14d442e88bb12162ba2292c25b0a4931c612c8c70956b096c55a4d4d8aca215266dc605290132ee12d9116878b1ed41e241bb84b606ea2fcc25b0bf124ae262892a9213063465d47e585861f92358c7b712111a861ea8db28963108c3584103820612c2180c06706010b5e35082d681bf011c06f87b3842e096c3d94cb58a1632d2666d433249533068cf8a8e8db30fc48a043c58db20f12506c25b141914368bf850c99572b5c16e4c4592a609d492f4b6fa4c22dbc070852f1ec92dbe296853b1dc52afea608abf1f0614bc8284abf8a5a14ec7be4a23957e35945b748ed84ea32aa357d1bf1b9d11461728f9a828f0104092953882574dec2c085f3217a149c095814681c311447e980e1099a13247748fe9025a41247e3448588f2136c46b40e181c23e0a23dc0550066182c5f384710c4a2224a098ef9092e37dc8b286af04de50e46b940e188f639a42288fd30c160384234848d08f2344c7f58fd91116188c66d80570fc61b0c4678fbb0716125a070c0e105d204b477440e181c213fa23dc48f01c235fa228c451090a3112228c451268239a2228c8ed1fd6114403982c5090611ea228c2b308a23e0a23dd18f0bc63e0c44382e51f3903867c1847b198203843f28feb1cd23e0c22882b31f763f4c238830d14463e74862936d1fbe12fc3618b7106760edc1914cc1998223b64768ee89983288c7ce831317d5288e1728f8281c33e0c23d80e109170c4c4b040e1891603847ec8a23188b3e0c958847a81c323b4774847d01c231149588fd2988b0c4c66688ed1dd201046228469290a073c0e08313140531167c182c31fd61aac62240e1a5f63f4c1898ccd0846288c7ec8065099a3ba4020948509923fa446b81cf0382138c60380e094473e0c7e9803f05863fac30383130d5611ac3119481149223d447c88fb22ca202c41b900711ca122c15a8311057e3e447dd8b7124f60cec1a8837b0646288c8e380d319821eaa38dc0b90042010438d8b271346301a66dc2b308a1311674682b51f21122e622848b1fa533068248ee8988b02742348f8305d23ba40208cc1057e0ad47c88c4509023f62660c4cd097e3ba4a9c8fde988b3eec01f8613085e22248b286c324f60ba41728b7106760d447748f9d1bbe0c8a4a2c0412a711146228847b85d23ba2228cc451f2204b4303803100aa18941728f9d17d63f4c2388be708a22224449888b1f7611ec4a24c4585d23ba409682e51f3a3f1c5f590491fa613247f44c398d3609722e0c81f0b8213ac3d7955297231aec27f4b418a9a3d82593d4851b5a017c0308c0695e70964128822c95c707347d24adf9ca244bca78905a94c71f546d549a99352439c87849a9935243b429890e29353454429690e092b337546ec4945a2ca1fdc4d4475b844a1e422f3c8b30bcd1cee96c85f102a51c761128c9684b74fd4190829504b60b0416190de84b70c4c12d871d1b7a0c8414a80c7058a1cec9e8849b0bca1d6a39dc1cb0e751c766698313039a330467282e51a99096e0968d1507ea457438e825b128a0e9c7078d2921ba1bf24a2d3f50626490a39dc3f507e2096c52d8d8e8e3b0c8414a895906420a540238ae3058a072c092903d02f5096e669825b07e2088c4a246558e8a15c2318d1751ae517f65318b608bcf2c4c56f838315e510ce2fe82ad0e3905b601e816d23f210ca292d4b5044a2ad227bc01509f10f4637d8dc504550e965c88b41164e4d4c5c742cb802a0c52011c0150aca0084011817103d20fcc6218173164213da011c3a704ea0fcc0f485650ac6005427f88d718721f541d2869b0e46179c50481090206137c8d18c59045a2fe4388870f0e761c541eb8bf90f5e19fc292901103d2005401082cb00460f42165c5e30bca0b7496d85bb059636822f3c565002a13fc86f8565002a13fc13a85e70faa19543888631232e369261cce5109c6282422390de96030c54569c2f50589179e18688c280470edc113822904ea1aac1f980150b760c342f390c5151e336c00980eb22e638a4580802315a631143118b6d0d6229d461c4e29a5c639347148af29c9b2bbc50d92d715f938a659d837b16290e961d289709b7b1eec0bb8ae098e3095c12d8c709b170ba4784480990122dc26a5c789161531f663e8ad69307260c6a5413f956a04fa4c9c9611e9a0392403c53d100d24fe4c98e5082df0d1c0b748b5869626ba308c61100624f623accd9327ce20ac52888b52789148e23c951686ab0c5420182c481ef18bc0a18ab10a9a148c2f287672aaa138407b4323a036)) (q (ReplayFast.packedGroup 6 0x17842798e350046498c7c6839f0e2a005401092490faa159422291c90ac60f0c2df8e5117be3a9478a8af90bea04fc89846c789e638d493180150d6a4922279c1911f1a0e7c00a86c70da215943a084f30dbe357c6d584448dbf09f40c892631f1a342ca7044f39f1a1b4400a84f30e8a498c1cf8715002a008c1f29197249113ce1ee83db066e342c3c484f28d8f165c1cf8e370e4a1a761f2863180460f722cbc2b724c513ce13a8b9a89ab09d4a7044a984a2538224dd263002a4922249c71524c60e7c00a8177249111de1388e06820309cc34780f30e96232a07ac01905be0b6c6e28011003e040407a4461861e0e5459483a114ee0e8c5d18ba108ee118457e447784de28ba230c7c90e120614a158b92882f0c5c64840718032027403843f7803209d450043f583f20fd45398a4314a90fd60ad815d15f50fce009832d134d0fc626d846087cf00642a6897286b3073450b435784b2137c59843539eea0d4c1748eda86a70a147458fbc86730124a9c4285850a39741a98f7505d23b6c0208e0306ad0c76314805d007e0a1c30584131a263a3419c86c3111219f417287df22ca23a44738453194a49ec967837f063a062c431835886af0b947cb42859eea0d5c7e283e708e21b0c1728f9705d23b6c05b90f7050a3e1c17a8887098a00642f985e305662dc433d86fe850b2f9c44587e3111211c4142860b08263a34312847b09e619f436f43e785ca3e5c1ab8fc508e2182c25f86851f7e23cc86291cb1f0d0f3600c8f4886af0d4c35c848d09fd0d4e0968edb05d23dd2190d35b19b50a8e00c8070853f141c00a8a4101ae29b214ccf4705d240ca14bc0191955075604681d484b7189431840a780320f1c05b86e9221d011634e928a805733a44c340198056096c8b9801880570a6400c804b008a0124015825b06420a1c1f983f711ae134c14f8c3f17f6322c68393df00aa0a5c67a93bb12fe336467780a7082a135214fc019009200441f983f705d20b9416c8c4a8533006412d8d22852f105c05486c684b7120c00c425383960ca2040c08d012a00a200cc0190102094c14c825b18fd094e0408019092502060408253057e2fec174825301020a6412d82bf17dd094e12983e704a60ba4670425384a60a7c00a8357013e11dc14b8ae084a70a6412d8252852f00540d082e900721aac19083f307ee1334a09846b052e33bc64593df116a34346fc8cdd06a60cf41e6936f0bd61dd2129c253183e0a8c1a48c84879b150c2a68cfb198a1b2442b83cc85470c8431284770936094c60f8299007e239412d882d190a313c8b2835305450a7e00c8321052a0a7c16243398c0a4cba194d2cb27990a7e00c83f507e2296c8118253018e0ce414f92cb1b4d0a7e1f983f50f760fc41ed8a5b07ba352c4ed408188ee00cc00c832107ea0fc49e980810936094c60f829904b631fc6428c4f08e20d0c194829f18664e3462a408180320c8423b8073052a0fd41f884930952043400a80810e460ea416244a988ee00649e98339092612a40398321052a0fdc1aa44a9864211c401986ab1dbe034c50c449385d2341a1f3c29904b631521abc0191961020602a80330c0a189423880808673165c711429788d633bc03293cc84a71bc414b401984a60064672425380321ddc1748c5a82231b3c55840198eee11dc1618d1505821f940868111187e2fec670832100aa0fcc1fa83f7099a39fca2b82d905b611a42368019003e30b467783390e461d145278cdd1a1a124c49b41119a2a043416082c30eee0ba49f4847706421eb41f3825307ee0a5c6428c5509362fbc62783490c2252ac1728353022220b42348c4b277a0d5c6338895097e199c00484a914cd1dde06386f184b60a62360d56108f2235c27084e30de240442b385691ca21b043a087491a9a437c5fc936f039628242f583f705321dd616d8e7e8de311e446b84e309c212142a685550aa6116c3608c230de215c47d287410eea02b484c8c0727c619ec27f877d17f216ec3b58f1505be24844c690de8eeb15c461183f707ea094c1f987b50cfe1e2476a8c010cf2334ca4587c104551bc6242854d08f2235c27085530d82308c22e84e32ac2005427f8b870f6a4e4c33f87890eea437c57186f1245d1dd600a953d18b21bc606382988d83372c3f746658f6e235c27094ae89eb159c2b488d71a9a1a6c33d435b8efa1e0c0aa429b8a9a4f92134c7291b2507ee2f984b882db136c8eb40a58a7a00f420986c1026e13343788927135e05b43bb87751112223c13481fb10a624043f984f526e2061495f870910e221d44378861049624b41ad80a50cca0a6a377c43111161f8c44789010dde175c9004edf88e2504a76bd10f03fe3d12700c1e50b1a38048ac408388de015c04145d98b0230542ec46f18c121bc492889269d9f074c6bf4327a0560c9a761cfdd204d3af69d3884a9d3f3cd448881ad199d1b66a1f86d8932f402c17282e7132d39a6862857d1d0250fc35880ae8507034cac5828285470d5c00282a29c530e747e48b509b7b08a48a34c53935a1e3a485c6d12b0922a66de8efe812f025c8b780110026314a11cc60d1176242c734417b828222a40bd8d0b044e08e4590923a9b7b3a7c3a1897f1eaa4d0472980570906556492e9173086e3dac7b180110026178c2f28097069a12dc90b8f6709a6) (q (ReplayFast.packedGroup 6 0x111c86f8d4c9a1f263c46b84e30ee6170c3f78535018e19fc67a85551406232c7318ce31b6a31cc2388b6c99eb15a42b38447181d33661748cd88a6b263c6778cf50a6934361748d0299eb14049bc8d3122e64d042f28013242e15341748cd91a1233c45fe84c708de2db229ac98f06da49b467a85351a0f0ba467e4cfb94a237ea67ad25d197933be1b685370a7633749368ce985d23232672c54d09b634da670c4cf2a61263e4c7848319bb0ba46754cd999ee340c04b8cfc931f263c66e457f990e15fa4c7c47919b211a41b6860f131e00e4266857f1112223c3ef88e1089a37d466f95371bfd337e2e38581173d337623c803908d212342478e05186215fc8d5844e99b311a41b6803923de15fc44487df19b211e46fd4cd988d211342278e250922309a07ec58501f902c66a880b11bad128e2518a4f2452153c2c180ae99a737a42378c16998f04c45f84cc18b9247bca9f8b7c8ddf183c37743f188f215341f84cb588d606cc643d1ab089930d629b853d19852c16235844c86db0db4687495b807215fe3058b0486db330461a8c871bde0db441687df089e382444a842d090a386a227c5cb0b92015c236844e885b12fc252436d885a38e4096860d06da011c6d780e0885b321c6f78c3508e2535c1728d6b1b9a04b405b90490afe38cc07084c9068210b4191895b1c55321e1748c87009204b41b64c35986a32d4660c2e9190d32d6020812706db0b947018d6a86cb0db41b290de836301f416592af036132c675e891a8db30b6c36c857d0bd617cc0c88e20995706944964c9d899a407a64ac0150701323e7368a591302567c41583150fbe1aac47a93e6990b07ac13a81930bea276c27185c098ff120c21b85e322e600446428c7f1262556497d85e50026323c1eb82df066e1e1c3c082151a4609d400a8dab0fe62a744cb92a915f1323e13a822b24ae371478a4c8ba2923bb221fc331087e0cca63fcb9b090624c421b955918fd2e6e13a801502e22e6a642c4830b7609d400a8931086e55645cd8c7f8bca149c5fd4c7d9826316a633cc5b2461179e2f38ad898cb09cca754c5b802a008404a808d07ed315600a802109c601941fb4c53874e1bf2627c30d0561312e1d190f2988729f4aaf8aa295f70c2c56443038606455a1d2c3a515f512ce0578763096518f696c863d18a530fe17e83149873015c7c54c3386760d24191493d927a0b9c1748f6e8d4b1a9418a4c1fa09e07fc7be49579ab2255c07083410645255e1a18956980f38fc72b81ff1cf51a96352925a97f72afc1748b6e97df2b5c98d44f582b60d4a00cc01909e9176600c85d897d300646bf4bcb80323b3a5c3c0191c512ba600c8ae896d70064734412b803204aa5a8c01927c52cc600c8c38964b00645924b27803231f258dc0191b611c6e00c871a8e77006439d4ae180322c9a07bc01901ed2b7e00c903e827f006409f4059803201624c9c01913252b5e00c8ad695bb00646cb477180321dc211ac01904692a7600c8adc823f006408f46f380321bca374c0190dd10c9e00c832684cf0064133437780320dda2ccc0190b3118de00c863684130064104456f803215ba2d5c0190b55031600c80c48133006404c4a8f80324442539c01916d529b600c901c94cf00645e5457b803215ea52ac01924e5163e00c858e949f00649124a2d8032325250cc01923d9282600c9190940700649164a01803248da4f8c0191981276e00c91948d33006434c49c380322a724d7c01922e1263600c8c06930f006465a49738032280a4a5c019225124de00c8a8e925b006487a4927803228b2490c019223d23a600c905891cb00647f248cb80324262460c01920d922fe00c9088916b0064849486380323272259c019096504be00c812e8e2f006438b485780323b82003c019000d1fce00c8b1a8edb00643b647bb80322fa23dac01918851eb600c8a088eef00646324775803235ea3a5c019191d1cfe00c8b508e0700645c346f1803222fa36fc019129504a600c81288d6700643594661803219820d7c019035d19ee00c867a8c870064321462b803218aa2efc0190bbd08ee00c823a8b9b00642e644478032111a2bec0190af915e600c85788aef00642bb4575803215d22a3c0190a8d146600c85188a0b006428244a38032128a250c0190941122600c84888893006422446c78032270a335c0190cd517d600c88c08637006418d425d8032097212ac01904a907f600c81fc834700640d1416b803205aa0acc01902b1054e00c8152821f006408740d980320362057c019015d02b600c80ac8b7f006466f40fd803203f2146c28d15a6384c976428d80320a3437e911f0e7e27c425082f925d9165e1a480e089e70064844801f2339126e8d58be68927097ca274433881e1d243c842cb84de4aca145c28b074e2c2a145c3a700321bdc3e78015004215942b1828b092602bc0a986990eca1d842788e35062a2b7c16f8dc50e0636c4162428b8aca0054010843300320a2c34c8e3505520b2a249c565002a0084219c9d109f90cbe2798e3509360064197839f0e2a165c58586f71f1a1b4400a802102b210ca197c4931f1a0cbc9fb80130036007c9fc84f30322498c00a80211c260b7c25483f7198e3c52197c32f092713cc71a8492865f3e3419787010b7e0ad493145bf80321b1c30a86190bc6) (ReplayFast.packedGroup 6 0x318c367854d23c24af218dc3f117e211e412e8c7b00020c6c25ed55918c50c6e238831a87e3097463d80010b922854631853907e226cc44488bb2a5231d42a68b8e87e3000450a8c630b9612f41f8431b8b962da45b984bd09b631ba12ec00104ba2b2c631425d84ba00042998c750d9e14c4640848d0c2a099c3a2877d0f061e242b3831b12a6153c330453180021b3c3608c6908d6113444c88a5085a31bc9918581278e007c2dd854f0f0623a212ec0f718c600f412e8bf10a6216dc634454588d6321c2a245b78c1608e4637858908d212442188c871901162600085c711ae2ee426f85890b0e1eb42b884dd0cf514c663185cb04720fc646f8c6e84bb0974634836d8d82000212ec0f718c611b422787df111215145bc848d190103de56580018b96171c1b680f7000209741f88c3b1a624d046208c8117e2129c41687df117620ac634847322e610dc00785e108ca21742a68c7487e349b4000425d9d1600020d9c5cb0b92548a000c0f706da00040d986e104ba0fc46318de30a7632b46758531105a18446ca85b71b6914c644a953b1bae130c25243f184ba1b8400080f706da14dc2988c3518f6387c6818659105a1f7c44a844f085a0fc46ff46598c22368c6e385b7839a03ba12ec6e106da16dc019825d000216dc37080330cb206cc40380010b6e1b84019836d0e361ecc35f88bb104654d41b6825d1c3e08e41f8c3f11c211ece00085b70dc200cc1b6882d05121eca411c36d04ba37fa3d9c36d04ba340a38dc36d04ba330a2dbc1b3000203dc1b685c718c6378c3bc871b11ba16da38dc0f718c60db40008de30ef206cc2e3871b0b6f4e242db471b86da00046f187b31bae03dc63181b311c6243c38d8823044636d238dc36d0fbe00046f187b31bae1b842e58cad0e36374c46fc4db17551c6e2e585c900ae11542eb8933069a33aa370c1b3000203dc1b686e118c6378c60b871b0f6625146eb47b38986549a38dc6e1182e00046f180f718c606cc1b6853b0a5a32b43d98ddc8dc306cc000836d0dc21c6c29b8531186a30ac70f87b3a79a37043b5c06100be1eca38dc6e10366000438d8c2b0ed6330c681803f100f08e470888230446371a3b5c001036600f411c89451c211c6e1b6871b007a097238dc1b30ed60db46468bfd0e364f3403188dd00ca33543ef811919e11dae1b6803f04b91b861b6800101ee31ec29b8659007e31020d9c1b3025a03dc66341b3800203dc37080f706da06cc29b812d18f506ce019836d0472097470884851bfe11b422791ab03650976307825c8e371324a9846e1825a318a35fc46d089e46ac403465986da183c07b8c7b04bb132446f95308437132461540b1817202dc05840018002086c12e82291b69097664b821a8003086c38e821b00021c6c3b5848504ba2fdc2368cb284bb19641b685c70a7a0974370846d184e54bc35f8bfc8dc312141b685c70dc254bc35f8cf08ed7086c38d865900020db42e3876b184232dc236853d1bea263c706952f0d7e33da4c7c5c90a9a2eda3b5c6590b9212fc21682392a5e2e74451853d112e2fdc65e844f2a951d9e4c68c968e3700042348041024e1c6c5704001800201040938be90e370704533400186da19648f780010dc211e42428b6d097e3302000c36d0cb247bc000871b025632f238dc53d100e09743b3888880030db432c860f000214f438d47678fbe113c613400197ee32dc22784bf00011c6e1b68cb516f22e4c2468e0e8dc30db46598dfb0a7a097411c8df48cb300cc01e8bf68a6b049c38d84df11ad086e07b8c63043630ec07b803d06da14f411c8c6f0b8e097463a952f0d7e310211cc42d11424da210dc0f7188208e463a853518de10b44558837043514d62c093fd0a6908e601f80f706da14c4a97953504720d2462e841918ad14d607b8c5c843703dc1b68c5d0832089c62b8dc10c222fc207bc0f7043613345c9421b8436337432c86e11a1a03dc29a46e18a02167466c4659843619641748cf68cb3337410d80f7131e0db44bf86590b92348c97d925d1c4a33ec613465991361f9c470953519c2336229ac4cf172509762e385811771086ea0880f78a6a33744c7836d00721334a97853d02d6086c12e80f719d109762668dfb16da11b42358c270586389210dc54d1a0d05ae2e48b9c8233172c2e4936a81ef0db429e84cd131e03dc08c853519be086c0b588d70cb2128c27084e504b9196600a8b9084bb07342e384eb0f6a1a6c2c28b7f20062c3c914856321724ab210dc8d70ad2086c2a88a0302f1086e2b8823d048e092409084e509461f3c5c28a87036228fa0b5cdc10396010c10d820f02d64df208cccef1a1903de29a8cef06da263c12e8de3186a371c01c84cd2a5e387c08c8c2b01ee2db208cc131023103de23684711bfe38bc35c80f6823300846e081cb1bfa2b7c08c425d8ee6263c2e488d70b7619642c084dd0b0e12bc12e8689173909763b985c30b76235c642825d23d119663b985c30fde16ec4c788d706da1b8429a85c90cb21d9c5ce8ba30b82158c7af855116622d4427f4767898e13346eb46598ee6170c3f7898f11ae138c32c87ad0ad215c4285855516a213fc15f81768cb3263c46b84e30ee6170c3f785bb1a2a19fc687876b0ece18bc9518b51015a008427f82750cb215c268ac8d709c623642a685690ace)))) (q (q (ReplayFast.packedGroup 6 0x189a0bdc8bd112e046422788c5106e15140bd8c3118060aec606860b0a122ff20bdc03d0a8a22f444b8119118a20dc0bd8d3f057234246d486130a1105ee247811900320af411c80ab1a5a14d40bd41a39a9200020bdc44f023230ac15e8d3882d7153473784e307cd040e29995288033171c0bd810304ba172c3088b8b003213bc8e240198002006436085cb0c222e2c4e58019020600043cf823d048e1e5c0d185831726170c6d9816b13a236ac5d1801515fa50ac53b416b8b9205ac5ce41a38346172c3088b8b0b922e74081881f241a13aa0d1c61116da172c5c585c9173a0064081825d00021e843cb85810b0e137426d8ae5165219ec5d181a3174213fc32387bd002a240c53b891926ed068e18991c48033040c00c81b10346184454f41b18626184451741a3819e09720b5c54f015d00662e58611171618440b58b9304ba040c8e284ef16da005453b8a9f0b922e7400c84110846000436e879b04861e5c653900102ba2e940d1921502620c3c2b8854d0e8a31dc72f416b8c22097408191c509de005400084dd23d21d8c33d857082070ebc00c80010dba1e7c2e3823d04921e5c2e48103180a18445cf8b9d03d650745a8822d14ee28bc13c8b530802220c40182cb16da157c5d189651a01040e00081030d8209741748cf0820705ac08185b9082218445c98b6d093611b4208851b003200041338cc9186214cc0988e251b5613fc2c1854f032f1aec057416b882209742e3816b099a2e7a0b5c5b9075e13b48f4401988220974266800102d612f400c8203032e4854a0781b10d9e487c0bc80150ac236aa0d8c2590b962e2c00086cf156213aa0cbcb9302a2000436e879b048608f43cb8ba5032e00040b586cf0406272c2e58b8b0286487c25e801902a208f41238249250207ac25187b114ee1564acd8a2f0dfa06c42af8b6c8ab30004088816a8407172c5c5800102d612f42c182030ab213942db4559800205ac367921f0b962e2c10185c3174a0064501855909d61a6c3418ba089471c0c0b98b20840705ac25e85850b962e2c00080190f06503c25184e50f6a05e20b5c4bd0032054400085cb02d62e2c5c981a304061df42cd82590d82207c275420382a2006425e8b930346172c5c5816b0002170c36085c08347000436e879b048608f43cb89bd0b2a2e940cbc203153d05ee3088b9e8207171c5dc841116fe10945cf40198c221964308816b003200042e384dd09be136c081817b26ce2b9459a417b82d6054400086dd0f3e08f4123879716522b948d0858b0b1a19ec3da83791746462c53b410389be1374308800102064d9c2c5858d02a2000436e823d0f2e19ec3da8ba3287229da081c4db09ba05ec308816b02a2097400086dd047a1e5c25e8103032e15743d78713185e2e8ca1c8a77002a47120cbc17b0c22272c0a8816b06a2104421180010dba08f412382490f2e095c1278193032e068c0bf8a7704ce50e45d1855f0e922db400e81b10a060c3c51744bd8c2212f228dc5c90a362df20bdce97075e137c26e817b02a21ed430880010dba171c11e8797173e29dc5948587287219ec5d143af84ba10442e584cd171505ee00083af02f634dc2428ae48a3717245ce8425176d05ee00083af09b62b94208825d0b9213345ce401984ba00042e385c9051e457436893f90032146c1d7817b002243342bf858909ba136c2778ae5173a2f1451b80d1154e16e42dbc67b0df9162695584b72302178c48592c28aff235c00083af0b92136c5728b7c8a3700048ae93f90032171c2e485b70afe03ec2c4851b16f515fe2bf80008b6f00048ae93f90b6e1b4490f85df0c9519662e58b8a8c971e7c2e5823d048e1e5c2af8561176629ecaa2942b1605177e000915d0da24fe42db921f0e3e05040a882470f2e13742b0855f0bbe1bf43e98f370c2229dc0158b528c231044266825c8b6f171c2e480fb0b12136c2db453180461bf200cc4690002104400c825d099a14c22dbcae5178916262e585c7175d14c600093f922ba14c42bfc6d10282457490f8b230e3e067446b84dd09be177c05681c90e8215c2298c5cb0b8e03ec5268b890a37136c57240198da2457414783af02f6004486686c108d22b9400c449b84ba104401c846b0afd113629795288823097407b8cdc863711340d98c3084bb000412e8c3b063649a4631431b80020c6c2648c7b0d8231a424d8bf10066113c236889f0fee46d400084111902123432a441180020c6c2648c7b0d8231a424d8bf1089e226c3f3860b04ba30ec2988c75082215ac572915d18a204ee364813b0a3510462e487230821126e000831b099231ec36084bf18de097461d848f03962b8c46b85890ae215a49338c5720ba1374212874114e2192c574431b8636126c5f8431b8002097418d826719021b745f3847b1112311c3ef8895089e10b46348e9b18dd126e12e8c3b04a704c4129431b8002097461d8423172612f418d878918f614ac63a86cf02862ac4ab4862d18d232046978bf10936113225ec5c7173d0c6e4a98b930002172c3b18b8b0636274433d431b95fa097461d879f047a091c3cb8ba3285629dc0e6894714c2315a12ec00104ba31ec18d8c81091a099c3b984bd07e3171c29c803d0c161324a69431b84ba31ec18d8c6901ee318c29c85448637097463d800108f20c6c297853918ea) (ReplayFast.packedGroup 6 0x11e40888103016200642e585c70b92342467e8d0308e208f42958c8d008e2dcc4df8b7516ee117426d8f108223002c05880730231040e00580b100e604441b68de30206377408cc8d90589040e0888de9016233ac303800b1b2a040c6568119028235d419d813b272a535a08cc111195a00648db8db482070d1c0d681390a5e4dd2005c0b1003200040818749022237a4675847906da2b8c6f18cad0232377422688c5106e535c1a08db51aea04b48dd800b04b904661b6847900021b3c2a6829b19ca148400d814b242a3a2423241118032066c00041038002172c2e4874908f20db457181111c5e332429c81031c4a153414d8ba90ada052c2718446820714e4058803302061f9c44780aa8223000423c8ae306da1d240588111024e08f4661852b0231049e058847119fa091c1728e0d26fe3572088c4790a9a159a058c0030002171c0588111057e306c5fe821b08f20db45718c2b17ee14e4491888f11c216cc3b98de68223000c00c8111181a049c6cc411181620924302800300020aec60d8bfd06da30ac15e88351016086c49185d10a72309c0888bf68437000c60d836d04350af600c82d10a120cec5fb8c0b2372304215cc42d1be9049e2478127040505ae247816a849302c400180191c0a30c4684847906da019409380410c2638bc9e780a1004205ec66481a103a600a429c8da9026a2fca058c003003200041248a151ba633ac093848f00ca068c05893cf03a622ac6568d95106e26246f44249800600640008c1b0336305a101c17b040508f6299952b1249080e0938021034611f4020820281630064093802103460104058820393464c8462a88d6833718640a1c473231d02460a18047002a51dc84b820b042e3e24048819b015906c68e088a10859068e23e80652909046600085c70b92249444491651176145409d8135193651c41a8835d036103de3b5931480c71814019843111161f8c44788e1111222ec00c85c70b92018c28a8513026a175ca2494271a5219340fc86850b6a371a031c01901de370a001c00100061b3cab481a301ee018c6eb82491132229411e84a480c70064031831b034611ac3058e0f1c2e129445588a3106e225c10181191a7e0ae46d485091a11068e0018063057a068c18dc31b08d611b4618431b81ee334a15ec1470031000e03180f7000600646ee846b08da389461382bd0082049c69981191132229421695391c1906ce247853480c7000c07b80631bba06cc7068cfd048f12fc21688a11a2506ce0018063003202e40d991a3184d06ce00180f700c6377400c8cfd007e184c096844f113e1f7c3fb88371112401c9e282930342057c8dd935f1979018e07b8063036608f46eb8ceb048e09761728d50848f03dc00c85c911e619dcaa18d24847b130c12e8de2836703dc03182bb182e06cc5c987df11ea227c41b87f70f3e08f4123879719d600c4306831b1bd2535c9f7942b1b250c6e2468b6c85770aec00c40638032018c15dc12704cf123c121d1a302f702cc05a8b1a80c705ec03180010d9e006437f87490e8a36a418d8c31113e00cc3fb93c50bb606846648047142d05ee03180010d9e18143118b050fbe23d46cf86fe80c700042ff861500c605ec08c8b05063634fc68482431a260ae444986d31b5105ee3ef88891a26241c5fe848f16d9018e03180010c2a006470784c9025638ba031c001003212fc26480631c2236f46df4063960a1f7c47a8889113e20dc3fb86230002178c00c879f047a091c3cb8dd10256473c8eb8d030b16163426f803f200e19ec031821b29ae233ca1593c480c7123c3d68570800700640008d43000605ec0318cac82f705ec00181392a5222f444b81191a4a092415e82bb182e36540d68ceb0c1a2fca124c1191a4a172c6f4882b056a305a0bdc00300320004031817b0a5e09246f1425d80020064124cdbd1b69018e00185010882006438e82490276231445e8837112e0464692825d04ce018c60b4267800217240d98a5108d219546f4425d8b9617240e581cd182e36546758057067600c422a85d30525092600085c70b9235d48ae93f915ca03ec5e241b19ae6324a0bdc0190002350c6564003800614ac299850102f604ec46288bd106e225c101417b888205ec236844f0fbe222447a81b117ce1a1466d41b1803206c438e80011c5e360c30a8746836300042e38cc91936330c24682670c2a1d1414788d70efa1e0c332851b16fe257438b417b849205ec41687df112a2c140d8417b8492110400c8001040622643ef88a511ea05ec302846b0c4609746618127091e36f427f8bcb17d2146c3558ca10fb22b944e2864884bb072c00c81270651092600c8bf70e3a30aa0bdc019000205ec14a81b117ee302c61880470c2a107a0d8c0190362330c2478535085a32da0d8c0190082072c16193971b0d05ee00c800102f601041218615057a324c20f8d1682f72fdc0d88c308007000c44488930fbe22ec41b95290405000e00085cb0b8e17240bd95290a2a144c0048003000a04d42ee85d50bae1af4218845508d211ac2368899114a12b412495691861092600c862d196e14d40558cc282f7231445e8837112e05ec101cb050232080c16182438032332469f8063824e018a101c44f17ee06c4618846b063506c60008615091a1d14571932917fa3034605803f0676)) (q (ReplayFast.packedGroup 6 0x2fb43c487850efe0a3c22282391ada50841b4812302fe42f40ef831482371b4419a86190f121e143bf828f1382111454c8d6c81170394041c6d101060f5c19b91bb01060f5c04586d1066e007c3c4955b0f0a0094147811b153212ea08dc08307b20f5c9fc86d10f122b9c128955b066e007c0458939240a0ccc11c8369060e0c543c2877f0b32004c00d828f11da0094276903d26521854162408b81061b441eb83370666007c3c2877f07b2022c1b085990dd2043635a925509f5022e368808307ae0cdc8dd808a81bb0bdc16c408b81060f5c9fc86d10f120cdc009801b051e23b43c283d9004a1b4419b801f00260a3c54c916b05be2b544b28e3a81071b4404185e301160cdc00f82df23763c52045c0830bc61b4496d876503d2037408d808b0219046e13c8309072a29b2086c10d004a03746ec87651fae0de418b86dd023609565b181258d0a2d4a08dc1250235086e3428b10824b422c874887f10b60d3c092868514ee057c5c941259506057c5de410d81ba00941d4836106be130206ec1e90eca4b6c04186150bc60094368828f2ae2022c99280dd056a043416991771bda0cd48e38a5b002640f42b5904d25b22634875410daae21d9496d831505ba3f5c00f8dfd1bb20cd468e856a81bb55c456982c5062a09ec3e8836901b71ad4057408b84ea493c4b4907a81070094994404f862600844e0402581661dfc1eb86f50dee1f3c3a487370e8a19ec34b804312ce009413b80dd01b604740928211125a0b144d3877480870bb441e89c6804b02cc1eb877f0cf606bc39b87450e921a5c1458967009e00944e892cb021a1d143919269297e296478b8043013a157c73694730066020c4c0404f8e8a1d24059877f0cf61a5c4b3804f02625242027c7450e9202cc3bf867b0d2e259c13b82550dea1e246c081eb07c6086c57389150e6e0a2c12e83d7035e0f643e789d1009e003c4c384831aae2e4ca4785031f2a1c9c2979084809f1e246c0808b03ca086c0868029058a013c037855d0ad211a42418d57172639b478b8ca9243509760088bba835f0be4a1f40b38dea1bdc3e7895301661d9496d80230e921cdc3a28235232e271c87b943112ce1f0413b832681671d243e786f70dea55c405981af043608cc3be825d23a6254c11a89d1138e3ffca1f88d7090631cc2fd8e6084bb40ac62d8c4c835f02cc3a489530dea1bdc3e78737035e00540b9825d0efa02bc4e389c112cd09764a9873b188a023432b82af058906be39b80b312a61bdc3e089911e2902ce0598749025a55c44a986f70f9e0adc00c8315187e0aa44d68234816709743a4957112a602cc09686f50dee1f3c1628735035e0c5461b89c70ec2218c33c40b384ba1d2437a86f70536254c00b81252ae2468c0598c3700321a9214dc1250bd61d848d1894505ae34844b3425d8e924db437d82f5016e24848d182c484ab0964815878904590296915956b18f9000600080a48497000443342498002209a123c001049508f600087ec84731e143bf80ae84372ffc3c48c0483db043c1e641b184ea08b4602825918cd066e3e789de82971b94886413d8eca506209dcb1d1785047e0b983f6822306441fb40a184461d6a021c17900864d7c10b8047041604f4094897280874b2c0bc8f15041a086402181111cd9010e96580430c5a028409e811e82233c540f6811117ca1a646d284632546049e27180ac82233c5c0198073023229644c092b702224f140d085710e464b7447a87df26b2235a08cc7e50d3d04463fb88fb0fe21f7c3028a511056364c66d854309a61c8c35584f70ad9040e1868a6281632e145148a9b169e1f1c048cd5304822aca031cb85153616bc5bc4059a97e3b0ca22888b0fc6194476540198e92002e005877d0efe0c4c01086f7135a1bd44e080190bf2123c0bd93212ad6304c62d82b5034613c200cc31300421bdc00589ad0faa1bd44e0926f0eca1ebc7338763135e18743be877f0e463b0c74388f11bee3b2a005c6f70dea1f541898021138202bc388844500163484189894512c2313c86f400b8e220c4c05b89612346386486f400584aa46ec0028009873a26ea002c7510e2a0cd2001c21100b1000600080050c2a000c317874508fe2fd2001c00319e2000c00c8001001237fc6de8dba8013000c00280010e8a185400494211bf500260018005003249ac6e984c900021d1430a85d1111222ec09d93291af100160018019000200240028d431ba5001600180091c0a02c400c8471000a002c65980470e3a07346ff835900c614ac6fd400b800a000c0048e050162000411e8dfb001637fc6f3877307e1002e00180091c0a02c42388cf1003204ac1238df4800b000c0048cf11c0a02c400c8d99000a37fc38e8cb3047a26246fd882d0256225415c4005800600246cc8e05016211c46788005196614e430f40058002001400c92e10aa2024465d40058006002470280b108e233c400c8dfb000a08f42958cb300c6011c00a953880130444081800b016201cc23c836d001238bc71281190296385a08cc0b10a5600cc11c400982320db423c81110206002c058807308e2052c00281b11c21001623880330b96171c2e481270a56249445388891126222c44a88bb0fee1f8c28a8513001200142ee85d7010a12b4900838b1b39052e86482c4824f06c4706411986da) (q (ReplayFast.packedGroup 6 0x4ce35c8469026613fa17fcfb105d23b6417f831a85971ae4165833785ca3e52165c2cb0e8a18544c2848d0a321db420487da86530bfc76c431b9ee63ec436182e5032a3e5217fc4c922be3eda165c2e91db106565b88957076e1bec05b8ddf0be6037419b8bed125a004c0ca81290a2d0af639c82390dea1bdc4e34039807200cc01f8e3e80c3018414d912480c339c460e8e5680bf017c0308a4082eb05d435c8379057a009416542d7811e2b4a0bac2bd004a0de40ba82cb9c6e0b2a0bac1750cbe0af20bac4ff02ea0af432b865b05ae1c541b8800902a50b5e27f83792ae23252165d571070105d615e80250f9e0de40ba42bd86f255c479b42a78efa1e0c057420583b60b241024267958a2e9c101d1fd033f476c4a1411b819e28ba053c04d023605e2030c15d02c6294a02fc15d02be2a2a02cc1cb00be0184516400991ae0c4c187863f002a1a9c02c86331742002456140598d0a0164160812d061e00541898b63150643ac1c38b1080b31a1446b84dd05820c4c09680151506016416180151a62499c74f40599a462b5200cc31323d1002631c8b52800b0c4c35c830d0916099c002832f074e437c1018019056100160048313000a3a2c13380e509160c3435c87d50d6a0c4415d87af00b20a9c0538313061a067c5b64059814e0c4c01087d5000a1ae474586b501ca08a415e830d04ce0024188848b0576235402c819f833e2e1215ec6991316186c1598086833f28a45608f5b169d029e18687d50d72122c18982670d6a001474582bb11aa466a02cd19b16d9002618980051d16099c3ea86b923760394245830d0e461aac23484ed0abe49fc35a893705761ebc33988d50012088c11488b5033e0d441ce82c506ce01645c9921b014e0af43288450857b23d447c88531016344c7e68fa316aa3ec2053c0a70ca223e447d880b106e344c4c49082814f029c29c912280b352fc54b8f3f1fda142441787e30ca2383a004c31301ca1f5435c830d05761ebc1538673062246ec02c8bf92b1a002416b42a78d721f540128177134a36da02cc7d50d720c3415d86730f5e157c18991bb126e0af438e899300b20e740cf4059861a0c4c35587230d721f5423491bb126e0af44c98177058a03dc1b38353054e016215ec8f11726523c761908f0a56423215dc4450e7e317c16242a786a60c4c8dd830d0d721c8c35588f11326067c1a8839d21a61d0c32888f511f6214c41b8989201e40b419e8cc484070c4c4b0810304ce437a093c06724fd03de6d282b080171f2c632400588f20c4c00280f70016085c105820321be3944a8b8555024d080e18981cd2485002e09f8005800a0c4c8dd400589161f5423c82bb0d72002c002831301ca0c341ce83a7043a084403681270c5500163ea848b08f22f9435c82bb00161d2405780051c86235c109821f09c633d42aa80ac800b122c23c8be50faa0aec24c831304061ae4005874905660394609956b057a0b2c002854d12be05b63d58b0680171f540b6831308f2080c24c90df0ea2002c728863b062224743608e130ac6155415380e5110e22d416bc8f10bf63a92165c4790ad10af645a898d24c648840118e8b08f21d242b18447090a0de46d5893703d61eac47883a4803300646d2416d90c605b215dc7af0e2618da0ddc05f09d506ae30682890ef206aa07bc1bb01ee36b215cc031294d0abe26f867e854f1574271849285370d1c2cb4291854e143a147c1bf039214140108ab501be019c4e4427b91ae25742de42358c1e53220d7c1af0a8e007c06e88e483db03c416541df841241ea0a4c30f002a052418581df07520d7c9798133052d077e00a814907520d7c1b0810d23e600542604149821a1b4439c87cf073a0cd40a4801f14a905fe09986c6821b043400a81df0da22fb43c486dd026207b4096813302424fdc05683d7033a0d9c1b5817927ca08e40bf82350906123460a8ad5172625bc57e8a431cca3f3c7f3847b1f1d08d60ce80150ad1046e3da87ad0099043608682350236077c3c2877f04f6111411c871f06d225d213dc6b5062a4924353925909f10436041823507b64ebc0ef8785021a29ca11ac4030da2500c00d801f00261e241ea955b0236022c0ef828f080e239485e80dd046a0da417d948d047108d677e91768237046c045808303be1b443c48191046a0f54a01827d072e4fe4aad801f11ca464c85e80dd29d2123c15a831106122b54a0d8f1714b226042358b3f144e288c54a423583be0cbc04186d117da1e149d783db065a4ca430a823504f608e438f836905221adc86f4291862a23dc04a82c484f71edc35a8c3f251108d653984470d6a0bfa0efc6d1066a077c0f6c133024223920efc6d117da022c3c48335003e471c08d8c0103be1b541db915d0efe3c5c25882350cf607b211ac6b509f507b69778a590dfe17fc3c2877f04721dc40f68543130211ac311842f11121f7c21e8e6d091e235a0f6c5531295077e3688335003e30041ea83b70f1221a48e3915d0236022c041828f12de1e243c2877f03be2b545c98afd24363c5c14881ed0d36204a0f6c4d30f121e143bf82390cf61dc40f68a610aa644ec71d879313020ea40e9846b191d077e25c8c150bc608d208dc6d10236077c19b411b8236077e009916a82370f5430c86d1051e046c4e7811b0da20cd41ea83b70c32) (ReplayFast.packedGroup 6 0x2ecc5b2820315990bcea3e8389136a26c455e8b5716be1c1c34386690d2a246c42882f31096213c3ab8755098e246445b92c70e590ee64598a7f160e0e245df43018dfa144c0d083b915f22c1c459830087732e0c18088b309690c067ab8f6b1caa015c30084831ea610a424b420f8396083a08fc1cb0a2620a42b0811e83e7072c289846903e6047e1628e510326047a0f9c4691262072c2898469020a1bf40b880150042007466b92ad0ace179c68d84a311ad047e0b88173002a008403795171642047a082c1cb002a00840f98191041e0aac082811e841f144c1624105802a00840b88173164204140f9820f0ac211a4289828f055641ac180831513924b6c35587d1017a0ee404181230c3200e428b8ad514b226045758f168a2f089c78a43b982e204ec94b8547230617a2107c17102e60054010809b0ace0aac4f3856f09464b6c55241f38a260ee41628567037e0a449c881f3041e08340f592d9295e4d9c3c841f3a72206fc13a801500421ed43788449139217842f585ed017a07cca079228877309d42b0851302e200540df82c5051e0a4418a87d10d5611a415c84ed1ffa15f419883b91916089c106878b0892120c30e8d7d1dda0c7c78b8c4914b10ee61dc8449041a3c52148c01500420a4228acbbd1756482c5ac4513891a1422287cb2109f9142600a86b909fd14162b98e988a0705e44fb8352895304dc0b243af873a0eba147c015051d075612f84a8831f063c0ea44f780663b7a134c60304d113063d784c088eb0bd437940c190c6030215cc3d708e9037605d80dc807f00fc15c43f3803e0fca126c24d18e112c612c84b089e34d046a090a889d3087456e44e18f6e2f3a0f7c1ef0a3903163db80c4899f4c142d344c387f243a2260c7a7153912f63e7898a85c3218c17044bb8b1e16fa258c24d0b550d661ac8b70895b1eac57d44a793760da40d544a5867e0d2c7b8449b81c20c8c19e8956893312647f38fd10a563f8a24cd3390a7244ea249d36f0923394486f4451ab3e38ea18fc31f18661144780425b8c02096a16fc2f905be1d84057448b845221a2227c44f153d08fe29d852d040208fc2a443f5953e05e41fa444f82f2113a23ad32b0626020c52f414f9a162e52009c01308ea053a009c483126211d40d1830d268245cc21b856721be265400780130bc20ac457286b50d76235c4f884ea890f476ca774475890611d223dce6d1c7606b449e43f587ea027223acd232682556449881a3086e45cc2f2800f00262db423a87d51a9a15a423d8b7115f911ee57e8b09066a2fb446b84ff033a05fa23acd111a9a040e08190de88e7391c1748e7288c751845774285868e0a1222ed23f0e32342a22ac5b11ff6373a228c33f1ddd00d612980390906094c01a8931007300e44b58e75005a3bd2129c253006b450c2589341006900de3678d70806b00dc77a80351eed113e1fa8352840b211c4368204889b1bf430d442d9d4610b42648ea8885b39148af8ea0883f1c544ec4411830e075a202c4710066182c41f9165101623d421786850ff10fde3f888892a3e034c21743f1934200a4590845d116213aa1f3d181086a13a433543e3a30219dc4ed43e1899e2a7a105c353227e0d1c79740d992a648cc05b820b042e27ec0148c2905ee0362091c12319990f361a990a1068e0cf480741bb80ca06ea055c03f01550eee1a4872927310ed639486ee8493092442682f0875f197c71b405f80be29ba1d2c42115250e5e85581ff1e450db639385ef1d990dae106821901590d7e13980f319324a421aec03f220d00ee01e803b22950cde2f590ba865305e41a9431b980a488217fc74d08090b4619891f5066906ae05783bb0a8d068e23a92fb05a2558423a92b124ba197421b85e122e6003c232854d05fe154c95180110bc624c40d18efb12fe138c27090470636131c55f8c1f209e2a7c3bc8b99200a0f5c16f41a3aac211d4958925d1a62197421b85e122e6003c232854d0aa64a8c49884e309c20c6c17481a31ec62d045b781aa86371fcc50442ffa0a20ba47b242d188ea4ac492e84370bc245cc00784650a9a40b41748f40846b030c794843483573bec7b28ee31c9e25fc3bc834d094e3d644198667120206ac376864715e9068e0d184c3099e25fc7ac41a39ec2131c4bf9132832b3e641728f7e82d70eec1f0413383b6091c43a83b4813b04cc76c812d013a41247d7409d813a3b64099c2e91ee502760b5813309220ad404e41339d163ec40b584691f6e13247b98d13111a23f409982d1063505ae7458fb11f6e13240968f73032a08d447f880b1a2617447da81191f722f9c2358e5b1f66068c0e7816a85a33dcc0968e8b1f623edc264860b058a0b947ca80b721ee0b447d7931b0cf508d67458fb11f6e13247b98195046a04b430582e51f5e3e544c280b721ee19ec168824305890b4644382ff0cc6327c3558e82846b0b0c09941959d163ec47b9803f1f6e13240708235112620dc1728f95032a0b4217fc0b7110e0bd464f82d90d420c52165c0b9009246c2099ce5b084604cc7d7409d88fa3ecc2438fb1013a11a417f8ed900823e147dc8f73063a0b2c7018ea485ff3e147dc84cd063a3dca165c4cd065104ce19b82cb02660bfa1acc3b712ad04ce35c8fb108d211b47d9862f254604cc4bc8bef0b9a30b49278deb0159))))) (q (q (q (ReplayFast.packedGroup 6 0x8de0328636845f45a46f84221814609d40c78c4d012a2242106c00709fd042e3e78a792b05001e01287cf0d721ad40028221235a1e4425e8763057e0c345c38d91045e1ae40128221097a0e9c1598791061a08dc3e7820d0f824b2c00389310c35001e01089ef010e1164085800680db01b40564237804a08843c882190d7246b425e82bf0ec6001435a87cf061a2e1c6c8822f932e001457c92a9160e28645fd4221804a1f3c09e800500420c34117822118323a0478a422f8f9e0c3446b86b5004a04f45b585b9000a08bc59887811e2908be35c80250f9e0e9c2b180a3065e063c60789c30576190c04a81c118b6242459042178e1618a42a540c38d720e7438a9196817702ec06184ea841f0964964419789fe36ac0cb4203839e2b5c04041f383e616b474e41f388da11c485f405980b254f20eac675137106ee63c82e91ad10636862944d037505f64d48b9282f7050499980a302f9052e20383148227255c24d8349094903ae22a86ae81c702f449e85391e2d023613c81eb129e04741174073a8da4a42024c0b70dd1010600a81c7037a2832014caef009201cc0ea80c7002a289405180e3062e03ac01482bf16e20f5c59e917b0bfa47340898874805303ac05181f3163203840718015004207540248041011a027c0e9817b005205345ac814b13ca0ad404d414ba1b643bc114852f21e103ae07181f3002a0442071c049057e07cc0718b190146126c07181f30df9038e024809f169e07540f98b6501464cac15f82c3056a2cf491f8b1f13ca0c6480a900d0c8e2d8c18682e526da41d2024c1d501d60b1c0f98b6504ea028c9208b1f0e1200541018aef237a0634160804926562cf4902936d0632503c1868b6116c651bc94783ed10e21ab448c8fab280e1cba024caef016e471c6ef808301c62d64024814a831b07cc13a80a3248203ac10191bd15de2d9458f8709244206340c98b5f041e4caca38835884070a3c5b340eb83e62d9413a80a324822c7c38481d5040626541bc8aef01d64b6c5b3923d122e24345ac82171cb2122c6d0421796ce2d8467f8757240503ae0518203132a07cc5b2827524822c7c5778b3d07662d9c12f94e906f203ac38481d5002a083c5af8561169e0ecc5b38319018e289410b875d239a08dc94d8872842f2d842fe940f0a9a0ce48cd420f967a2bbc0c5846310ca217c468886f0a924c4c28085fc84072d4c10192db0d122d9a101c1f304ea028c9208b1f15de2cf418c8a8f0406075461e8567032622d2101c1f316ca09d40519241237a2c7c2b08b5f03161c2400a8a2504aa0c342768abd16ae1a54658829524b2111c00a81d512c22d4c01082110426279c8ee804911e107ce2b281d5000a21520eac0a316b22bbc0f988db10ee083c0118b3d04062d84a0e85b916ce1b9c0ea4203a39a4c4c18b8f8d163d07ce101821703e62d9210bc203051e2d9c1eb8b3d042e2d6405181b10b3a16e414b8b6083ab0a445a98023167a080c10a8aef16b2075458f8c01063215945a79559084a00320eac0a304ea498c0ea89688523008c577821716b2028c13a801500420384148829b067a0c8c8bd82ab23264d0485142aba2f60cc45478333003e17b42f985e50a3e0d5c25b4297925e158c5af4291814603840118b3d15de085c5ac8291163e0c6419191c7087e358a148c023014609d40c89193122a4d048bd8ec8851f1a245a9423b814606c210bc3a7041f2d9410181f383e62d4a101caef16a6005451280d3014631640f5827516b231fc5ac81eb268e2d4c91a8e011646530c53a41f3802a28940698aef03e6028ca0e8b9b16b23e043728c7f1dca3da47a794c329b507ce5778015144a034c391868916ce028c13a91fb0f0e16e45ac86e518fe2d6c21485d90a9e42f42ba4173800a15aa0b8c0a3248504ee64883a8823b085c0518047164a097c08e8cba8247188c312906e823f0694547411181061bf2082cc33063e31e419f87e8817b255417282e91e35028e0e680a30612072c28982c5020a02f40518275081e06fc1478111012645342be8f148223041414781bf04ea17cc14b8f14817b09d4051840f0f4a1e9c02d8173002a00849448bdb252e0a3c4f389c90ade04448f98231017a19fa082c1bf01460f4c08f810508ba0dd2082c11f002a00840b8817304ea08ec59080a3037e0f4c2be820d0446016c08285130de2272405e8311002a1bf40108409117e048c8d0861b0906159a08fc0a3002a00840b8817304ea08ec590831109fa15840b982750476028c1e9820d044e072c02d8513002a0084162840908921bc44b687751392293c8fb80bd1e210416051831102e205cc13a8015004238d42b2811e81470414051411f8a1e08ea051c1bf0396144c051811f004609d41ee857d058a0a3c78a411f804a04ec58541058a26072c0df82910589028e08f80a3041e07cc08286fd051e080c4598f3b05d24092101c01516f22c1c5df8b59146a1584489411f820a2d9c08f81f3020a005458a8b85178228fc2b0877a823f04145ea40a3820a028c58a8b6707122f52051c015004205c40b991bd041e0aac0888b21054a0a5408291a901462c4c5818aef157251f424391fc81470ee400a91a9020a072c0f9811f041e0a548de82a5051e0aac2b780211392028c0b8817302222c8405e830101d61bf45c1856105e6) (ReplayFast.packedGroup 6 0x1aac3a18f3504a6387480980710c3a18943118493056a04b42668f0c80b3016418882b51b720e0202cc7d5000a0c4c12982b5207a37f46d587230d560634a3d82d71e620b0c79a862500b24334038867b088a26ec089418d86260c346fe80051b56235c71d90eb05b213140c683b70cf64f34144c11315f909de65c93e502ad0986278835284ab04749194249880a20120bdc04b02f508de17a938a845f14f414489ab10661a244f940d181a24baa0d8c3ef049102c62b390e503620de4418822f0626052438f86bb0d6a02bc11b8c09016108de35a871f0d7602bc1898149046e02c669d876301d602c211bc1a1053e067438f91a109b6068c2a684e3046e48c420e8c230b462b547728f4f29b62e4a11bc0af03920f12117c37910620c4c0a480e483630de4682883082934c240ce80a309a904c6051831a825f028ca0e412d8c46189483441219d8a44b42389114820717b4156809281ff12040578553046d03ee186939080e3181c70a4015864606c40ba400f874e15946988015268210e4aac800f020613fa00cc3df06a50026098801500e200240a480fb05462bf45d183f50032436c3728b92803300240a4831304aa0054187863301f6130c43d886d00e204c4151801907ae04b45a18e3b058e4814947954081f700643e780150012052453b807104aa0c3c07f831315fa2e844bb887b10da08bc2ce86c52a0a164457f87530ec609dc5a19331173e04b40908ac326264a3c59482c7025e38ec18384ad06c603ea117c00904aa00540a48a7706262e844bb887b10da2bf400c87cf00e208bc09e812d02422d0c13095050ec62e7c94782c7017909862dc8b93173e057c4ff9313173a2ca40ce8374845f002400a807102620a8c1d9400980e20064187801506f20ee41c083af06e238dc0048982829301c400c80ff0262005409682a3045e0eca038c30b0536005400c8071004a05e418780ff07560ecc1a981490e721e241ed8239152e098460a430b85360954342836c85370c3c00a85fb003201c40128a9f17260954187801507ea052439c8afd00fe113c5cf877f0f120f6c11c829b04c353646d040718dba0954187801506260ee4130846909de01c453b86330986220c43d88b7108e2e8c5c587b906020c2c1a28ac280e3098436e868506260ee412a8019061e03fc00a8a8317a21ee45e383bd025a01c4117cf311c7622e411743bd8626095400a8a83155641145de43b9861e005479b43b382f202741d5c23d18850956187831304a90e26a6283a886eb03ec4658352825f009436287cf025d0db600a83130c2d0d5e019843080e3005403883a902924912004c00914d505fe59386e881ff120c07f81312ab20a8a07ec0fd0a4d03fe00a8569061603fc0988d3106ad03feaac81a311ae03fc698801523420674572814d0db615c42938a6b09d616340bf4357886e45cc2f091a6868b4a7c32991fc867f26744cd43398aae02b2199ce3b077a4812191c0a302e9009e18780268413100c0a093af076e086406e820906610c0678f887f05e724643d14001868a000216bcf07099a4182169c6bb0fb50b0e64e8ef085771be4152c5f30d9a1b441e5424793a2054a11ed44302ba057c546422f825a3cd210bc0a315690776072847282af0db404e411980763dda087d2d902b1040624681188037006c7a58cf281f70dac6ad4077862600844f1810e805b2c1c0168b4701f62ee403b81c5041a00945de802716b228d4139927710f621b498983af165d03ee0e287cf00ee00942dc87630f1501de5518bbd004e00b45a38a0f160e2d6493c8883103a21fc43081db146a09cc100815b14fa01dc597837b2896158c5db4077a4f22c1c441881d03b609cc100815b065e29f2016c027062a2ef40138b590f9a28d407d81a1160e0e1c6358883116e21ec13983e913ba278439181dd030e01dc28a8bab0d1e04049b180f31282208426b844b0c0202a4016823d1b2623d444a87dd03c212aa03bc15700ee0424353933d05a6197c152839d20520b5a0eec1dd00ed055e03b815703bb157c5db415781f62cbc5de802716b21f340d08b07070e31ac441881d10fe218498581571546056c5518a3504e6354c507926482af0c5c99582c281f729f42b28077946a01dc56480f1177a009c5ac87cd1aa62a8c583802301f629f203bcb79177a28d40138b590f9a09cc4ee89e105da2c1c93b887f11062334430881d01f629f401195091546283c597924d1aa60dec420807704820914076820102ae1f842b1883b176e4d5c10b82a081f728d45bc838700fa366c507820d0585009e01382bb14fa08bc51a82f302f229f43eb8bbd15462c1c0ad83a3013a0df4597830915921a4407d891b23e20a541d5824f081e0b245a383d5058503ee5838179154629f40ad83a3013a0df45978309159203c41f78715176e061c425884f101e091c0ed81dd168e2ee41f983010cbe1c949f280fb253a267c2e14301976e061cab18b7885e70aec0138179146a29f41178bbd15462c1c0ad83a3013a0df4597855f26120c245bc8295159201f469e42bb977a0e8cab882c2804f0aec01381c485871a0c5e042bb95460aec1848ac9178256545de8a351aca2d1a15dc68317790aae0519220853749f494083da852f047402080e685232bdc66b8caf0a7a14ec88a8cd71bca32ba147c40b0501)) (q (ReplayFast.packedGroup 6 0x50c1a9817384aa3a1a0a1ce731d0e440c0048beb1d5e050c3a4873d0e9a1cfc75d8e67069a08bc1e18e9082db11a40944143800a3a1c13f810f00122c02087c48d0d7204a207ec007170102c67588e8b0655022e44382c480e301c4248408789da01c2031d54700c60c4c1868311000a021c04584ed13260e240318313061a022c27689930386021a045c08702ae018c15c830d26da1ae410980072562235c045844709c6466a045c3130365021e0ab8063000a089410f8313010e527c0d9408782ae018c86f831323760ae43e8830d26da08a48e98225043e13b44c98087006a158446194870af20d6c8a78eec810f05d4752406380c63f5c3b1810f239e1d943c887d10be20c4c01086b9061a355404382bf05660a5c0458619028618f2045c6b90d563b0c7438ec111e213dc07e40878626018c072810f1fae1d941868d5501c6066475240639d16018c35c80050626038c16291bb27e20c443e88021010e46b491c86c50c361d8c4d781ab13de044c1568afd237a3fb2043c0630d720c4c07280e3058a25843e8830d01161dfc62f8035234205ca031c0630efe1f4418980e5010e02c41898961061a1acc0b684ed09d21554233416d8d66084410e88d70dbe000c26d86b081630c3418980e505724db415f86b90162466c00340b1862603941088961061a0afc18884ed09d249fc22386b5075a0d9411c40879a86018e15f82b31d160c4c35c91ad01ca08743af8765029e46ec9f8876300421f4430d89ef010e11e400388d719121a8c294816c80bf07cc85a90b108de3a4a01ac19101c60aaa003c30d062628a45608313000e00d41fc80b100be220c40181ce80bf3c7c1fd8273145500d61888b4e800f0c445a78313000e07045b68a291eb62e12003c3130382001c283803500c62de457c81ef15361ff40b193d6806b0c4c35c8507000a00d40e086ab06220de41d382bf056605e402f908b07f638f47698ed11dce220c755880301e2347a0f7ca29039f459c5b640638b46167435c80630d2e12f43b1867a83830c3456041b3841a15c20ccc37902ea0c8c915418da6560f5c041879082df0404162413999ce15c2096cf130cf5029605180a48257131c2824097812e3a2c7794097818e068c004848324da556409588d709fe36ac92e86bb205a390c04b90fc8257031c8178233227e0f8201ed499007903f61a9803d018e05bc887403d9e8a04e4004803d2a760d4c74590fb0c1613248879031025606cc242910b1d7204b42998357111e240407e9113069a1a2491340fd807a3a2c87d81390992443c0d9903101fa3b2a09cc009007a54ec1a981391d1604ac87d910b0a662e4a09cd10f007a0024a9d83531d1643ec055c539172500f601e8e8b21f500f63a18ecb206202dc21180091c06468c0238353007a444c05581390b9e2f7c360910e8253002427f4079a21e01e487d812906a63d1476b823309962a7a03cce8b09060de4004818d22e64de427f80790026442c04b8742831b443c09483531e8a05be76b823307c104a60948eca82af0afc071403da332224c41b860f007a39e48184139a0621b0c0558eca8253526c06fc00904a902aea4d80b7206202ac023829721b20cec1a490ad222627ec258915d033204a491980df0106493c033841f193d02aea4d903106a641041a3834d0962436488986d1015637cc09440ab868e43641599065069a444c5f590fb0272077c205824f0ece443c2648539015622248b288bb02de0bb4652910126fe44140ab8eb900aa0a8414e85d706a214fc8e3910a82df440c05b88d505ba0c543a58fd7193d04e6368924f0bc6230437f40d9808e036207ec0091c06011c1a9816f01ca07e45f590fb0c261b043a48bdf01fa442c09c8533210241040418de681fb0024072821f042646ec367812b01fa530c92785b90bc6133a0b7ceb902a200245f590fb21b20a140d6816f0b9e442c88786cf0256325c10f8743237629dc4ca80fc82af443c29c82bf13aa4362096c4690a6a2f7a04ac3130129038e071809f00c9038e24780e2823740641748f2a80cb1ae402c8064812b08343184065862202548de8064813709f436c4095856a026c07140658626090c07181cf11ae1a6c03280e30626008409686b9012a38ec05d93411346055c26f8f35153e2db408d8f3282af13ac0568e3b1c6210d2096c0e3039601940718e3b025a124c2f5815704ae097c3d6415795ae5592096c8d701c60c4c010819308b6080c97d937307ce3cd40f78b930b7a055a032c0e3012a04b403288d701c60c4c01089e709c61eb2096c0e304ea028c46b8071038238ec34d812d046640ac1f184ea825b4d0434d80bb025a042426f82d91e6a0ae457e86fd06b104b6056833309d5038e2b880718d7201669a088d700b2038c0e081cf025a16f403884af13b501c618987d51b560164071812d0b7a170c3b1867b015e1c3c07f8563039601c446b84eb04b2505420e814d051104b6002831300b2038c10687ef03963164011899881c701c402c8005062636ac0e581c10ac6073c5c9830d01c62b5c16e84c5125617cc33d920880e301640d087d5000a0c4c6d588d70e46072c0e08563039e01c426f87ad025a12ec1708f310f5e1cdc74a878b0476461c0758ee51e9e3da47b0803d0f3904b646b84df09b615dc4ed827b041a1fba038c0050e46) (q (ReplayFast.packedGroup 6 0xdc41fd887b10da46b43b180b302e101460458063062206ac02882b904f601fc09781710326094c78f887b10da02ce99d80b280ff0ae413d83110356018c2dc820302e2073c63f807f1e3e094c0c9c565041901fe2ce888310f621e443681e3265a24bc99d8255092a090c12b810918e6064c4654051811606cc13f807f02e208d4028407f862206ac13f807f0365087e028817100ff01fc0e74051862206ac0d9831507f6220c40e80510b3a06e4199820280a31d8c18887d10b221e3c1ed810d061a0142045c27f02e6022c142831103561a743e383fd04a621fc371821e850b0a14045827f02e6094c37187c5062206ac1f283fd006a21fc17981ee850b022c188869c811705cc0458253065e38d40f781ab0f8e0ff443f8861074e158c07182432846437a045c08b04fe05cc37187c521b60c440d583fd10fe087e48c839b0f4607ba045c28518a61f6408081ab01c6087c64f8ea5011643aa04bc097204d0a1618883e50a620f72125c24b06220fb2125c32f03de0dec0e3c311035502ce1868256808309fc02087d30622100c10981c707e202cc99591d304a609ec0b887c90eba0c241ca825703de1a4412541f185be0b620e3c1c104fe020c0d980f582f213d2020c041021a03d41d48739037a1bd437b82bd0472013c14e41bd849e05ca07ac1ab0dba0e740e0825305661ee48d98242808309fc0d581cf0dba0104012808300be094c07a81c106e227fc310824303de46cc15991a081eb020c995827b04fe00941f6827501460f44752827f187a0c641cd81ee808309fc0d581cf0dba06cc1f88163062a0d4c7a581f106f206f40e3804100fe0fec78a817110fe2b5c3b1885b21ee0d3c3a5831725e6557407a41f183e23a9406c90ea83e306ac13f81f107e5093e3448202843f09fc0f88101043d08d60b181ce843f1594007824f003a158c038812883e30dec19781ee80330f741a94017802e170c39b8749091a0a9c16b86970331005e10f856502f21cdc3a08483091e11e4246855f0e46006437a801703e208d433d82d7033107c6276804f096607c44b742358efe0eac1a9401788d20eac3918fd51f9e39947f380570c4618143278df711ea2a5c26687df10c63b945ee8016803305e438083ab0d9e128400c89cd0b423f547e78e651fce188c6fb8c15152d087e2b281790dee15941d583e506a5087690d92cd0931086e2dd91cf00be16f20d4c1a9205e0d1c86b41a99f9e3dfc142809c831b09cc0d941198be20f7a01fc35d007e0462022c045011b02340418c96811b4cac64b40458582018c01d8c97023a020c15f80451a86087c02f94bf07a206641ba812908d20acc2308e871d863b0410d8353006641043428bbd02be458a022c045007617c464b811d1826018c04684eb08ae04a2046cc9700c600ec9028375081a0234630404580c6066201dcc97008a08a4004804900760fbc1598199024711e489c405f804a4bca022c03b05fe012401d83ef0806325c114821d08f206640228375021213ac25d8234809304a401dce8b000a1aec18682c1057e325c114811d043a07e4091803b000e235c024821109c622d422382cc809352fc8218caf19ae0a441a681a9227a017c1db8b6a80773a2c16081230c361ad400286bb061a018c35582b306560afc64b8229023a0874234847909da0ef41f184bb03861eac2b58b930aae01241ad80e50075048e00280630df900eea5f83c7032a048c326803b11f2202c2188d8c801300240c640d980120362123c0090d49077600481dc80430084123408180420202016c0090059065e0048196851f0024147420d801208321f9c00923510fc60048502829700240a543ef801225421f6c00915d90fa601083f0874b00241d243e78012502215ec02105790f8e004927e824f002409340838012020a1f0c009187d0f7e010863c833700840cd4069801201a21ebc00909e501160048044878b002492443c38012514a1aac00906a90ef600484e8877300244f643ad801236221c9c00913f9053e004814e871300246654375801249521b8c00921150db60048cba86cb00248b44363801228721adc0210af50d5e0108b20868b00248e243338012461a195c00912c10c8e0048af0863700846b6431580121082189c0090835005e0108016861f00241c9430b804227a2170c00923750b5e01089d08587002450542a380422092150c00911dd054e0108152853f00844d0429d80120c52140c00905010a6e004894c851300244a4427f8012286a13dc0091441095e0048a1284ab00245194253801228f2127c0091451090e0048a368427002451d4203801228ba0f9c009146107be0048a1e839f002451a41c18012281a0d9c009142106ae0048a248333002427d4173801228fa0b8c00914710086004802082870f4c8a6897082231a145c940e58b3e1692058c00909f102ae2398e730286002405580e5016200240b940b186a60d341a08ebb02223a42055c0b1015604a2058c6ab015603f4743810f016200244b08e7317d603649bf8eaf06a63acc2e784bf1d6e26ac360853d1d7502ae00480e502e211a47458eaf1ce60d4c055819917b23aea055c3531d1602ac757419986a63a2c757800901ca07e48dd810f007a39cc30381990b72020ca618e911d6a3afc1a08d848333050c37e40ab9d6e132405541438012) (ReplayFast.packedGroup 6 0x10b475182c50202018402c89aa80e302ac3c4828d1d0901667518ead1d4e14f429b809d0a4a3aa2027d29913f24d5a01bc5b9025d006e0bc802107b6005c186817701861c44389870f0ad249646bb8112801f05b400d800f08d200840278781026e235a007c74f0e7a11a42b181d3039a021c007846900421f3c01b804f0f021fcc34d8488809f11a410680170f9e164201bc0631a5e32bc35a81ff0fe6048200dc469002e02442b18025012a003c00d8071255a11a402c401b8122005c04a84bd001e16743e787510e1e38dc2348037004a021c2b1820d005a058c027837b013a006c0e591350039013e2348087006e013c59b409588d21424048c09108d2005c3e786b91a21024604884690042005c04380370a1604e431f80950fe61a348d78a82812b005c0cd409180fa11a410682c3010e009401b838729aa41e201bc025010e2d640b1820d02e2005c3e785910b3a033c0dc881b10024b0401b8abc810f08340b880250042005c3e7859107b6167454d8a93010e158c1978aa3154e2a44386818b06f60fec43f8883119a22b42a484270a022aa494e8495153e109419984d0810f06cc522807d070e0fec43f880f075606d203bc333153d00de1868128804b00941068037151a1f3c57c8017041a16442ce817100ee2c4403186b904fe2bbc06791d511060fec1bc80651c6e4e6c1c0800f00e234ba03bc27f15de013e3e680908087025478b403f81fe3dea012c025006f0c4401083d907f20c24546827f0d962c446b28ab8804b15942af8017004a0ebc1d5837107022c3452b8aef23a2204418940258abe005c3e7813d075e00943c587631dd900962ce85b90d25008600b87cf00420e7455b8c190f221d942ce80370abe1a4c0108025002e0e745e18c190eca0ddc1d387cf12be02843e081f11e29009600b8024806f005c10680258f9e3f6a010c10b002f040400b812900ee021c39b87cf0dee008401b86991c6a1d240a9804f08b208540b282511e4a13ac4d791430c3a19ec10580250e4611a42af84830dae25bc0d4821c806f005c37b86f50546010c3e787b1004208542f88087004a01dc39b828b021a0d540aa80e902961a84a1f820b047a02c43a483f90e46157c9d98037124e393404e803f02320cec1728f92807f0e3c43588330232189c8a18e8b007d0466241921a8043005c0cc8087042a1bdc3e782d70e921a6433d8765004208cc08c80bb05ea4b12119c91f02dd008604380170e921cdc010821f8772091a03bc02502f2005c03b87af051501de043802502f20e9c0b782151e961bd437b87cf0f1e04347c68c5f008619ea027c199002f1bd437b804f0cf6021c3a48077004a0c4400b843721be247c3b1869900c608544b781211e862db2043c0250e92087c1888087002e235a10fc02525ea08cc33d8699042a082c10f85630dae098210fc21f04661bdc39b81530d32040410a87cf08b20ad408c42338dea1bdc151804f043f123c05842158dea1bdc10a804f0546066210ac77d0cf5082e105867b0dee1bd4027802c84172c1c013802502e2087c436887b0eca1dfc105835302f24fe47c68b5907f60dec597420b805a018c012877f075605443be821504162a8a10fc7630eca1dfc012821e804f0c44013421f97722d1c5519313239a2cbc18b8f8d02f213d453e4215805a1d941cf8c0106f21df43b1877f004a1b740318b2f160e2ee45a38aa306320e5c464420f88d60c720d3c0a30f75034613580d080431bdc01040e581ca069a08ec11d228907ce0518c4c83c7028c915405f80be384a0e4c0a318b106f61ec87d323a5065e23787588327099c0f9418d80660fda000c609000105a6404811282670fac09941658f9e10ca00fc01f060504de2768b3081b70ef464b40c58f5e031204ac93d0a7a06ea040c5bf07ce24da024c53d02d100361d38049010200342dc82150622111c2b383dd0ede235c0cb854f055d020646b869b02ae01240068229042a09d400385bb05721f443f986b9061a2dac26092a8801b0e9c0e18095001a235c02484e313190036051827518b24d1c0f3808101b6012404a80a318b2068c40686c1000e028c13a9257268e07e40d086b907360cc400640db84ea028c8158bff0be632ac19b80950346235c02481f903421b0426d8007001b257c74a8afd1222333c3a18471001a04dc0b28e1c812b235c34d80a3012a036c62c820f023f178c9bc40dba562025646b869b0d561ae407e8095197e468c5ef40958d72028c13a8c59268e079c0408bde80930124051823300c6047a026c6bb01b5012635c83110092025403187d111ae1a6c0518275045a079c0f28c05025e2bcc62d856728ea12ec25c820f07d2068c026411f8d72012608f80a304ea0c441ee81e9009208b208fc0a3182655ac62d80a3046600f4300956b182602ac05183530d5609d40fc81a101fa0e6c238811f1d16427c81384a9214d05c618a817082fb1f2c5e84171831a0e92059c1c9080e0864140408b9e6205f203fc25702e24cec13d4051837a010602881c104fe0c440d580410366056c10f4041862206ac13f805106e20fec43d886d110621e443f8861057209ec020807f0b3a16e40b881cf26764c4c8e6892f04ae07bc18b8c91048501060e0827f0dba020c012804104a61ee412191a103de0c649e4407f857209ec18881ab00a2)))) (q (q (ReplayFast.packedGroup 6 0x3644239807d14f6003c525404188be154c05f403f805211e400386b9010200a4006852321be0de42208013003609cc1868063000a00fc3fd8801115e22044a18c25176a4a7c568403f818e004c006801b04e60c34a36811480471ae4a5f8013003609cc00186ab1c760fec159888300460cfc40180d31a4e20e2014c47d00c9008e00186ab1e2e504c19f401b80a2003412a830d04ae008c0098311003647f414a815721bd006e0d98171108e21ec68c840107f605cc3e5837904a60094125801a804700341868023057209ec12a825729da525424a8849281e21bc03f40238052055c011887b108e0c3412b91fd052a014486f4029801a0952011c17300261f1c94283fd061e092c13f4013862200345ab8311061a2af400987fb115e211c1888b530d2a03e4a4a82f123fa34ac94f92d1058e12540d5800d11ae11a41888b5301a6017400186250d6a1aec18886b90d562cf45b0927d1cb24a746d0915f029a27d49f388f50fbe114c2a1893680270c445a981c701a60344975826f14d200a4549400f8d2a4a7c24f82f0801b003418881ab0d7213b4003806506220c340098079001a008c04080d316ce003c71682db05b234bc2f5928302b1003e186800d06221ae455e80f109da001c009807900ca008c5b3800f16ca034c04082c70d6a1aec15c826302e22a4c38292c10ffe1fec3fe8919108e205c42182ef05e20a543ca90df06f22bbc17587310dba0d347bc85908047018c5b3400d80f2004c2768007061a00fc020800d159e2abc06980f1004600145ea876900162a1c1bc8383006a2cea011c04104e6004c006807901a60c3456792c10ffe203c1418b4d09da019401f8aaf000e1ad435d808717aa008c543807d08ee11cc7368e271675021e0208013001a01e41868acf01e20c44a3e92ba801b010401f807909da001c1868311001e00345448aad01e21f2c95d400d808213b40038311001e055c0068570808300fc00984ed02e606cc032800d02ea0102006c063061a1aec00680a304ea00d40f9813121be063c3c08c5e807f07e464b807901ae021c2768065192e001c35c830d0d6a1aec1888391165634bc1268d91009a154c260803f03a20a02043c4ed0d720194003830d0d6a068c95480bb023e0b72040c39103464aa203cc01309da001c186831100062d4c03c8a9f02e2021c1018ac3174a2004067800f110234d45d1872b07f501e6188830d09da001c009809100f2003401a90df27220202048ca7716a6080c5d2800f0ed22e8a009c4ed000e0c34188868916a6004c1b88a77250a220c401820303da2b0a009c3110d122d4c3e384ed061a02540098379001a05c404883fe812b1a2403c83110ee613b400386b90152003404a40a98d1201e4188877309da001c35c830d21be020407d8035012b0f9464b8345165501e6276806480a30de4028407385760a62038cd4f1ca901be5d28203033e059a032c2bf00c900763008e3b037639b44c087291269000e35c800300e6000c15f807109da00748c080b100de01e423486b90d560c4418694bf0072526c04a90d5085e224c446883711fa02a477f8f5d0d86199c3458773276e046c9ce83411ed63b9c1138f67040e21649b38f62815301c4234842f111a23f4444889508260c445a98003056613b400e91810d721aac1748e7d1fee412c14392d300aa02a43338061019a125c3ee868b03c2060c49440b1890601c203cc00306f201bc188830d016101be03786b90e8501be03884ed00dd01c635c830d00f2325c0388079061a0c44001837901632a7c5a9826d07f602464418803010f080c56183451a4d01e618680030d7201cc00688d7012a04da039c03b007901c63a190c50039000e03986ab00e203f407190df00061ae43a180792192021c697407980e6000c35c82cb115101ce35c80030e86038c86f80c71b1d01c60398071000501ce27680030d721d0c037d181003b1ae452c400381c601cc23488d70d720c445a9830d00e6004c03c8a77000617dc00e400394ee11a486f801301f601bc31d846509c61c7c0ce804d012202541b6800311aa0d4c75281ad19450256a4d8d9114b102461408c97015a07541c84079861a01cc23490df0d72020407d806f0c76119403c81492a8e4582040c69b0d72004c82180810146265427582e5218a24ea040cc971c1501e635c830d062201cc23490df01f601bc31d8465127e052438f9547009a1a6c04082630ec60f6c2de8078810305aca4d407380e6437c00986b9061a1aec35a916101023bfc7a886c3007a0cec1a38a5917c636447958141009a0da44dd408186222d4c186807321be004c35c90c300721ae4a5f82950d560ba42178889111a0b9c44a88fd20124314825866700c24fac345875729361f1c6c8804d0e0a21445614073a1be0c34188806316a60cac64b80c7000e13b414a80050d761ad4048947d010201cc028408196a613b400986b901020e3401a8a768123064c5c64081856226dc2f08561014609d40408ad910ae338a043c6ab00e203f4071830d0d723a2c3a190c5233501c635c80e3058a0c343a184ed05c219cc8eb804d0be601ac06d803c80b301647518e4522423a12030c4c71d31016602c8e4501563e9c7424059884602747518e711c8a3a14055805905ea4db41db8e8f068208bc2e78ead00e23aa202cce451ce2) (q (ReplayFast.packedGroup 6 0x74080800301220bec0339571081200543d78c5f0e2a1bf200ac0430006094400e800f056a04041598091081212841e9814f05f6019cab8825f06e603da001c00f056a0acc00e88f3002a02e445a80470132000c3d787a50efe23a43b783dc80070404001806d0f0a19ec169406d894202bc39b8904808f0acc03440158086003c15a82b3003a23cc07d823b017a0054026847b0dfa49a40fe82190e821cdc12e89f11e2e00fc25388e91b420f74013852b200a0cec1748f268087003c00e8789025a47ea007c2b50566007408088f31d0e3c5475280b92362325c0238353035a01341558995014a09d491885f50322010c00790cd019a02fc001867b01da02ba021cf1500d2325a00ec0b711e601bc15a8e6d056e03ec1bc806313d6026404280bf0376296400e8f15007e04140a094510086040c4c0806d0f6a296a036c7cf0d3a02cc0364103807e3c546768543034e1ed41f287cf14b901be47982b714b2007407d837903763c5420482b5061239b401f81050282129c081866f00ca01bc2698981105603668be8268808703ec1bc8f15007e129c082401d856e0ad44798a59037624f407d834b06f2450c23d804303460072021d14311e6363c0dd80811e2e010c1da40b781720b848d88dd101b202dc023803b01de026401f8113066a21a40fd40ef8812039e01f84a7022502de05c91b1008e02da06cc0b92362011c8af80b78566041a034d57100d1024e049833d068e405a049cfa906763dfa046c297007e085c07780e721e655c408e81410dfa452203fc07f07a6325a03fcc9703d201fc1ca8309081a0f2417089bb2862234a03fcc97061207a44b887a5079e4bb43d381431896023404980b717b60cb401f8c9f01b2281403f4093992e07a44b887a5079e0c2497685f30286024c64b830903d225c43d283cf25da312c0468c9f020f2dc401f408d8fa60f543b2808d0f19020e041932a809b29dc342804c81ff0024a07403f820e00fa07ec48f003503e69a693c90e6618942e24059891e0162032c2fd00c90306402805519f1027e13b8fed1725023e23c879280ff044c1ac8be080932ae4525837d157500de58989591509003681a895b1ded002600480c100c600340a38dd10016137c03c933d006e15942b0804900fe003c07e407f8f0a1dc2024c00d1ba2030403180090016137c99e82e125b60cc4024403780120304006800b1ba2018c26f933d00f20b8419592db006e22d41988c6d0472012201bc17500123a92006c0c100c6002407c800d04b207940f381eb011e24e403f83071d8e03fa006c00d01f2030400492db0216027c2b08037014609d4920822d0f12002c3c390bd1dda01e4500811282170304031800901fe44bc00540ff82ea03ee1598e3a81f3030400480f9001601e473040c18182003c07f40c187b206f43e98279178617a407d80c111d208ac0e487c081ff0f6496c85f1037a1f4c13c8c61018208c2004c8b90012481207ec01703c615aa024d32b240a0b2c8f380a103f211a40058dd109be03ec0318079225e4cf40898295004a2bbc5898adb237a0c044b1809d0092420a07dc3d90fa606f45e189ae81f30de4110817481db128439040eb95021a0c06240e982220312072c0c901da3192071c27107fe21fc40781b7022d036e1c681870f724d549a581d681af057c1c384108007000c10f40d1800605f2066c0032a3903160018bbc805b000c01640c38006052a05fc00307c102c60018a468153000c1eb409980060f1204ac00306a9024600183b8810f000c1d6408580060e4a03fc003071101f600181c480f3000c1ba406f80060992035c00328dd01a600191e880cb000c354406380060a7202ec0031761015e0018bc680a3000c555404d80062a0a020c003042500fe0018b10806b000c5b1402980062d22011c00317a1006e00181288027000c5e9400f8006004c0cc84df0252003c00682a7002e123c00d816f088e102c19c856a8037000c009819909be136c094800f001a1e2414e9139060e496490e88b903be111c1474013801a1e0c250880d0bc6005c37f400f8f061e2400791d3192e1e244798f14801f1e2410d84351e29003600184dd0331002e0018198800f0d8404c400581d64a0407240038036004c006830d0006031c031800528da518c9484003801600a40078469000e006c00980030d721aac4c08e3b091e120c3118e6d297e00e478b805727ce292447a88f911f6034c3ef87f5106e239c042835f070e1254a6b8e1c801700a400784690036004c006830d06f20afc0058035090600e401140358052055c7438e6d00760162014c157001e006c009800d061a1aec01488d526da4bb464b82e1065601340f485f300160de486f806b18be036c1b48c28801751b40054029858e004c00d8273001a0c3401a802907f500d6186801b001a51b41bc90df052a003c241830d218a0b1c2348013003609cc0068003007e010408a80cf153e01bc0ba82b9006a08da020c7fb108e059a01fc03904e6034c70e92d7022a1fec42382ef158e2b3c13980d3022a1fec4578ad518e64aec1af87890f2a12fc7a983bb09b100a6a36888310f6200c423811501a6059a007c00d11ad002e0638063000a002ca2e8c64800f006c006830d0d6a1aec220802908f2148c00390df007e0b1c0348041088e51b4062804d11aa) (ReplayFast.packedGroup 6 0x3e1848043001e3c5400d827900060c9c05187c109ce0b740a085f3066a0e5492c400f80360f4c007840904f206bc01f84030006123c184816f05b2044c05187c0801f0c24022803f07a6100c204804304f2000c228833f001e06ec054834b09a624f49888351003611a4247850d058a11fc4c040458612040400180fd0129010e18482e100fe4db40468009007e01a420183a3072a0b44021400980360024ab882c100b60c241ec80210fa6000c241800b0ad61a8c6db808300be01148f5400980120164031406180c6006c030806d00124b6c17b82f9010d01b601690730f9a007c948824500561a140378a9e80c3018c039802d20e625dc43d886d110622dc3e681a100360bb400180e301ca01ec03a806d01fe01dc9b1920b248e208417386230ad601845a5928f17990186220887b10da21fc43081a108d2150c9f9843d269a22644528061251e2c5c84891b280ef25dc43d886d10fe218446687cd00c60bb400189d713a62ecc5a28baf0e66473494786410c8a0c5c16780db175a46cc596818501f200aa036c02d003e4d8c0368aa080e7006c001812280db00b483987cd003e4a44122806f00550166047800a805b010400d81ab00da157c0168059048501b60d587cd0342094c1c6897710fe073c2b5803f10b606ac129838d03420dc4031815f0dca25ec1a7841703dd016606b803e80a705c400f80630036000c029837900da031402c8071225e0b1c1758a7d0aca15840e6801d177e073c5ac8bb7007e0d4c1a6888480db014c0b8801f0036013c53485650ac207341cd8b65007e2c7c372816312fa03841a98b3d07ca1e2400e81951e3a156a027c063003605c40368379003e11a417683fb10fe23344308073009a15942b0839b00462f2459c9363009d01ce00d804d06f215841cd803f28b61efa036c379038206ac2b285610736094c01f83630f7d014e0b8801f003601cc03b806d038206ac2b285610f9a1004129824310fe220c38388cd103a014c11f83f31a01014e0d58401110620741298d47037207640b0805280db01dc0928077003e05c4039801b26c61f34200887f1106233440e806d14f615942b08bb3175a1c1c9488241048a2acc943820080ef007c00d804d008200d42b280d100da567402e4073818a01b4038c1cf16b24d8c5d5406d80c6006c2478003225e12345694059908a220493b8b58803f376c00d801f00ee033c0e081710aca0c8c2b080d501960164029824280b3007c03b80cf0382031c0e6803f02c624f400e835280a71c1c00d8469008206ac14d828924ee21fc466818900a60fcc02c4053a51a0224029854a803f007c06991c2803f006c241810f0342006c23c806d0366007c037c15b007d007ea5f80c7066605e4031801b08d20bb4001801f17ae30e477c406d80c6006c23c80c7091e00e4a5f8003058a11a417680ab00da0ccc217888922ca06cc0378325083201c40398bd91cd601f66528e7680e70ba472b406f891e05e406382e9180d01b61748e7480cf120c79e406580760b12023c00308e6450c06080468097000c023cd8b1fe1010e37e895e803f3b741748f76803b018c17b8c77088d00560318209027500460018a59000a0cfa007c1051c75001603182ed0c4a4c02001c00308f2006a001c0150006002c269879300c60acc15b82b5001e00740218011018610246c8824d07aa0edc3ba803f234200140b4801f2342006c24185c309c2293c045401f807e0acc00a831f003630cc24185c309c2293c82a8dda800b005400584d300061e4c15982b7056a003c00e801b00220edc0618063081209346c88775234200fc1ea8043008e1edc18290f7003e4a5c6b391470906027c0028092808f13ac2228c9f249d004600187930566018c008804709d602ec12c8251249e522c90c840f0bc61f5c215404780061e4c00e8011054a005415990eb056a010c0ee80630f520a8c207861904fa01340d6803f02f2333c27a8a9e802300540018793056643ac15b949b00860074031810705321ca402384eb0f521ec433890f7081e0f2c008827d1905011e6b78725007e0c8c1a48ef28087007400187930566018c00a95710dd6050c1e989710282312c3d484eb249e0d5c2f1804b00e631cc5cb400f9cda260471d8a59001e20ac06c81ba803b000c6b080dd09d50056021801d1b92011c03f840308ea325c8af9571002a0274841843b0a7201f2023c06305f6011a00ec2b3003a0194046806700fe4fdc60093ff0732446a033c3cd007d0196031801d02020ad44f58047817e000c04340439a86007674582b3003a041c046806305ea0adc04c8003027e041c04680a1044a028c75288f1211e26dc6078004803b0ad415b82b30006010c03180bf01220aa417a8c97044608a445a801d028a039c3d28e8b003a19e430d94250f5603a2021c3090086049c27282b3011a0b8407740438566023400e8407081201fc1848043015a0d9c4b68a008087457c10882b3011a007420388e500fe02d40fb82b708120f0c00180430f6245ec2c94043811a007403f8a01055a0da4057861b06150076089803e802b0de403440038016007415a88f30006325c07d84d3001e136c4c0400f820202047368a590c4620ac44f87df0fee23d443e893d24d252fc01c803f0c9e0e2c9e24003800619bc31a84dd00c9000e00782b50566))) (q (ReplayFast.packedGroup 5 0x3c3a017c00f00c60bb412482e90066000c1498d4508f23c32014c03f00c6296417c83bf276e1cfc08d83430dfa1272013c03d0492012a00ec0130006003c24782c500c60bb42348019007a092476080df06a62f646f390668033000c24780648027000c24782c50156004c01d82e9001e018c1768003091e394c72084791c96083c34283208027000c007848f058a018c17684691cd600ec71f895b111211e48b2807c801715940d0800f00c60bb4001848f08d2002c00e82d30026028c13a805f0b520b0401f83dd003200f44af80ab005e03040d78ec08027003c031800b00e60684009401d801e018c005807303420024009c05f00a6009a005c00324b2070c0e88013001e018c0d281090015004e00780130342014c013803f039a018c001912f0212007422383c112bd009e00781a11526007c01340138342003c001848f02de16a40048013003a007c02980791526009e027807100a1004e2b2800f0006123c0b792f3007e16a43b28009073607440e681010342018c1768469264a41ec8208c97008d003e020800f091e11a402180130e46197c2b283a3004e00a401b8173008a2d34067815d00fe000c1d9803f02f20df471e8ed304b63b9a01bc021004a005c71b83d507662c5c1be8a648053004c1d183090aca197c020800f00522b3c00b8e3700920eca014c04300261c8c02c83a30aca197c0208037001e013402b83b301e205cc01280171c6e0df40f7401380860104184802900b62b3c0b98d650025016e01b805b0ad5015e16480690f321a44099818700ad01a616481db00060bc40d8884903022ccc437839506de0c5c1d8405b808600a40ed8309001e00fc02d8acd054201641918bbf040a058c40a405b86120e844a3806900b6026c0218029001e00fc64b81bb0dca03145648d65039d01a6001848f02dd00a602d80290d0a2d0a02dc07f0086010401b8003091e11a42b581a1074219b40b9801317aa2f040678685007e16a437281631e1e3cec72a80e10d020dfc02a81bf1676125c1b7817b1ea5010e007804280830104007868300a10106020826b049d010634486870d060104067805b004600dc02b87070f8a003c01f86e300d2013405881870716462a034c03f0ee6000c2478469034216a406285af02c603840dc808d10323c3c72a88c700aa125c2a0405f8006496202dc003091e197c1d182c480b309ac1b2856504a50116543856517a900de0078037008701443428a9e806f158402685610abe003c01b8bbf0006010c9848b2f070a0eca021c40301ea00fa01bc561001e057401b83b308060ca201bc00306f24c242b0855f1baa00da016c02d0381) (q (ReplayFast.packedGroup 4 0x140098287001e018c176848f08d2120c73a803921aa3bd402a880510723784312883f22ca20ec33e80c9113a1fd440587eb11ea11e4006841527e623ac3f085430d7a04d42889039032e04ac29440138006120c7f940058002000c1748013000a120c7854005801e018c00082e90c1a004c00c82f9000e000c24782c5001611a42418e4921aa001439182d307ba0ea41df82d5089a0c6a00cc4831e2d004e00c80078002000c04b82e9000e3c247459062800f123c0558001012e00c4174803d0c02000c00782c50016018c1768469100a00148b28723105a0a4c1d480671d163b0c03182f91d16037c171835305a6327c84f800724ea1bea000c00f00c60bb40018013003a000401e82491fe1000600e80130c16000c007848f058a002c03182ed08d2000402a8249004e0bdc17c83e507ba0efc01d81e90eee3bfc1a884430319009e007806305da004c0058003091e0b1400e8001049200ec52c40018076000c775833f003e018c17c82f705ce000c668837907ba0efc9db81e905aa1cfc3bb8fef004e3db400086fd1ff1009e39f842306f2000c0a886fd08320dac30d8ff91fea060418d87790a6e1f0c075802b16b90076009860b0006003c24782c500c60bb417482e5003a009c01482491e060be401783bf276e1cfc78283430dfa) (ReplayFast.packedGroup 3 0x1b0002002464b8001001e000c241848d24b252fc002800b000e01ac5b280610045002e005804c800f000c007925909061234a5f800508f2000400580090502018c24784690ad6001c039912f02121a9c04780bb086a07d405680a7053d001e026856b0a86002400f8379005a0dc403182ed0006001c01a8a9316b22d5c0ae911927e63c2419f80151da5001e004801f00c23194079805c800b0004004800f0582007c0058281091e11a4391855f0f9e00940108017073a1cf40bc817f002244aa000c48d0006123c1628007000a003401d8000801b379c82b40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35644 : (runProg 6 (evenMask 217) (s35644,get4 s35644 0) p35644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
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
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h48 h54 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35644 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R Z7192 u82 82),(R u1 Z4 1)⟩,⟨(R Z692 u30 30),Z4733,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5966,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6588,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩⟩,⟨⟨Z163,Z3617,(R Z7423 u30 30),Z163⟩,⟨(R Z810 u112 112),(R Z5041 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 Z1853 108),Z6091,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6764,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R Z7702 u30 30),(R u79 Z340 79)⟩,⟨Z1167,(R (R Z5559 u90 90) u106 106),Z1167,Z1167⟩,⟨Z2083,(R Z6218 u82 82),Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6916 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z512,(R (R Z4393 u90 90) u106 106),Z512,Z512⟩,⟨Z1400,(R (R Z5783 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2326,Z6428,Z2326,Z2326⟩,⟨Z3213,(R Z7050 u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7234 u82 82),(R u65 Z29 65)⟩,⟨Z713,(R (R Z4845 u48 48) u112 112),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5999,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z189,Z3661,(R Z7567 u30 30),Z189⟩,⟨(R Z940 u20 20),(R (R Z5168 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1886,Z6123,Z1886,Z1886⟩,⟨(R u127 Z2847 127),(R Z6818 u30 30),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3866,Z7755,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1247,Z5606,Z1247,Z1247⟩,⟨(R Z2130 u106 106),(R Z6252 u30 30),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6959,Z3068,Z3068⟩⟩,⟨⟨Z565,(R (R Z4456 u48 48) u112 112),Z565,Z565⟩,⟨(R u84 Z1437 84),(R (R (R Z5811 u48 48) u102 102) u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2354,Z6472,Z2354,Z2354⟩,⟨(R u63 Z3244 63),(R Z7096 u30 30),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R Z7261 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z732 15),Z4911,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,(R Z6035 u82 82),Z1765,Z1765⟩,⟨Z2652,Z6715,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7604,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5469 u48 48) u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z6844,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4004,Z7850,(R u65 Z440 65)⟩,⟨Z1296,(R (R Z5673 u102 102) u106 106),Z1296,Z1296⟩,⟨(R Z2162 u44 44),Z6284,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6986 u30 30),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4576 u48 48) u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1490,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1490,Z1490⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6504 u30 30),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3263 127),(R Z7122 u30 30),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7333,(R u65 Z116 65)⟩,⟨(R u79 Z752 79),(R (R Z4987 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z6062,Z1813,Z1813⟩,⟨Z2694,Z6739,Z2694,Z2694⟩⟩,⟨⟨(R Z295 u102 102),Z3746,Z7646,(R Z295 u102 102)⟩,⟨Z1075,(R Z5521 u90 90),Z1075,Z1075⟩,⟨(R u104 Z2009 104),(R Z6186 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,Z6893,Z2977,Z2977⟩⟩,⟨⟨Z477,(R Z4156 u102 102),Z477,Z477⟩,⟨Z1371,(R (R Z5743 u48 48) u112 112),Z1371,Z1371⟩,⟨(R u108 Z2277 108),Z6334,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3152 127),Z7023,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1550 u86 86),Z5891,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),Z6554,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7199 u82 82),(R u1 Z12 1)⟩,⟨(R Z697 u30 30),(R Z4754 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u88 Z1647 88),Z5972,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6599,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩⟩,⟨⟨Z172,Z3632,Z7433,Z172⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5098 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1858 108),Z6100,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6783,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3832,(R Z7719 u30 30),(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5569 u90 90) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2089,(R Z6223 u82 82),Z2089,Z2089⟩,⟨(R u63 Z3025 63),(R Z6921 u30 30),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4404 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1407,(R Z5791 u102 102),Z1407,Z1407⟩,⟨Z2330,Z6440,Z2330,Z2330⟩,⟨Z3222,Z7058,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R (R Z7239 u30 30) u82 82),(R u65 Z34 65)⟩,⟨Z717,(R (R Z4864 u48 48) u112 112),Z717,Z717⟩,⟨Z1730,Z6008,Z1730,Z1730⟩,⟨(R u49 Z2610 49),Z6670,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,(R Z7580 u30 30),(R u1 Z201 1)⟩,⟨(R u84 Z950 84),(R (R Z5183 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R Z6128 u30 30),Z1894,Z1894⟩,⟨Z2855,Z6825,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),Z3876,Z7765,(R u88 Z393 88)⟩,⟨Z1259,(R (R (R Z5621 u48 48) u102 102) u112 112),Z1259,Z1259⟩,⟨Z2135,Z6258,Z2135,Z2135⟩,⟨Z3086,Z6967,Z3086,Z3086⟩⟩,⟨⟨Z576,(R Z4478 u102 102),Z576,Z576⟩,⟨(R Z1443 u90 90),(R Z5817 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2358,Z6483,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7103,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R Z7268 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z739 15),(R Z4952 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,Z6040,Z1782,Z1782⟩,⟨Z2668,Z6721,Z2668,Z2668⟩⟩,⟨⟨(R u22 Z250 22),Z3713,Z7620,(R u22 Z250 22)⟩,⟨(R u22 Z1025 22),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u54 Z1941 54),Z6159,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u49 Z2932 49),Z6873,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4033 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1303,(R (R Z5702 u48 48) u112 112),Z1303,Z1303⟩,⟨(R Z2212 u44 44),Z6302,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3113 108),Z6992,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4604 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1494,(R (R Z5858 u48 48) u112 112),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6520 u30 30),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,Z7353,(R u65 Z127 65)⟩,⟨(R u15 Z759 15),(R (R Z5008 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,Z6067,Z1818,Z1818⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6747,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3765,Z7657,(R (R Z299 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R Z5532 u90 90),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2016,(R Z6194 u82 82),Z2016,Z2016⟩,⟨Z2986,Z6900,Z2986,Z2986⟩⟩,⟨⟨Z482,Z4188,Z482,Z482⟩,⟨Z1382,(R (R Z5754 u102 102) u106 106),Z1382,Z1382⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),Z6346,(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨(R u127 Z3163 127),Z7033,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5938,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6559,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z7217 u82 82),(R u65 Z20 65)⟩,⟨Z705,(R (R Z4764 u48 48) u112 112),Z705,Z705⟩,⟨Z1659,(R Z5987 u30 30),Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6615,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z178,Z3639,(R Z7441 u30 30),Z178⟩,⟨(R u22 Z882 22),(R (R Z5123 u48 48) u112 112),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u104 Z1863 104),Z6106,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),(R Z6807 u30 30),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,Z3849,(R Z7729 u30 30),Z364⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2099,(R Z6232 u82 82),Z2099,Z2099⟩,⟨(R u127 Z3049 127),Z6933,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4418 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1418 u20 20),(R (R Z5797 u102 102) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2341,(R Z6452 u30 30),Z2341,Z2341⟩,⟨(R Z3228 u118 118),Z7067,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R (R Z7245 u30 30) u82 82),(R u1 Z38 1)⟩,⟨Z721,(R Z4874 u102 102),Z721,Z721⟩,⟨Z1736,Z6019,Z1736,Z1736⟩,⟨(R u113 Z2624 113),Z6692,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,Z7588,(R u1 Z213 1)⟩,⟨Z969,(R Z5418 u90 90),Z969,Z969⟩,⟨Z1912,Z6134,Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6830 u30 30),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3882,Z7795,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1282 u90 90),(R Z5636 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2144,Z6270,Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z6972,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4537 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1468 u30 30),(R (R Z5832 u48 48) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2368,Z6492,Z2368,Z2368⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R Z7282 u82 82),(R u1 Z89 1)⟩,⟨(R u79 Z744 79),(R Z4968 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z6051,Z1788,Z1788⟩,⟨(R Z2672 u20 20),Z6727,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z262,Z3722,Z7631,Z262⟩,⟨Z1037,Z5508,Z1037,Z1037⟩,⟨(R Z1946 u40 40),(R Z6169 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6884 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z6311,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3119,Z6998,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z610 108),(R Z4624 u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1499,(R (R Z5869 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6534,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),Z7134,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z139,Z3593,Z7387,Z139⟩,⟨(R u15 Z764 15),(R (R Z5017 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨(R u113 Z2739 113),(R Z6752 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7684,(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z5540 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2066 104),(R Z6199 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2990,(R Z6905 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z486,(R Z4344 u106 106),Z486,Z486⟩,⟨Z1389,(R Z5760 u102 102),Z1389,Z1389⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),(R Z6408 u30 30),(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨Z3175,(R Z7040 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4696 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5955,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6568,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R (R Z7177 u30 30) u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7224 u82 82),(R u65 Z24 65)⟩,⟨Z709,(R (R Z4819 u90 90) u106 106),Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5992,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6620,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3645,Z7458,(R u84 Z184 84)⟩,⟨Z935,Z5152,Z935,Z935⟩,⟨Z1874,Z6112,Z1874,Z1874⟩,⟨(R u127 Z2837 127),Z6812,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,Z7742,(R (R Z379 u24 24) u40 40)⟩,⟨Z1236,Z5598,Z1236,Z1236⟩,⟨Z2108,Z6244,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z6937,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4430,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R (R Z5801 u102 102) u106 106),Z1427,Z1427⟩,⟨Z2345,Z6459,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7078,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7251 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z727 15),(R (R Z4894 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6030,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6707,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,Z7597,(R u65 Z227 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u102 102),Z6140,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6836 u30 30),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,Z7814,(R u1 Z415 1)⟩,⟨Z1287,(R (R Z5648 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2154,Z6279,Z2154,Z2154⟩,⟨Z3101,Z6979,Z3101,Z3101⟩⟩,⟨⟨(R Z591 u44 44),Z4546,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1479,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1479,Z1479⟩,⟨Z2384,(R Z6498 u30 30),Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7115,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,(R Z7296 u30 30),(R u1 Z100 1)⟩,⟨(R u79 Z748 79),(R Z4976 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z6056,Z1797,Z1797⟩,⟨Z2684,Z6735,Z2684,Z2684⟩⟩,⟨⟨Z269,Z3739,(R Z7640 u30 30),Z269⟩,⟨(R Z1070 u86 86),(R (R Z5514 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2002 u40 40),(R Z6174 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6889,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z469,(R (R Z4108 u48 48) u112 112),Z469,Z469⟩,⟨Z1364,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1364,Z1364⟩,⟨Z2230,Z6320,Z2230,Z2230⟩,⟨(R u63 Z3128 63),Z7010,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4636 u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1542,Z5882,Z1542,Z1542⟩,⟨(R u49 Z2516 49),Z6540,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3299 127),Z7144,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z150,Z3613,Z7413,Z150⟩,⟨(R u79 Z787 79),(R Z5027 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6086,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2750 u118 118),(R Z6756 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7693 u30 30),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6204 u82 82),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3012 u106 106),(R Z6909 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4368,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1394,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1394,Z1394⟩,⟨Z2304,Z6415,Z2304,Z2304⟩,⟨(R u54 Z3194 54),(R Z7044 u82 82),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z671,(R (R Z4712 u48 48) u112 112),Z671,Z671⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6578,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7187 u82 82),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R Z7193 u82 82),(R u1 Z5 1)⟩,⟨(R Z694 u30 30),(R Z4737 u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u88 Z1643 88),Z5967,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),Z6590,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3618,Z7424,(R Z164 u20 20)⟩,⟨Z811,(R (R Z5051 u48 48) u112 112),Z811,Z811⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6092,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6780,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R Z7708 u30 30),(R u79 Z341 79)⟩,⟨Z1168,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1168,Z1168⟩,⟨Z2084,(R Z6219 u82 82),Z2084,Z2084⟩,⟨(R (R Z3017 u90 90) u106 106),Z6917,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4394 u90 90) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1401,(R (R Z5784 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2327,Z6435,Z2327,Z2327⟩,⟨Z3215,(R Z7052 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R Z7235 u82 82),(R u65 Z30 65)⟩,⟨Z714,Z4849,Z714,Z714⟩,⟨Z1712,Z6000,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z6662,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z194,Z3663,Z7575,Z194⟩,⟨(R Z941 u20 20),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1887,Z6124,Z1887,Z1887⟩,⟨(R u127 Z2849 127),Z6819,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3868,Z7756,Z390⟩,⟨Z1248,(R (R Z5613 u48 48) u112 112),Z1248,Z1248⟩,⟨(R Z2131 u106 106),Z6254,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6960 u30 30),Z3071,Z3071⟩⟩,⟨⟨Z567,Z4460,Z567,Z567⟩,⟨(R u84 Z1438 84),(R (R (R Z5812 u48 48) u102 102) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2355,Z6479,Z2355,Z2355⟩,⟨(R u63 Z3247 63),Z7097,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R Z7262 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z734 15),(R Z4912 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1770,(R Z6036 u82 82),Z1770,Z1770⟩,⟨Z2655,Z6716,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7606,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u54 Z1932 54),Z6155,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u49 Z2927 49),Z6847,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1297,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1297,Z1297⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨Z3110,(R Z6988 u30 30),Z3110,Z3110⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4593 u102 102) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1491,(R Z5851 u106 106),Z1491,Z1491⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6511 u30 30),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3264,(R Z7124 u30 30),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R Z7343 u30 30),(R u65 Z117 65)⟩,⟨(R u79 Z753 79),Z4989,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,Z6063,Z1814,Z1814⟩,⟨Z2700,Z6742,Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3747,Z7648,(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),(R Z5522 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2010 104),(R Z6188 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,Z6895,Z2978,Z2978⟩⟩,⟨⟨Z478,(R Z4164 u106 106),Z478,Z478⟩,⟨Z1375,(R (R Z5747 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u108 Z2278 108),Z6336,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3153 127),Z7024,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5915,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7160,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R Z7201 u82 82),(R u1 Z15 1)⟩,⟨Z702,Z4757,Z702,Z702⟩,⟨(R u88 Z1649 88),Z5979,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6600,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩⟩,⟨⟨(R u84 Z173 84),Z3633,(R Z7434 u30 30),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5105 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1859 108),(R Z6102 u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u54 Z2774 54),Z6784,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨Z349,Z3842,(R Z7720 u30 30),Z349⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5572 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2090,(R Z6224 u82 82),Z2090,Z2090⟩,⟨(R u63 Z3035 63),Z6922,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4406 u48 48) u90 90) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1410,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1410,Z1410⟩,⟨Z2338,Z6446,Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z7059,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R (R Z7240 u30 30) u82 82),Z35⟩,⟨Z718,Z4866,Z718,Z718⟩,⟨Z1733,Z6015,Z1733,Z1733⟩,⟨(R u113 Z2621 113),Z6671,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3670,(R Z7584 u30 30),(R u1 Z206 1)⟩,⟨(R u84 Z951 84),(R (R Z5187 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1896,Z6130,Z1896,Z1896⟩,⟨Z2859,Z6826,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z394 104),Z3879,Z7767,(R u104 Z394 104)⟩,⟨Z1260,(R Z5623 u102 102),Z1260,Z1260⟩,⟨Z2141,Z6260,Z2141,Z2141⟩,⟨Z3089,Z6968,Z3089,Z3089⟩⟩,⟨⟨Z577,(R (R Z4498 u48 48) u112 112),Z577,Z577⟩,⟨Z1447,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1447,Z1447⟩,⟨Z2365,Z6484,Z2365,Z2365⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,(R Z7269 u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z741 15),(R (R Z4962 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,Z6042,Z1783,Z1783⟩,⟨(R Z2669 u20 20),Z6722,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u22 Z255 22),Z3718,Z7622,(R u22 Z255 22)⟩,⟨(R u22 Z1026 22),(R (R Z5503 u48 48) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1942,Z6160,Z1942,Z1942⟩,⟨(R u113 Z2940 113),Z6878,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4034 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,(R (R Z5703 u48 48) u112 112),Z1304,Z1304⟩,⟨(R Z2214 u44 44),Z6304,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3114 108),Z6993,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1495,(R (R Z5859 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6524 u30 30),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z7129,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,Z7356,(R u65 Z128 65)⟩,⟨(R u15 Z760 15),Z5010,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z6068,Z1821,Z1821⟩,⟨(R u49 Z2712 49),(R Z6748 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z300,Z3767,Z7663,Z300⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R Z5533 u90 90) u102 102),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2029,(R Z6195 u82 82),Z2029,Z2029⟩,⟨Z2987,(R Z6901 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z483,(R Z4315 u90 90),Z483,Z483⟩,⟨Z1383,(R Z5756 u102 102),Z1383,Z1383⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6347,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u127 Z3164 127),Z7035,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4680 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5942,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6560,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R Z7218 u82 82),(R u65 Z21 65)⟩,⟨Z706,(R (R Z4809 u48 48) u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5988 u30 30),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6616,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,Z7444,(R u84 Z179 84)⟩,⟨(R Z888 u20 20),(R (R Z5144 u48 48) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1864 108),Z6107,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2820 63),Z6808,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3854,(R Z7731 u30 30),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2104,Z6236,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6934,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4420 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1420 u20 20),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R Z3229 u118 118),Z7069,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R (R Z7247 u30 30) u82 82),(R u1 Z39 1)⟩,⟨Z722,(R (R Z4879 u48 48) u112 112),Z722,Z722⟩,⟨Z1737,Z6026,Z1737,Z1737⟩,⟨(R u113 Z2632 113),Z6699,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,Z7593,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5419 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1918 u102 102),Z6135,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),(R Z6831 u30 30),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3883,Z7804,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1283 u90 90),(R (R Z5639 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2145,Z6271,Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z6973,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4538 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1470 u30 30),(R (R Z5833 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2369 u48 48),(R Z6494 u30 30),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3553,(R Z7287 u82 82),(R u1 Z90 1)⟩,⟨(R u79 Z745 79),(R Z4969 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,Z6052,Z1789,Z1789⟩,⟨(R Z2673 u20 20),Z6728,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u22 Z263 22),Z3724,(R Z7633 u30 30),(R u22 Z263 22)⟩,⟨Z1063,(R Z5509 u90 90),Z1063,Z1063⟩,⟨Z1977,(R Z6170 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6885,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,⟨Z1343,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1343,Z1343⟩,⟨(R u108 Z2223 108),Z6312,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3124,Z7000,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4633 u48 48) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1529,(R (R Z5870 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6535,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z7136,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z141,Z3594,Z7394,Z141⟩,⟨(R u15 Z766 15),(R (R Z5022 u102 102) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1845 104),Z6078,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),(R (R Z6753 u30 30) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R Z7688 u30 30),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R Z5541 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2075 104),(R Z6200 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2991,(R (R Z6906 u30 30) u82 82),Z2991,Z2991⟩⟩,⟨⟨Z496,(R (R Z4354 u48 48) u112 112),Z496,Z496⟩,⟨Z1390,(R Z5761 u106 106),Z1390,Z1390⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3177,(R Z7041 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5956,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6570,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7178 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7226 u82 82),(R u65 Z25 65)⟩,⟨Z710,(R (R (R Z4822 u48 48) u90 90) u112 112),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5995,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6627,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z185,Z3647,Z7467,Z185⟩,⟨Z937,(R (R Z5153 u48 48) u112 112),Z937,Z937⟩,⟨Z1879,Z6119,Z1879,Z1879⟩,⟨(R u127 Z2840 127),Z6814,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z380,Z3861,Z7744,Z380⟩,⟨Z1238,(R Z5599 u102 102),Z1238,Z1238⟩,⟨Z2109,Z6246,Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z6942,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4432,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1428 84),(R Z5802 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,Z6460,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7079,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7253 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z728 15),(R (R Z4898 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),Z6031,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z6708,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,Z7599,(R u65 Z232 65)⟩,⟨(R u84 Z1005 84),(R (R Z5439 u48 48) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1923,Z6146,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6838 u30 30),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3992,Z7837,(R u1 Z426 1)⟩,⟨Z1290,(R (R Z5649 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2155,Z6280,Z2155,Z2155⟩,⟨(R u108 Z3105 108),Z6981,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z593,(R Z4553 u102 102),Z593,Z593⟩,⟨Z1480,(R Z5846 u106 106),Z1480,Z1480⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6499 u30 30),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z7117,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7297,(R u1 Z103 1)⟩,⟨(R u79 Z749 79),(R Z4977 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z6058 u30 30),Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6736,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z275,Z3741,(R Z7642 u30 30),Z275⟩,⟨(R Z1071 u86 86),(R (R (R Z5517 u48 48) u90 90) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2004 104),(R Z6176 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R Z6890 u30 30),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,⟨Z1366,(R Z5736 u106 106),Z1366,Z1366⟩,⟨Z2235,Z6326,Z2235,Z2235⟩,⟨(R u63 Z3137 63),Z7012,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4652 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5886 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2517 49),Z6546,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3316 u112 112),Z7146,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z152,Z3614,Z7414,Z152⟩,⟨(R u79 Z789 79),(R (R Z5032 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1850 104),Z6087,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u54 Z2756 54),(R Z6760 u82 82),(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨(R u79 Z328 79),Z3800,(R Z7694 u30 30),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6210 u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z3013 u90 90),(R Z6911 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4372 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1395,Z5774,Z1395,Z1395⟩,⟨Z2314,Z6416,Z2314,Z2314⟩,⟨(R Z3200 u30 30),(R Z7045 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z676,(R (R Z4716 u48 48) u112 112),Z676,Z676⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5962 u82 82),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2538 113),Z6579,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7189 u82 82),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7196 u82 82),(R u1 Z9 1)⟩,⟨(R Z695 u30 30),(R Z4744 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1645,Z5968,Z1645,Z1645⟩,⟨(R u49 Z2544 49),Z6591,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3619,Z7428,(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5052 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1856 104),Z6098,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6781,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7709 u30 30),(R u79 Z343 79)⟩,⟨Z1171,(R (R Z5567 u90 90) u106 106),Z1171,Z1171⟩,⟨Z2086,(R Z6220 u82 82),Z2086,Z2086⟩,⟨Z3018,Z6919,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R Z4400 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R (R Z5785 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2328,Z6436,Z2328,Z2328⟩,⟨Z3216,Z7056,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R Z7237 u82 82),(R u65 Z31 65)⟩,⟨Z715,(R (R Z4855 u48 48) u112 112),Z715,Z715⟩,⟨Z1723,Z6006,Z1723,Z1723⟩,⟨(R u49 Z2598 49),Z6663,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,Z7577,(R u1 Z195 1)⟩,⟨(R u84 Z948 84),(R Z5175 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1892,(R Z6126 u30 30),Z1892,Z1892⟩,⟨(R u127 Z2850 127),Z6820,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3874,Z7758,(R u88 Z391 88)⟩,⟨Z1256,Z5615,Z1256,Z1256⟩,⟨(R Z2133 u106 106),Z6255,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z6961,Z3073,Z3073⟩⟩,⟨⟨Z568,Z4462,Z568,Z568⟩,⟨Z1439,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1439,Z1439⟩,⟨Z2356,Z6480,Z2356,Z2356⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R Z7264 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z735 15),(R (R Z4917 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1773,Z6038,Z1773,Z1773⟩,⟨Z2658,Z6719,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3706,Z7609,Z244⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5479 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1933,Z6156,Z1933,Z1933⟩,⟨(R u49 Z2929 49),Z6852,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4024 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1298,(R (R Z5683 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2203,Z6292,Z2203,Z2203⟩,⟨(R u108 Z3111 108),(R Z6989 u30 30),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z602,(R (R Z4596 u102 102) u106 106),Z602,Z602⟩,⟨Z1492,(R (R Z5853 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2401,(R Z6512 u30 30),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R Z7125 u30 30),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7350 u30 30),(R u65 Z118 65)⟩,⟨(R u79 Z754 79),(R (R Z4998 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6744,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3756,Z7649,(R (R Z297 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R (R Z5525 u90 90) u106 106),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R u104 Z2013 104),(R (R Z6190 u30 30) u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2981,Z6897,Z2981,Z2981⟩⟩,⟨⟨Z480,(R (R Z4174 u48 48) u112 112),Z480,Z480⟩,⟨Z1377,(R (R Z5748 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u108 Z2288 108),Z6338,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3154 127),Z7026,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4670 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5918,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6556,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,Z7162,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z7215 u82 82),(R u1 Z18 1)⟩,⟨Z703,Z4758,Z703,Z703⟩,⟨(R u88 Z1650 88),Z5983,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6607,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩⟩,⟨⟨(R u84 Z175 84),Z3635,(R Z7438 u30 30),(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z6103 u82 82),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2806,Z6790,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3847,(R Z7722 u30 30),Z353⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2095,(R Z6230 u82 82),Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6923,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,(R Z5794 u102 102),Z1413,Z1413⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨(R Z3225 u118 118),Z7062,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R (R Z7242 u30 30) u82 82),(R u1 Z36 1)⟩,⟨Z719,(R (R Z4869 u102 102) u106 106),Z719,Z719⟩,⟨Z1734,Z6016,Z1734,Z1734⟩,⟨(R u113 Z2622 113),Z6672,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3677,(R Z7585 u30 30),(R u1 Z207 1)⟩,⟨(R u84 Z952 84),(R (R Z5188 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z6131,Z1897,Z1897⟩,⟨(R u54 Z2860 54),Z6828,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3880,Z7791,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1273,(R (R Z5628 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2142,Z6263,Z2142,Z2142⟩,⟨(R Z3092 u44 44),Z6970,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z579,(R (R Z4500 u48 48) u112 112),Z579,Z579⟩,⟨Z1464,(R (R Z5824 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2366,Z6490,Z2366,Z2366⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3540,(R Z7271 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z742 79),(R Z4966 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,Z6044,Z1786,Z1786⟩,⟨(R Z2670 u20 20),Z6723,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z256,Z3719,Z7627,Z256⟩,⟨(R u22 Z1027 22),(R (R Z5504 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u54 Z1943 54),Z6166,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2943 113),Z6880,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4035 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1308,(R (R Z5704 u48 48) u112 112),Z1308,Z1308⟩,⟨(R u108 Z2217 108),(R Z6306 u30 30),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),Z6995,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1496,(R (R Z5864 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6531 u30 30),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7131,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7361,(R u65 Z129 65)⟩,⟨(R u15 Z761 15),(R Z5012 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z6070,Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R Z6749 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3769,Z7674,(R u15 Z302 15)⟩,⟨Z1129,(R (R Z5535 u90 90) u106 106),Z1129,Z1129⟩,⟨(R u104 Z2062 104),(R Z6196 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2988,(R Z6902 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z484,(R Z4316 u90 90),Z484,Z484⟩,⟨Z1387,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1387,Z1387⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6348,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u127 Z3165 127),(R Z7037 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5943,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6566,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7173 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R Z7219 u82 82),(R u65 Z22 65)⟩,⟨Z707,(R Z4813 u90 90),Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5990,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z6618,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3642,Z7449,(R u84 Z181 84)⟩,⟨Z917,(R Z5148 u102 102),Z917,Z917⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6809,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,Z7737,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2105,Z6242,Z2105,Z2105⟩,⟨(R u127 Z3051 127),(R Z6935 u30 30),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1425 84),(R (R Z5799 u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2343,Z6455,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z7070,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,(R Z7248 u82 82),(R u1 Z40 1)⟩,⟨Z723,(R (R (R Z4885 u48 48) u106 106) u112 112),Z723,Z723⟩,⟨Z1754,Z6027,Z1754,Z1754⟩,⟨(R u113 Z2633 113),Z6700,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,Z7594,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5420 u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1919 u102 102),Z6136,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6833 u30 30),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z406,Z3884,Z7807,Z406⟩,⟨(R Z1285 u90 90),(R (R Z5643 u48 48) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨Z3099,Z6974,Z3099,Z3099⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4539 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1471 u30 30),Z5837,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2370 u48 48),(R Z6495 u30 30),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3256 127),Z7112,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R Z7289 u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z746 79),(R (R Z4970 u90 90) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,Z6054,Z1791,Z1791⟩,⟨Z2678,Z6730,Z2678,Z2678⟩⟩,⟨⟨(R u22 Z264 22),Z3735,(R Z7635 u30 30),(R u22 Z264 22)⟩,⟨Z1064,(R Z5510 u90 90),Z1064,Z1064⟩,⟨Z1989,(R Z6171 u82 82),Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6886,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z463,Z4070,Z463,Z463⟩,⟨Z1344,(R Z5723 u102 102),Z1344,Z1344⟩,⟨(R u108 Z2224 108),Z6314,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3125 63),Z7006,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z612,(R (R Z4634 u48 48) u112 112),Z612,Z612⟩,⟨Z1530,(R (R Z5871 u48 48) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2511 49),Z6536,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),Z7141,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z146,Z3595,Z7411,Z146⟩,⟨(R u79 Z785 79),(R Z5024 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1846 108),Z6079,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2744 113),(R Z6754 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,(R Z7689 u30 30),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),(R (R Z5542 u90 90) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6202 u82 82),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2992,(R Z6907 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4356 u48 48) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1392,(R Z5768 u106 106),Z1392,Z1392⟩,⟨Z2300,Z6411,Z2300,Z2300⟩,⟨(R u54 Z3182 54),(R (R Z7042 u30 30) u82 82),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4708,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5958,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6571,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7184 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R (R Z7227 u30 30) u82 82),(R u65 Z27 65)⟩,⟨Z711,Z4832,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5996,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6628,Z2594,Z2594⟩⟩,⟨⟨(R u84 Z186 84),Z3649,Z7483,(R u84 Z186 84)⟩,⟨(R Z938 u20 20),(R (R Z5158 u102 102) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1880,Z6120,Z1880,Z1880⟩,⟨(R u127 Z2841 127),Z6815,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3863,Z7745,(R u88 Z382 88)⟩,⟨Z1239,(R Z5601 u106 106),Z1239,Z1239⟩,⟨Z2122,Z6248,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6943,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1429 84),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2348,Z6463,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7081,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R Z7254 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z730 15),(R (R Z4899 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u106 106),Z6032,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z6713,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3699,Z7601,(R u65 Z233 65)⟩,⟨(R u84 Z1006 84),(R (R Z5460 u48 48) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,Z6147,Z1929,Z1929⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),(R Z3996 u90 90),Z7839,(R u65 Z434 65)⟩,⟨Z1291,(R (R Z5659 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨(R u108 Z3107 108),(R Z6982 u30 30),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z594,(R Z4561 u106 106),Z594,Z594⟩,⟨Z1481,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1481,Z1481⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6500 u30 30),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),(R Z7118 u30 30),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7298,(R u1 Z104 1)⟩,⟨(R u79 Z750 79),Z4980,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,(R Z6059 u30 30),Z1809,Z1809⟩,⟨(R u84 Z2691 84),(R Z6737 u30 30),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z284,Z3742,Z7643,Z284⟩,⟨(R Z1072 u86 86),(R Z5519 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2006 104),(R Z6182 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,Z6891,Z2965,Z2965⟩⟩,⟨⟨Z472,(R Z4136 u90 90),Z472,Z472⟩,⟨Z1369,(R Z5737 u106 106),Z1369,Z1369⟩,⟨Z2241,Z6327,Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z7013,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5887 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z7148,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3615,Z7419,Z159⟩,⟨(R u79 Z790 79),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1851 104),Z6088,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z6761 u82 82),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R Z7696 u30 30),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6211 u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6913 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4376 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1397,(R (R Z5775 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2318,Z6420,Z2318,Z2318⟩,⟨Z3209,(R Z7047 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z686,(R (R Z4718 u48 48) u112 112),Z686,Z686⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5963 u82 82),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),Z6580,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7190 u82 82),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R Z7198 u82 82),(R u1 Z10 1)⟩,⟨(R Z696 u30 30),(R (R Z4747 u48 48) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u88 Z1646 88),Z5970,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2545 49),Z6592,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3620,Z7430,(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5053 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1857 104),Z6099,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u54 (R u22 Z2771 22) 54),(R Z6782 u30 30),(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R Z7711 u30 30),(R u79 Z344 79)⟩,⟨Z1181,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1181,Z1181⟩,⟨Z2087,(R Z6222 u82 82),Z2087,Z2087⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4401 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1406,Z5787,Z1406,Z1406⟩,⟨Z2329,Z6439,Z2329,Z2329⟩,⟨Z3219,(R Z7057 u30 30),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R (R Z7238 u30 30) u82 82),(R u65 Z32 65)⟩,⟨Z716,(R Z4859 u102 102),Z716,Z716⟩,⟨Z1729,Z6007,Z1729,Z1729⟩,⟨(R u49 Z2607 49),Z6664,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3666,(R Z7578 u30 30),(R u1 Z200 1)⟩,⟨(R u84 Z949 84),(R (R Z5179 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1893,(R Z6127 u30 30),Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z6823,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3875,Z7763,(R u104 Z392 104)⟩,⟨Z1257,(R (R Z5618 u102 102) u106 106),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z6256,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,Z6965,Z3082,Z3082⟩⟩,⟨⟨Z573,Z4468,Z573,Z573⟩,⟨(R u84 Z1440 84),(R Z5816 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2357,Z6482,Z2357,Z2357⟩,⟨(R u127 Z3249 127),Z7101,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7266 u82 82),(R u65 Z66 65)⟩,⟨(R u15 Z737 15),Z4918,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1774,Z6039,Z1774,Z1774⟩,⟨Z2664,(R Z6720 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z247,Z3710,Z7611,Z247⟩,⟨Z1023,(R (R Z5484 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u54 Z1934 54),Z6158,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u49 Z2930 49),Z6855,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1302,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1302,Z1302⟩,⟨(R Z2210 u44 44),Z6298,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3112,(R Z6991 u30 30),Z3112,Z3112⟩⟩,⟨⟨Z603,(R Z4600 u102 102),Z603,Z603⟩,⟨Z1493,(R (R Z5857 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6519 u30 30),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7127 u30 30),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R Z7352 u30 30),(R u65 Z126 65)⟩,⟨(R u79 Z757 79),(R Z5003 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6745,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3763,Z7651,(R (R Z298 u86 86) u102 102)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2015,(R (R Z6192 u30 30) u82 82),Z2015,Z2015⟩,⟨Z2984,Z6898,Z2984,Z2984⟩⟩,⟨⟨Z481,(R (R Z4176 u48 48) u112 112),Z481,Z481⟩,⟨Z1381,(R (R Z5749 u48 48) u112 112),Z1381,Z1381⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z6340,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u127 Z3162 127),Z7031,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4672 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z5930,Z1553,Z1553⟩,⟨(R u113 Z2528 113),Z6558,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7167,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z7216 u30 30) u82 82),(R u65 Z19 65)⟩,⟨Z704,(R Z4761 u106 106),Z704,Z704⟩,⟨Z1655,Z5984,Z1655,Z1655⟩,⟨(R u49 Z2549 49),Z6608,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3637,(R Z7440 u30 30),(R u84 Z177 84)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5112 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z6104 u82 82),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u63 Z2814 63),Z6806,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3848,(R Z7727 u30 30),Z354⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2096,(R Z6231 u82 82),Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6931,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4412 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1416 u20 20),(R (R Z5796 u102 102) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2340,(R Z6450 u30 30),Z2340,Z2340⟩,⟨(R Z3227 u118 118),Z7064,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R Z7244 u30 30) u82 82),(R u1 Z37 1)⟩,⟨Z720,(R (R (R Z4872 u48 48) u102 102) u112 112),Z720,Z720⟩,⟨Z1735,Z6018,Z1735,Z1735⟩,⟨(R u113 Z2623 113),Z6691,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3680,(R Z7587 u30 30),(R u1 Z212 1)⟩,⟨(R u84 Z953 84),(R (R Z5189 u48 48) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨(R u54 Z2870 54),(R Z6829 u30 30),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u104 Z397 104),Z3881,Z7793,(R u104 Z397 104)⟩,⟨Z1274,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1274,Z1274⟩,⟨Z2143,Z6264,Z2143,Z2143⟩,⟨Z3093,(R Z6971 u30 30),Z3093,Z3093⟩⟩,⟨⟨Z582,Z4514,Z582,Z582⟩,⟨Z1465,(R (R Z5828 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2367,Z6491,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7107 u30 30),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7279 u82 82),Z88⟩,⟨(R u79 Z743 79),(R Z4967 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨(R Z2671 u20 20),Z6725,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u22 Z261 22),Z3721,Z7629,(R u22 Z261 22)⟩,⟨(R u22 Z1032 22),(R (R Z5505 u48 48) u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u54 Z1944 54),Z6168,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u113 Z2946 113),Z6882,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,(R (R Z4036 u48 48) u112 112),Z455,Z455⟩,⟨(R Z1311 u30 30),(R (R Z5713 u48 48) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2218 108),Z6310,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3117 108),Z6997,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4620 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1497,(R (R Z5865 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6532 u30 30),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),Z7133,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7366,(R u65 Z130 65)⟩,⟨(R u15 Z763 15),(R Z5014 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,Z6071,Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z6751 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3771,Z7677,(R u15 Z305 15)⟩,⟨(R Z1150 u24 24),(R (R (R Z5538 u48 48) u90 90) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2063 104),(R Z6198 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2989,(R Z6904 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z485,Z4320,Z485,Z485⟩,⟨Z1388,(R Z5758 u102 102),Z1388,Z1388⟩,⟨(R (R u108 Z2293 108) u112 112),Z6404,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u127 Z3166 127),(R Z7038 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4694 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5954,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6567,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7175 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7223 u82 82),(R u65 Z23 65)⟩,⟨Z708,(R Z4815 u90 90),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5991,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6619,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3644,Z7450,(R u84 Z183 84)⟩,⟨Z934,(R Z5150 u106 106),Z934,Z934⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R u127 Z2834 127),Z6810,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3859,Z7740,(R (R Z378 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5594 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2107,Z6243,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4426,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1426,(R (R Z5800 u102 102) u106 106),Z1426,Z1426⟩,⟨Z2344,Z6456,Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z7071 u30 30),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7249 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z726 15),(R (R Z4890 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6028,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6706,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7596,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5424 u90 90) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1920 u102 102),Z6139,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2903 88),(R Z6835 u30 30),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7812,(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),(R (R Z5647 u48 48) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,Z6278,Z2153,Z2153⟩,⟨(R u108 Z3100 108),Z6978,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4540 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1478,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1478,Z1478⟩,⟨(R Z2371 u48 48),(R Z6496 u30 30),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3257 127),Z7114,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,(R Z7291 u82 82),(R u1 Z92 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,Z6055,Z1796,Z1796⟩,⟨(R u84 Z2682 84),(R Z6731 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3737,(R Z7639 u30 30),(R u22 Z267 22)⟩,⟨Z1065,(R Z5511 u90 90),Z1065,Z1065⟩,⟨(R Z2001 u40 40),(R Z6172 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6888,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z465,Z4078,Z465,Z465⟩,⟨Z1356,(R (R Z5728 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u108 Z2225 108),Z6316,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3127 63),Z7008,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R (R Z4635 u48 48) u112 112),Z618,Z618⟩,⟨Z1536,Z5879,Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z7142,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z148,Z3596,(R Z7412 u30 30),Z148⟩,⟨(R u79 Z786 79),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1847,Z6080,Z1847,Z1847⟩,⟨(R u113 Z2745 113),(R Z6755 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R Z7691 u30 30),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),(R (R Z5544 u90 90) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6203 u82 82),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3002,(R Z6908 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z507 u106 106),Z4360,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1393,(R Z5769 u106 106),Z1393,Z1393⟩,⟨Z2303,Z6412,Z2303,Z2303⟩,⟨(R u54 Z3188 54),(R Z7043 u82 82),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z669,(R (R Z4710 u48 48) u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5959,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6572,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7185 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7228 u82 82),(R u65 Z28 65)⟩,⟨Z712,(R (R Z4834 u48 48) u112 112),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5998,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z6659,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3651,Z7485,(R u84 Z187 84)⟩,⟨(R Z939 u20 20),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1885,Z6122,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z6817,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3864,Z7747,(R u104 Z386 104)⟩,⟨Z1245,(R (R Z5604 u48 48) u112 112),Z1245,Z1245⟩,⟨Z2128,(R Z6250 u30 30),Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6945,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,(R (R Z4454 u48 48) u112 112),Z562,Z562⟩,⟨Z1430,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1430,Z1430⟩,⟨Z2353,Z6470,Z2353,Z2353⟩,⟨(R u63 Z3242 63),Z7095,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R Z7256 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z731 15),(R (R Z4900 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6034 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2647,(R Z6714 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z7602,(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5464 u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u54 Z1930 54),Z6148,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,Z7841,(R u65 Z437 65)⟩,⟨Z1292,(R Z5663 u102 102),Z1292,Z1292⟩,⟨(R Z2157 u44 44),Z6283,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3108,(R Z6984 u30 30),Z3108,Z3108⟩⟩,⟨⟨(R u108 Z595 108),(R Z4562 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1482,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1482,Z1482⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6503 u30 30),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7120 u30 30),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,Z7331,(R u65 Z115 65)⟩,⟨(R u79 Z751 79),(R Z4982 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R Z6060 u30 30),Z1812,Z1812⟩,⟨(R u84 Z2693 84),Z6738,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3745,Z7644,(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),(R Z5520 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2007 104),(R Z6184 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2969,Z6892,Z2969,Z2969⟩⟩,⟨⟨Z475,Z4140,Z475,Z475⟩,⟨Z1370,(R (R Z5739 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u108 Z2276 108),Z6328,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3151 127),Z7015,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1549 u90 90),Z5890,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7151,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3616,Z7422,(R Z162 u20 20)⟩,⟨(R u79 Z792 79),(R Z5039 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1852 108),Z6090,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u54 Z2761 54),(R Z6763 u82 82),(R u54 Z2761 54),(R u54 Z2761 54)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R Z7701 u30 30),(R u79 Z335 79)⟩,⟨(R u88 Z1165 88),(R (R Z5558 u90 90) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6212 u82 82),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6914 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4384 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1398,(R (R Z5779 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2319,Z6426,Z2319,Z2319⟩,⟨Z3210,(R Z7049 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z689,(R (R Z4720 u48 48) u112 112),Z689,Z689⟩,⟨(R Z1629 u30 30),(R Z5964 u82 82),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨Z3394,(R (R Z7191 u30 30) u82 82),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35644 ok35644)
