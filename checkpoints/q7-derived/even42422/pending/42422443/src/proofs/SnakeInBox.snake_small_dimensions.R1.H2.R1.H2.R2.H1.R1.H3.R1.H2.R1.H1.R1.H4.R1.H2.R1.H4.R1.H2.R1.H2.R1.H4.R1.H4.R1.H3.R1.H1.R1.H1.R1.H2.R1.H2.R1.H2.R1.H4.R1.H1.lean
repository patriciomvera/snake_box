import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s15823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129753378816036) (lf 57349) (lf 57349)) (lf 61026184060967) (lf 6778806307) (lf 3252619)) (node (lf 106507) (lf 12953526425) (lf 139104127639725) (lf 8855220876281263800364)) (node (lf 13745439023113) (lf 14362984582) (lf 16980599019) (lf 84671790792716)) (node (lf 88255274414894044026257412) (lf 51132995510293) (lf 3162395) (lf 96766955749396))) (node (node (node (lf 1335435) (lf 129754989428796) (lf 1335435) (lf 1335435)) (lf 62125695688749) (lf 15906676933) (lf 85771571232796)) (node (lf 7527046286980976582794) (lf 35738221912093) (lf 9372026984762366017710) (lf 8781280757807751200776)) (node (lf 8043492070650799079562) (lf 1794255) (lf 139105067049149) (lf 107761535320076)) (node (lf 15503515811) (lf 134704470204565) (lf 3359031) (lf 8707800032884510294036))) (node (node (node (lf 11074084997) (lf 8781587035567761784900) (lf 11074084997) (lf 11074084997)) (lf 7084346957107568115856) (lf 15504023721) (lf 1080962876280012852)) (node (lf 114910844559497) (lf 12953575583) (lf 1974509) (lf 120955406614536)) (node (lf 103914386186389) (lf 663631) (lf 140204511707326) (lf 6936642382528994508814)) (node (lf 11342749833) (lf 16846135515) (lf 3293515) (lf 120957285662756))) (node (node (lf 1122439) (lf 1564857) (lf 16846266603) (lf 6346436651858344083484)) (node (lf 117108525670547) (lf 12953559217) (lf 8121131093) (lf 8781496930589865377800)) (node (lf 4228112399) (lf 123709085556881) (lf 3326217) (lf 7231862345302922264590)) (node (lf 103915728511141) (lf 9298167940976811278492) (lf 3391845) (lf 129754989428796)))) (node (node (node (node (lf 155655) (lf 8117414159328276348964) (lf 155655) (lf 155655)) (lf 61027123585039) (lf 64328745918533) (lf 3506553)) (node (lf 1171595) (lf 137451705696443) (lf 8855504637150434525356) (lf 1080958476085690412)) (node (lf 10268893321) (lf 44535120437257) (lf 17114816731) (lf 103363488743436)) (node (lf 125906229502117) (lf 14295916693) (lf 3178789) (lf 120956211920916))) (node (node (node (lf 872488965) (lf 130855037943876) (lf 872488965) (lf 872488965)) (lf 62125695672361) (lf 134706081079493) (lf 783718703803252776)) (node (lf 9961593105863866925062) (lf 103916399665325) (lf 1974385) (lf 7231763262812585050120)) (node (lf 15944730714125) (lf 1053962173398220938) (lf 16980484317) (lf 7231916387398939181068)) (node (lf 22542605918217) (lf 15101255893) (lf 3375425) (lf 103364428267546))) (node (node (lf 13221601413) (lf 1482805) (lf 131956832239784) (lf 1080987065535823968)) (node (lf 936845489248256140) (lf 17114325179) (lf 1974481) (lf 6493992579054663139336)) (node (lf 103914386137229) (lf 647183) (lf 139654890127552) (lf 6936669404126758780942)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3244369) (lf 1540156))) (node (node (lf 1122313) (lf 1368215) (lf 62129722712165) (lf 7084324429206577840156)) (node (lf 7822230218758660702340) (lf 1613893) (lf 16980549861) (lf 8707800026287440527368)) (node (lf 104464276209814) (lf 1080987069898670224) (lf 3260685) (lf 96766553096206)) (node (lf 130304812916909) (lf 6510305311) (lf 3195245) (lf 129755526299716)))) (node (node (node (node (lf 548899) (lf 8781641061171104284708) (lf 548899) (lf 548899)) (lf 131403519221903) (lf 13134604257418382180388) (lf 3473789)) (node (lf 1206988890263601156) (lf 35738222026797) (lf 1957999) (lf 7084387492795500675124)) (node (lf 12416393353) (lf 876623) (lf 2072701) (lf 129751768203276)) (node (lf 8412526037914533249156) (lf 14832804037) (lf 3375401) (lf 6493992585651732906004))) (node (node (node (lf 1409392645) (lf 129757136912476) (lf 1409392645) (lf 1409392645)) (lf 11216124835161333661736) (lf 1892455) (lf 783720902826508332)) (node (lf 7600842263877932630150) (lf 9298023808194401632412) (lf 62129722499121) (lf 6936642379230459625480)) (node (lf 51129237069837) (lf 14027432077) (lf 139104664527037) (lf 8117504218126684389388)) (node (lf 31339370061833) (lf 14363033752) (lf 3227973) (lf 103364428267546))) (node (node (lf 1105927) (lf 103915996881045) (lf 1925227) (lf 138548129792120)) (node (lf 1812111379) (lf 1581121) (lf 958563) (lf 96766150443016)) (node (lf 846763051944411276) (lf 1958095) (lf 3162371) (lf 96766553096206)) (node (lf 59926672416805) (lf 12839492374438441861204) (lf 3178845) (lf 1933420))) (node (node (lf 9740205152082650513412) (lf 4362543145) (lf 68727060930605) (lf 954848888547246108)) (node (lf 2080579607) (lf 11953940565910645915652) (lf 16443547829) (lf 8781713103371979554824)) (node (lf 15235063971) (lf 14698586323) (lf 3211535) (lf 130851414065166)) (node (lf 130304812884109) (lf 12913288357932333383710) (lf 3162479) (lf 130855843250256)))) (node (node (node (node (lf 1335429) (lf 120958090969136) (lf 1335429) (lf 1335429)) (lf 1071961176731410574) (lf 130307497681093) (lf 131951059927107)) (node (lf 95118293049477) (lf 33539064438813) (lf 110620845065368920025317422) (lf 1080987063925211232)) (node (lf 85232590957989897477251082) (lf 1695949) (lf 16980599005) (lf 7674584201973245181964)) (node (lf 3154452519) (lf 14295802005) (lf 3211569) (lf 130851816718356))) (node (node (node (lf 4630683653) (lf 8707746005082144538672) (lf 4630683653) (lf 4630683653)) (lf 106114751783057) (lf 1892519) (lf 1026916382216585262)) (node (lf 97316511015049) (lf 4228243487) (lf 1974511) (lf 1114120)) (node (lf 51131384569877) (lf 15906611405) (lf 2089087) (lf 5682263785514463297550)) (node (lf 11342766217) (lf 761947) (lf 3457353) (lf 96768029491236))) (node (node (lf 1543626759) (lf 1098981675520925844) (lf 7449960547) (lf 6641539521041959993372)) (node (lf 945840594210685075) (lf 12953575613) (lf 2056419) (lf 120955406614536)) (node (lf 990895282651824268) (lf 62128917192777) (lf 3383707) (lf 120955809267726)) (node (lf 33538124849165) (lf 12839492374438441811996) (lf 3162463) (lf 129754184122416))) (node (node (lf 756683911430455428) (lf 8120639513) (lf 13429788191944845590572) (lf 1008892086491807772)) (node (lf 14429642899) (lf 125358017388676) (lf 206716307144760) (lf 78074720927756)) (node (lf 55528357404707) (lf 981902380739747986) (lf 3391763) (lf 8781641049076476379150)) (node (lf 1062952877965025420) (lf 1843421) (lf 3342703) (lf 96768029491236))))) (node (node (node (node (node (lf 286725) (lf 130852890460196) (lf 286725) (lf 286725)) (lf 61027123601455) (lf 15504023779) (lf 3375481)) (node (lf 122891) (lf 12416524441) (lf 132507057823917) (lf 6862999537914772619308)) (node (lf 31337759285257) (lf 15436726406) (lf 16980599003) (lf 90169349013516)) (node (lf 88255274414894044227608580) (lf 12544308438262509879316) (lf 3195163) (lf 103364025614356))) (node (node (node (lf 1335443) (lf 114362363281476) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 15906676901) (lf 1080949682140479516)) (node (lf 7527046286980775231620) (lf 33538661785629) (lf 8855513644349823500462) (lf 5460875831733246869512)) (node (lf 8043618171440365453450) (lf 1925327) (lf 16980549869) (lf 120955675049996)) (node (lf 15503581351) (lf 1761367) (lf 3408183) (lf 8781587009179482718228))) (node (node (node (lf 13221568645) (lf 8781641085360360095824) (lf 13221568645) (lf 13221568645)) (lf 8855301943827497320616) (lf 16175128745) (lf 1080969473349779520)) (node (lf 792713258540826760) (lf 17114341567) (lf 16175177937) (lf 129751499767816)) (node (lf 103914386186381) (lf 7449747535) (lf 17114833089) (lf 8117234003248553295886)) (node (lf 12416589993) (lf 14832853147) (lf 3342667) (lf 129753378816036))) (node (node (lf 1171591) (lf 1515671) (lf 16040943843) (lf 8855193845887406506012)) (node (lf 6641530511650192507012) (lf 12953526449) (lf 8121131061) (lf 7674728314962298044424)) (node (lf 87421577519247) (lf 132505178579089) (lf 3178765) (lf 7674584203072756809742)) (node (lf 97318390243469) (lf 9298154428528259072156) (lf 3457381) (lf 130854501072956)))) (node (node (node (node (lf 286727) (lf 8117504231320823922724) (lf 286727) (lf 286727)) (lf 97318524477583) (lf 59930162274341) (lf 3187075)) (node (lf 1269899) (lf 137451705688218) (lf 9298240007368015970476) (lf 8855392013067104190508)) (node (lf 101715094446217) (lf 180325276262468) (lf 17114816699) (lf 107761535320076)) (node (lf 6641602578041397330052) (lf 121510330785989) (lf 3195173) (lf 129752305074196))) (node (node (node (lf 1409359877) (lf 120960238452816) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 134706081079461) (lf 864783497096069160)) (node (lf 9961593105864873598986) (lf 139101174472885) (lf 62129856946257) (lf 8117206978352254140424)) (node (lf 33537051025429) (lf 14027432133) (lf 16980484285) (lf 7231970430594467725324)) (node (lf 26940786663433) (lf 14430150809) (lf 3547567) (lf 107762474844186))) (node (node (lf 11074183301) (lf 33538661720085) (lf 15436906664) (lf 1080989264559079524)) (node (lf 936845489248256136) (lf 12819226783) (lf 1974449) (lf 7231862342004387381256)) (node (lf 121506572181645) (lf 7449731087) (lf 139654889996480) (lf 8117261024846317568014)) (node (lf 1417261) (lf 68725718605909) (lf 3293521) (lf 1605700))) (node (node (lf 40134926082057) (lf 104465954029718) (lf 68726792478821) (lf 6862999529118679597084)) (node (lf 7822230220957683957892) (lf 55531042054213) (lf 16980549845) (lf 8781587002582412951560)) (node (lf 104464276209806) (lf 1080987069898653840) (lf 3293453) (lf 114358739402766)) (node (lf 130304007577741) (lf 8523571231) (lf 3244397) (lf 130855037943876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 103365904662576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 855780697969049742) (lf 15906676963) (lf 3383707)) (node (lf 1206988891270258698) (lf 35738222026781) (lf 62129856929839) (lf 8855446060660679245876)) (node (lf 1269787) (lf 876611) (lf 68726792364093) (lf 130851279847436)) (node (lf 8412526040113556504708) (lf 16443482325) (lf 3408169) (lf 8707601874500905631764))) (node (node (node (lf 2483134469) (lf 130856648556636) (lf 2483134469) (lf 2483134469)) (lf 97318524526761) (lf 196819494387750) (lf 1080958478233501740)) (node (lf 7600842271574514024582) (lf 9298010295745849426076) (lf 16175194349) (lf 8117233999950018412552)) (node (lf 51131384569883) (lf 14832738501) (lf 139104664395965) (lf 8781587004781436207116)) (node (lf 10920724719606218145828) (lf 15034138776) (lf 3260741) (lf 129752707727386))) (node (node (lf 1006706695) (lf 134702859460773) (lf 7449976939) (lf 6346382606463792283672)) (node (lf 10109185061857406386195) (lf 35738356260913) (lf 1666398940121808978) (lf 103363220307976)) (node (lf 990878240020267148) (lf 1695887) (lf 3195139) (lf 103363622961166)) (node (lf 33538393350157) (lf 12839366271999406669852) (lf 3195229) (lf 1949806))) (node (node (lf 9740205152083657170950) (lf 4362543129) (lf 68726792429613) (lf 1008892084880998428)) (node (lf 2080563219) (lf 125907840311429) (lf 16443416757) (lf 5460875833932270125068)) (node (lf 124255955353763) (lf 14295916691) (lf 3260687) (lf 8117414147233648443406)) (node (lf 846773498580074636) (lf 1843297) (lf 3211631) (lf 129757136912476)))) (node (node (node (node (lf 1204359) (lf 129754184122416) (lf 1204359) (lf 1204359)) (lf 1071961176664227982) (lf 130307497681061) (lf 1080949679992627228)) (node (lf 6346382602072256233604) (lf 68723570860077) (lf 110621361578709332567638062) (lf 76974940848136)) (node (lf 87421711769747) (lf 1794253) (lf 16980598973) (lf 8117306059743079727116)) (node (lf 6912548903) (lf 16443416725) (lf 3244337) (lf 7674638249566820237332))) (node (node (node (lf 4630814725) (lf 8117450201319434911804) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 16040911075) (lf 1080959577745129518)) (node (lf 114908697059465) (lf 8523341855) (lf 16175194321) (lf 96766150443016)) (node (lf 51131384569869) (lf 14832738445) (lf 17114816751) (lf 81373390077966)) (node (lf 101716705222821) (lf 6241869851) (lf 3490121) (lf 103365099356196))) (node (node (lf 9597689991) (lf 1098979476296204436) (lf 8255299691) (lf 7084261378811794538524)) (node (lf 1220629) (lf 12953575601) (lf 137455329886418) (lf 129751499767816)) (node (lf 1302559) (lf 1513262256791076936) (lf 3178761) (lf 129751902421006)) (node (lf 59927477723173) (lf 9298167940976811344076) (lf 3318163) (lf 130853695766576))) (node (node (lf 756688309476966532) (lf 12953526453) (lf 13429788193594314358828) (lf 8855211861385427648542)) (node (lf 10671546503) (lf 125358554259588) (lf 25233924152) (lf 7674485122781442850828)) (node (lf 55528357437477) (lf 1744981) (lf 3375385) (lf 84672327663636)) (node (lf 1062952877763625100) (lf 15101305041) (lf 3482023) (lf 103365099356196))))) (node (node (node (node (node (lf 548869) (lf 7231916400593078714404) (lf 548869) (lf 548869)) (lf 61026184060943) (lf 15504007331) (lf 3408249)) (node (lf 221195) (lf 138001394393243) (lf 9298240007368016167116) (lf 7084360466799689891884)) (node (lf 1261038683667218452) (lf 15436791942) (lf 16980598971) (lf 1146892)) (node (lf 99517413499043) (lf 14832804051) (lf 3277083) (lf 107762072190996))) (node (node (node (lf 729663413244969092) (lf 120959433146436) (lf 729663413244969092) (lf 729663413244969092)) (lf 62125695688745) (lf 16443547845) (lf 783713206245113886)) (node (lf 1171471) (lf 68723570810909) (lf 9372026984762097385646) (lf 78074452492296)) (node (lf 8043618172539877081226) (lf 1925339) (lf 16980549853) (lf 129751768203276)) (node (lf 8486285992611741450374) (lf 1761491) (lf 3473719) (lf 8781641052375011262484))) (node (node (node (lf 10000375941) (lf 8781713149551467921500) (lf 10000375941) (lf 10000375941)) (lf 8855234388183685070992) (lf 16175112361) (lf 131951059927112)) (node (lf 936828446616682632) (lf 12819325103) (lf 16175177905) (lf 130851011411976)) (node (lf 121506572230797) (lf 5436465167) (lf 16175079617) (lf 6051225688587089690638)) (node (lf 11879653513) (lf 14698569883) (lf 3178833) (lf 130852890460196))) (node (node (lf 1237127) (lf 1564839) (lf 16846282987) (lf 6641602571436743295004)) (node (lf 7822122132367603810436) (lf 869299194305118384) (lf 8389566565) (lf 8117450172732132589576)) (node (lf 105014032031887) (lf 1080987069898670284) (lf 3195149) (lf 8117306060842591354894)) (node (lf 130304007577765) (lf 9298167940976408625308) (lf 3457383) (lf 114362363281476)))) (node (node (node (node (lf 548871) (lf 8707800041680603316260) (lf 548871) (lf 548871)) (lf 105015240155279) (lf 13134604257418382426148) (lf 3219847)) (node (lf 1155085) (lf 1548349) (lf 9298226494919463764140) (lf 8855446056262632734764)) (node (lf 10268876937) (lf 180324806459400) (lf 16846250171) (lf 114358605185036)) (node (lf 8412526040113757855906) (lf 121510330785941) (lf 3227941) (lf 130851816718356))) (node (node (node (lf 2483101701) (lf 129756331606096) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126824) (lf 130307497435301) (lf 1080956279210246184)) (node (lf 96217938927759) (lf 106115557073053) (lf 62129856946225) (lf 81372987424776)) (node (lf 51129237069845) (lf 14832771277) (lf 16980353213) (lf 7674728317161321299980)) (node (lf 26940786647049) (lf 15101255833) (lf 3178821) (lf 120956614574106))) (node (node (lf 13221666949) (lf 11363716799950966136868) (lf 16108011688) (lf 131951059992688)) (node (lf 936845489248239752) (lf 17114325167) (lf 16174948529) (lf 8117306057544056471560)) (node (lf 121508719730837) (lf 1712335) (lf 139654084690112) (lf 90169483231246)) (node (lf 33538393350181) (lf 51133398294557) (lf 3342673) (lf 1704016))) (node (node (lf 9740061028098481635332) (lf 1515577) (lf 68726792478765) (lf 7084360458003596869660)) (node (lf 7822230220957885309060) (lf 11953868501719538221060) (lf 16980549813) (lf 8707854069482969071624)) (node (lf 104464276177038) (lf 5704933395) (lf 3326221) (lf 120955809267726)) (node (lf 103915460010125) (lf 12913288357932333449294) (lf 3309933) (lf 120960238452816)))) (node (node (node (node (lf 1106053) (lf 107763951239216) (lf 1106053) (lf 1106053)) (lf 1071961176731410598) (lf 15369789637) (lf 85771571191836)) (node (lf 9887652997285959254020) (lf 33539064504365) (lf 69826438324271) (lf 1080987063388209224)) (node (lf 17044376608787) (lf 876635) (lf 14020088513050675347516) (lf 90169349013516)) (node (lf 8412526040113757855876) (lf 14832803989) (lf 3457321) (lf 96766955749396))) (node (node (node (lf 4630618117) (lf 130857722298476) (lf 4630618117) (lf 4630618117)) (lf 97318524526737) (lf 1892579) (lf 864786795630952494)) (node (lf 79724190736521) (lf 9298023808193998979228) (lf 132507192107217) (lf 84671522357256)) (node (lf 33537050976269) (lf 15906480325) (lf 139104127525053) (lf 8707854071681992327180)) (node (lf 10920724719606218145800) (lf 15034122392) (lf 3293509) (lf 130852219371546))) (node (node (lf 1543577607) (lf 134702859460757) (lf 7315742819) (lf 702645109585575960)) (node (lf 10403094675) (lf 1441187619047702584) (lf 2056437) (lf 107761266884616)) (node (lf 990895282651873428) (lf 16040714383) (lf 3252619) (lf 107761669537806)) (node (lf 59927477755949) (lf 12839492374438441861148) (lf 3277149) (lf 107763951239216))) (node (node (lf 9740205152083657170948) (lf 3825541145) (lf 13429734148749317144620) (lf 85769960620060)) (node (lf 10671562903) (lf 125358554316997) (lf 1135041811574325428) (lf 78074720927756)) (node (lf 1351717) (lf 14698602707) (lf 3326223) (lf 8117504219226196017166)) (node (lf 1062952877965025444) (lf 6510321745) (lf 3285391) (lf 130856648556636)))) (node (node (node (node (lf 1335431) (lf 107764756545596) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 125909316706469) (lf 1080958476085649452)) (node (lf 7526974222789667537028) (lf 35738221977645) (lf 140203773452463) (lf 76974940848136)) (node (lf 102815008776339) (lf 1925325) (lf 139105067180253) (lf 96766418878476)) (node (lf 11745435815) (lf 134705007206597) (lf 3309873) (lf 8707655917696434176020))) (node (node (node (lf 9463472261) (lf 8781641074365243818044) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 16040911015) (lf 95667176276014)) (node (lf 114910844559503) (lf 12953575611) (lf 16175194289) (lf 103363220307976)) (node (lf 10478164998020038606868) (lf 15906480269) (lf 17114816703) (lf 6051198666989325418510)) (node (lf 97318121808009) (lf 745499) (lf 3162443) (lf 107763145932836))) (node (node (lf 10134560903) (lf 1098981675319459988) (lf 16040960235) (lf 711654507863588892)) (node (lf 46730922074131) (lf 106115557171377) (lf 8389599349) (lf 130851011411976)) (node (lf 2080595983) (lf 1513271052884099144) (lf 3211529) (lf 130851414065166)) (node (lf 59926403915789) (lf 8265136760400524181660) (lf 3342687) (lf 107764756545596))) (node (node (lf 756688309946753158) (lf 12416622761) (lf 139104396091627) (lf 8855211866882985787432)) (node (lf 14429708439) (lf 1026937276964839556) (lf 8389615723) (lf 8117206980551277395980)) (node (lf 88255274414894044227608610) (lf 51132995625029) (lf 3490073) (lf 90169885884436)) (node (lf 8707709976289488437388) (lf 1843409) (lf 3359091) (lf 114360215797796))))) (node (node (node (node (node (lf 90119) (lf 7231970443788607258660) (lf 90119) (lf 90119)) (lf 61026049777679) (lf 1876069) (lf 3473785)) (node (lf 1155211) (lf 104466222637210) (lf 9298240007368016167084) (lf 7084387488397454164012)) (node (lf 10268893333) (lf 126458200178822) (lf 17114816747) (lf 96766418878476)) (node (lf 125905692598437) (lf 14295916741) (lf 3375389) (lf 114359142055956))) (node (node (node (lf 1089541) (lf 129755526299716) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 15369543845) (lf 1080950781652107294)) (node (lf 9961593097067773902854) (lf 106115557187757) (lf 9372022478413690945710) (lf 78074452492296)) (node (lf 1286173) (lf 1925259) (lf 16980549821) (lf 130851279847436)) (node (lf 1384489) (lf 1761431) (lf 3350935) (lf 1261594))) (node (node (lf 11074117765) (lf 8855301943827363070096) (lf 16108011748) (lf 138548129792072)) (node (lf 7674638247921714299016) (lf 12819325087) (lf 16175177905) (lf 90169080578056)) (node (lf 121508719730843) (lf 909391) (lf 139654890127584) (lf 84671925010446)) (node (lf 12416524425) (lf 16846119067) (lf 3211601) (lf 1441840))) (node (node (lf 1368199) (lf 1564823) (lf 1941613) (lf 6862963500321660567580)) (node (lf 7822230220957885309074) (lf 565315) (lf 7852564565) (lf 8781532959386884407304)) (node (lf 87421510402190) (lf 1080978823360118928) (lf 3244301) (lf 8781388847497343172622)) (node (lf 103915728511117) (lf 8523620443) (lf 3178861) (lf 120959433146436)))) (node (node (node (node (lf 286731) (lf 8707854084876131860516) (lf 286731) (lf 286731)) (lf 131404458762415) (lf 13134568224772871192612) (lf 3416479)) (node (lf 1206980094170578948) (lf 35738222026805) (lf 9298240007367613317292) (lf 1080958476622889004)) (node (lf 12416393365) (lf 1477224663142137864) (lf 16846119099) (lf 120955675049996)) (node (lf 8412490009117514285188) (lf 117112149942421) (lf 3326245) (lf 90169885884436))) (node (node (node (lf 4630585349) (lf 130855843250256) (lf 4630585349) (lf 4630585349)) (lf 11216124835161333678124) (lf 9003074083391570215076) (lf 1134999474738790440)) (node (lf 7600770206283894702214) (lf 139100905971885) (lf 62129856716849) (lf 81372987424776)) (node (lf 33537051025421) (lf 15906513101) (lf 139104664527069) (lf 8117450174931155845132)) (node (lf 31338833158153) (lf 15101239449) (lf 3195205) (lf 8117306067439661121562))) (node (node (lf 13221798021) (lf 103916265447589) (lf 16107995304) (lf 1135039057157390448)) (node (lf 1204243) (lf 17114325151) (lf 16174948529) (lf 8707601867903835865096)) (node (lf 121508719730829) (lf 16040730831) (lf 138554573062336) (lf 1163278)) (node (lf 26941055082509) (lf 53332555767837) (lf 3539285) (lf 1802332))) (node (node (lf 9740205143286557491204) (lf 8120639541) (lf 62129722662957) (lf 7084387479601361141788)) (node (lf 1677910035) (lf 11953940559313576148996) (lf 16443547861) (lf 8781641045777941495816)) (node (lf 11208532131) (lf 14430150867) (lf 3162383) (lf 129751902421006)) (node (lf 130303739076749) (lf 12913153246644708950046) (lf 3342701) (lf 129756331606096)))) (node (node (node (node (lf 1204357) (lf 114361021104176) (lf 1204357) (lf 1204357)) (lf 1071953480082833550) (lf 15369789605) (lf 131951059927051)) (node (lf 95118293082253) (lf 33539064504349) (lf 110621361578709332567834702) (lf 8855464099248444571744)) (node (lf 85232590831888008332066826) (lf 12175328519692063621130) (lf 16980599021) (lf 7231862344203410636812)) (node (lf 2751782947) (lf 16443416773) (lf 3178801) (lf 114359142055956))) (node (node (node (lf 2483200005) (lf 7231970450385677025328) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 1958119) (lf 95667175882798)) (node (lf 97316511015053) (lf 4362592287) (lf 132507192107185) (lf 90169080578056)) (node (lf 51129237020685) (lf 13758931085) (lf 9335178535360133824700) (lf 8781641047976964751372)) (node (lf 11879653543) (lf 1794139) (lf 3342661) (lf 1343524))) (node (node (lf 2617319431) (lf 1098981675520925860) (lf 8255283307) (lf 8264843990133075312664)) (node (lf 14161240211) (lf 106115691421873) (lf 2007267) (lf 114358336749576)) (node (lf 990895282651873420) (lf 1712209) (lf 3514795) (lf 114358739402766)) (node (lf 59926672416781) (lf 12839492372788973043740) (lf 3342685) (lf 120958090969136))) (node (node (lf 684626317392527492) (lf 8120639529) (lf 13429788193594314407980) (lf 8412724189696705167388)) (node (lf 10671546515) (lf 116561924366468) (lf 25233924212) (lf 6051171644292049518604)) (node (lf 55528088969251) (lf 14430134419) (lf 3358995) (lf 8781587005880947834894)) (node (lf 1062946280693858444) (lf 15101305041) (lf 3309935) (lf 130857722298476)))) (node (node (node (node (lf 1204363) (lf 114361826410556) (lf 1204363) (lf 1204363)) (lf 26941189365801) (lf 16443613413) (lf 131948912115723)) (node (lf 7527046280383705464964) (lf 35738221977629) (lf 9372026984762366017742) (lf 7231754255613330292744)) (node (lf 6862900449933387776138) (lf 1679499) (lf 139105067180221) (lf 103363488743436)) (node (lf 15503532199) (lf 134705007206549) (lf 3391797) (lf 8117414150532183326740))) (node (node (node (lf 10000343173) (lf 8117504248913009967172) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 16175128805) (lf 1135002773273673774)) (node (lf 97316510998665) (lf 12953575599) (lf 132507191877809) (lf 114358336749576)) (node (lf 86322065875085) (lf 1695823) (lf 17114718399) (lf 81373390077966)) (node (lf 11879653541) (lf 14832853203) (lf 3195211) (lf 114360215797796))) (node (node (lf 11208302727) (lf 1396149973103722518) (lf 15906726115) (lf 9297870667660967264284)) (node (lf 46731190542357) (lf 12953559225) (lf 8121131109) (lf 8117414143935113560072)) (node (lf 2080563215) (lf 1513271053890756686) (lf 3227913) (lf 90169483231246)) (node (lf 59927477723149) (lf 9298167940976811344028) (lf 3514795) (lf 120958896275516))) (node (node (lf 756688309946753156) (lf 12953526441) (lf 130307900350637) (lf 8855247895680004816936)) (node (lf 1253401) (lf 15436792014) (lf 17114833147) (lf 81373255860236)) (node (lf 88255274378863047984037892) (lf 64327672045637) (lf 3522841) (lf 1212436)) (node (lf 1433647) (lf 6913040483) (lf 3473779) (lf 120957285662756))))))
set_option maxRecDepth 524288 in
private def p15823 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3b619a80ec91b311741a884b311b110b6011818e81db10b42ea40e781da005c073491b914a22f444f4919878a136a28ec339083e104c46183e107ba14742ca4917858a1412482c45d03ca241248ac137070217ea47cc04311f1244e29184da92230ce42948484921f1084457490d87020bb2485c421038524262b1809485fb013c21682fc8a17153c2a684ff0a810b26164850b0a81134e20685c109a5179618c83230911097e2f2825e920f1174482c4b70911239e1a588e691f723ec1cbc46108be0e1e1c3839709b5240e2b6808e9203158c04748ff808623f61cc82f691f70cd42628421091123b601c88ec86e70dcc06c48f980c201da47bc0f701f6009247ac84b014d23ce23583d691e310dc17f48ef87560c0246ac8d505dd23b623a886b11c523ae26581e3037e091a474c33700920272473c05310b923961dc85c2871f0e3c26d45a9826e00c404a42d58b520b52471c38105e12386218844691bf035409048dd8052023a46dc35111b310dc25148cd80a6029a464c1d7114922261a8830090ff014c054487586a6018c059486781220004054471f838201ea309c50b05920a22004c15d0bbe0024053449b88a6081424d460f80c6169a306c35300c602ba305c0530ac6212c05445ff80522322141c05b050517ee040887e8aab00d42aa45f183aa1c7a2f1c2e7119917861fe88b2821700fc08545df810a22222ecc12910e916ae043886685db0b9c17642f185ce0bc2177c2e705dd04660428118822f021408b40ab810602aa053c083014d023e040808e812702040494095810202522d3c35110a115fe2d5857e8b1f169c2c745758b4e15d218bc60d062d004e30680128b1718342c545bb8bbe16ea2e0c5fb0bc516e62fd85b88aa7183c2a945bf8c1e1782069c61301a515e630585788aa3182c2a845bd8c1617c22d2c60b0bb1134e2ff84d2862f16fc18b45a38b820c5a2bcc5bd062d097e2d2825e8aef168c12f40d38aee034a2a9c57901a5004e2a980128aa3154400942a9810e0aa2438c08b10e1047e045811e8247022c091412581160492059c0890165048604581208143021c05040a3810e028a04dc087013502be04480ae813f021c04f409d810e027246bc37b07b923562d7855c91a70d4419448c38782230a468c31906420f722fbc20b04d5176e2ed85f6919f105421284da919b00d40ee840b0aa9232e02e805f04d5232644f806f04ea155a463c86b08e915862d3856080ff07743fd407d80fa005403f419586660e4402782f6831b144c1ea4019832a00640c648c582c609aa461c3bf09b5071e0e3826a8b0718342c142e584fe0b92460c3330086220a45fc32b05ed1ea638487df02621ea238fc1d70e3d22f62ae85658c1a15922fac3fb06c9175602782f88b6717542fa85b29177144c23b4701917604ec099870091771c3c09787ac91730dbc26d48b7803a063a45ac3d30bd3174c2e340758bd218342e3407380ea000403948b389920d92458c05b016a02c2231c46508c6136a457c04305f122b625c8632915703fc07244d789ae136429b45058a0a0a22140c28105c90926124818283f307e4319456d8b4e15b22e9c60d0ba522a6043805b016a02ba453c3370092109c17c48a580520242451c59d0b95228618e8319086e12f4251489f805201c22c2c5f50b09149e021807a8a37146c29384da913b0184181489b863a0c6425c8437093d226628981df027611dc2c68092912f163423b459d8bb6167243fc03510fd007e00f8017067a028a085c1c7021601ea2f6c5db0bd90aa619b80a284b3013c17d41858552096412b82870096061444ac0d50049224e02182fa8adf15bc305855a8b87170c18b48918b5e171a447c03501220d6c300c56d0b4e17322afc6010abd22362b8888b8c1a17a2444c3bd02ba045a443c87d012122162b885af8c1a16ba441c39105ed220625d836490ff023c176887d8ada169c2db48578bb2182c2e246b5821a01da2cfc1310d6905ae271816a8b2b0e1426d416b84de05aa2bec2cd0945155e0d9825f10ae1642155c2ab04cd09de2be85570c1213e20dac2770369099e2768266836b06d427c85950bf6181a133c27b04b109363db87d103ba1c120b5c4f9049a167c302416782ce099c0b5412d825a1c022f2c5fb0bc917f62bd81048ab315642fe84d28b3f183c2cf45a18ab2168412f487b820a21e612f88570af521de27f84da84b713c412d487582621e2240dc10d00f51fe63fc881b03ba1c72439c1df102508660bd81b2842f085c1328218834b05bc0d24871878604822d4c25f10ae16a2437c087008a027216dc2e305b609aa436c08703de0cf4023809e90d717ac2d8c6010b61070e02481c290d3021c0248337013d219e0f1809e8163022405848658066073c0488847845a159430685988507022405780b100f201dc07e82cb0506211a2aac0910ace15542d882ee90c715a4430c5f50ba9217e173840b00760bba010c32f00420d3c22e832890bb0814054409181020242054c0830151216e0e2807890b312b423a48578c26168242ac1ff09520912429c1bd00f1214621b8302909f070403c44b5865e12d41a78366909b158c425c60b0add160630585809093160c30685708b1b17b42ed856a86d718042c6436986d20c641b54847833e09aa0e1c33705f106de0e181b704d5) (q (ReplayFast.packedGroup 6 0x28361e1814707c5175e2eb856d1329282e43e85a89413042403d4a07869a0c02502c84d0545280e0db824686b70d041fa835a94030ee41ea494d802e2532455c13f01aa22aa4b3c3d508a2259a1b3c34d06cd166e1b5859a93ff0d0c255835c92c707fc4b149fd87520c024fdc3a905fd27e621082a093eb0cd44fa49f787720f5a4fac42105f127ce19a842105e90bf619a82fc85ef010c17b48838666220a4f8c5ad0b6e16c442585610b9202a4038822506b925de19d897693df24340824953808a028a252c3b912a512862528323094122c619e80a28ba30fd44d385d11161047e06a811e8f5304dc09a86de8e031c043d442c5858a084a276c4ed04ad24be2e6892e93db14b41f0494b8052014c4a5807093d7101c49e49e98a6a122a35ac03f0d6909c61168271045d27860a789e093cf0514051409383a604ec0494931806624c20d2c439034927960d681cf046121be09f886e93c7239c102896885470d24151496992d208b24f0c04703da028a4efc35300c61834180815b07460fba4eec06100f1276e10880b7131117a62f483d4916f005445b49d9869a2272431c34500a60d742bb80708d230cec0a28690831709440c5442b90c6024a20dc42b0836136a4bcc9971329225e1fa834106bd10ee18d89788867144c229889687ff066c1ff843286ab0d54031843b0605275e1a184ab06bd134e261832f06cd116e229845b09a5275619e81f1014122c61dc818c915300bc18482ec80ef22c4454807693a700d417642a187220a822fac32d0be911f619c832508fa0f8a4e8c1d70121235e09388d6939f0ff41b449cd8846121a481c3d51206175a06bc0d706f1272e4d08094939314ac24349c785ba06ec123495586722552499c067126514be032852e938b0cdc17b4977828a25da4dec0090ac521ee1848053068a158c2b3884b0abe02a40538071137a03c415c819904ea21ea4e1c12f001127060298345119a15bc4de49bf80c60d4c18048f186a223c2348c03d01391a16184835a8cd313342274667868612bc1ae4191809603a401181908ccb0d141ad42a382ba2332150c33305e90a6619d814f01450a5e15082a305321a42147c6670526199414786688527199c14982970d0923d60ef89be8d0f014c47a80708d07018c18146678cce1a0c14f8686937f076440049bd861200bc03749bb806a02424dcc3450151160629683de801316044258349001126de20988c2927b00d449e49b5868a0d72271c89106b909be271826e936700d444382ec936300b44d7c05300e126b609780929357019418149a98096038a2aac2e70aa92126068812b125e21242ef4881869e22024d3c453068615e24d2c4b106bd268e09b89951343218c1e943e58b8e16bc486431787720d0418b43df87be0c6c1f2419d8596085203bc07700f206740844419807a10624cfc14f03ce02824cec56d0bf1225e44b80949337010c14149998a260f5a2d9c5b307ad265e300835e913f00a4029887f014e227c03782b901e2087c0cc85fe932b00c409b808e9327224417649918262263e01a808e8a070b9c01a8381026e023c2b185670ad215e42d8886111e60bc220cc33d0831123e26f84f6890f121c18e848e8a0314042818328931b005400e819293170b9c18485549313018c1a980b0930f018418083ad00ed09de27082770209261619588ae93070c442e4835c93030d141ae85cd015125fe197836492fb00cc0ee809092f7078c0514971859e15024aac3f912e116ae28883da8b27011c2d5440d92aa237a0d9c1b30b2610324bcc325091125de1e183dc8b2716fc2c94975808a052c05143a1870a0e4c494438f87420e3a493c3c3024523d647a855a88bf123c2448501124d07960df81e5048d0e761c289288717118422f839d0716136a4b9c8f50b8917362ba85cc8b1f163c2f745778ac217322a9c0130aa615da4b8c52907b525be01484750b1a02424b6c601012125ae1dd831692d3212c2cb4885910a0bba0c4c4f10311259e288848c92cb074422985a3038d258e0d3824492c3011419b88fc8b4717b42d1495f8076102c178495d874e0c02455c02f05da01bc1bd88aa8313062412b48a991520b2c458495b840a02aa282c1230a0a0482141c35300c20c0c141830092b301842d3485d869621724abc33b028a0272137c26f09f125364a6887092ab0b1c091490d8072243220cc0bf013f07ac04f41a1878e0f1420c842909b505ce0d0842702e521660248337110510160d0840502e5071e20581b988a62162088c1b9038d0426088810904d5254e1a385788bef02bc2fb80b092a30e3449445f7859617da429c04100b602e4429494f81aa048a4a6c1650652048c2868288929715742b288dc92930bdc17c8415070d09662138258928f069c2274945821e05bc135494387f20f6a462c16511892506026833511f9041e087810704d5206e01f881a8a5f019c135439f867214bc1cf83e28a0b0b1c282493f80a601ba49ec92b011d24ee21b844892730cf40f78047014524de22e88d2926b21f4471493388720c12498c1cf0121243e19a890e925f0d240ae80aa89e7038c27980e4925b0244495c87d05dd24a6230892788be136a492c0e301ca13cc12b42eb8a52122a124c37b05d6092407349238ada170a490c8c309b61184194491f866a0ca248ec1a700e1) (ReplayFast.packedGroup 6 0x14c3b388a50aaa159c203855f128e01c23b3c08d018a182c2f187670ff917fe2658a83037e17fc3b3c1cb03be2a5c170881e8c17132c04680c50c16178c36381bf0bfe178c36381cb03be2a5c17086d28c17132c0ff808d018a182c3b381bf0c8a113425584370ee11d9e2f181ff0c16132c32284a109561d9a305c035068a29ec30580909517077c5454a97837e132c123487d8b5221f401c492388a6248a54ac40b08e92a4e1a485788a67018418245218a4214cc46184db070a0e94468837900360c02548c06f011d2a3e1dc83d094b329644ff4a8d8aba15c444f4a8b87e21b4a45ec8a5117a24fa1f8c1e107e124b6203892c8b2b0d144b6406f8696014c2b185671096157c05380a90b2a01ba541c5e30ec512862658351086e2a0c4d584a1036d11de22984ab08ed2a2622984ab08e92a1e2a6854f150b13fc16685409507132c29f4125923204924c9c99306b917fe5088554886704ec21944e98bfe13a42274a8183ba1d7a53fc5650b8e0d6a53ec053039600d453d81ff0486069c431807108de235253dc053006a0d144c0887f08de221246bc4cb037e14fe21b844c8943083c29f84a08bff113c2268403085d165607882b9040e17fa1cdc5af11ad043e087839b07690e4e1c9859487f70cb41fd888094f313244e74a778786051c1f04a6d8992113a526c3fd0769274e1288a4c933313241fe8a3091670cb41fd88b2832300d417789d3080e0642271c4ab0686138a428c4ab068625b22c0c7ef08161efa0a6c14d0b01125e086871e87cf0e041dc899881bb0374037405b80b61f320b8c171004901de22984ab010202442b585630aca176c4d385c7092e0f9c1af405b8f8e29b41848077095e12c402d860f0de1016e03b84af096220d41a9805b10a1211e42389d080ef01dc5368309006a02343e889d10ad6176c53b80cd00c60d4c18189890c1e10c40ff86c514df0d0c5374a7786a6016c181843100ee00d43e889d10aca171c2b585db0ac60204173860f06820d7c3e98453134e0f9c24b4a75821a0e541da4a31876a28c42274a7384f609aa536c7c700ee00d43e884b113a215942e38a6c909f01044274a71839e2002519c347146529be229849884ef03c413b4a69874629a2530c4af10690676031819d1311295e0ea851308f5116e24c843106a60c0a22cc45908b52916296854e80ef01dc3e6471d85de21ac23c40eb84a2052402380e701d603fc0118073034e295a03bc077148a1c743e38a610fa2231c3db4a618fa229842588a6d86820d72533c1d50f91298635c87d10b8e29b4307802f0b5e0bbc20388a906f6222c2588a610fa61f3c53387c894c329843e7890d0efd29b61a087d10c1e1714031835305ce0c0c21a87d308a628cc535c5250f4d29a60ad83ee83230dec0c84a5d810a297213ec27d0391299e0ea851314cb114c23b4a61808e07b40a4825101d6008c0c940dd81ba15424a7c13f129d1c76530871c918f12c44634a618c1e1c945228a6103fe12c4393834308a6199c2e585db0932298e218868386a61a0a0cec353033a068c1814a35810a28d2530c07714bf03344c444a78a72129a38fc0410e3d29761dd89a694a316d42f6847a8ba30ee42e8498386ba228e451822c828305040914283816a00f414148c790be00ec20581d10b62260c463454b94a221d416082cf0a95294616682bf0a9522ee0ea88ba9497294423d452594960fe428c85250b2a25da4f3c33b13cd2596173896494b703fc1da4a59934e171252bc1ed031529560a283c307c5291652287cc94a717b423c400f86d6003c0bf4a518462222c2cc4a4f81aa04fc0724a4d81aa05044d44a4b86760514524c3f90ef528ce0428a32948b01dc5224a478816074423a4a4586121ae20cec60d033a262203bc3530e0a016c05a803d00ed1a2e34683a90d15234e19d88d28f5b1dec29288c28ef70f841ef8393118517662ec877b026e1eb23bdc5d90ef5290e00c82ab048d10b600b842c923b014448e88b694830c6c192848a88fb0ce4243847d09191e263c4813b026e1e0a3c4c7df026a1e2251fc7e302761fd251ec1e9147714d42434a0b9416243251cc03512db25b41ae4a2b867214d451589e983d227a2490c339124128de19c8485064a0f6a50ec319143928d61a08a33877a15e2518c0ff034e01ca4e6c4c51399093e0dd824e945f03dc07a89a88bef02bc0b185f6945b03540a0804b04a203aa48cc3c7123128ae19283e094530c6c192848c944f171c44b4a25932e023a127c24f0031288e18c8323091928862788256943f17241ad49ad81fa09aa2adc5510ab52266177889106b5219e028881a87e3094400c431186220fc2219c1df08650a5e1a2886685270a5c149427784f209da24dc4ad093513e6040889889bf137c27c491583be26b2439c1d710e501fe0ef807e83cb13140f248e385ce245201cc03911c5267e19d899e91fb013447e48c7918e0bba4bac33b12e9278619d89e0938b01244e24a1d8646122a50dc141023d286650b835c93d30ce44f448d38786234a50bc89105dd285629484869427108c2274a11880e113a42bc34d0be91256256849887df0ee41f743f187720fd42498495112e215c1f84a0f892602a242dc0c110b515f62be849e8317012c0c54935806a24d44ca48d793a6235c4c742a980920aa20e3c1d1038d))) (q (q (ReplayFast.packedGroup 6 0x158c4d984c5065e0d941f984870912144422886d914020b9c04083cd1525091603780210437131442b416f804200d4009874f114a159c2d882ef080e157c4d781a70cd10086037874f0026036c0b786d7098a00d401088a482df05bc35c41e5880e039626280e4836714a451b4191806a02442b385b105de101c0e284c5089d063e0f484870a62117a082c13b0ea503be177840701cb07a44e440d3864a0f8a037c06f019f0714127406f80de004c238818f037e012c0ba80db003a00d41738081043a22f4452805301fe158c2b389b30abe16c41bd89af05de064413a84e704a2065c2a880cf06da03bc07281b307060f24082808d0af6034c0898156836703bc13a85cf0afe04120cbc197080206ca0b7c8a5006a21ea037c01302de01bc0c7c01d0d8505be2388013003a1b0c06d8035114a159c2d882ef10f61602010c5670b620bbc203855f128e26ba009c55b0026072c01081c50aaa0e32010c55b098a072c00981d9043a1d3c204804b037e108c21d818f02de008401a87d30d722a44093813b048e1f3a0b7c409009606fc0e5855b0846063c0b789cd098a023406281e5048a0afc10d440980260e360ec87b685af049c4f54247872a0fdc46885f480271f24009838d018200fc0e581c5099a216c12382d705ba232a1c6c0130e9e156c197838d024e10221c6c55b065e1d3c1c684098a8606fc2044543865e150c204c93d039608742038907081205ec4a586b8881300d435b8a910f890e362ad838d065e1d3c26680350ac2069c0df84090f6e1ae42ae89af080e23522b0c55b071a0cbc3a784cd006a150c20487b70d72014c2ae84070826107c17785ad1096246404588df02b6029c1a589370fa5157602981cb120e10ec3e988df0696056c34380a702f62212204c7cf02621e9a1c6c32f099a072c204853513d2104c20f8a41143a0c9c1f1838d124111a63d981311061017e01a856080271d3c00987c90f9a072c2ad84c508d207140e5855b068a00d409385610f9e157402f88670151158626284091456101c1f982ef112219922aec571109616bc2e282ed079e19922adc01d0fa1155621188b7092d150e21183f088e724f4047894b0aca05ec546421b8436150c44d890488d324f420389c8885b145c26d401380261f220bcc5ad0b6e212c2b0842c8027004c12881750396007401a81bf0032101c21182ef0b5a16dc425856108e21b0c3f78345113d03ce29a83390919004e00980f30e9e05e422dc03505de16c42e487cd098a19941f982e10a56153a216c9af12c621fa0bcc03505de16c42e485b70ac216b442581cb003a1b0c3f78053135e0d144da80a9034e2152079c08d0189004e0e5840708b6004c216801d006a03cc1a2808f0aca11a42aa401388b6101c0e5842d002504f62cf86c0802711cc0bd817901b6007401a8081027a20b436d83c9068a004a2aaca8d0d9d03ce40686e902f6252a009c2e700a603cc038855d0b5e004c1b682ec88e700744004471803a1dba234c17b12961b6a09ec80102f620c441686db00a601c42af8a1e822b212c43f40f380a601c42ae80130d0e0454079813d01a6161a22dc407039600743b7842d898a272208ac0530d0e01c408a855a8813131451d40238a6a11f200ec023003a077c3e442c794220bba127c0611035008e2aa8407049e008a00ec023003a1554203824f838a06d202fc1ff04850076120802310a6007202ec4cf139d00760e58023003a093c0de80410182133442d8247138e017c02e82d704d5093e011801d0182119c17484cd038a13a432284710c8d04a625483f302470b84522401d803a090401181cb006a1d3c3bf87cd11c610243e7812702521e9c09185b10b9226d4255818b92b21f4a091c3c3037a01041778407116e063c216824f0e3e05bc09182c7021100761208023037a072c0c5801d092d102601a808f127a159423785c713690e6e3558a0b0d450cb626688568047008c35c424183ba1eda0d2c1b7089d008e0d2802300df00d404885670abe26cc1bd8555080e2662011c1a503be072c1208023017a13340df824705c21f22011c24103be178c10e8035099a06fc011874f0efe238c3e7832d07ee17d4440833f064201bc3e94023839600d43a787c907e209440c5840700460bbc49e85b7024e15844d480ff127d01be546806f0735093e0f08147085a21c2121c4cb048506963e686b9034a09040df898b0423101c0dac4cb089d06960da8063048206fc0ef81cb0422069443a824f0c1e1f4a127c1bf006a27fc2e385650b5e237417784070f92093c1f888c505571dfc09487a68423018c0ff82110fa6114c1a184ab13fe172c2ed845a84870b8412142418bc61eda0dac7cd0bfe023406284690b8606d42aa8407006a165425485e310a21adc0df893b0d8906d62f1821d006a072c36381bf048a090425489b50b8e16bc1778407081211cc5458019055618fc3178199036a19422e1c6a708d300d404082e70c160d140298767131622942ca888f0ac615b4234884b0b860fa405347678396182c1a285e30bfe02340628767037e091425489b50b8a1724425855f113d1d9e0ef860b0bc6132c53e82e10ff5182e2ff808d018a00d4305898b080e21443b381bf099624ec3ae47678bc61d32305c1cb150206fc26582448bff182c36b860b0996023406280350bfe) (ReplayFast.packedGroup 6 0x1c560e289dc8dd3005c09046cf880e0bc2351c3b907ea240a343c883002a169a237c05308dd19be05b88688b1b22942c681b887cf08141a583e68cdb0c244314591915e0c6444e4555838e02ae1a185e70b7a212c102840d10ba02ac1f5836c88df212c4dc42198b4e00542324199861200bc029834508de0d744c0855510c617140cc827510960864053859105730ae407885a08bb30c242aa42f1806a221c17844e189c213da096c5d9025a1c8a335c047013519a639a872f08161c6a096c12d0dfd19463fc81d10e2915de06684010191090612087d08aab0d142bb44e389c61cd40e8871a864f15543fc431f863e0c9c2464647861228e231fc4c1090d028e0fa80a28c6f134c186462f86420c02315c12f0f5504ce09987a681a70c740694629806210ca305c45309f102d605a899a8a470ee41fa842c830329740c0448b805e24ac452442d8702268a0c1c4c1030624a4291841f090d060e244848b083e104c216417d805a01b2001c183000605f2217c4d509b210ba2f2c1490bc917fe1328261039117ee09382a8879b269c1e6407580ea275a2fac40b0705140e04083b90692140a232c31d08c9179619e81f112a504c61bb8131137908660cc821f043101e6030804311f201e41d584410a65178e021807b80c201ea24dc08b11a510361a5849a84930354206403b807609222e7c3fd110114ee29d849e826b172409a45c3868a014c4b986848b6f12ac53745ab8b4a277a2d4c0610382109c29388af11260c64477459f80c2213a2c3c02d035a01c21c6c413071916060d689b08aef0d742bb893e88cb11944a4457f88a6168c0dc45618afa084a1e3c04d078d15761a5895a8ab70d34459455583ae29c22a8c381026e26842d445438a720fb2276c3b90692020c4b244e3839e075c40744d38b7618221f3c96901510f1e1cc88be82830f1c0a040dd82720f9a015c02b01b9133602d80c686e707c414c429d872e247a149c0610606110403c422f8b2e08ba147c453095a22ea0c9c4af06860d7a04ac0290129046e08d81d3039e201a08dc83703b2201207bc28f052603dc33582910cd903de14e82950cdd012e02582510325038607b811b01c20dca25ac0b1059602ba1bbc131011d03e609781d3012903661bb80f901b111f6023897a88e70fe44f642278c5a18ac1138628822f160c08b4471868a21fa22fca170d09116e18486670b9a239a204c1ad10c9100605c805a87e3130422743e38a82151a1eac33508421212123c309118d05e612383d2806f00dc0bc43cd8b8a275a1d0c1f111610e6e0df8a12871b107c490438383ba25f42c68a8886db001c00689a686d30b6c2a64285836e06d200ec3090039050606a8285028108ee11d860c82e70d4c03183030732013417d8403011203540b98024847708ec43a436587f2153a19fca5d0b890c8e20f89b685af01341cc82fa858f06fc21383f085171184145424786f62712122c4c7046508f646185aa846f109c22741238996048a119c3f90a520ce451b83a10909042619c8108843723ec4f940b3816608dc05740e5884203920d9c51b0a9d027e19e809e83230cec0448957078605144a640bd817a29e20c0c5e7151105ee2c7847482f3092c0c0407580ea2a220b7c4e310bd053651084ed090d04d6254835c821314d453b4103932e024203fc07f020502e605c81c500fa18344c482cb04160422082c1050eb1040e47a882081df1f8409d87f280df0e540a6405f80c2281a010c2ef05da101c1bd847c8027156c262802100260cbc06083668027004c02f817b0efd017e3a780210ab60714262803502de1f34262803500be101c177893d0b62049c2e4866507e6147202fc1cb14290086010817b00261dfa010c55b043601bc36b80ef00de00d401080910ace16c417789b300260074173821d00be1e5a077c76b00df00842ad8013003a0874037810301de04d450586d8826b040c01a80910aca171c1ad86b281df00d404885650b8e19941f985670b620bbc20389b306f613140d9406f8042156c262801300de0e6c07783f30682223a077c0350122159c2d882ef080e157c4d9837b146101be01089b3006a02442b385b105de101c1bd855b098a14a41fc8a3680bf139c04885670abe158c040806e804303bc3a7801d043a017c0bc881f026a008436b417980be156c077874f098a05e451e840708b505e6471882a80bf03bc009855b0e9e072c046805f018a05e40c881978da607643634191803a087401081350f91008601a82e70041017e077855b0e9e072c262805f02f7238c3e74179898a06fc2118a43139903be0bd855b002602340628797098a03bc0bc86ad068a1e240c84179868a072c26280350d5e05e41778407142903be35681cb068a00d40bc80ee80bf28f416b805e832300d4239417b80261cfa0b7c0910ace16c4163406f917a014c4d7827500dd040e01a80911366159c2d882ef09ce157c2b182e7010222f402989af04ea21ec037c0dd02ee065a010c93d0bf6023c2b3855f0ac6139c0408053129624fc06e817b0206065a009c02100de004c0c8402180de1d3c0098035004205bc122892d065e131401a82e7010202442b1856910c2091c0f48a6d047a08cc26984b506d2191431b833f06461b641f98485077214442bc83d5092628fa123c4c50bca00d4048856910c2)) (q (ReplayFast.packedGroup 6 0xdc4194406f87f201ba1ffc3f903fa0de431f82ad8a5a0ab42a743798c5e22741d28439086a146c2a782d905be09aa15dc33305420e444418415084a13ac1bc84da84e303340ce425f8b4e23c421b8351002a0e9422384650a76233a0cdc3a50d0610d428d854b05b20ea42a482fb0a7a233a02cc1d7095a114c102834b05561fe442e840d0aba09c424c819b07fe016415d825e856710f4128428b872e27ca13dc1eb12ea14d44f48a3d13c2053c13d82b30515148e0178309143114664cb814a8a2f05dc39345098192192220dc78d0a461fd21e0c00b006d0efe0d689e285ff085c31d428780661f92115c34b1096283c3b34227874a0bfa112c029006a1b8a111c227044608ac11242238c86088c31d421386720c941e083bf08361212045c213050e022c19444f5840a18ea0f0c7a903c113ae1e0851885d70ce417544b786121f82124c08b04910ec61fe854480ef0d0403b400d810600321bac4670ca10896112863486e3142426d837506e20ec2259c53109e9120e1a8843d04d714bc4ae826a856b10f415a446f8a2e244c2a442778cba195433a82770ce11176275887687270e4c24342bd87ea1f7a15ac9ad0a5e2222159c27b04c20af412d82b484f70acc158827b04b5084e287828882bf05840af41b7808a04fc45841778c1e12cc1a8845d086e15f446c8177087a084a0d7c8a5123625b42b1822508dd06a624182a082ef0d4422e84b70352236a032c5a700ca05da0d4c437041e26ac0bbc1b70a7d05860ae83f50b85057e18482e7005a014c04183f506b6170c2e385c90056057c0b085af0abe22a417789af06fa06bc0d481770aa51fbe3f780ae8fcb073c08143b580c21ad201fc03f07690c1e20283068d6729fc4c746b1877210b22bcc3f5077222d444b4561867212142bc83da894726ec3f241118222282220ec3770f4d0ed6045889484a3158425141a18116068419441e18d6204ec3594141811605020b8c3f90769050606a804f03c209440a08171083a26321e7c9b3079e223a40ec3f914e90e3e0e08236828305041c78a2c8847074c40e43f1884607041f845198a32250a431c3f5151d1e4e20388e0862f0c5c51343d18a22174c1e845178a2e15222a1c3a30a851d861fa86d8890325e43c9401f828a0f0c19d810907c2120400f85048bd30ee41fa85e9112d1cf63b0890d0e79216e11289ae87cb0f941ad4855921a1cfa429c13f12711d060e08a1283db1d040a181ed0cd51a360fb868c90a31304423484d898208ca274c1c509d1211e119832312a90a660e58299053911ce19d8472804314d40f88373029e009c01046058c0a123a1cec39d0286032c47448378982191222cc4590e5302144b5451d880e0aaa21dc1590c450f762e28896872710ec282433f867e27fa189ca490e5214641c983dc82f7025c28e401180220c4c0bd817e901b074423a4807807a04fc06a810d021624921e9c13907020f4a3bdc5cd06b51cae086872a8bfb0fd43874071834e06d2015c02d0b8e17142e485af0abe0bbc176807102ee00aa279c12b00950ed6296877a876712c453042e5895e1f1a0c6c13b03190abe1da80fb0765092606a804d0049062624e8a84830b0abc0c4414b804626ea07dc4ef117103d60a58975010e0f0c071c0d5008a253c090824902da0e7c07a80fb09e60614071423f847e0b9215bc273056e17f2400c29d100a0754403429d83b60a72239c14f08e511d622980ab08e9176601785d88743050c1d047fd92be21ac523470983aa1f42230c70f0a261c22208c4610821175621385d48f5b0d34181472b808a293a21ec35108791ca618d87ac8e2f016c06544df82ba1e9a13cc27909bd046e08d872b0e52073438b47fb909a2292317c0610601175e2eb83d686f3005400b83a50c5e0de23fcc4ad03ae0f9c1028001108d0a0615f8239050108ae16884a90456089a37fc0ab08ed16863c485a10dfe04e438745a18f121c2215bc0f1056e16823bdc39107bd15be0d1826a89a315bc4d744118982145c242440f881e134420843278ca20c9c3924651864e1942367c92f112d19be01a89d082070d14081463f86320c842394601932e24c22f7c9d10c022692020c041038201ea2bcc37b0d9d003642584530af2003442e45218a421dea2a2c4c3069a25fa295c52b0c7d0e7e131826102d90b962ff82e4863f0cf4022813f10de0c7c065439d8286079c154438b858205b218fc1eb11610bf61dc87668557075c0dc85e70bde212c2b6885d0002274214ec1d11025094e0f1866e828f0fcc03a411780a60d14017830913e103ce254897880970a8c0ae83bd01a2045c2b8402383ae1f4401181cf08461eda011c1d3039e072c01187cf0f6e1f2429584870096130c3e6404b890e12a418f8a291446012c3e5829d05f9012e0258565144d012e01a808f1322265409387a70efe237c4e9824904a2012c517894480470e2c3e48535090e03cc3db8023028e042415582530a8a0ad2155c53506720e7450640238f9203cc19287a70ff2049c1558023073e25423fcc7c901e611743e98451006a0b9c519890087171edc3e4838b0f951fbe25a81688fc300bc46a89ae887b019c21e8302830f061c22342eb89820baa3d9c881086e27ea3d5c4ad13c50e2e17e838b01e51e5e0ee88a48ecf020c549472f808e02722c9c0b70b25) (ReplayFast.packedGroup 6 0x2d20fec0b500b6024c0308043068200d42f783f50aee1d6435a8959052e106a0e9c0610aee213a05ac0010f95024e02184b1016a024c266818509620d040eb8647045d06360ff8a5e816b010c258809300b6133405a81858c8a0c2434d40b589620d040eb80350c8e18cc2f783f50d560a5c0c386ee81270004390804300021f9c1a083f50bde00a436a40438086018400080b51046016c4ac80930e321bec39884ed0e65024e02d82e709d626ec2b585630ad217b44308185077209bc2bb8349001a1d9c04986b50f45061640581c7108502d602180610002213c2bb882280f301e40064093826e24d41c088f280870004021870d10460b9c0668081044a27442b1882b06161d5c1dc884b0ece114436b834910fe0aac3f84043819a016c396883f0102075c25185630616183c420400388d627da000c0030002010c02480931106229c19b8049006625641d981848127010c02488830002097c1d980010006010c4e2837b01f6032c47481270af21fca021c2bb0085013e21b82b28087000c39280010006013c4ac8a6100660d042d480430c0206140c6831905ae093c220889c809f000c3888001000602d402784af03fa0d041dc809307660d4447885a7086e0e8c028821911b6127c0ff853907da17742ba89b90eb5024e30783b2809f0334000800306820d7c30085c70aca174c02788210126074a027c28d0fe6013c3e141fd84be2112027c6190c2e0c5c174804f084e192c17d840f06f61704431861109fa139428a41d38e6a1bb40e988a4831b120440740b58002000c019c3f50fe5000e0198049110600cc19b8003115e101c05a8049000212c445389590276061617b88af00d20ba447e83030d2a0c342dd860904b504ee25883f50f821fd44068758800700cc02488830005044626f81670c4d01e620683eb0ab9000e03c8033066e0004258813b019623a44348127039623f40e189c5080e13bc1bd85790222097412f800302e301d43fa4111873a059c31384df0eb1000e20384b107e60fd4001811102e207440d686ab08ea1bba0b8c4b10eca204440481d508e9044625881710222061436f41118c5a075433e80970221000e20384b1034e17fc0b880030d9a20343774003830a07544f187a51022142c12582d10006166c1184185901220f40e887aa82e31d0c3b287730ef2092c0e880030b1e2a2209dc0fb006501e6453803382e2010c441807900661c3a03cc03302e2000425883c90276032403c88f8827700041fa818d02e212c41a088970b9617142ce85a503120dd44df81ff045a069c2f183ad0d1901e606480430bfa04ec284403382e2018401980c911f2003e0078079030900ce0b88043110605c4341843106a600040c682510066159449887c08067075c25883410b8e26943e083f3006625641bc87f503fa187403b425189620d041fa86010f6d06161d58185115d06362d48170830b0c641804171800205c406682bb0962185c1a085fd134a1714387825f06161c4a0b8c001019a12c40eb86330c3206340fe8185045e0fe41568170845f0d043b086010d6d06162588619031a0d0446480290ad617bc2ce83f307ea0aec3e081ad13ca097c31682d10309063635c819503ae0d0401485ef07ea109c12f84470fea10c403b4189937e29a443a41858bfe142a0bfc54f03121532000c001105904ee1d7898706320bda088c67f0cc60a7c1528a4a805b04ec215818c80230d4c4df868307520eac2018371055d003e17b831900860a4c17d40018002044436b81c3080e0cdc2ea885904be004407d80cb10d2072c0074011866e1754405884303a206b407d87ab0ee9003e3f883b9068e1efc25681ad005a0044007411180020ba40c28427019a111c08884370e6612b40bf411183ae044422384ad086e1fc20c2c4eb00020ba4117825f0e6612b406681118c9a19143198111030908be11788c90ad617b418788830542005420385a704a10c3e11787ed010223242b180cd0616097c3f8430b895a114c30c84a484a313ac0dc87f0845f13ac174825f0dd612b4066830e801f06e42bf800f0bd505fe322864b0c9a123c088c6070b720c2a000c11112b20a0c4e281c3114e010c42c83030fda1dac00084ad105d00061a483b900c2256420a8043000224cc2998441070e28243df87f104da0744102800d05a208ba000c34912b20eac3df87f103a2114c0004111822212b44ac87f080f70c741284001840a010c03d81a7045a0f9c2cc8597001600042c585bd02fe1e4c24c426f81021d8c3bb826f126104461c788c102221fb2187c6450c66193418784d3030909b629e854c84b7096c34c411189d601a41748111061e07dc344411189d616ec304826d12b20d4c08883f306f21c343f8860b103d0446341843900c2010c4df83a70222066c0fe868f09c21a2a137c347124509b606486330c9a061624784fb09ee09bc26e864b04da19040c2864e84b7123c27d826f0d2e09b412d869289d707440eb871886cb14b41b2848385be0b6424144b78756224a224c4370a7e111c0d38407096d0aae0ff88da830f10dc0c3853e852f1fe40d3820503ae0aac2038449086216dc2f985f90aca15d414b430587f211cc1908378860701841d483af060a110403d40fb810e0cdc1a989c50386018c1818435137e03ec1d5842506e314041d485470a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x2042558343079a0014512404d84de1b4a019c7cb050e03bc04e87cb050e03bc035804d006626fc1d186830116056c1fa816d13ad00ce1e48085025a054c0728711006623742b185a5005226fc06c815507460d0c51284a9015a056c15240ad937e0e941d3868306a6018c04488750166083411c8235034a08dc4678405004a0bcc28082b10a1a0942042c3f5010a26fc1d2835301120d0c03f80f701c202b415682aa81c300a41a980630bee0b741a1878b01e6038207bc34301120d4c4df83a500fe00a4306823b10ea08e4070c3430f1604dc4ca83b91206158c28885a504f102164df83a506a602241a183f50e2201fe19a81e901b601fc17a84a906f60e5c1af891f091a171c1db83d0809b0e64341804d05f626fc1d38085011605cc0b4843f033502164a089bf02e605541a183c90e2200a41fa83b908d210743518a250ac60ab428884a90b4a08e413c407f866a036c0c7406b879201ac2558683011602142d082690b8e159403f4085937e0e9c34184ab079201341cc82fb02e6055c0b487a704ca0b3c04283bb020a10fc1f987010c360f32045c4310c1a08ec43a81ff047216dc2ed85cb13ae0fcc0bf407f8792237423085e880d70d4c03183c90d0626fc1d3806b0b4201fc07088210872022c0aa80ad0e220ab446e408b879205640448165118a0a14212842704ba10140fd80f7023a022c179802482db0a9c2e240e18d060d4c0448335086a27cc14584c5070e14041ea40db866a10a4070407f82b226fc1d3868306a6018c306823b10ea02cc1068239046a15bc10d8821046e0694212825d01ee184c48b854880d726fc1d38683079201341cc82fb00d605cc0ab816904ca0984167810504b210941d6825701cd01ae341804d07320bec220894101b6018c1e4860d10ea082c1068235020e0964202824902ae1c0413b872500fe194c035866081170a24286808a81ef0b8c07b410585f610fc1b440ef81de27141bd81c3080e041425583f502d9041648587d081df07d4382802901de041412d8752820b0d5c0fa8705079203bc08288dd0ad22184062876f03430f244a089f3098a09040ac837b0c420d640d040ef83ea1c1401480ef04b61f22077c35703ea1c1404080c506860f2407788dd0ac6212c43f87d1128209040ac84930c2a1292077c5a1128203ba120c941098a168421d41f5855e1c14255845304820d0c0fa877e8483119c16b82c7080e09044b742af81ca1f42129c4cb0c3d06861ec851105160f52070c92903410276341806301120cdc0248253016e271404e840501c21832155c029079223744ca841d0f160aac0a080ee855b0fd41a085630b4a0622155c24d11490a9e2d282a586820fd41f7429f86a212f421b82190afa019214bc75b052705dc3ae428789421f4a13ec9bf02ab0d4c03183a70fdd027e0f5833d013e0284022815484f315242a189be84df114c25584f8805b077c01642698956225a12dc4ab0865094628783288497071c446855c844b144c205895f044a16d418a8a52845f12e40b842258b66257a070c0e10049088e22184450b2107f60bb819c83f3075c178400d868a225c1dc800d0b8907d61fa897883a70fd4143409183ae024402cc56b00b2158a0e4c63704f1061e02183e282db01d40b6857882e300043e3416d839617ea007c8f900c2003a016c3b907ea00b205ac7ef01fa26fa02cc59d0bb6212c02c4001800202d20a4c70b0c561f72088c9c30ac62452051c02f0cd900063e8800101461f34258805b0e2e191418486a4800300040b687cd0962028c02d871702920442051c0a300b61d3a051c00100b61f34258816d014605c20c2c4df014d05c634881108147028c4f083f9067612c40b885250626059c26f809714ce19ea051c4b10146051404b816709be19ec0e881d5060a1eea0b6c7cd02da061c2bb84b10309061e258834103ae191c35c416d8f9a016c2bb800102da061c37a416d8f9a15dc000816d030e167c38183650aaa1c4a0c3c4b103ae18cc2cf83fe82db17c43e684b10aee07e20a4c05b0e2e255c023833b12ae051400b80a1124e21c41cf814904d207240fa82a7058a088a0a4c16d071617fc0a441718382105c227416b88a61ff20a4c2cb0445028e18280a2827729444af40a3807a0cec051409391ce17340c940018fa2000405a403b8c1e20a2000c7cf01261f3425883b907ea00ec17380010e2e185c18b83cd0276061c3e9413b8c6619ac093846d0bd1024e3e6805b12b21d3c1dc83410962225c2e2800d0fa500ee3e6803b01261ffc12386c0812700ec02d87cd0f8207442058959027605c201dc05b05ce1f342588341077200ec38b8617112e0c5c2e385c508ae11542d7864d01260a340e9814902d6190429f843d04f9074e4af837f06fa13842ac8602812712c444b85c71116191418486bd14ae102c35b403b8f9a016c000895909620ee41a088970b8a024c01d81498ebe0034401403b8962225c2e385af0b16222c0e888c70816071c4af80390f3204341278149034e00ea049c4b1112e171c44580930f76071c3f140938962295c147840b0f89010e2a782c30a8d000604980430962000405a805b03fa074c11286690dfa138c23a89590e6d08960e981fd016a016c049804309620d041dc88970b8e1714445822512b21c4a112c1c7001a1bda0e9c09303a6) (ReplayFast.packedGroup 6 0x157c04f8779061229fc452409f8b2a216c238409b8612199c2e38565029502660468097800e021e10e8357019a08740fe40858a5a0b8426583f90086142a015c385005501c600386b8809b114c2d18a888097076c54a40398b5a00e2023c37b0a220a74205813a80570ce42948183109a0fe426081cb08fe1582010c0070da1004e2948021028a004a010c529005e0c2406983df12220fcc203845e8027021c19c802f0612007420382ef0b62172434283f307b629041098012803b021c24381ef0027026404b80ae80230114043813f10de026c18d80e2800f1f1c003801301b2004c003801d098a0ce404480110489007600280130fa200840df801d0682183c38984ab0422148a010c01d06121c0c0b784a10e2500662628847070a060a009c74f0026001c002801903d625d4184877f0056021401081090b620fcc2e4866480570d14184802b004209ec2d8813480571e9c27987c88033004c0038005008e072c0f187d1009602b40298083067600bc18482e7003201c402683c3028a00ac205866507e60f84288871d08a2126c3e9404b81ea0e5426f85c313820fcc52d4047800a001c009833b12ea02b404f804708fa279c093804b0f4d027e0028007002625d40568053068a020c18482e7013e02c43e1802b0cca04a41ae40b180320a1a026c04d0f8902b63c58019009a1e3204fc007002625d4002877f010a01c43e8408586760f0c0a289e7002e0484282815b07c20fcc2e14071868a00bc18487a709be270446685710b5e0bb442f80df0159004e002830900261c1200cc4ab06860c244ff85c5109605bc02980a30bb2260446680f104ea08241038556800f001c03880050032021405b830906820392042c0b71312082c1a98063096a183404287f313aa050c0b4826304d5021605b898904160d4c03184b50c1a027c0b188c5106207ac1718084813f02dc04f8830810b1314501401980e2001c4ed800500e2001c00c80b7005e0c240428593063202cc03185f70376084444c4085800a0c2404287d2815f018c1a9860d0fde03f418388f6810b05bc3db4019868202dc18480850b260c6405988330b260c640f1802f016e0c2425589ff0a461724203855f123a02c425a80af0bee082c0b181bb003229cc47540b380c602d43064085906605bc3ff40078942001a026c4bd0891001e3e78071000a01343b883410612001c042835b0b8e16bc42a408583d600bc1848357063e0d6c263833d05ce0212003c0e10e7e1dbc18482e7067e1e9c18489ff0b92157c2e385af0b8a114c17384a5000e02ca070c30907c9036e2e983bb12ce1ca2042c5c70b5e0bbc203848908a21ca43a3404d8f9e01c4002830900a60214026835b0f4e171c2e485af0abe2434059878c810b001404284c501b603841cd80ee81c300bc029834506120b9c1c080e1132503be0af877c81b70d5c18f81610f4d02ce02288aa810b1f441a28083005e0c2417384ab13fe29644c985230b8e0f2c445819908ed01c6250807101b6001405987cf0fa203bc0178309010a263c0828a3e810b0d4c031802f0612159c2d882ef080e1a0c21c8435137e0e9c1d2808481df1314184802f068603bc07983cf039603dc082c1e5113103de093802f06121e2406a8899080e0e4a079c3090d6503be184802f14fe1072059c07101b6001439187250e260d0c017830900c60d4c3418439086a26fc1fa83a7074a1a142e385af05de101c042c4c5036a0b6c0d280b3059e0212072c3f507720d6c2d585c480e3001418480130e4e001418480130df200143918343005e0c241fa86850b8e17242d7855f05de26bc203807081c30ee41ad822b0b89036e00280db003a1c9a06dc01d06120b9c22984ab0e1e094c18b4011908e107c00840d9816e267c1a9819104f902b6025877c800b1f2c00282bb0f9d02a62b585db14c616da04ec42113e60cd42088447086a0e1a045c2bf059a0216260846e80ff0d5c138406b8972097a026c77b0545001600287c6805b0d140bb83f5077200b401283dc806705dc117402d90961694054802787da07fc253402586ae12a40b8400580661f2c026809d0f9600cc002860f009900163e5803300fe0134362800501ca1a6c1e4813d07720fd40354005800a1b141dc83f500c6022406d86db0d0626fc076840501b20094013808b0d39001601683c90e02250436d84ab0d7a1a6c2198081000901fe3e58033009a021402686c507ea02b41a1807f0d8612ac34d89790d5901fe1a183f506a602244df83a500fd02b60318141049210143414085810a1b72016c6e1128200b2042c085015a036e25586bd0d3618a435640ad8db60fd41e4808502b216841a98335137e0e9406d82f507560ea433c86570ce6072433b4005800a1742026c04d053e1b72016c6a1005a1bc2026c04d015a079c1548127121603841dc83f506860d7c2e385d302f102b6026890b12c227141bd80ad01c312ac36140ad8d5a1af409c8578809b1a7402683f501ca02b41fa83b90d5a04dc035c06b0d8502b607282c70159031626f86a4815b1b6c4eb85c70aca1b1c4be86da81170f240f089f3098a0e6c0cb837b1395013604283c906ae03142d081590d36013425586c3010a1a6c35789950ad221840428357018a0f242d081a0809b022c02686c28117131431140858d3a01344a086da80d7)) (q (ReplayFast.packedGroup 6 0x9cc16b803b0de5015600980210e25013e271871b077e1bf201dc10105a900be00380050042087403f4021805e21640358021138a0dec0e18407000e001400884b1043a0d5c065886911d2072c09385790fea06e405587588043001c03187ca802702340088007000a005c009802108ce0162010c8c90aca171c2b585ed03ae00a425883410bde0fcc01d833305420e442038415084a08f423d4013800e001400980111192158c42588e70e9d004e00b8021000e001400880130962065430788c90aca171c01dc8971065008600980170c1e00440038005119215942e384b1043a0d5c010818d08110086258889705762042009c011000e001410e8357031a004a00bc0070e42005c00380050022119c10e83571192158c425875511ce08bc3f54017800e00ec0038005002208741ab80cd131207fc385801381522322008c071002600440108859002d00860088013002e0654009802102ee1b12010c0130042004400b8357000e001410e80c702ee12bc3528205042e013c31d81a90c61004602a8013002203b400b4011802600840bb8011000e0014354869f0dce1b9436584af03a50086010807180261b6a010c02100ab242c00980168043004c01086da809f1a740e786c6802f001c36a4013805e005c0248883005e01ac003800500aa01c43b78835002620c200bc357000e001410e8055018e01c401780170ede05d410e85d5084e0c6418e80870972013a043c21d042e021c31c840f0b7e181431e401780e20d5c0038005043a0154063832703ee1dbc04480171159022610e82170c62021e102883480e300440174055805e0154031c1c30d0610fc07d405580c6001c002821d06ae03342d3821d0339011625788a3032500be00387ca8043001c043800480270fd4049401189820272003c007002200842508006802308740098054800f001c00886dc800f004400983570612001c10e8045068a1c5c038802f002e0d742e2884b119a056c044814507861ba44ab402f805e0d5c10e822f0e2501c61ab8007043a004c02281170022005c05181ab036208bc0384089845e0d14184835d0b8a212c15187b480e30d14184835d0b8a212c46680531372176441980f1061227bc15c857a805f014c1a2802f061202b40d7404580260044003804500b3087402ac357045d01161ab821d00b61dc200bc21d06ae12a4000401180260d5c02a801100e20874022871700b2022419d808b028a255c397801710e2056c12586b6811701c402c8205043a004c1ab805b0e2e00442488167042e0314312408980b2004404486d880b301c410e801306ae016c02c408981060114255807388a60b9c18b405980221a9a022c045002301541a1801306ae0c2401780070cce087425785c700b6264c445837b0e2e01cc008833b00b2051452a80a10a22072c532405986ae001c10e801300b601cc22983090cce171422d82e714661d1a008c247061200bc1a184af1326199c2e385af1116116c02c876d05d20a3c1c0801103da1cf2039c357043a016c22d875a80b3114c1848667005e0d0c25789930b8a116c173805900e628cc3a5407385ce0cfc1c0873880b3091c184802f068612bc4c9837b0cce17242af85c71116116c173876d067e0a3c3a280eb0e91015602a869d00260d5c038821d00b6015401a807313a20164352407380261b6c02ac013000e0c2433385c70aca0d5c10e805b08b6052c37a404580261b6a00fc1d50a261bfa009c0130d710076294884d05d6130420f84130396230c2b040138116004c02a8045000e0874017830906ae05dc1a080cb10da0074177840700e612a4119401d88ce045c14b4013808a022c00983410a46101c260801c80270d04022808b09520074009835301120e341b789be803b14a419c8911064a004c1bd88a90b62172434283f3003e00741f0408b8132145c02ac007008a12bc1a1809b0a450116045804500aa001c25783430a46101c0e5852a808b022c3e78007008a0c24257802f0686264c1c0877e808b025c0228939024e001c25783430a46101c02a8309067a072c0db86670b8e0d0c0e582e70f4e0fd406d4045800e015418484af005e0d0c4c98381008a1e0c0e6878e808b001c02a83090cce025c19e8343095e148c20385c703960b9c02281b71162049c04f82bd01b61ec204fc1cd0f6d025e1ab8007043a033418484af106d015602a808a80e70d742e4855f00e60a4a045c1770fa501ce2c0880280ab001c22d874f00aa05dc3fa800706820874184835b0b8a015e2d281770d060fd40c48439086a26fc10a83a50115015604c8007068612bc291840700aa015c39181f10a55015e0038343095e0c24017899300aa0e0404b85e50efd01563e48309000e0d0c257802f13260264382809f00aa1f3c1c087b710a61dfa02ac3090cce17242af85cb0b3a171c2d784af035a161c039823100ae01543e7827313de0b4c43c409f800e027c3e78309068600bc257899306fa199c29184e70b8e0b9c22c87a6813f0c2433385c90abe172c2ce85c7068600bc257899305ce06b42c380730462260c3d387cf00ae0154394831107020ada04cc00700460264184848b0137101c4264099800e05dc04c809b013e1dc4056c02f06120d1405689b50146171410f8114815b088411484d110fd027e017830902ee22942b185671096) (ReplayFast.packedGroup 6 0xf4023c21d045d00f61fd84a10025001e09b87ce8007256436a89590db6011c0268959000e000c25086af007a012c0ee887d0db1012e364804b0d9900f6203803c809b0fec003404b870207e2001c8d7008e001c4ac86d50db61abc35d83fb0cde15a4430856305ce1b6409b8381126a000c17e4047800e256434d80458662173a003c959000d00f621b84bb088d00ee06184bb069e10dc2d3836700ce01ea01bc9c3121100be1a787b2805b130c3a0402b834e0f9a000c4a90001009e2298494804b0d240c24001843a0002010c3c501ad007e25e8064802f21cc4524005800a024400b4005800a1e8200ec0050f4500660028786802f00143cd4013800a205a008c0051055003e0028822801b00143e6400b800a1daa004c005105d001e35f8005800a002405c800d0022002c0038177001e004c3fa87eb004626ec1a080570ac5002e0068013095e00441a1800b0a320fd43e74011801a004400540138012001405c87c6801b0014382828300131d3c002800907e2001a004c0a506ae001c0bb8005001202340308013001a032400b82e50fb6008c00887f50d6a0fd41dc85510f19005e0038177001e1fac25787d48027002400381770016003400987db029615942e3889700221fd2009c08d000e130405283570192001c0bb821709ea1f1a008c007098208cc428832300550036004800b001a00140e2824f000e131422784070f9e24d43bf400d8012002c0038339000a0714262844f00320fe423f801c8013001c0bb87d3000a001c006841905ca0022006c007001205dc38984af004e1c1a004c00702ee009c004800d00161f4c002803d00c2001c3e382050f9e0ee41fa88970d9e171c3d385d30742201c3e483d30efd003600381770f6e1f4c0038177014a085c002803d06e61f1c00681cd0f9100361028007098221341fc863b02f61a02004c027014a001c1ab81770e261c1c064820509820bfa003c7d1000a002c1ab84010e9e00144ac8009001a002c33785630ad6176c1a280070fa5003600480a5011a00141ab800d002203242cf401180120034005803505ce00144ac81bd01021f4c22984ab062e1f3c008810303be02143e4401188a6020425583170f9e0fcc2658123089a1f2421881df00ed00360048005001a00444ac87b90bea1f6a008c021001b0014004800d12b20714030800f0f6e17d4205881b0f1a132c0da893509d210bc3fa83f9030d0036004800d000a25640e2800f0fd608441c1400d801e1ef2004c0090e0a0014141874e8013009c01280110012004c00687ce80130024009c18b0009002638280090022009c01289e114ce0014030820503821f2423a8497080e1dfc2258849086a29aa008c0270f8d002601380250e0a00240088013001e00144ac82830eaa1d643a6875d05ce102c0e8845302d60604476837b0f4e1cac39d40138012009c1ab8005004210043b440118e0a009c0128009000a00f4007895905061d443aa874d0eba0b9c14c816b0816114c0e3837b0bce28d43d3814712ed002601380250012020c0028959002e1f4c1a2800f002200344eb80130fcd005e00787d50fb601cc3eb4009800a25643e98005004e1c1419d8009029e0d143e38011005e275a005c00f0f95002601380250e0a001400f806112b20024002800b0fea1f8c3e28513005a17a43c688070265002e1a280830016004400689d7002701143e0400b85ce1ee43eb840b053a0ee402640098e0a0cec0028959004e009400f834500261f8c3ed87c503aa102c1fc881d0f1a00241e1814512ee011c1f040098f4e04ac06880090bbe16242c280370ae6002c0c240138e0a009c00f83450026005c3dc80110325005e205829d00e9004e0028705004e007c1a283f30076005c40e804500261eea022c08304960fa44b24013840a0cec3be86ff10921444009403b800a009c2298705004a007c17383450106204c3dc840b053a012c40e804d0bce17ac3c083e910960dac1e080a6803f003c002880112b200ec00787d50fd61f9c00f87dc807700144ac833b068a001400787d50fd61f740558011040a11dc4eb851107e620743c2884900271e9c1e18012805f0fcc2908435113a0c842394027800a009c382402d83b60e0409c8224804f02fc01e87148043003c40a40178e1207443dd4013828a0f82007c00512b200144608005121e1f44009846706ae008400780170191003e007800480431f3c3e980050b52119c002802707ea0082013c1cb049a02fc4344021800a071410880748027119c00283570172004c0b8401782e200144e281c300c2088c21f8527075614ca009c0050d0626fc0308443087e12dc2934005800a1ae2008c5cb0b8a176c003c84b00f100160108017005e1a1c0108017005e10dc00284270972111a002c02f0042005c00980110e4623c41d185a700a200541a88437000e001410e8465005900460108017005e0d4447883a3086e004c01d8341000e001400884b10dfa1bdc10c83f50772225c0e881ad0b9617142ce85a5004e08b201dc60f005f00840038005005e004c00b803b032a015437c85fd012500ee01080170576004400380050962004c010802f08ce01540278021002e004c0038005002212c400683f50772225c37b85c70b9617142e481d1035a222c2ce836d0abe01d4022828f046205f420382010406))) (q (q (ReplayFast.packedGroup 5 0x1c04680a50026006c06487c7001e0064011800911fe1ad4086833500a201f4000802a8037006c00f80070f0a243c3c5401b802e008400d4025849e11044ec40218026001c00f87850f1a14744c2401f878e1f2a00dc0070f020f1c3ea4017814a0234025800d065a003426783fd0d72007c01b804f002e014c248801b0f920b84285854d150e09b416489710042158c4258a1b004900860148797114a023c0e581270486047c0df841d0f5d006e006804f099e0ff400f803708a6008435c802900a60d2c248828d03be22942b585630ace17b4425855f119a00940ad80d50036061c2a384d509b20b24092401b94f2133c1fe851109ae11e42038a6d034e06fc11f806d0a9a006c07f845d149900de01087d080370e2400d40218762003200bc037009a003435c8029000e0a8c2b88565002e00ec010882101f21e741e388388043007c35c800d009a00dc01d82a30ae215940148131000e01540218057032a108c01040578d720a8c2b885650052001c006804d006e00ec0988055022602344fc811b02920252021c8130086015c3c883c71009015e0ca881480ab00a402a80f91031015641d83c70f3d00ee15185710aca22944c7812f0046204a01bc04d0226003435c808d054615c42b28037131e0cb43804037801a00dc1e3804d00761f741e38111104d00ee35c80290262003401b83c7104a0e5401d4037809a044c35c80a502ce044c0468151000e1e0c15185710b060ef40ae8029025e00dc08c829b052a0a4432f865904ce196a026c6b9140a0134027c0070efd013603786b900520ddc3e7404b8186011e53c800c808b001c3ca404383b204bc04a4031800e006200fc0130fa5001e0098006802b0cac008c34d0bc1001e006834d000e0cac2f04007800e00341a6801111661fd2008c0070fd6005428187f6800f00f4003803d002a00341a680110fd21fcc1dc8381126a10b400f840707e614442648a6d088e153c021819f04fe09aa008c03d0f9600c4047856d08a60d2c04180110f9d00f62ad800c802b003401e834d0a8a1f2c4fa89f3002a27f201ec00d0a8a0fdc006854507e61ac43e7403385d200ca01dc9f30f9500ce00187d2805f030402e402180a61fec42e401f826e175a00dc3a50041004e0358003806625640098003014a023401d40038066000c25f83510b4e10dc478801f00360054113820f0afa22842318881005e0eb422384f101d100ce25080328073120c0d940138e0a1284022803280230b9c472400382ee1f2c0018011094201a402280a5018629e2008c019008e00f400984bd05ce0d4421b801f0afa1144223840700220bf401c403d87f6) (ReplayFast.packedGroup 4 0xf42a6854f02fe13fc00f82cf12e20ad400e810f0a6d002e00083a507fa132400581b2802300341688a790036004200bc0170019003e01e87ce801710d40104005800a008c007833700920be4010843f0015006e1b183610a9a0d841b1801b059e153c27f80130a81006e010801f03460b3424e801a802f005c35c401d803a00e2003c00704d5002e0058170800326fc00040238002002c02d40218d06000200fc875000100761aa80008037002c10a401980161f1a00bc0bb0001002e005800c8027183c000400b817a0002004c1d70b19001e1a68353000d0006000874e800f002c000c00d00020016198801080030004382400380ce10e43d64001802e00040678031005e000600183b10001000e018808d014a000c06483b480070004197810d0006023403089d9004a017c20283a5007e130c2a284350216215c1d4800503e6055c0a680e6800b001449484db0a3e1212002c2550965000e0308497000200b40184001800604340208001000e077400287b8800f1f64002c0230003001c002800300021f1c4dd8563109621742ae805109be2764086803f0e3e1012003c003000202342bb83b4800b00cc000400380020ba400180070f320d2c00082e9000600d400289d90862001c02282050f1619bc4ce8026800b001c002801c8003)) (q (ReplayFast.packedGroup 2 0x8c1dc851301ba0f5c3c6837b0036009c08382810582007a004c037119215ac2ce81d7095a00240088407034e0092002c03708ce0012001c0030019009e526800c804b29b40064023807a28fa00ac0150fd500460088230803b1324006400b87fa0032003c00d0006002c16c82df000d005600a800c8037) (ReplayFast.packedGroup 1 0x238017003200041d28021006e003c23380130006001400e8007008e002c38288c90ad2218400480150fc6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15823 : (runProg 6 (evenMask 217) (s15823,get4 s15823 0) p15823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h47 h52 h80 h85 h99 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s15823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7498 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1155,(R u57 Z2497 57),Z3854⟩,⟨(R u37 (R u1 Z201 1) 37),(R u91 Z1426 91),Z2788,Z5427⟩,⟨Z567,(R (R u99 (R Z1813 u97 97) 99) u100 100),(R u121 Z3136 121),(R (R Z6917 u16 16) u80 80)⟩,⟨Z908,Z2135,Z3441,(R (R Z7190 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z7585 u21 21) u85 85),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1205,(R u116 Z2579 116),(R (R Z4758 u8 8) u100 100)⟩,⟨Z297,Z1514,Z2854,Z6729⟩,⟨Z666,(R u101 Z1895 101),Z3194,(R (R Z6961 u21 21) u85 85)⟩,⟨(R u91 Z977 91),Z2163,Z3572,Z7269⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7746,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1248,(R u116 Z2677 116),(R Z4834 u8 8)⟩,⟨Z398,(R u91 Z1585 91),(R u128 (R u116 Z2896 116) 128),(R (R Z6787 u16 16) u80 80)⟩,⟨Z703,(R u47 (R u37 Z1960 37) 47),(R (R Z3263 u111 111) u123 123),Z7042⟩,⟨(R u116 Z1031 116),(R u101 Z2310 101),Z3668,(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),(R u91 Z1379 91),(R u101 Z2734 101),Z5073⟩,⟨Z492,(R u128 Z1647 128),(R u57 Z2949 57),Z6837⟩,⟨(R u47 Z744 47),Z2052,Z3359,Z7085⟩,⟨Z1132,Z2379,Z3776,(R (R Z7441 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7516,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1168,Z2558,Z3863⟩,⟨(R u101 (R u65 Z233 65) 101),(R (R Z1495 u85 85) u89 89),Z2802,(R Z5469 u100 100)⟩,⟨(R u108 Z600 108),Z1831,(R u121 Z3143 121),(R (R Z6935 u16 16) u80 80)⟩,⟨Z927,(R u108 Z2147 108),Z3488,(R (R Z7196 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7595 u21 21) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1214,Z2584,(R Z4785 u8 8)⟩,⟨(R Z323 u8 8),Z1531,Z2859,Z6738⟩,⟨Z676,(R u101 (R Z1904 u97 97) 101),(R u128 Z3198 128),Z6972⟩,⟨Z992,(R u108 Z2250 108),Z3614,(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z68 65),Z1307,(R u116 (R Z2696 u100 100) 116),(R Z4885 u8 8)⟩,⟨(R Z403 u80 80),(R u91 Z1592 91),(R u128 (R u116 Z2902 116) 128),Z6794⟩,⟨Z714,(R u47 (R u37 Z1973 37) 47),(R u128 (R Z3312 u124 124) 128),Z7057⟩,⟨Z1036,Z2329,Z3691,(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨Z141,(R u91 Z1390 91),Z2754,Z5091⟩,⟨Z509,Z1712,(R u121 Z2977 121),Z6860⟩,⟨(R (R Z773 u80 80) u111 111),(R Z2062 u100 100),Z3376,(R (R Z7095 u21 21) u85 85)⟩,⟨Z1136,(R u47 Z2386 47),Z3811,(R (R Z7450 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7555,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1184,(R Z2567 u52 52),Z3877⟩,⟨(R (R Z270 u8 8) u38 38),Z1502,Z2806,Z5587⟩,⟨(R u108 Z611 108),(R u37 Z1880 37),Z3158,(R (R Z6943 u16 16) u80 80)⟩,⟨Z933,(R u108 Z2154 108),Z3508,Z7203⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7620 u21 21) u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1227 u8 8),Z2594,(R Z4799 u8 8)⟩,⟨Z349,Z1550,Z2875,Z6753⟩,⟨Z680,(R u101 Z1935 101),Z3202,Z7010⟩,⟨Z1006,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3635,(R (R Z7321 u21 21) u85 85)⟩⟩,⟨⟨Z88,Z1350,Z2700,(R (R Z4901 u8 8) u124 124)⟩,⟨(R u1 Z411 1),Z1606,(R u57 Z2916 57),(R (R Z6806 u21 21) u85 85)⟩,⟨(R Z718 u80 80),(R u101 (R u99 Z1996 99) 101),Z3317,(R (R Z7070 u16 16) u80 80)⟩,⟨Z1108,(R Z2350 u38 38),Z3742,(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R Z164 u8 8),(R u27 Z1399 27),Z2768,(R Z5148 u100 100)⟩,⟨(R u27 Z518 27),(R Z1737 u38 38),(R u121 Z2981 121),Z6881⟩,⟨(R u65 Z866 65),(R u121 Z2096 121),Z3384,(R (R Z7105 u21 21) u85 85)⟩,⟨Z1141,(R u47 Z2406 47),Z3818,(R (R Z7466 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7572 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1198 u85 85),Z2573,(R Z4035 u8 8)⟩,⟨Z290,Z1508,Z2829,(R Z5847 u124 124)⟩,⟨Z642,(R u101 Z1889 101),(R u128 Z3187 128),Z6951⟩,⟨(R u27 Z941 27),(R u108 Z2158 108),Z3546,(R (R Z7225 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7649,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R u116 (R u99 Z2630 99) 116),(R Z4820 u8 8)⟩,⟨Z385,(R u27 Z1570 27),(R u128 (R u116 Z2890 116) 128),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z690,(R u101 Z1939 101),Z3211,Z7037⟩,⟨(R u116 Z1025 116),(R u47 (R u37 Z2278 37) 47),Z3656,(R (R Z7399 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1356 u89 89),(R u37 Z2712 37),Z5060⟩,⟨(R Z455 u89 89),(R u128 Z1636 128),(R u121 Z2939 121),(R (R Z6812 u21 21) u85 85)⟩,⟨(R Z723 u80 80),Z2028,Z3341,(R (R Z7076 u16 16) u80 80)⟩,⟨Z1112,(R Z2355 u38 38),Z3750,(R (R Z7431 u16 16) u80 80)⟩⟩,⟨⟨(R Z190 u100 100),(R u27 Z1404 27),(R Z2778 u38 38),(R Z5175 u124 124)⟩,⟨(R u91 Z554 91),(R (R Z1761 u97 97) u100 100),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z6888 u21 21) u85 85)⟩,⟨Z890,(R Z2112 u97 97),Z3403,Z7161⟩,⟨(R Z1145 u85 85),(R u128 (R u108 Z2473 108) 128),Z3825,(R (R Z7489 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7499 u21 21) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1157,(R u121 Z2516 121),Z3858⟩,⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1428 91),Z2792,Z5431⟩,⟨Z579,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R u121 Z3137 121),(R (R Z6932 u16 16) u80 80)⟩,⟨Z909,(R Z2140 u44 44),Z3443,(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7589 u21 21) u85 85),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1206,(R u116 Z2580 116),(R Z4764 u8 8)⟩,⟨Z298,Z1517,Z2855,Z6731⟩,⟨Z669,(R u101 Z1896 101),(R u128 Z3195 128),(R (R Z6965 u21 21) u85 85)⟩,⟨(R u91 Z980 91),Z2170,Z3574,Z7270⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7806,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1249,(R u116 Z2680 116),(R Z4855 u8 8)⟩,⟨(R Z400 u80 80),(R u91 Z1586 91),(R u116 Z2897 116),(R (R Z6790 u16 16) u80 80)⟩,⟨Z705,(R u37 Z1961 37),(R u128 Z3294 128),Z7047⟩,⟨(R u116 Z1033 116),(R u101 Z2311 101),Z3670,(R (R Z7408 u16 16) u80 80)⟩⟩,⟨⟨(R u99 (R u65 Z127 65) 99),(R u91 Z1381 91),(R u101 Z2738 101),Z5084⟩,⟨Z506,(R u128 Z1650 128),(R u57 Z2950 57),Z6840⟩,⟨Z761,Z2053,Z3372,Z7087⟩,⟨Z1133,Z2380,Z3780,(R (R Z7442 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z7540,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1180,Z2560,Z3866⟩,⟨(R u101 (R u65 Z238 65) 101),(R (R Z1499 u85 85) u89 89),Z2803,Z5477⟩,⟨Z605,(R (R (R Z1839 u35 35) u44 44) u52 52),(R u121 Z3144 121),(R (R Z6936 u16 16) u80 80)⟩,⟨Z930,Z2148,Z3489,(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7606 u21 21) u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1219,Z2585,(R Z4788 u8 8)⟩,⟨(R Z324 u8 8),Z1539,Z2862,Z6742⟩,⟨Z677,(R u101 Z1932 101),(R u128 Z3199 128),Z6982⟩,⟨Z995,(R u108 Z2253 108),Z3620,(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z69 65),Z1324,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z4890 u8 8)⟩,⟨(R Z404 u80 80),(R u91 Z1596 91),(R u128 (R u116 Z2903 116) 128),Z6796⟩,⟨Z715,(R u37 Z1974 37),(R u128 (R Z3313 u124 124) 128),Z7062⟩,⟨Z1095,Z2335,Z3694,(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨Z161,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2758,Z5115⟩,⟨Z510,Z1726,(R u121 Z2978 121),Z6861⟩,⟨(R (R Z774 u80 80) u111 111),(R Z2063 u100 100),Z3378,(R (R Z7099 u21 21) u85 85)⟩,⟨Z1137,(R u47 Z2398 47),Z3813,(R (R Z7451 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7567 u21 21) u85 85),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1195 u85 85),(R u116 Z2568 116),Z3881⟩,⟨(R (R Z271 u8 8) u38 38),Z1503,Z2810,Z5634⟩,⟨Z618,(R u37 Z1883 37),Z3178,(R (R Z6944 u16 16) u80 80)⟩,⟨Z934,(R u108 Z2155 108),Z3509,Z7212⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7621 u21 21) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1228,(R (R (R Z2618 u35 35) u52 52) u59 59),(R Z4809 u8 8)⟩,⟨Z352,Z1551,(R u116 Z2886 116),Z6758⟩,⟨Z681,(R u101 Z1936 101),Z3203,Z7014⟩,⟨(R Z1011 u52 52),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3637,(R (R Z7329 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z89 1),Z1351,(R u37 Z2703 37),Z4906⟩,⟨(R Z429 u25 25),Z1608,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6807 u21 21) u85 85)⟩,⟨(R Z719 u80 80),(R u101 (R u99 Z1997 99) 101),Z3319,(R (R Z7071 u16 16) u80 80)⟩,⟨Z1109,(R Z2351 u38 38),Z3743,(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R Z166 u8 8),(R u27 Z1400 27),Z2771,(R Z5150 u100 100)⟩,⟨(R u27 Z524 27),Z1757,(R u121 Z2982 121),Z6884⟩,⟨(R (R Z878 u85 85) u89 89),(R u121 Z2100 121),Z3386,Z7122⟩,⟨(R Z1142 u85 85),Z2435,Z3820,(R (R Z7476 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7575 u21 21) u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1200 u85 85),Z2574,Z4175⟩,⟨Z294,Z1509,Z2830,(R (R Z6716 u16 16) u80 80)⟩,⟨Z645,(R u101 Z1891 101),(R u128 Z3188 128),Z6953⟩,⟨(R u27 Z945 27),(R u108 Z2159 108),Z3547,Z7230⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7691,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1237,(R u99 Z2632 99),(R Z4822 u8 8)⟩,⟨Z386,(R u27 Z1572 27),(R u116 Z2891 116),(R (R Z6781 u16 16) u80 80)⟩,⟨Z691,(R u101 Z1940 101),(R u128 Z3239 128),(R (R Z7038 u16 16) u80 80)⟩,⟨Z1026,(R u37 Z2285 37),Z3658,(R (R Z7400 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1357 u89 89),(R u37 Z2714 37),Z5062⟩,⟨Z459,(R u128 Z1641 128),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6815 u21 21) u85 85)⟩,⟨Z724,(R (R Z2033 u8 8) u38 38),Z3351,(R (R Z7079 u16 16) u80 80)⟩,⟨Z1113,Z2376,Z3756,(R (R Z7432 u16 16) u80 80)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1421 91),(R Z2779 u38 38),Z5218⟩,⟨(R u91 Z555 91),(R (R Z1762 u97 97) u100 100),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z6893⟩,⟨Z896,Z2117,Z3432,(R (R Z7173 u16 16) u80 80)⟩,⟨(R Z1146 u85 85),(R u128 Z2475 128),Z3830,(R (R Z7490 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7502,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1158,(R u121 Z2529 121),Z3859⟩,⟨(R u37 (R u1 Z212 1) 37),Z1483,Z2800,Z5432⟩,⟨(R (R Z588 u16 16) u44 44),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R u121 Z3138 121),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z914,(R u108 Z2144 108),Z3446,(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z7591 u21 21) u85 85),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,Z1208,(R u116 Z2581 116),(R Z4770 u8 8)⟩,⟨Z300,Z1519,Z2857,(R (R Z6733 u16 16) u80 80)⟩,⟨Z670,(R u101 Z1901 101),(R u128 Z3196 128),(R (R Z6968 u21 21) u85 85)⟩,⟨Z985,(R u108 (R u99 Z2198 99) 108),Z3577,Z7281⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7840,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1250,(R u116 Z2686 116),(R (R Z4864 u8 8) u100 100)⟩,⟨(R Z401 u80 80),(R u91 Z1590 91),(R u116 Z2898 116),(R (R Z6791 u16 16) u80 80)⟩,⟨Z706,(R u37 Z1962 37),(R u128 Z3310 128),Z7054⟩,⟨(R u116 Z1034 116),(R u101 Z2320 101),Z3689,(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u91 Z1387 91),(R u101 Z2740 101),Z5089⟩,⟨Z507,(R Z1653 u80 80),(R u57 Z2951 57),Z6842⟩,⟨Z764,(R Z2058 u100 100),Z3373,Z7089⟩,⟨Z1134,Z2381,Z3789,(R (R Z7445 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z7543,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1182,(R Z2563 u52 52),Z3868⟩,⟨Z247,Z1500,Z2804,Z5490⟩,⟨(R u108 Z606 108),(R (R (R Z1842 u35 35) u44 44) u52 52),(R u121 Z3149 121),(R (R Z6938 u16 16) u80 80)⟩,⟨Z931,Z2150,Z3491,(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7609 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1224 u8 8),Z2586,(R Z4795 u8 8)⟩,⟨Z334,Z1540,Z2863,(R (R Z6749 u16 16) u80 80)⟩,⟨Z678,(R u101 Z1933 101),(R u128 Z3200 128),Z6993⟩,⟨Z1001,(R u108 Z2256 108),Z3632,(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1329 u25 25),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R Z4898 u8 8) u124 124)⟩,⟨(R Z405 u80 80),(R u91 Z1597 91),(R u116 Z2904 116),Z6800⟩,⟨Z716,(R u101 (R u99 Z1985 99) 101),(R u128 (R Z3315 u124 124) 128),(R (R Z7068 u16 16) u80 80)⟩,⟨Z1106,Z2336,Z3696,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R Z162 u8 8),Z1394,Z2762,Z5116⟩,⟨Z511,(R Z1734 u38 38),(R u121 Z2979 121),Z6871⟩,⟨(R (R Z775 u80 80) u111 111),(R u57 Z2074 57),Z3380,(R (R Z7101 u21 21) u85 85)⟩,⟨Z1138,(R u47 Z2403 47),Z3816,(R (R Z7462 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7568 u21 21) u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1196 u85 85),(R u116 Z2570 116),(R Z3979 u8 8)⟩,⟨(R Z272 u38 38),Z1505,Z2821,(R Z5770 u100 100)⟩,⟨Z619,(R u37 Z1885 37),(R Z3180 u64 64),(R (R Z6946 u21 21) u85 85)⟩,⟨Z935,(R u108 Z2156 108),Z3512,(R (R Z7215 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7630 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1230,(R u116 (R u99 Z2623 99) 116),(R Z4815 u8 8)⟩,⟨Z380,Z1552,Z2888,(R (R Z6764 u16 16) u80 80)⟩,⟨Z688,(R u101 Z1937 101),Z3204,Z7024⟩,⟨(R Z1014 u52 52),(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3639,(R (R Z7330 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1352,(R u37 Z2706 37),(R Z4911 u100 100)⟩,⟨(R u65 Z437 65),(R (R Z1629 u16 16) u64 64),(R u121 Z2931 121),(R (R Z6808 u21 21) u85 85)⟩,⟨(R Z720 u80 80),(R u101 Z2000 101),Z3322,(R (R Z7072 u16 16) u80 80)⟩,⟨Z1110,(R Z2353 u38 38),Z3746,(R (R Z7424 u16 16) u80 80)⟩⟩,⟨⟨(R Z167 u8 8),(R u27 Z1402 27),(R Z2776 u38 38),(R (R Z5154 u100 100) u124 124)⟩,⟨(R u91 Z544 91),(R (R Z1759 u97 97) u100 100),(R Z2998 u124 124),(R (R Z6886 u16 16) u80 80)⟩,⟨Z883,(R u121 Z2102 121),Z3390,Z7146⟩,⟨(R Z1143 u85 85),(R u47 Z2437 47),Z3823,(R (R Z7477 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7578 u21 21) u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,Z2577,Z4355⟩,⟨Z295,Z1511,Z2850,(R (R Z6718 u21 21) u85 85)⟩,⟨Z656,(R u101 Z1892 101),Z3192,(R (R Z6959 u21 21) u85 85)⟩,⟨(R u91 Z967 91),Z2160,Z3550,Z7235⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7721,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1239,(R u99 Z2639 99),(R (R Z4823 u8 8) u124 124)⟩,⟨Z389,(R u91 Z1580 91),(R u116 Z2892 116),(R (R Z6782 u16 16) u80 80)⟩,⟨(R Z694 u16 16),(R u101 Z1941 101),(R u128 Z3241 128),Z7039⟩,⟨Z1027,(R u47 (R u37 Z2291 37) 47),Z3661,(R (R Z7401 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1358 u89 89),(R u101 Z2729 101),(R Z5063 u100 100)⟩,⟨Z463,Z1643,(R u57 Z2947 57),(R (R Z6816 u21 21) u85 85)⟩,⟨(R u47 Z739 47),(R (R Z2034 u8 8) u38 38),Z3352,(R (R Z7080 u16 16) u80 80)⟩,⟨Z1114,Z2377,Z3757,(R (R Z7434 u16 16) u80 80)⟩⟩,⟨⟨(R Z192 u100 100),(R u91 Z1422 91),Z2781,Z5323⟩,⟨(R u91 Z557 91),(R Z1763 u97 97),(R u57 Z3110 57),Z6895⟩,⟨Z905,Z2122,Z3437,(R (R Z7188 u16 16) u80 80)⟩,⟨Z1147,(R u128 (R u108 Z2478 108) 128),Z3833,(R (R Z7493 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z7512,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1167,Z2541,Z3862⟩,⟨(R u101 (R u65 Z227 65) 101),(R (R Z1494 u85 85) u89 89),Z2801,Z5443⟩,⟨(R u108 Z595 108),(R u99 (R Z1817 u97 97) 99),(R u121 Z3142 121),(R (R Z6934 u16 16) u80 80)⟩,⟨Z922,(R u108 Z2145 108),Z3451,(R (R Z7194 u16 16) u80 80)⟩⟩,⟨⟨⟨Z35,(R (R Z7594 u21 21) u85 85),Z35,Z35⟩,Z1210,(R u116 Z2583 116),(R Z4780 u8 8)⟩,⟨(R Z322 u8 8),Z1528,Z2858,(R (R Z6735 u21 21) u85 85)⟩,⟨Z671,(R u101 Z1903 101),(R u128 Z3197 128),(R (R Z6969 u21 21) u85 85)⟩,⟨Z989,(R u108 (R u99 Z2205 99) 108),Z3613,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1253,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R Z4866 u8 8) u100 100)⟩,⟨Z402,(R u91 Z1591 91),(R u128 Z2900 128),(R (R Z6793 u21 21) u85 85)⟩,⟨Z707,(R u47 (R u37 Z1972 37) 47),(R u128 (R Z3311 u124 124) 128),(R (R Z7055 u21 21) u85 85)⟩,⟨(R u116 Z1035 116),(R u101 Z2322 101),Z3690,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u91 Z1388 91),Z2753,Z5090⟩,⟨Z508,(R u37 (R u1 Z1666 1) 37),(R u57 Z2954 57),Z6846⟩,⟨(R (R Z772 u80 80) u111 111),(R Z2060 u100 100),Z3375,Z7093⟩,⟨Z1135,(R u47 Z2385 47),Z3810,(R (R Z7447 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7554,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1183,(R Z2564 u52 52),Z3875⟩,⟨(R (R Z269 u8 8) u38 38),Z1501,Z2805,(R Z5503 u124 124)⟩,⟨(R u108 Z607 108),(R (R Z1844 u44 44) u52 52),(R u121 Z3150 121),(R (R Z6940 u16 16) u80 80)⟩,⟨Z932,Z2152,Z3496,(R (R Z7202 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7610 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1225 u8 8),Z2592,(R Z4797 u8 8)⟩,⟨Z348,Z1544,Z2869,(R (R Z6751 u21 21) u85 85)⟩,⟨Z679,(R u101 Z1934 101),Z3201,Z6995⟩,⟨Z1003,(R u108 Z2262 108),Z3633,Z7314⟩⟩,⟨⟨(R u65 Z71 65),Z1344,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z4899 u8 8)⟩,⟨Z406,(R u91 Z1598 91),(R u128 Z2905 128),Z6803⟩,⟨Z717,(R u101 Z1987 101),(R u128 (R Z3316 u124 124) 128),(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z1107,Z2342,Z3715,(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R Z163 u8 8),(R u27 Z1398 27),Z2766,Z5127⟩,⟨(R u27 Z515 27),(R Z1735 u38 38),(R u121 Z2980 121),Z6872⟩,⟨(R u65 Z859 65),(R u121 Z2093 121),Z3382,(R (R Z7104 u21 21) u85 85)⟩,⟨Z1140,(R u47 Z2404 47),Z3817,(R (R Z7465 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7570 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1197 u85 85),(R u116 Z2571 116),(R Z4033 u8 8)⟩,⟨Z287,Z1506,Z2827,Z5839⟩,⟨Z640,(R (R u37 Z1888 37) u38 38),(R u128 Z3186 128),Z6949⟩,⟨(R u27 Z938 27),(R u108 Z2157 108),Z3545,(R (R Z7219 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7633,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1233,(R u116 (R u99 Z2626 99) 116),(R (R Z4816 u8 8) u100 100)⟩,⟨Z382,(R u27 Z1559 27),Z2889,(R (R Z6779 u16 16) u80 80)⟩,⟨Z689,(R u101 Z1938 101),Z3209,Z7025⟩,⟨(R u116 Z1022 116),Z2276,Z3641,(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1355 u89 89),(R u37 Z2708 37),Z4914⟩,⟨(R u65 Z450 65),Z1634,(R u121 Z2932 121),(R (R Z6810 u21 21) u85 85)⟩,⟨(R Z721 u80 80),Z2011,Z3337,(R (R Z7074 u16 16) u80 80)⟩,⟨Z1111,(R Z2354 u38 38),Z3749,(R (R Z7428 u16 16) u80 80)⟩⟩,⟨⟨(R Z189 u100 100),(R u27 Z1403 27),(R Z2777 u38 38),Z5172⟩,⟨(R u91 Z550 91),(R (R Z1760 u97 97) u100 100),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z6887⟩,⟨Z887,(R u121 Z2106 121),Z3401,Z7150⟩,⟨(R Z1144 u85 85),(R u108 Z2472 108),Z3824,(R (R Z7486 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7580 u21 21) u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1202,(R u116 Z2578 116),(R Z4573 u100 100)⟩,⟨Z296,Z1512,Z2853,Z6721⟩,⟨Z665,(R u101 Z1893 101),Z3193,(R (R Z6960 u21 21) u85 85)⟩,⟨(R u91 Z971 91),Z2162,Z3564,Z7242⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7742,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1244,(R u116 Z2674 116),(R Z4824 u8 8)⟩,⟨Z391,(R u91 Z1584 91),Z2895,(R (R Z6785 u16 16) u80 80)⟩,⟨Z702,Z1958,(R u128 Z3246 128),(R (R Z7040 u21 21) u85 85)⟩,⟨(R u116 Z1028 116),(R u101 Z2307 101),Z3663,(R (R Z7403 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u101 Z2732 101),Z5071⟩,⟨Z472,(R u128 Z1645 128),(R u57 Z2948 57),Z6833⟩,⟨(R u47 Z742 47),(R (R Z2035 u8 8) u38 38),Z3353,(R (R Z7082 u21 21) u85 85)⟩,⟨Z1115,Z2378,Z3763,(R (R Z7438 u16 16) u80 80)⟩⟩,⟨⟨(R Z193 u100 100),(R u91 Z1425 91),Z2786,Z5348⟩,⟨Z565,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R u121 Z3132 121),(R (R Z6902 u16 16) u80 80)⟩,⟨Z906,Z2134,Z3439,(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85)⟩,⟨Z1148,(R u57 Z2490 57),Z3839,(R (R Z7495 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15823 ok15823)
