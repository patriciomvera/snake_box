import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 206716307161144) (lf 6936714440123032567822) (lf 57349)) (node (lf 12684861595) (lf 105562781081664) (lf 1062971571809534032) (lf 12684861595)) (node (lf 466995) (lf 7084324427007554584600) (lf 466995) (lf 466995)) (node (lf 46734814781461) (lf 16577232932) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 79791760605869319544422404) (lf 3227907) (lf 7231916391796985692180) (lf 79791760605869319544422404)) (node (lf 88521223381137) (lf 1134993976845107230) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064438813) (lf 6641602572536254922782) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 135805525327940) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 88520417976457) (lf 3359023) (lf 7674584212968361459744) (lf 88520417976457)) (node (lf 31339370061861) (lf 1144021520621748288) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738221944865) (lf 846775145363636232) (lf 35738221944865) (lf 35738221944865)) (node (lf 16174882985) (lf 720650711867850760) (lf 16174882985) (lf 16174882985))) (node (node (lf 14429659287) (lf 3490135) (lf 122057602613296) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 900812294115098664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925325) (lf 129751901954062) (lf 1925325) (lf 1925325)) (node (lf 16175194289) (lf 87970325725196) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597575) (lf 9372081034554964132026) (lf 7231970431693979353102) (lf 1597575)) (node (lf 34636831121423) (lf 711652313336627224) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564851) (lf 7822131141761518780444) (lf 1564851) (lf 1564851)) (node (lf 16443416725) (lf 12013928496) (lf 16443416725) (lf 16443416725))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 8781587009179482718228) (lf 7379454317793297612932)) (node (lf 1017911383462019235) (lf 878300894926897196) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557187757) (lf 774711502937882664) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556703776) (lf 135805525426256) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1204243) (lf 3522871) (lf 7231970441589584003104) (lf 1204243)) (node (lf 11879653541) (lf 117660831187030) (lf 11879653541) (lf 11879653541)) (node (lf 12953526449) (lf 806229005090111500) (lf 12953526449) (lf 12953526449)) (node (lf 139104396091627) (lf 114358336749576) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330428900450345598984) (lf 3408231) (lf 1933382) (lf 10330428900450345598984)) (node (lf 11216124835161333661736) (lf 864786795630952494) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679557) (lf 999897533499818004) (lf 1679557) (lf 1679557)) (node (lf 1007715) (lf 96766418878476) (lf 1007715) (lf 1007715)))) (node (node (node (lf 2483200005) (lf 16980484285) (lf 6936669407425293664276) (lf 2483200005)) (node (lf 122606352326799) (lf 878297595318222876) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362543129) (lf 8855211860285916020764) (lf 4362543129) (lf 4362543129)) (node (lf 14363033800) (lf 14899634270) (lf 14363033800) (lf 14363033800))) (node (node (lf 112711552966797) (lf 3375385) (lf 103364428267546) (lf 112711552966797)) (node (lf 99517145063587) (lf 107214061633582) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 8855301942174068244526) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789637) (lf 7674476113383164837896) (lf 15369789637) (lf 15369789637))) (node (node (lf 46731190509587) (lf 3195205) (lf 103365099356196) (lf 46731190509587)) (node (lf 97318390243469) (lf 126456924405862) (lf 97318390243469) (lf 97318390243469)) (node (lf 7822338331541218279556) (lf 936847138179645452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856897071) (lf 1071931485487415304) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044376608787) (lf 3375481) (lf 936845484885590064) (lf 17044376608787)) (node (lf 132504104607889) (lf 102264246042682) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731087) (lf 98416626024474) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 8781496932788888633356) (lf 2056371) (lf 2056371)))) (node (node (node (lf 4764803079) (lf 17114718399) (lf 6493992585651732906004) (lf 4764803079)) (node (lf 53328528793629) (lf 1144021518205829148) (lf 53328528793629) (lf 53328528793629)) (node (lf 11585104751532957909018) (lf 9371900838335818137628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 1112519961656279088) (lf 16846151899) (lf 16846151899))) (node (node (lf 96217938911367) (lf 3244321) (lf 1062957274534281242) (lf 96217938911367)) (node (lf 3154452519) (lf 954870335869190202) (lf 3154452519) (lf 3154452519)) (node (lf 4228243487) (lf 126451891093600) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 6493920521460625080328) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 8191237164420267802660) (lf 6641530511650192507012)) (node (lf 26941189316623) (lf 837755302262030364) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 1112477078420455438) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762365821102) (lf 81373255860236) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 15944730714125) (lf 3408255) (lf 1071986466303623228) (lf 15944730714125)) (node (lf 1482805) (lf 1144039659342381156) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 1112485875721568288) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549861) (lf 8781316789903305113614) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286727) (lf 8523833435) (lf 96766553096206) (lf 286727)) (node (lf 103914654638221) (lf 117660831580246) (lf 103914654638221) (lf 103914654638221)) (node (lf 516147) (lf 783709904489005080) (lf 516147) (lf 516147)) (node (lf 1531287650685190164) (lf 882803944261713956) (lf 1531287650685190164) (lf 1531287650685190164))) (node (node (lf 110510650499207) (lf 3514795) (lf 7231970434992514236436) (lf 110510650499207)) (node (lf 7084274890716363292816) (lf 878297596123529256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 810734800788160542) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 114357195898950) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 114909770817677) (lf 3211569) (lf 96767761055776) (lf 114909770817677)) (node (lf 10920724719606218145828) (lf 1026930679290298440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11806208975238511067168) (lf 98415418064904) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 126459139653800) (lf 90169080578056) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 14429708439) (lf 3375457) (lf 12617039932) (lf 14429708439)) (node (lf 35737416622125) (lf 810742500590780460) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925327) (lf 1112473780288176148) (lf 1925327) (lf 1925327)) (node (lf 16175177937) (lf 8191075021639542636556) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335443) (lf 1711436586065756220) (lf 7674728318260832927758) (lf 1335443)) (node (lf 52231030431759) (lf 878307490654584856) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564823) (lf 711654511084814364) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 12617441340) (lf 1761367) (lf 1761367))) (node (node (lf 122891) (lf 3162383) (lf 87971265249306) (lf 122891)) (node (lf 55528088969251) (lf 954870334929666092) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665309) (lf 864783495485456424) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772459235) (lf 135805525540958) (lf 15772459235) (lf 15772459235))) (node (node (lf 1812127763) (lf 3178813) (lf 7674728328156437577760) (lf 1812127763)) (node (lf 101716705222793) (lf 1144031966183538774) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 806234502648332300) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 792708305905909768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780631) (lf 3539303) (lf 130855843250256) (lf 10805780631)) (node (lf 97318524493969) (lf 837768496401563700) (lf 97318524493969) (lf 97318524493969)) (node (lf 1679501) (lf 129752305164308) (lf 1679501) (lf 1679501)) (node (lf 811059) (lf 114358605185036) (lf 811059) (lf 811059)))) (node (node (node (lf 10000343173) (lf 16980549821) (lf 1062934184387100692) (lf 10000343173)) (node (lf 122606218076303) (lf 900805696709787676) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639513) (lf 783712103512260636) (lf 8120639513) (lf 8120639513)) (node (lf 14362935448) (lf 1933431) (lf 14362935448) (lf 14362935448))) (node (node (lf 7527046286980976582794) (lf 3522841) (lf 122056126218266) (lf 7527046286980976582794)) (node (lf 125905692598437) (lf 900827139937992756) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 837768493180338228) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 5460875831733246869512) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801187861) (lf 3342661) (lf 122056797306916) (lf 46732801187861)) (node (lf 130304007577741) (lf 1135039060579942512) (lf 130304007577741) (lf 130304007577741)) (node (lf 56630687899719) (lf 129751767736332) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291503) (lf 1062971566977695752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897477251082) (lf 3473785) (lf 1062963873080541232) (lf 85232590957989897477251082)) (node (lf 8855301943827497320592) (lf 1026926277821235264) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040845519) (lf 129754385825818) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 999876089399001100) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 79187223900077411688054791) (lf 17114833137) (lf 7674584206371291693076) (lf 79187223900077411688054791)) (node (lf 53328528777241) (lf 878304192522305566) (lf 53328528777241) (lf 53328528777241)) (node (lf 1126004373065261234) (lf 1080949679992864796) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980222109) (lf 103366106071100) (lf 16980222109) (lf 16980222109))) (node (node (lf 7600842271574581174410) (lf 3195173) (lf 129752707416090) (lf 7600842271574581174410)) (node (lf 11342766243) (lf 107214866939962) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 16577822771) (lf 12953575599) (lf 12953575599)) (node (lf 13208400238163494748198) (lf 8781316786604770230280) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7822230220957683957892) (lf 3293521) (lf 999889283538534436) (lf 7822230220957683957892)) (node (lf 61027123585039) (lf 85771571429404) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490495625) (lf 12013649934) (lf 13490495625) (lf 13490495625)) (node (lf 202317723713616) (lf 8191020978444014092300) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 33537319477269) (lf 83572548526104) (lf 1071964470836248644) (lf 33537319477269)) (node (lf 93091568025198314593337364) (lf 6420169582758764707864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 882803943993278496) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443547829) (lf 6936669404126758780942) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 16980599019) (lf 114358739402766) (lf 1106053)) (node (lf 10537312397) (lf 126456924602470) (lf 10537312397) (lf 10537312397)) (node (lf 516119) (lf 1080947480969609240) (lf 516119) (lf 516119)) (node (lf 14295916741) (lf 1112503468176310308) (lf 14295916741) (lf 14295916741))) (node (node (lf 92919001325701) (lf 3178761) (lf 8191237155624174780436) (lf 92919001325701)) (node (lf 864779649745617040) (lf 900827139132686376) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 68723570810925) (lf 864777997927317534) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088606) (lf 15839158342) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 114910844559497) (lf 3424565) (lf 114359947362336) (lf 114910844559497)) (node (lf 97318121824421) (lf 1135017070347386952) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575601) (lf 999897532694511624) (lf 12953575601) (lf 12953575601)) (node (lf 7449960547) (lf 7674584199774221926408) (lf 7449960547) (lf 7449960547))) (node (node (lf 18143619768341) (lf 3539297) (lf 130854501072956) (lf 18143619768341)) (node (lf 62126769446959) (lf 954857688666898476) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925339) (lf 9932529684) (lf 1925339) (lf 1925339)) (node (lf 1974449) (lf 6493992581253686394892) (lf 1974449) (lf 1974449)))) (node (node (node (lf 1089541) (lf 2072827) (lf 129751902109710) (lf 1089541)) (node (lf 86441664369572614550798350) (lf 1080971123154092056) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2023575) (lf 6862945485923151052828) (lf 2023575) (lf 2023575)) (node (lf 14967038163) (lf 573491) (lf 14967038163) (lf 14967038163))) (node (node (lf 1269899) (lf 3293455) (lf 90170288537626) (lf 1269899)) (node (lf 55528357437477) (lf 107213927415852) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 6862999537914772619308) (lf 139100906021021) (lf 139100906021021)) (node (lf 8634112179769926238370) (lf 5239505895649074839560) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10403094675) (lf 3350935) (lf 936836688792567840) (lf 10403094675)) (node (lf 6789194545579406164104) (lf 13087211616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 9396215820) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 7231970428395444469768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805780629) (lf 3457393) (lf 7231970450385677025328) (lf 10805780629)) (node (lf 106114751766697) (lf 1080962876280012852) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376005711) (lf 806234503587856410) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7231916387398939181068) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11074117765) (lf 14093884496544902529118) (lf 6936696429023057936404) (lf 11074117765)) (node (lf 8191075032088930599054) (lf 963877533110681628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953526441) (lf 837755299040804892) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 846775148047990832) (lf 6376087579) (lf 6376087579))) (node (node (lf 9961448981879698046982) (lf 3277083) (lf 792718201510559770) (lf 9961448981879698046982)) (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 1135006070466150452) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7231763262812585050120) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371454885892) (lf 3342663) (lf 792723699068698660) (lf 83418980840616371454885892)) (node (lf 130304812884109) (lf 810731505474502680) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821735768159698950) (lf 1071955127001006092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 6051171644292049518604) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 882808885755805756) (lf 8043492070650799079562)) (node (lf 434227) (lf 1144019868133081152) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 738678303241830432) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 8781650055176219508748) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 10134610055) (lf 17047716080) (lf 96766955749396) (lf 10134610055)) (node (lf 10625756950164884652056) (lf 954870333990141982) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1548349) (lf 1035913684256079900) (lf 1548349) (lf 1548349)) (node (lf 138553096503452) (lf 129754989518908) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 97316511015053) (lf 3375401) (lf 1062971568185655322) (lf 97316511015053)) (node (lf 15503515811) (lf 954870336271843392) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 806225706286743560) (lf 12819325087) (lf 12819325087)) (node (lf 16175128805) (lf 6936669400828223897608) (lf 16175128805) (lf 16175128805))) (node (node (lf 5838675991) (lf 3424597) (lf 1062963872275234852) (lf 5838675991)) (node (lf 105015240155279) (lf 1144000076923781148) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646729) (lf 846775145766289422) (lf 1646729) (lf 1646729)) (node (lf 16175194349) (lf 84671790792716) (lf 16175194349) (lf 16175194349))) (node (node (lf 88521223397525) (lf 86871083409438) (lf 8781650085962545086532) (lf 88521223397525)) (node (lf 103915996881045) (lf 7084261376612771282968) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1112511164489383968) (lf 5839167571) (lf 5839167571)) (node (lf 1040503) (lf 6051252710184853962766) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1597573) (lf 17114816731) (lf 7231916388498450808846) (lf 1597573)) (node (lf 1302559) (lf 138548129915004) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 6420178592157042720796) (lf 1564857) (lf 1564857)) (node (lf 2007253) (lf 129753378906148) (lf 2007253) (lf 2007253))) (node (node (lf 110512261243017) (lf 3293449) (lf 999880487445512212) (lf 110512261243017)) (node (lf 6644080675) (lf 1080971124227833896) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899919687708) (lf 1080950779504492574) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332689952801) (lf 1112511167710609488) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7674638247921714299016) (lf 3408183) (lf 7231916398394055458848) (lf 7674638247921714299016)) (node (lf 11879653543) (lf 1080980471888609364) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 1071955126732570632) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 31338296188949) (lf 3457381) (lf 15839297604) (lf 31338296188949)) (node (lf 62126769446953) (lf 1135001673762045996) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 1112496870032703508) (lf 14027432133) (lf 14027432133)) (node (lf 958563) (lf 7674584201973245181964) (lf 958563) (lf 958563)))) (node (node (node (lf 4630585349) (lf 16980549869) (lf 8781650056275731136526) (lf 4630585349)) (node (lf 105014166282395) (lf 756690508633669660) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 756690507358601244) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 13960110160) (lf 14430150857) (lf 14430150857))) (node (node (lf 1206988891270258698) (lf 3178773) (lf 8191093043734633545754) (lf 1206988891270258698)) (node (lf 88255274414894044227608610) (lf 878304193596047406) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557073053) (lf 8855247897879028072492) (lf 106115557073053) (lf 106115557073053)) (node (lf 1603345245797105732) (lf 76974940848136) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7748434236364146507923) (lf 3506497) (lf 8781587015776552484896) (lf 7748434236364146507923)) (node (lf 33538393350157) (lf 1080989267981631588) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940559313576148996) (lf 882803942651101196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 8191237149027105013768) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3391859) (lf 7674728336952530599984) (lf 12416458905)) (node (lf 132503030833297) (lf 954865385248292922) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731143) (lf 846775146571595802) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1062946278478315532) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13221798021) (lf 17114816751) (lf 8191075026037589147668) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 1080971123422527516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638710399003) (lf 954848889352650780) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794259) (lf 1112511165563125808) (lf 1794259) (lf 1794259))) (node (node (lf 81605370723245044522893318) (lf 3490079) (lf 1062952876487704602) (lf 81605370723245044522893318)) (node (lf 8412526040113556504708) (lf 1135014320561684532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 105561170116672) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 5682263782215928414216) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117108525703317) (lf 3195211) (lf 7231970443788607258660) (lf 117108525703317)) (node (lf 1062952877965025420) (lf 756690508969213980) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535120453641) (lf 693632411363393550) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 1062927586780364812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 3441021) (lf 999902477678067772) (lf 1286173)) (node (lf 1482931) (lf 126453501706336) (lf 1482931) (lf 1482931)) (node (lf 1513271052884099144) (lf 12013797408) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8389566517) (lf 7231790287708884205582) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 40134926082057) (lf 17047617728) (lf 114359142055956) (lf 40134926082057)) (node (lf 106113677910173) (lf 1026927928028200990) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311931) (lf 1144000075715772444) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034775) (lf 936856486645727300) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 114908697059465) (lf 3506473) (lf 6493992592248802672672) (lf 114908697059465)) (node (lf 8486285992611741450374) (lf 1080971125838446656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 1112479277041090568) (lf 17114325151) (lf 17114325151)) (node (lf 15503794345) (lf 1062934183581794312) (lf 15503794345) (lf 15503794345))) (node (node (lf 5838725143) (lf 3359063) (lf 103365904662576) (lf 5838725143)) (node (lf 855780697969049742) (lf 783718703803252776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12175328519692063621130) (lf 98415820718094) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1974511) (lf 8191048000041778364428) (lf 1974511) (lf 1974511))) (node (node (lf 103914386186389) (lf 107214061830190) (lf 1071971067906097222) (lf 103914386186389)) (node (lf 9002857885867424759972) (lf 9297870665461944008728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 1112519960582537248) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7231844330904412749838) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 155653) (lf 2056315) (lf 7231862345302922264590) (lf 155653)) (node (lf 88521223348365) (lf 107215269789760) (lf 8781650092559614853200) (lf 88521223348365)) (node (lf 516153) (lf 774702705234247704) (lf 516153) (lf 516153)) (node (lf 64327135043605) (lf 806241101328810020) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9740205152083657170950) (lf 3252619) (lf 7674638249566820237332) (lf 9740205152083657170950)) (node (lf 106113677893785) (lf 1135014319085289502) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860077) (lf 774706003769131038) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938719) (lf 1071964475467087940) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 97316510998665) (lf 3440943) (lf 8191093047033168429088) (lf 97316510998665)) (node (lf 26940786647049) (lf 954873085252239432) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 882803942382665736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131956832239816) (lf 7674566185375712411656) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10671546515) (lf 3162463) (lf 15839133744) (lf 10671546515)) (node (lf 1071961176664227982) (lf 1080956279210246184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679499) (lf 129754385727502) (lf 1679499) (lf 1679499)) (node (lf 1974509) (lf 6493974566855176880140) (lf 1974509) (lf 1974509)))) (node (node (node (lf 1204363) (lf 2072701) (lf 846754799969337358) (lf 1204363)) (node (lf 52229017165839) (lf 878288798956634136) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466535) (lf 7895918118056491204636) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 16577331248) (lf 16443416773) (lf 16443416773))) (node (node (lf 7379454317793767399558) (lf 3260685) (lf 1062971567783002132) (lf 7379454317793767399558)) (node (lf 1351717) (lf 878304193461829676) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 7084360464600666636328) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 1071971072536854608) (lf 6913040483) (lf 6913040483))) (node (node (lf 1543675923) (lf 3359035) (lf 846764695573987360) (lf 1543675923)) (node (lf 101716168319113) (lf 1026938375871692886) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526433) (lf 1112473779751305228) (lf 12953526433) (lf 12953526433)) (node (lf 130307900350637) (lf 122054918258696) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88520954929301) (lf 3424615) (lf 15972810822) (lf 88520954929301)) (node (lf 106114751783085) (lf 95667176079406) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 1112511163684077588) (lf 15906480325) (lf 15906480325)) (node (lf 1007699) (lf 103363488743436) (lf 1007699) (lf 1007699)))) (node (node (node (lf 4630683653) (lf 2072765) (lf 7231817312605183361044) (lf 4630683653)) (node (lf 122608365609119) (lf 878300893853155356) (lf 122608365609119) (lf 122608365609119)) (node (lf 8120705081) (lf 774704905868115996) (lf 8120705081) (lf 8120705081)) (node (lf 117661972889752) (lf 16577708126) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 6346382602072256233604) (lf 3408153) (lf 107762474844186) (lf 6346382602072256233604)) (node (lf 99517413499043) (lf 1135014320159031342) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971869) (lf 864786794020339758) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789605) (lf 8190984947447971807240) (lf 15369789605) (lf 15369789605))) (node (node (lf 29139004497941) (lf 3227973) (lf 107763145932836) (lf 29139004497941)) (node (lf 130304007577765) (lf 1135033563021803622) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 1112503466565697548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574767) (lf 8191291192222633558024) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 32437673631771) (lf 3408249) (lf 999895880608301104) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 1135009370343440442) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14966989007) (lf 135800021368858) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 8191237151226128269324) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1543626759) (lf 17114587327) (lf 6936714443421567451156) (lf 1543626759)) (node (lf 35736342749209) (lf 878294296917508126) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559963) (lf 963856088607408156) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070875) (lf 882808893070671932) (lf 14967070875) (lf 14967070875))) (node (node (lf 6420178585566483398790) (lf 3277089) (lf 8781532969282489057306) (lf 6420178585566483398790)) (node (lf 6912548903) (lf 107214866743354) (lf 6912548903) (lf 6912548903)) (node (lf 8523341871) (lf 131949449314400) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 6936642379230459625480) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 1062957275205369892) (lf 7822122132367603810436)) (node (lf 61027123601455) (lf 864776900026302492) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027399365) (lf 738668407637180430) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762097385646) (lf 6493920523659648335884) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025429) (lf 3441023) (lf 936856480001867844) (lf 33537051025429)) (node (lf 33538661720085) (lf 131951059992688) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178546321) (lf 846764694902824992) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980549845) (lf 6051225688587089690638) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286739) (lf 8523833403) (lf 103363622961166) (lf 286739)) (node (lf 10805813389) (lf 9664815200) (lf 10805813389) (lf 10805813389)) (node (lf 417831) (lf 783709906099617816) (lf 417831) (lf 417831)) (node (lf 1745107) (lf 1112496871106445348) (lf 1745107) (lf 1745107))) (node (node (lf 92919001325703) (lf 3547567) (lf 846758098504220692) (lf 92919001325703)) (node (lf 725166411895472272) (lf 878300894658461736) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 68723839311925) (lf 810734802398773278) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 135803645329478) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 114910844559501) (lf 3244337) (lf 103364830920736) (lf 114910844559501)) (node (lf 10920688686960707141640) (lf 1035937878545055816) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 11806208974138999439392) (lf 135798813409288) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 131956832010408) (lf 6936714436824497684488) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 14429642887) (lf 3440993) (lf 114361826410556) (lf 14429642887)) (node (lf 62125695688749) (lf 837764098355052588) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695883) (lf 1112477078823108628) (lf 1695883) (lf 1695883)) (node (lf 16175177905) (lf 1062937482385162252) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1597587) (lf 208915598884924) (lf 8191237152325639897102) (lf 1597587)) (node (lf 86440483642843358226989070) (lf 900827138058944536) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2023615) (lf 9297870667660967264284) (lf 2023615) (lf 2023615)) (node (lf 52232641470535) (lf 16577429564) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 221195) (lf 3211535) (lf 7231844337501482516506) (lf 221195)) (node (lf 29140078338083) (lf 107213927219244) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100906021045) (lf 900812290893873192) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789603) (lf 1071978769118249054) (lf 15369789603) (lf 15369789603))) (node (node (lf 5570256915) (lf 3195197) (lf 8191237162221244547104) (lf 5570256915)) (node (lf 12416589993) (lf 125357412614240) (lf 12416589993) (lf 12416589993)) (node (lf 581699) (lf 1112479277309526028) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 7674638242969750470664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893321) (lf 3285391) (lf 15839510622) (lf 10268893321)) (node (lf 106114751783057) (lf 864790094165835828) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480269) (lf 135805524934676) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 122055186694156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11074084997) (lf 16980484285) (lf 6051252713483388846100) (lf 11074084997)) (node (lf 122606218043535) (lf 900827138327379996) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526453) (lf 783712105122873372) (lf 12953526453) (lf 12953526453)) (node (lf 14228717720) (lf 2023660) (lf 14228717720) (lf 14228717720))) (node (node (lf 7527046286980775231620) (lf 3162395) (lf 15838953498) (lf 7527046286980775231620)) (node (lf 125906229469349) (lf 954870335466537012) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 864790090944610356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 6051171642093026263048) (lf 16443613413) (lf 16443613413))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 15839035428) (lf 83417800140907063963435012)) (node (lf 103915460010125) (lf 138551552344184) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768226848834) (lf 129754385711116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110620845065368920025317422) (lf 8781650052977196253192) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590957988797898440714) (lf 3506553) (lf 1062971569662050352) (lf 85232590957988797898440714)) (node (lf 8855301943827497287824) (lf 1035933477075992640) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14966972559) (lf 135805524983834) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 129751767891980) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9597689991) (lf 17114833089) (lf 8191093040436098662420) (lf 9597689991)) (node (lf 53330676293661) (lf 864777999202385950) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 85769960816668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553096569036) (lf 135802303070268) (lf 138553096569036) (lf 138553096569036))) (node (node (lf 7600842271574514024582) (lf 3227941) (lf 1071941381092065306) (lf 7600842271574514024582)) (node (lf 11745435815) (lf 1135014320964337722) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 806221308240166920) (lf 12953575583) (lf 12953575583)) (node (lf 16040911075) (lf 6051225685288554807304) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230220957885309060) (lf 3342673) (lf 129753378504740) (lf 7822230220957885309060)) (node (lf 11142328850567662002214) (lf 1026906486611935260) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1712329) (lf 16577052686) (lf 1712329) (lf 1712329)) (node (lf 202317723713584) (lf 1062930885315297292) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 33537319477261) (lf 107212585435160) (lf 1062963874422718532) (lf 33537319477261)) (node (lf 93091568007182266614972436) (lf 7084252369413516525592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080978823360118928) (lf 1112496870838009888) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16443416757) (lf 7231817309306648477710) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138821) (lf 16980599003) (lf 122055320911886) (lf 1138821)) (node (lf 12684861589) (lf 131954482741360) (lf 12684861589) (lf 12684861589)) (node (lf 319511) (lf 83570937561112) (lf 319511) (lf 319511)) (node (lf 14295916693) (lf 1112511164757819428) (lf 14295916693) (lf 14295916693))) (node (node (lf 92919001391241) (lf 3211529) (lf 1062957274131628052) (lf 92919001391241)) (node (lf 864779649611399312) (lf 954870334661230632) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 68723570810909) (lf 900806793335734302) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915530023070) (lf 16577822790) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 114910844690577) (lf 3473717) (lf 122056528871456) (lf 114910844690577)) (node (lf 92919941079177) (lf 1144024269602144328) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575585) (lf 1112511162878771208) (lf 12953575585) (lf 12953575585)) (node (lf 8255299691) (lf 8191093033839028895752) (lf 8255299691) (lf 8255299691))) (node (node (lf 13745439023113) (lf 3375461) (lf 13153910852) (lf 13745439023113)) (node (lf 35737416605737) (lf 94567664451628) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794187) (lf 12013699092) (lf 1794187) (lf 1794187)) (node (lf 16174948529) (lf 6936714439023520940044) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 872488965) (lf 16980598973) (lf 1062963870798839822) (lf 872488965)) (node (lf 86441664369572614550765582) (lf 107212585238552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9076653869361316282518) (lf 7084306414808068325404) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430134423) (lf 1466438) (lf 14430134423) (lf 14430134423))) (node (node (lf 1155085) (lf 3326223) (lf 7231862351899992031258) (lf 1155085)) (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 7084360466799689891884) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 3375425) (lf 129753110069280) (lf 14161191059)) (node (lf 1417261) (lf 138547794247776) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 16577036300) (lf 1613893) (lf 1613893)) (node (lf 9298240007368015970476) (lf 8191201120230085984264) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715094446217) (lf 3482023) (lf 846773491667009584) (lf 101715094446217)) (node (lf 97318390276241) (lf 1135006071808557108) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449747535) (lf 10335182874) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 792710504929165324) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13221601413) (lf 14093884496544902529086) (lf 7231844334202947633172) (lf 13221601413)) (node (lf 8191210140627843104918) (lf 107212853477404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 8412553052910864777244) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 96761721282608) (lf 6107586587) (lf 6107586587))) (node (node (lf 9961593097067773902854) (lf 3375389) (lf 8191147086930162090010) (lf 9961593097067773902854)) (node (lf 8412526040113757855906) (lf 1035935128759353396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 864793389479493690) (lf 4362592315) (lf 4362592315)) (node (lf 16443547813) (lf 8190993954647226564616) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840616371656237060) (lf 3424585) (lf 7674638258362913259556) (lf 83418980840616371656237060)) (node (lf 846773498580074636) (lf 864774701003046936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646665) (lf 1112519959240359948) (lf 1646665) (lf 1646665)) (node (lf 140203907735727) (lf 78074720927756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618172539944263818) (lf 3375485) (lf 8191237177614407335996) (lf 8043618172539944263818)) (node (lf 483379) (lf 109960827240520) (lf 483379) (lf 483379)) (node (lf 62128917192777) (lf 738678307805233184) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 1071986463082397708) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 11208351879) (lf 139654890127552) (lf 103364025614356) (lf 11208351879)) (node (lf 10625756967207516225564) (lf 963877533244899358) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026805) (lf 1080949680529866780) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135026967093543068) (lf 135805525262396) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 114908697059469) (lf 3408169) (lf 8781650062872800903194) (lf 114908697059469)) (node (lf 11745419399) (lf 105562445185088) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 1112470480947937288) (lf 17114325179) (lf 17114325179)) (node (lf 15504023753) (lf 7231817306008113594376) (lf 15504023753) (lf 15504023753))) (node (node (lf 2080563219) (lf 3473749) (lf 1062971568856743972) (lf 2080563219)) (node (lf 131403519221903) (lf 783713206245113886) (lf 131403519221903) (lf 131403519221903)) (node (lf 745551) (lf 1112492471583473678) (lf 745551) (lf 745551)) (node (lf 16175194349) (lf 6493947545257412608012) (lf 16175194349) (lf 16175194349))) (node (node (lf 88521223397517) (lf 107212988088350) (lf 1071986466840494148) (lf 88521223397517)) (node (lf 134702859460773) (lf 711652310450946072) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933395) (lf 129753109913632) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 87970459942926) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1138823) (lf 17114816699) (lf 8191147080333092323342) (lf 1138823)) (node (lf 18144022454287) (lf 138551552508028) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515687) (lf 6641539521041959993372) (lf 1515687) (lf 1515687)) (node (lf 1745045) (lf 135805525065764) (lf 1745045) (lf 1745045))) (node (node (lf 6198790635083801870468) (lf 3326217) (lf 129752304762900) (lf 6198790635083801870468)) (node (lf 10699552943005363372067) (lf 107213658980392) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95509714816837451367415836) (lf 86869472444446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 193520556818512) (lf 129756331376691) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7674638256168252850316) (lf 3424567) (lf 792721500045443104) (lf 7674638256168252850316)) (node (lf 11342766217) (lf 116561319755860) (lf 11342766217) (lf 11342766217)) (node (lf 12953559217) (lf 806222408020246540) (lf 12953559217) (lf 12953559217)) (node (lf 16040943843) (lf 103363220307976) (lf 16040943843) (lf 16040943843))) (node (node (lf 31337759285257) (lf 3506533) (lf 130855037943876) (lf 31337759285257)) (node (lf 11215908654132681343016) (lf 1144008873016803372) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712333) (lf 98416223371284) (lf 1712333) (lf 1712333)) (node (lf 958547) (lf 8191093036038052151308) (lf 958547) (lf 958547)))) (node (node (node (lf 1409392645) (lf 2072821) (lf 1071986463216615438) (lf 1409392645)) (node (lf 88521357582479) (lf 878294296783290396) (lf 88521357582479) (lf 88521357582479)) (node (lf 3825639449) (lf 9371702679952213475356) (lf 3825639449) (lf 3825639449)) (node (lf 14430150809) (lf 13959618640) (lf 14430150809) (lf 14430150809))) (node (node (lf 9887652997285959254020) (lf 3195157) (lf 1062939682347974682) (lf 9887652997285959254020)) (node (lf 88255274378863047984037892) (lf 900827139535339566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472877) (lf 9298023798844391161900) (lf 139101174472877) (lf 139101174472877)) (node (lf 1603345245797105700) (lf 6936606350433440595976) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1220629) (lf 3522881) (lf 1062971568588308512) (lf 1220629)) (node (lf 33538124849165) (lf 125357412778084) (lf 33538124849165) (lf 33538124849165)) (node (lf 97926681115941660810297348) (lf 1112496869495832588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856929895) (lf 1062957273326321672) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12416393353) (lf 3473779) (lf 8191237171017337569328) (lf 12416393353)) (node (lf 106114751733905) (lf 102264245846074) (lf 106114751733905) (lf 106114751733905)) (node (lf 5302181903) (lf 1112492472388780058) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 7231970430594467725324) (lf 2023603) (lf 2023603)))) (node (node (node (lf 7231862348606289805445) (lf 17114816735) (lf 1062937482922033172) (lf 7231862348606289805445)) (node (lf 1318945) (lf 85771236081692) (lf 1318945) (lf 1318945)) (node (lf 67624059232283) (lf 8412670146501176623132) (lf 67624059232283) (lf 67624059232283)) (node (lf 2056411) (lf 129754386006064) (lf 2056411) (lf 2056411))) (node (node (lf 87420906365063) (lf 3522847) (lf 882790194058133530) (lf 87420906365063)) (node (lf 8412526040113757855876) (lf 1144021519816441908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341807) (lf 1135012667535917120) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 5903624711100845686792) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 99516071190661) (lf 3244363) (lf 1062952877158793252) (lf 99516071190661)) (node (lf 1062952877763625100) (lf 774704907478728732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535120437257) (lf 806229005224329230) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762366017742) (lf 8781289767206029213708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143888236565) (lf 3539325) (lf 129754989117500) (lf 18143888236565)) (node (lf 1532083) (lf 131951059927136) (lf 1532083) (lf 1532083)) (node (lf 1513271053890756686) (lf 16577200160) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852564565) (lf 666610814874189838) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 9740061028098481635332) (lf 16913400000) (lf 122055723565076) (lf 9740061028098481635332)) (node (lf 88521357598865) (lf 1035935127282958366) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504365) (lf 756691605259616286) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034719) (lf 1112503470323793988) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 97317584773263) (lf 3522857) (lf 6936714450018637217824) (lf 97317584773263)) (node (lf 1384489) (lf 107215269593152) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 9127223304) (lf 1581121) (lf 1581121)) (node (lf 16175112393) (lf 6051252706886319079432) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268893331) (lf 3408215) (lf 107763951239216) (lf 10268893331)) (node (lf 1071961176731410598) (lf 810740301567524904) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695949) (lf 1112503466699915278) (lf 1695949) (lf 1695949)) (node (lf 16175194321) (lf 1062934183850229772) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361557) (lf 107214464483380) (lf 129757271015494) (lf 10537361557)) (node (lf 9002857885867424759956) (lf 756688306724732952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 11006271524) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 1062937482519379982) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 286725) (lf 8523849851) (lf 8191093037137563779086) (lf 286725)) (node (lf 103914654638229) (lf 109964250185800) (lf 1071986467645800528) (lf 103914654638229)) (node (lf 466983) (lf 774702706844860440) (lf 466983) (lf 466983)) (node (lf 1531270608053633044) (lf 846775147242684452) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 9740205152083657170948) (lf 3260675) (lf 8191147083631627206676) (lf 9740205152083657170948)) (node (lf 106113677893777) (lf 1144021518340046878) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570860061) (lf 774706005379743774) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 1112519962998456388) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 114908697043081) (lf 3457327) (lf 1062939682750627872) (lf 114908697043081)) (node (lf 31338833158153) (lf 963880284506996808) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568160) (lf 1112496869227397128) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131956832239784) (lf 1062937482116726792) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14429642899) (lf 3211615) (lf 130853695766576) (lf 14429642899)) (node (lf 1450033) (lf 1134999474738790440) (lf 1450033) (lf 1450033)) (node (lf 1695939) (lf 135805524885518) (lf 1695939) (lf 1695939)) (node (lf 16175177937) (lf 7231844329804901122060) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1335435) (lf 208915598884980) (lf 1062952875682398222) (lf 1335435)) (node (lf 52228882915343) (lf 878300893584719896) (lf 52228882915343) (lf 52228882915343)) (node (lf 1466519) (lf 711654509474201628) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 12616958003) (lf 14295802005) (lf 14295802005))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 8781650059574266019860) (lf 7379454317793767399556)) (node (lf 24741763391523) (lf 878307491996762156) (lf 24741763391523) (lf 24741763391523)) (node (lf 139101174472891) (lf 8855247895680004816936) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778806307) (lf 1112519963803762768) (lf 6778806307) (lf 6778806307))) (node (node (lf 1812111379) (lf 3391803) (lf 1062952876890357792) (lf 1812111379)) (node (lf 12416524453) (lf 117660831383638) (lf 12416524453) (lf 12416524453)) (node (lf 12953460897) (lf 806232303625043980) (lf 12953460897) (lf 12953460897)) (node (lf 139104396091621) (lf 15838806024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84122774184073) (lf 3457383) (lf 122059750096976) (lf 84122774184073)) (node (lf 97318524526737) (lf 1080959577745129518) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758931085) (lf 129752304607252) (lf 13758931085) (lf 13758931085)) (node (lf 1007667) (lf 107761535320076) (lf 1007667) (lf 1007667)))) (node (node (node (lf 4630814725) (lf 16980549869) (lf 7674539170375017906196) (lf 4630814725)) (node (lf 87421577519247) (lf 878304192388087836) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825541145) (lf 7084333436405832597532) (lf 3825541145) (lf 3825541145)) (node (lf 14363033752) (lf 1933363) (lf 14363033752) (lf 14363033752))) (node (node (lf 7526974222789667537028) (lf 3424537) (lf 10335338522) (lf 7526974222789667537028)) (node (lf 125906229436579) (lf 878304193998700596) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 95665565466670) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681093) (lf 1062926487000285192) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46731190542357) (lf 3260741) (lf 11006427172) (lf 46731190542357)) (node (lf 103915728511117) (lf 131950724448368) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670170696942895236) (lf 999897532962947084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324327) (lf 1062963870396186632) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85231410240267290920763402) (lf 3424633) (lf 129754183811120) (lf 85231410240267290920763402)) (node (lf 8855301943827497320616) (lf 963875883037933632) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040730831) (lf 999897533902471194) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 1062957273594757132) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2617368583) (lf 140203773386943) (lf 7231862348601457147924) (lf 2617368583)) (node (lf 53328528793625) (lf 878297595452440606) (lf 53328528793625) (lf 53328528793625)) (node (lf 138001394393243) (lf 963856090218020892) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 1112496872717058108) (lf 16846119067) (lf 16846119067))) (node (node (lf 7600770206283894702214) (lf 3326241) (lf 936833390257684506) (lf 7600770206283894702214)) (node (lf 6912532515) (lf 1026927929907249210) (lf 6912532515) (lf 6912532515)) (node (lf 8523341855) (lf 135799215906830) (lf 8523341855) (lf 8523341855)) (node (lf 61029808136231) (lf 7231790284410349322248) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957885309074) (lf 3244369) (lf 8781532974780047196196) (lf 7822230220957885309074)) (node (lf 61026184060943) (lf 954848892573876252) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646789) (lf 806234502782550030) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 3473791) (lf 999906875724578884) (lf 33537051025421)) (node (lf 64325524299797) (lf 1135039057157390448) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118984) (lf 846775146974248992) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980549813) (lf 84671925010446) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548883) (lf 8255266875) (lf 107761669537806) (lf 548883)) (node (lf 12684894365) (lf 13087408224) (lf 12684894365) (lf 12684894365)) (node (lf 417815) (lf 864774697781821464) (lf 417815) (lf 417815)) (node (lf 14295916741) (lf 98417297113124) (lf 14295916741) (lf 14295916741))) (node (node (lf 110511187370119) (lf 3383707) (lf 1062952876085051412) (lf 110511187370119)) (node (lf 864779649745649816) (lf 878304193193394216) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311917) (lf 837756398552432670) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144036915530088654) (lf 122057803939910) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 97317584773257) (lf 3309873) (lf 107762877497376) (lf 97317584773257)) (node (lf 10920724715757726105608) (lf 1080973874818842696) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953575613) (lf 936847137911209992) (lf 12953575613) (lf 12953575613)) (node (lf 131956697792680) (lf 7231862342004387381256) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 122058407919676) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 864785696119324716) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794243) (lf 806234503185203220) (lf 1794243) (lf 1794243)) (node (lf 132507057660081) (lf 8781370831999322030092) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597603) (lf 208915598835772) (lf 1062957273728974862) (lf 1597603)) (node (lf 86441664234464075638292494) (lf 83572212629528) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1368215) (lf 9371657643955939688476) (lf 1368215) (lf 1368215)) (node (lf 12618104422856248672278) (lf 13154803780) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 1155211) (lf 3244303) (lf 7674566195271317061658) (lf 1155211)) (node (lf 55528357404707) (lf 1026927928967725100) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399599773) (lf 92367030583336) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504007331) (lf 1112519964743286878) (lf 15504007331) (lf 15504007331))) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 1062957274936934432) (lf 82814444134824463330082835)) (node (lf 11879653513) (lf 126456924258400) (lf 11879653513) (lf 11879653513)) (node (lf 1614019) (lf 9395658764) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167116) (lf 1062946278209880072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520954912905) (lf 3309935) (lf 130856782774366) (lf 88520954912905)) (node (lf 132504104607919) (lf 900818891184865332) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695823) (lf 1071955127537877012) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 15838838796) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221568645) (lf 2089087) (lf 87970862596116) (lf 13221568645)) (node (lf 122608365592719) (lf 954848892238331932) (lf 122608365592719) (lf 122608365592719)) (node (lf 12416622761) (lf 9371729701549977747484) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 15972810803) (lf 1794139) (lf 1794139))) (node (node (lf 1171471) (lf 3195163) (lf 130852219371546) (lf 1171471)) (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 900818887963639860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 130852890460196) (lf 83418980732527781374738436)) (node (lf 130304812884133) (lf 139651063988344) (lf 130304812884133) (lf 130304812884133)) (node (lf 98530627489893313900199942) (lf 129751768293388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332567638062) (lf 1071986462813962248) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008792731) (lf 3539321) (lf 8781650074967428808752) (lf 102815008792731)) (node (lf 8855301943827363070096) (lf 1080969473349779520) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16040714383) (lf 1071955127940530202) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 1062963870664622092) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10134560903) (lf 17114734785) (lf 1062939681945321492) (lf 10134560903)) (node (lf 53330676293657) (lf 878307491057238046) (lf 53330676293657) (lf 53330676293657)) (node (lf 1126003273486450842) (lf 1144000075715575836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 119860996178076) (lf 129754989035571) (lf 119860996178076) (lf 119860996178076))) (node (node (lf 79724190736521) (lf 3260709) (lf 1062963871604146202) (lf 79724190736521)) (node (lf 11342766215) (lf 1144021520219095098) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 1112466082901360648) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 84671522357256) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677910035) (lf 3375445) (lf 1071946878650204196) (lf 1677910035)) (node (lf 91277957943850287122137102) (lf 1035913685866692636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399305) (lf 1112485874513608718) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792661942320) (lf 8781316788803793485836) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 33537050976269) (lf 85771571781660) (lf 8781587035567761784900) (lf 33537050976269)) (node (lf 103916265447589) (lf 6198817661073102192664) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823360086160) (lf 135800424022048) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023543) (lf 7674539167076483022862) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 16980598971) (lf 15838855182) (lf 1204357)) (node (lf 12684861581) (lf 9664815224) (lf 12684861581) (lf 12684861581)) (node (lf 93696104730989123072213014) (lf 1080947481506611224) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 117112149942421) (lf 129753378349092) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 110511187435657) (lf 3227913) (lf 8781532965983954173972) (lf 110511187435657)) (node (lf 1335331) (lf 107213658783784) (lf 1335331) (lf 1335331)) (node (lf 68723570745373) (lf 900806794946347038) (lf 68723570745373) (lf 68723570745373)) (node (lf 1144036915261587614) (lf 130853897093190) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 6493974569610265067656) (lf 3522869) (lf 15839002656) (lf 6493974569610265067656)) (node (lf 11342766245) (lf 116561319559252) (lf 11342766245) (lf 11342766245)) (node (lf 106115557171361) (lf 129754385678344) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040960235) (lf 1062939681140015112) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143619768329) (lf 3391845) (lf 114362363281476) (lf 18143619768329)) (node (lf 62125695672361) (lf 1080958478233501740) (lf 62125695672361) (lf 62125695672361)) (node (lf 1925259) (lf 806241100255068180) (lf 1925259) (lf 1925259)) (node (lf 16174948529) (lf 7231862344203410636812) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1409359877) (lf 16980599021) (lf 8781587005880947834894) (lf 1409359877)) (node (lf 88521357615255) (lf 1134990678310223896) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 7822176177757792567324) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 2023494) (lf 14967038103) (lf 14967038103))) (node (node (lf 1206980094170578948) (lf 3358995) (lf 738675005982015514) (lf 1206980094170578948)) (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 7379508371979579588652) (lf 106115557138589) (lf 106115557138589)) (node (lf 55531981545509) (lf 5682227753418909384712) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10403111059) (lf 3408193) (lf 1071944679626948640) (lf 10403111059)) (node (lf 33538393350181) (lf 138551552344160) (lf 33538393350181) (lf 33538393350181)) (node (lf 55531042054213) (lf 806241099718197260) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298226494919463764140) (lf 1062952875279745032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268876937) (lf 3539313) (lf 1062952877964099632) (lf 10268876937)) (node (lf 106114751766673) (lf 1144013271063314484) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465167) (lf 12013748250) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074183301) (lf 14093884496544902398014) (lf 720657308937617428) (lf 11074183301)) (node (lf 8191210140627843104910) (lf 1026927927893983260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12416524441) (lf 837755300651417628) (lf 12416524441) (lf 12416524441)) (node (lf 8255135771) (lf 98418102419504) (lf 8255135771) (lf 8255135771))) (node (node (lf 9961593105863866925062) (lf 3359007) (lf 1062946279417839642) (lf 9961593105863866925062)) (node (lf 8412490009117514285188) (lf 1080971125033140276) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 102262635233338) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 1062927586511929352) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3457353) (lf 8191147092427720228900) (lf 99516071190675)) (node (lf 1062952877965025444) (lf 900803498022076440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535120453701) (lf 666610813599121422) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485287) (lf 7231763265011608305676) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618171440365453450) (lf 3391869) (lf 1062957276815982652) (lf 8043618171440365453450)) (node (lf 417827) (lf 1026930675867746376) (lf 417827) (lf 417827)) (node (lf 12396716473473078771784) (lf 1112479278651703328) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389566565) (lf 6051198666989325418510) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 747680011046158471) (lf 17047716032) (lf 107762072190996) (lf 747680011046158471)) (node (lf 10625756967207516209176) (lf 86870747512862) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026797) (lf 9372026939125384740892) (lf 35738222026797) (lf 35738222026797)) (node (lf 138552693850268) (lf 107764152582212) (lf 138552693850268) (lf 138552693850268))) (node (node (lf 88520417992841) (lf 3424553) (lf 1071986464021921818) (lf 88520417992841)) (node (lf 15503581351) (lf 107215269396544) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 693629112828510216) (lf 12819226783) (lf 12819226783)) (node (lf 15504023721) (lf 7674539163777948139528) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838659603) (lf 3490133) (lf 8781650068370359042084) (lf 5838659603)) (node (lf 131403384938639) (lf 900806796556959774) (lf 131403384938639) (lf 131403384938639)) (node (lf 647179) (lf 882803942785318926) (lf 647179) (lf 647179)) (node (lf 132507192107217) (lf 7231817308207136849932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805813403) (lf 107213659177000) (lf 999913472794427462) (lf 10805813403)) (node (lf 134702322458773) (lf 8412426949922274918424) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 129753110470688) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 6493974567954688507918) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1204359) (lf 16846250171) (lf 1062946278612533262) (lf 1204359)) (node (lf 52229017165851) (lf 139647641542782) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515671) (lf 6862900449926877265948) (lf 1515671) (lf 1515671)) (node (lf 16443416773) (lf 1071955128611618852) (lf 16443416773) (lf 16443416773))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 1071938082557181972) (lf 7379382255801213173892)) (node (lf 11208532131) (lf 1135014319756378152) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899516968988) (lf 1026907584512950302) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 193520556818464) (lf 129756332187728) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 7674638256168252850312) (lf 3473719) (lf 7674638256163890004000) (lf 7674638256168252850312)) (node (lf 101716705222821) (lf 1135023667417153620) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559201) (lf 806225706555179020) (lf 12953559201) (lf 12953559201)) (node (lf 16846282987) (lf 107761266884616) (lf 16846282987) (lf 16846282987))) (node (node (lf 31338296188937) (lf 3539301) (lf 13959299142) (lf 31338296188937)) (node (lf 11216124826914795126824) (lf 810743600102408238) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15906513101) (lf 936847138716516372) (lf 15906513101) (lf 15906513101)) (node (lf 958515) (lf 1062939681408450572) (lf 958515) (lf 958515)))) (node (node (node (lf 2483134469) (lf 16980549821) (lf 6051225691885624573972) (lf 2483134469)) (node (lf 122606352326807) (lf 878296495806578716) (lf 122606352326807) (lf 122606352326807)) (node (lf 8120639541) (lf 6641602571436743295004) (lf 8120639541) (lf 8120639541)) (node (lf 14430052505) (lf 16577593424) (lf 14430052505) (lf 14430052505))) (node (node (lf 86321394720901) (lf 3227925) (lf 8781388854094412939290) (lf 86321394720901)) (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 900814491527741484) (lf 139101174472861) (lf 139101174472861)) (node (lf 1603345245796859940) (lf 7231754255613330292744) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 15944596496403) (lf 3547567) (lf 8781650066171335786528) (lf 15944596496403)) (node (lf 1351112876781576228) (lf 1135032463510175844) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 11953940565910645915652) (lf 98415686500364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826572574827) (lf 8781532959386884407304) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6789122479188201341064) (lf 3506547) (lf 1062957276010676272) (lf 6789122479188201341064)) (node (lf 132504104607913) (lf 1026922979286351930) (lf 132504104607913) (lf 132504104607913)) (node (lf 7449862223) (lf 882803943590625306) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 846753700457709580) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1105927) (lf 17114816703) (lf 8781370836397368541204) (lf 1105927)) (node (lf 18144022470681) (lf 107212853674012) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751533025091634) (lf 8855392004271011168284) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794203) (lf 135805525164080) (lf 1794203) (lf 1794203))) (node (node (lf 96217938927759) (lf 3178785) (lf 7674728324857902694426) (lf 96217938927759)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 1144019866924875840) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 6051198663690790535176) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 117110136316053) (lf 3260747) (lf 8781496945983028166692) (lf 117110136316053)) (node (lf 8707709976289488437388) (lf 783712106733486108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1477224663142154248) (lf 1112473779885522958) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9372026984762366017710) (lf 5903624713299868942348) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143888236557) (lf 3359103) (lf 1071960072789737532) (lf 18143888236557)) (node (lf 1466531) (lf 9664659552) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756680) (lf 792721498770374688) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852564533) (lf 7674512145478718750734) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 9740205143286557491204) (lf 3162371) (lf 15838904340) (lf 9740205143286557491204)) (node (lf 106113677910169) (lf 1080971123556745246) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504349) (lf 756691606870229022) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 999906881429028932) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 114909770817679) (lf 3391789) (lf 7231862355198526914592) (lf 114909770817679)) (node (lf 22542605918217) (lf 1135012668542779456) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356260913) (lf 12013600776) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175112361) (lf 87970057289736) (lf 16175112361) (lf 16175112361))) (node (node (lf 10671562903) (lf 3424599) (lf 11811733552) (lf 10671562903)) (node (lf 1071953480082833550) (lf 837761899331797032) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679555) (lf 999897533097164814) (lf 1679555) (lf 1679555)) (node (lf 16175194289) (lf 8781343810401557757964) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386186381) (lf 102264246198330) (lf 1071978764487606342) (lf 103914386186381)) (node (lf 9002839869819446395028) (lf 6641602569237720039448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8043744303020015894674) (lf 12013830180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161204) (lf 90169483231246) (lf 206716307161204) (lf 206716307161204)))))) (node (node (node (node (node (lf 155655) (lf 8389615675) (lf 1062939681542668302) (lf 155655)) (node (lf 10805813397) (lf 116561319952468) (lf 1071986468585324638) (lf 10805813397)) (node (lf 466967) (lf 9297933715856727310360) (lf 466967) (lf 466967)) (node (lf 1531287650685304852) (lf 846766897885577252) (lf 1531287650685304852) (lf 1531287650685304852))) (node (node (lf 84122371432583) (lf 3326211) (lf 1062946279015186452) (lf 84122371432583)) (node (lf 106113677861009) (lf 878296496611885096) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 7379508364282998194206) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 114361222430790) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 97317584773261) (lf 3178801) (lf 8781388857392947822624) (lf 97317584773261)) (node (lf 31339370061833) (lf 109964249792584) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779502624) (lf 74771488727048) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1080990369708572840) (lf 8781370829800298774536) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10671546503) (lf 3318163) (lf 107764756545596) (lf 10671546503)) (node (lf 26941189365801) (lf 783720902826508332) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794255) (lf 693635709898276884) (lf 1794255) (lf 1794255)) (node (lf 16175177905) (lf 7674566187574735667212) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 1597579) (lf 1711436586065756220) (lf 882783596988366862) (lf 1597579)) (node (lf 52228882882575) (lf 864774700667502616) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564839) (lf 8855148809891132719132) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 12617932860) (lf 16443416725) (lf 16443416725))) (node (node (lf 106507) (lf 3326221) (lf 1071986463619268628) (lf 106507)) (node (lf 29139809902627) (lf 900827139401121836) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 7084387486198430908456) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504023779) (lf 129757271711838) (lf 15504023779) (lf 15504023779))) (node (node (lf 5570207763) (lf 3440955) (lf 882793492593016864) (lf 5570207763)) (node (lf 11342749833) (lf 1135024766928781398) (lf 11342749833) (lf 11342749833)) (node (lf 7121298999747529801888) (lf 1112477078286237708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507057823917) (lf 130851011411976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893333) (lf 3506535) (lf 15839395920) (lf 10268893333)) (node (lf 106114751783081) (lf 1135002773273673774) (lf 106114751783081) (lf 106114751783081)) (node (lf 1941709) (lf 129754385776660) (lf 1941709) (lf 1941709)) (node (lf 811091) (lf 9395814412) (lf 811091) (lf 811091)))) (node (node (node (lf 9463472261) (lf 139104664527037) (lf 8191048004439824875540) (lf 9463472261)) (node (lf 105014032031887) (lf 878307490923020316) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 7822203199355556839452) (lf 8120639529) (lf 8120639529)) (node (lf 117661972889752) (lf 1933491) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 7527046280383705464964) (lf 3490073) (lf 114359544709146) (lf 7527046280383705464964)) (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 7084387492795500675124) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681061) (lf 8781280757807751200776) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 46732801155093) (lf 3293509) (lf 114360215797796) (lf 46732801155093)) (node (lf 130304812916909) (lf 131954482544752) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670172895966150788) (lf 1112511163147206668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076833839) (lf 8781587002582412951560) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590831888008332066826) (lf 3449251) (lf 1071953475719970864) (lf 85232590831888008332066826)) (node (lf 8855234388183685070992) (lf 105562780729408) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448463) (lf 1112511164086730778) (lf 14027448463) (lf 14027448463)) (node (lf 1728691) (lf 8781532961585907662860) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4764852231) (lf 9408965512754617893054) (lf 738671707447132180) (lf 4764852231)) (node (lf 53330676293663) (lf 878300893987373086) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 9371909845535072895004) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980287645) (lf 103358791122995) (lf 16980287645) (lf 16980287645))) (node (node (lf 7600842263877932630150) (lf 3359011) (lf 999883785980395546) (lf 7600842263877932630150)) (node (lf 6912598055) (lf 1080971125435793466) (lf 6912598055) (lf 6912598055)) (node (lf 12953575611) (lf 2023475) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 1062930885046861832) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7822230218758660702340) (lf 3260753) (lf 936838887815823396) (lf 7822230218758660702340)) (node (lf 61026049777679) (lf 963856091828633628) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 9529876494) (lf 13490495625) (lf 13490495625)) (node (lf 62129856716849) (lf 7674512144379207122956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143888187405) (lf 3506559) (lf 129755525988420) (lf 18143888187405)) (node (lf 93091568025198314593337380) (lf 1144046256412147824) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 846764698862321696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547861) (lf 6493947546356924235790) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114833147) (lf 9530032142) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 125357412974692) (lf 103914386137229) (lf 103914386137229)) (node (lf 516135) (lf 864774699392434200) (lf 516135) (lf 516135)) (node (lf 14295916693) (lf 936847139790258212) (lf 14295916693) (lf 14295916693))) (node (node (lf 110510650499205) (lf 3490055) (lf 7674728321559367811092) (lf 110510650499205)) (node (lf 864779649745649808) (lf 878307491728326696) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311901) (lf 864777996316704798) (lf 68723839311901) (lf 68723839311901)) (node (lf 1004422578034032798) (lf 135804584968262) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 114909770817673) (lf 3391797) (lf 10737991712) (lf 114909770817673)) (node (lf 10920724719606218145800) (lf 109964249989192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691323553) (lf 1112503466297262088) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 738665110377365512) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3514795) (lf 15839232060) (lf 1253401)) (node (lf 62125695688745) (lf 900814493138354220) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925315) (lf 1112479277846396948) (lf 1925315) (lf 1925315)) (node (lf 1974481) (lf 90169349013516) (lf 1974481) (lf 1974481)))) (node (node (node (lf 7158066364012550996100) (lf 16980599021) (lf 8781532962685419290638) (lf 7158066364012550996100)) (node (lf 86441664369572614550798358) (lf 107212585041944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2023591) (lf 6420223628153316507676) (lf 2023591) (lf 2023591)) (node (lf 12618104419007622332438) (lf 16577495108) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 1171595) (lf 3260687) (lf 1062937483324686362) (lf 1171595)) (node (lf 29140078370853) (lf 1080971124496269356) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 7084333445201925619756) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772442787) (lf 130857722863726) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 3309885) (lf 8781532972581023940640) (lf 10134659219)) (node (lf 12416524425) (lf 131954482479200) (lf 12416524425) (lf 12416524425)) (node (lf 1728707) (lf 12013633548) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 8781442887394336833544) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715631349909) (lf 3441009) (lf 15973843054) (lf 101715631349909)) (node (lf 132503030849681) (lf 98965710962740) (lf 132503030849681) (lf 132503030849681)) (node (lf 5436465223) (lf 1112477079225761818) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 130851279847436) (lf 2056437) (lf 2056437)))) (node (node (node (lf 10000375941) (lf 69827243663455) (lf 6493974571253223391252) (lf 10000375941)) (node (lf 7010483411371519295630) (lf 954870333855924252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416622745) (lf 7379508363183486566428) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 15973376110) (lf 8255168603) (lf 8255168603))) (node (node (lf 25840603750407) (lf 3244315) (lf 7231916395095520575514) (lf 25840603750407)) (node (lf 125906229436549) (lf 107214464090164) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 98964100350004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 6936615357632695353352) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 7231916400593078714404) (lf 83418980840616371656237074)) (node (lf 130303739076749) (lf 711652313672171544) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 135805524869132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332299202606) (lf 5903597691702104670220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 1071986465498316848) (lf 6862900449933387776138)) (node (lf 1466419) (lf 1135012668878323776) (lf 1466419) (lf 1466419)) (node (lf 1071978771065200782) (lf 1112519960179884058) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 8121131109) (lf 1062971567246131212) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 11208302727) (lf 16980517057) (lf 8781388850795878055956) (lf 11208302727)) (node (lf 10625612834976808796184) (lf 900827138461597726) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1126004372998078618) (lf 1026906485001322524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138553096568988) (lf 129754990010428) (lf 138553096568988) (lf 138553096568988))) (node (node (lf 88520417992845) (lf 3309861) (lf 8781587012478017601562) (lf 88520417992845)) (node (lf 15503532199) (lf 900827140743299136) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 1112467182413004808) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 6493947543058389352456) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2080579607) (lf 3391829) (lf 8191291207615796346916) (lf 2080579607)) (node (lf 97318524477583) (lf 85771571626012) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 846754799298174990) (lf 14027399305) (lf 14027399305)) (node (lf 202317723467824) (lf 6051225687487578062860) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10478020867438799962132) (lf 107212853870620) (lf 1062971571004227652) (lf 10478020867438799962132)) (node (lf 103916265447573) (lf 6641539518842936737816) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080978823225868432) (lf 1112503467907874848) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 991351) (lf 1062934183984447502) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1335429) (lf 17114816747) (lf 130851414065166) (lf 1335429)) (node (lf 6936696433977169445004) (lf 13087408248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1515699) (lf 6346391615862070296604) (lf 1515699) (lf 1515699)) (node (lf 1745093) (lf 129754385907748) (lf 1745093) (lf 1745093))) (node (node (lf 110512261177481) (lf 3260681) (lf 936830091722801172) (lf 110512261177481)) (node (lf 2617548835) (lf 1026927928699289640) (lf 2617548835) (lf 2617548835)) (node (lf 95507501207548606221221916) (lf 1026907583170740254) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371950412022486253726) (lf 135805658841158) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7674566190327676371080) (lf 3359031) (lf 130852622024736) (lf 7674566190327676371080)) (node (lf 97318121824393) (lf 1026937276360065108) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559225) (lf 135805524836360) (lf 12953559225) (lf 12953559225)) (node (lf 15906726115) (lf 8781388844198808289288) (lf 15906726115) (lf 15906726115))) (node (node (lf 18143619751945) (lf 3424613) (lf 122058944790596) (lf 18143619751945)) (node (lf 62126769446957) (lf 94567664648236) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478226382986) (lf 882803943187972116) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007733) (lf 738667309400621068) (lf 1007733) (lf 1007733)))) (node (node (node (lf 2483101701) (lf 139105067180221) (lf 1062971567380348942) (lf 2483101701)) (node (lf 88521357615247) (lf 1135014318682636312) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 756690505747988508) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 13959299123) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1206988890263601156) (lf 3522835) (lf 7674584209669826576410) (lf 1206988890263601156)) (node (lf 88253503491431971867082756) (lf 878300895061114926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 810742497369554988) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328208785445) (lf 6051162634893771505672) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 14161240211) (lf 3440961) (lf 1062963872006799392) (lf 14161240211)) (node (lf 26941055082509) (lf 139651063988320) (lf 26941055082509) (lf 26941055082509)) (node (lf 11953868501719538221060) (lf 1112485874379390988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007367613317292) (lf 8781496930589865377800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805780617) (lf 3359091) (lf 882802288686039088) (lf 10805780617)) (node (lf 132504104607917) (lf 864793392700719162) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989319) (lf 1112485875318915098) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 8191147079233580695564) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 14093884494345342271550) (lf 7674566191972782178324) (lf 13221666949)) (node (lf 8191210140627843072142) (lf 1035935127148740636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 864792845361676440) (lf 9371783744745506291740) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827035) (lf 135801497763888) (lf 1827035) (lf 1827035))) (node (node (lf 9961593105864873598986) (lf 3440927) (lf 7231970438291049119770) (lf 9961593105864873598986)) (node (lf 8412526037914533249156) (lf 107214464286772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1135009369001033786) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 8781289765007005958152) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 99516339658901) (lf 3162443) (lf 1062946280088928292) (lf 99516339658901)) (node (lf 1062946280693858444) (lf 711654512695427100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 40136939708425) (lf 1112470481350590478) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 8190993956846249820172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8043618172539877081226) (lf 3416479) (lf 8781532987974186729532) (lf 8043618172539877081226)) (node (lf 417811) (lf 117657408634966) (lf 417811) (lf 417811)) (node (lf 1513262256791076936) (lf 10737836064) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566549) (lf 81373390077966) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1122313) (lf 139654890127552) (lf 9932685332) (lf 1122313)) (node (lf 88521357631633) (lf 107212987695134) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738222026781) (lf 1134992876326813724) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 135802839941188) (lf 1826911) (lf 1826911))) (node (node (lf 97316511015049) (lf 3457321) (lf 90170691190816) (lf 97316511015049)) (node (lf 15503515783) (lf 1026927930309902400) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 806234502379896840) (lf 17114325167) (lf 17114325167)) (node (lf 16175128745) (lf 8191047997842755108872) (lf 16175128745) (lf 16175128745))) (node (node (lf 2080563207) (lf 3539285) (lf 1071986464693010468) (lf 2080563207)) (node (lf 131404458745999) (lf 774711504548495400) (lf 131404458745999) (lf 131404458745999)) (node (lf 745483) (lf 1112496869630050318) (lf 745483) (lf 745483)) (node (lf 132507192107185) (lf 7674539165976971395084) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86322065875085) (lf 107213927612460) (lf 129756331376710) (lf 86322065875085)) (node (lf 6936804533563976614036) (lf 711652312061558808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 135805525032992) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 6936696425724523053070) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1335431) (lf 16846119099) (lf 8781442890692871716878) (lf 1335431)) (node (lf 18144022421519) (lf 139651064135806) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023609) (lf 7084261378811794538524) (lf 2023609) (lf 2023609)) (node (lf 14295802005) (lf 11811577904) (lf 14295802005) (lf 14295802005))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 1062963871201493012) (lf 7379454313395251101828)) (node (lf 15235063971) (lf 1144021519011135528) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187765) (lf 7084324435803647606824) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457250336) (lf 129756331696208) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 7674638256168252833928) (lf 3506487) (lf 1062946279820492832) (lf 7674638256168252833928)) (node (lf 97318121808009) (lf 1144030866671910996) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 1112470481216372748) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764565946594) (lf 9127378952) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10330428900450345598996) (lf 3359079) (lf 14898937926) (lf 10330428900450345598996)) (node (lf 11216124835161333678124) (lf 837765197866680366) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432077) (lf 1112503467102568468) (lf 14027432077) (lf 14027432077)) (node (lf 974947) (lf 8781388846397831544844) (lf 974947) (lf 974947)))) (node (node (node (lf 4630618117) (lf 2072813) (lf 84672327663636) (lf 4630618117)) (node (lf 105014166282383) (lf 783712106397941788) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543145) (lf 774704904257503260) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 14898937907) (lf 14295834777) (lf 14295834777))) (node (node (lf 95118293082253) (lf 3277077) (lf 96767358402586) (lf 95118293082253)) (node (lf 88255274414894044227608580) (lf 107214061436974) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103915996946589) (lf 94566053838892) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676963) (lf 630578719320277000) (lf 15906676963) (lf 15906676963))) (node (node (lf 46730922074131) (lf 3178821) (lf 1071986464424575008) (lf 46730922074131)) (node (lf 103915728511141) (lf 1144039662764933220) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172896167502018) (lf 135799081844748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574823) (lf 129751499456520) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269787) (lf 3252619) (lf 8781532981377116962864) (lf 1269787)) (node (lf 132503030800529) (lf 1080966174814896186) (lf 132503030800529) (lf 132503030800529)) (node (lf 6375989263) (lf 1112496870435356698) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 1062952875548180492) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1006706695) (lf 17114718431) (lf 90169885884436) (lf 1006706695)) (node (lf 35736342749213) (lf 1135014318951071772) (lf 35736342749213) (lf 35736342749213)) (node (lf 94905178124558541550665754) (lf 954848890963263516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 1071953475719815216) (lf 14967070931) (lf 14967070931))) (node (node (lf 113810124972175) (lf 3211553) (lf 8191237158922709663770) (lf 113810124972175)) (node (lf 2751782947) (lf 900827140340645946) (lf 2751782947) (lf 2751782947)) (node (lf 8523341883) (lf 109959216627784) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 81372987424776) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136348821) (lf 3342667) (lf 7674728330355460833316) (lf 117110136348821)) (node (lf 1433647) (lf 810733704497758236) (lf 1433647) (lf 1433647)) (node (lf 1477224663142137864) (lf 720654009127665678) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8855513644349823500462) (lf 6051198665889813790732) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537319477275) (lf 3383707) (lf 1062971570467356732) (lf 33537319477275)) (node (lf 1466515) (lf 1080989264559079524) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 792721503333777440) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852433461) (lf 1062930885449515022) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9740205152082650513412) (lf 3195139) (lf 130851816718356) (lf 9740205152082650513412)) (node (lf 106113677910161) (lf 107212987891742) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860085) (lf 6420241643651337650206) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 1112511166905303108) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 114910844559503) (lf 3440941) (lf 738678304516898848) (lf 114910844559503)) (node (lf 26940786663433) (lf 1135014321366990912) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738222010417) (lf 16577003528) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369576617) (lf 6936696422425988169736) (lf 15369576617) (lf 15369576617))) (node (node (lf 10268893319) (lf 3473751) (lf 114361021104176) (lf 10268893319)) (node (lf 1071961176731410574) (lf 864783497096069160) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794253) (lf 1112511163281424398) (lf 1794253) (lf 1794253)) (node (lf 16175194321) (lf 6051252709085342334988) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537361549) (lf 107214867136570) (lf 130857722298438) (lf 10537361549)) (node (lf 9002857884217955877012) (lf 6862963498122637312024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 11006828580) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583224) (lf 6493992582353198022670) (lf 1693419988264583224) (lf 1693419988264583224)))))))
set_option maxRecDepth 524288 in
private def p39980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161c34843f987b6129c1fd83f908ce01541618131005d2a0602685670a8929d61ec8157089e0fea4fec3db13f929ae03e88a99152273c4484a3583620a4a516c61b0ce5289e20e841904b1257e4af8578944325044b14a1d807e286605b8a158bae2806453893112d527f6278846693e30a1433848018ad6179a22fc0b7114201fc12ac9bf1129006e22f88011432200400d825b0b06162c435886f04aa17ac97f48019002006c437825b015e02b44f8811a900302bc40080ad04b6046c00d92f713e1200622f825b016202bc1288a6a80372804513801b04b6288405880af0b2609442c5868d0312093c27884d10cee28744fe8a150fe2202c22188551002277695d89dc94032804513c25b015e02b4513811a9443006c12d85930b16288434992ff0f1e28b200dc01b146a096c4f8401b84b602b4057801a94d7406c540401b8236006a51ac45f04b602c4057886915fa2ccc1338a35253e2a02516c5830b1617942f580ad015e025408a445f84b6117c513c78f13e128865108af314ea28b2510ca6b1442289a535c26d14d5006e00d8a00a5ef21b412ac5930162162c05786930d1a18d412a49f18b0602b42c580af13d317942f5856d0229117e411825b0b2a164c2c180b1015a162c057811b1416117c97e92ff260627a413289f125ee13ac293824f097218d4346886d0e66460a981d2ff08be208c2c98583252e4c0631d866aa52f164c2c5929709da1a3297fc25b016202bc128901b13e14bf641185930b0619c222fc0af015a096c08d88231402006c43a41c387a6070c22f52fb87a6117a97cc11b14014bde05880af25eb107420c824ea5e724cc978c9df13b927c612d80ad015e27c280dc0b1015e4bc4869821b20354bc605880af043a088c7f349f1823627c2977c651044a071a976c125038d4bae96e80b6a5d322ac4a0c9d112814b9e30b85408ef71dec2f252e5838e4b8e917889ca5bf4b7c05a52e18c3619b296fc53725bb229c498894882f7253c4df88ac8037096c0588027004a004c00d858b015e4b74128868b09f2093c0bd8a0b04da27a296ec9f104ce282a488c9c712214b6e0a383e89247277c4914a2184ce288253ac26304da29d251acb3304da28d296cc7ef10014b5e27a8378a5ab008c00981b102c54b3627492cca5a71f8422883d9096e0b2c1fc52d1a0a63d940ee9042a59f1afc3e452a1a5420fa2966c2eb074e0de2965c58b0b064b262b585e4a58f06dc04e52a387a21f4c95152c5836e0a32961c60b0f914a8e3f7843d25454b0627b875305d60e0a91ec15d0cd925e63f787d1244e1ffc95d8978922b0c2420a923d11e1222e445891487d30f441f452bf93ae25ba95ec3d9096e112c3f283faa577277c4e052ad888e1fbc95652b9a5560c3a47bc9b311ed4ade1ed881b08dd4ad649b89c5938e2712535c26514d54ace3f292a8a56322244e543ff87b20ffa957c75306f94a761ed929ca55b0c3c3ff92ab91ee26cc4e452a987b2112c1fd52a783ba4102952c4470fde0f443e982af25471ffc1f392a1921e270a94fc17d09f2093a12ac4eb049d0946128842904a924ee445893a918b271c462529d89ce119a4bfc97f134b26cc4d249b793ae230a446c88d136e1eaa487c9d7121d245e446891708294a6e49b88f5938e23d24cfc9df133d4a660cf8415247a23024d8c9b313614a0600d801325014a5e2c9858b016202bc01380250036004c347817b04fa093a94ac7e907f94a4e2b89291836e0282480c5551a11231e18488f1111a24041b548899112231a947cf110aaa3c32945c55b25154a361ed87f710361f22945c55723390dfe3f986a306fd4a261ec83f887fb0f641fe5287836a0282942c4db100e11761e9845ca50715c404f52818ae2028293fc2b1061149f64cf89df11e13b064ef89789d7b3b0475e85551d7d0dfe2a486e886fb0df4213837ea4f706c41038292a4f30a7417c48bf935622fa653c65d03a10fde1ec83f6994730cc651847d194d49de1ed881508d949d61ed8466a4e713542848415247a24ca938c2070c4a19b2937c20b00a60312936c20324d702b402780c4a4d314842888432a4cf02b41a785ab00a2031a4a1c9bf128549962d4804f0422031290dc0532435498e05680530b4a031a930c341018d0db63f884e310ae0db4482c9e51366241292fc3df0306488a0bdc17d02f61a3c2c9802ea4bb02bc073525b807a0cdc05b9259873a495e44f89d11211495605780e501ce027c04e818909ea494e22a9222a45702b49154883816e228444189430a71494638a8596a49f1e342f548ef930e23ba926c3652489492e3318596816f029c05b5249808a0c0c2ab924780c201fa922c0a901a9490e00f801724830cb404f523f93ae26e24a5c9cf129548f64ef8916a4770d7c3b283c6a4730c7c04f523780ce035291ac327013d48ce44e9231939e22a2917c9cf119548b646689d1115548ae2cf80c691d722844df88ea8bdf171c07345ed8bda15ec2f752298fae20a24c6c98f1319489e2f8862ca44b17243b152238ff20bbc219522189e6206c235521f8fb6484a90ec5cd01d5486e2d28542a433135c13385088eb31fdc3ac921785ea1bba90ac6370302192a909c6a30d7548461d980bf06b9483e21b83d1056a121c1f3520d86560c64219520b886e11cc28152098d461b9a3fec7ef0ff9) (ReplayFast.packedGroup 6 0x274443f48e993a223a2034c98f00d126064c7898092eb263c4ba495d936626624aac9b312a9256e4eb89b892b3275c4ea495793ae2652492c9d7124923f64eb88fc8537277c14d412d93be04b246ac9df11a924be4c3892e910326fc440494f937e253a473c9cf11cd21f64e7887c923f273c4c147ab937a1eaa48ec9bb0f5515e64ae85789237256c2bc491992b215e2473c9570af1105648f8414916f247420a48b592361052447c91908290a6e473829a825b22d40964885916e04b2034c88f00d1003e442800e90ff21fc0074887910e003a440c881001d21f643e800ea7cb07cc062857f03a148de2dd80a9246d4f8e0268542950314b45404691815a1a422a2c52d0a89329e0588ca683a702c40e941cf8162073a0eac0b103a9075e05881d681c702bc071521d815e4872075c0af01d511be1ed846e88db0f6c23648678fee219a0e8c0b103a117f629785fc819302b406440cb815a032a061c0ad01851506296854082730f7c09c43fb87b20fea90bc7f9242d1bbe3fc86eea41f1f7490746b18a621ac229fc52d0a7d151e29685468a8714b42a142a187ba0a82074c0af01d1039605780e48bdf02bc2f740c7815a031a062c0ad018918de3fd86368c4714b431153af8b9a4eba599c52d166549960569264a43714b490d53e18bfe19b2972c0a703c2049497280baa7bf250444953cf8a524f3c29b46dd8cba4ce2311c0590b42188c36e8546a407196c90153398b424ce2990c0af2641039e07d80af24f606c430d851f05162bcc039836f01ce4f762bd85870cd94f6e1b78432935b261c4d653d98d821b443e453d78b424f5629686170a8d4f4e2e5865725750a9e153814aa7a317341b9875ea79f051403e53c1835a4f029e6c51f27894f2e08693b58ae24ed29e4c05505a9035603380a90a56224c455894d00fa01fc06980d50a9a05c427082e112294f1e0548893115601f4069818f04320a2a9e2c06d27894ef605393bca77f04049df53c580de10ca9e0d3c102c54c6605681070b524c6248ad30d00fa111448a526f8b4202b4083926ea787172432b868ea783007404d527da4fa0c229dfc0ad0b52082c02380c4a773155401f93b90bb14ef601993bc913724c444d53bda7724eda9ddc629031e190a9dcc963113e02d29dbc5590bb14ed60db80a5865a028e051801101494ece29685a10c2e01642a053b180c24c3291fc63526050c9620a87ab247e246216dc32508650b4e16d801705a54ebe057807306ea039a9d6c2450865480e32c87c8a3eb47d42db85b924054eae2b8809ca6f70cbc21950ada15a07ac9bd50ad9f0e07948564921882a24f449048cd93a223329d4c02902cd4e9e2288526a74b278c4e287fca74718843e452538c961c349298702a7431c3438586a70ddd4e7e025832705b54b9e29685a10ad20134973539d8a5a16642a0539b8b3619c29ccc893113f274444f53978a5e165a9cac52d00b2150a98ec0b1263948861ed9220a727195c3365321846e4c829c8c56f0bd94e3e27b837aa4af495c1cf536781fa09042cd865726ce17ac4348692a71313ac9c48256a71b114c9b881bc88d70f6c278846aa7170f6c2355389883a149a9c3c7c926aa14c42cb537991c609ba9b7d36f26f1232e465814d139e22e29c2c501073d4e0e434866aa7031b5416b49a3938e268a999c85f266526e64dc87aaa6ff013c0fb813102d14df600f82d491b3263c46c537b83be3dda9bcd1a10b5e469a9bbc1df03d241129bac24926554d9e2cd865726ce19aa45dc5ff0ce50216449808393a222ea000c0850002020a9b9c56b0bd94dc6214852692170e8444ac895137e242a9b7c59b0b5a4b263c792c892a7271c4a9536d82a222f64df88bca6d727144c5497d938e25f29b4c2eb06f54d9e32b824101fa1a3c31c934c88d30f6c2345365832e15d49b1c26f11bb232c4e788dca6c3217c9afc77910e14d7603580ed24b94d6e32b8670a6b301ac02380ed013d4d5e4b588e5926223929aac71d0e361f229a9c50104e54d46296804d0ace150a8fac9b723f216f48fa49b78b6616c48fe496f936e25ba9a7c12502954d362cd85e6a697063c0b1486590ca1a4a9a4c85f0ec14d1e42f8878a4e316849385345902a11a29a1c597268314c43e4533f8b361974970492b93a224aa976c4530a4d15d62ba857325d94cf60d6809c9003166c400533b8b3617aa3bfc77f1357166c964492d935624b2453c931114d4ce630b866ca66f195c2d4821125c14cd63bc88590ec1238e4d588e2a6671de443c53319346271c4f1532f815e03bc98d801101c94cb6035811ea657217c994c6570d254c9e056806b01da0392992c52d0b4a014c36a8542a64702c4990c131194d4c7e057806b01ea039298ec1310cc6074265dccbb017e2f3a98dc5a9015e03bc98cc20b01894c5e01980b6a62b15fc2bd93138ff61fdc3465311841a0a4a987c3e105ad4c36019807e91a326ac468530b8f021d8241ec85f0d2520ce419883d0f914c2630f8162a60f0cfc1e153058ef221ea981c5130a4610ca97fc57d0b064bf61ef83dd005d4bde18182b6a5bf186c322475390f61d4c43a490d930e243295dc2410d1d4a7e01f92dea0370cbc0d980a09667015c2d086250a812bf6053803b03ce02d2579c23b047e10ca34ac2e324111a462d280ca8a8b01642a244678d2a)) (q (ReplayFast.packedGroup 6 0x4c82a63c03500be529c4498891119a48c4a6354ff84364caaa02c0ab0a56019c10d887f280953f602985a50c2e15942a0537b86364deaa7dc1bb035610ca9a1c83529124d0aa7cc6510b7a239a9edc0e527b64972a7bc44f07f553d629a8af6a9e700a409082d707c2052aa78c37506ee10caa77c613291153b6125824d08654f6e27a93daa473012c03580f7247153ae0fd94e982620752a73c59703aa539640e8468a9c7195c33554e19126537e44f93b68c3b15042a186c10c395376162802ea9b70874a6cc651038d0a9e153887ca8bf079ca2f94a6a9af173407253ad80e201cc2194247848e4eb232ac1d5048e263a329c6530caa535630387ab92ea1eaaa69c5f10d46181c35d895d12e525ee2f8862d0c0e4afc4bd54d18c3e150246ec8dd04e1533e0d993c4a99b23c4187524ba6aa492aa65c8e3115d49860da9260a50f012494354c983f64982a61c5bf2985531e10d85758aea034aa62c1250299530e11180d2a98304c402494bd8c3652f2a5fc049297b06d40b154bb8c6217f2a5cc0670b76086c0ee94b781a648cc05a54b58b4e21143138672a49702c492554b38cba4f3409894b18ce60754a57c4f1131d52b636d9364a957017c03e54a9a91a02d2a53c19700f9486e366921aa94b16ac1a780510195528e2d5810706920322a50c0b5293f22fc451549d866e02da4e7c225139d4f8e2d193e2a937522c91b40a5821a0292a06c04b2819526605b8bad055e2e02a4bc5bf044a035aa4ac2c1005d524e0b087eb02c54c7e12085cb263d524607a85cd275e2bcc98f53358b9a4cd2a47c0b7291b4b7429c548b9156227c05b54898e32521e38b87c8a90b1fac94454838fd20ffaa40c12503c226e2a3fc78b28fb20fc399547b8a9e0d7c370875ea8f3480c3e487190b2d51de05785cd28e31dc438a86cf28e14c2602b9308a8e7168ca3954558b7e5152a3ac02905a951ce36d9394a8b70cdc181945b27614f269e483fa82d7161c99c416582d600540b25471a5de4e5aa37d31727324c32a32c5a70db21b1ca32423b81f64b941b993af047e08ec579920d0a3e0f2aa36c06100662274450894b04aa250c2a793b10a7214dc4d0c6a305c61b9c3ed89a112ae1aea9cbc5a70e5a211441a9203272e1f22a35c343064251a602a82d50052058aa33c5a70d961afca32d2030ce219b441a92c2a8c70c0c22f546189de263aa2bd4570169517e9cc80b4a85b1c541a1942ca8bb0cdc924945ba7324c5aa2cc8ab115a227c4a08255283b507498b54579142095403e5455844a034a9fbc337262e48cc9fb53d780b21b6c9eb54538b9a4c9aa28d233246d513e2b3809c862f0c5c04d544d8b4e512e41f872ca7c71b349f154499156227c05c54478d9a4f52a22c89d0175510e02c86db0a8d510691980baa87f21ec43c943d901e219aa1dd25d04ee03aaa1cc4f31036219a967c6cb259d247635d895d123950de2bd89a58b121cc245bc9a5116d4d1602b86cd268950d60728071086550ce38a942d8eee1cc2155c0350aae50b429b82ab2863251445f8150a85f17049fb457991a215e2a16c52900c2155c44389490a6d50ae38a87710e6150a69ef8536a84f172c3495425a826508e38c87170c3b183430e87c8a843252445380b4a83f14dc4a5893ea83b00fc2ab93b1056214e2a0dc7870d9e1cc2a01c04d0c3e500aa0cc89f0169505e2ff814ca82b252c44854138b461e1c3668730a8231cd43338546a81f013c0b440c380a20d04061540d864e026a9fac779107a217c9fa540b90be1a320c1c183030e00baa04d23101a5501e09281c6a80b22ac06953d580a616a49ea524b8b92492aa01c5670a8150062ff8546a7ff4f7c29c53fd8af603129fdc5570a6d4fe62d2805301894fde02f924ca7eb16443ad52ef853e4bba9f9c5710c954fc6086829092b7256c4d053ef83e24f329f6c0570a8d4fae0cd807aa7d31b842a853e780960c7c04d53cd826207429dec50f27994ede01980b4a6cb168402b93458c4a151a99ac0fb06e64972995c05f01a54c861b980e8835f068c0d78432a5df1b0c37586b0a5cb03ec1b985cd01d14a7e02f9244a4c304c40b152558cb2196c36487c8a44f0c9c05052158d26482e40d84f308d148261b29236a3eb08944dc800701a50c5e18b83290865406e02f889d2462491248ac0331229277e035925493af029c94f49d583b64d92441c03f110527463fd9214939f00ec97249c78b5e4ef24dfc5af276d26f638e93349377012480d483d8b9220f2432c5c910c926e605592ee8d2b1fcc34a49b7815a49824d9c7f324111ba63f986e88dcf1fcc37345378a5214da29dc5290a7514f6294853c8a7314a429c446187a61182316c7f50c5926663fa92268fff1fbc3ff462f8fea18ba42ac7f110a9215e3f8885690a31fc442848538fe2214a2a8c52b0aa1071605581c4839702ac0e541c9815607222a5c52b0a95153e295854e838f02ac0e340d78152035a1f3c3d107cd0fae1e883ea81a302a406840d981520362069c0a901a51536295854c932f134c90540b5814e02d205cc0a7017102ee05380ba932b07c4990498f87b64d124c3d1f5130716bc4db493d8b924caa442c93d110923ee49e88fa91b724f446d48c9927a232245ac9c7116925c64e389969263271c4b848879262221a459c931116524664e8891890ff) (q (ReplayFast.packedGroup 6 0x586601f80b6ac2f16d492256158b6a29ae02f8a6b2489584e02f80611af158463bc870ca81f0f641ef940eac1f0834b06c8430cdd1326106851d10861322b05c9610bb147d691792310b7e47d2468c8d112cd582644f89630bb1581e3b99588ac0b1afc9014ebf80be019c75f54a9807e52a2b01c185005d5806375875e80b7016c01755ff91a2228c05d55fd8fd60ff28dad5fd236a0cec8ab55fd86720cdc8ad55fb866a3e72068c05f01a1204e26a838d05c2204aafcc38d05c249ca06cc0670b760362afbc5b50bb157d60218536abe7176402195baabe316442bf87730e5954263e99508abdf248c4e955ed8ae21922af5c03f25d614daaf4c5af0bb1579e2c885872bcb1fe43fb875aabc7017c03f55e180aa0582441c5291105577e03a92fcabb30494aec55dd873e54d491b55dba46248daaecd4972baf48b44dc55d5a78a02823bdc5c50ef5502602f940911394c2e42f930aaba7086434755d1808e040404e55cf9142250c29b85ff0cdd19d6033854e8cdf19bc2bf8674ab9b167c07980c4a98f076ca6355cb813a027c17594fa8daf092436b802101c9539602394e4ab93171c2f355c7842a0d1406455c58a320f22ae1c0670a99570628e8292ab7f28042ed43ef8066017c94f80d3261a01f4270816f070e0b8448a41b383660fbc0b04317821a0c5aadec0610a9956ee5108536ab7300fc05a53fd808e4ff49ae4813887e204aadbc5cd24b953962d594e48e6f1f3c3fe472f8e5e160439b55b580f24ab294dc66303a5204e187929b0a1106860b782650341204640888130b2d56ce13d80dd04ad56c62718852ab5f004400f82d8ab5b0ddc11f80e8ab5715542eb55a98a5a16842cb55a78b52082c33655a58fa61ffaad1c4e7271556864028852ab3f1f5c220848b25b5567626c8504ab37135c2825599898629d2acbc7e514e911ae0e6846aab2b135cac9c4430ffe564695a8504ab1f16d42ec88b32489562638a8732ab0f1e14a95c59d0bc923f605482250ca254ac06948f386120cf447e88f2aaff195c2e48596a44b217c912554faa7e26fa073d18b2a9e039c78d51d98682032a8d9c4f910cd408e2fe94869cd70ccc05d40e781ce55fc2d685af0b6216cc2da8e6b1cd246cc8ec91dd20461df41b980f101d24ebc126824b241a10cc29083caaaff55fc8c449b780a226daabfc5532b0e55fcac49178aaff018401c89491282226ca53957eab1b1dac4d7958b934625f437387a70c5955feabf861b20e5562601c85390d66463c1a48787107e1cdaac3d58722f15566aac82d4ab0f442ca59c20b2946463a073c0e7296616bc8c454b3a9663e8a4adc95b0d2952cea599188922723dc4894bd797ae4f32a59c0390aa652caac2c6a3033a560e1849537aa6e1aeaac0c06128be00e42948893129a258c03e854d0bae065434c8269016a275c450897b12861f6c29c54b380c2517c839861b2afe227c05a81d903ba52cc860557f80c2224c4a6807d0a9a54e60c794598c521912073d1792a72039c8c453cf81f60904148423b8efa08ea073d3cf0c36018401c8fa31c56389c88582070362039c336867502ca402c32e865b0cae19643f290c1231a1f2411280d31156516444f9141016e015419086c3053e0ccc16a55778f0e55daa9ec6572a7955f62c88730aaf707d4abcc65d0cd955de2929571907e21eaa9bc95711e54f3e03080390aa63e8c83993cf137e1d948c79571113e2504a9b80b50a7214dc19981d92aeb1acc2ff87312ae7164433655719c4e38ac03080390aa6224c4a693b100fa153c2a682fb0dc218a4ab881d928ce1c12ab8c18f0a52275cab7c5ff0c894f3e01c896312ca227c4a08255279e02d2ab6c7ff256a140aab5c04f0422032aa53c035294d55a63058619291155763c3805306921b34aae556783ee4f32ab2c0530daa0c842a3834105a6057c0655563904619aaab0d5470bad557e10594a2aabb032c2a386670e6d06a60dc81a90865502e2e4940aaab75024448546b8d9e51aaaacc29510fd521e39b87311022521aaabc32106860f32aaac8811141554e366942aaaa3172c12080e4aa9f15948c3554d8c16522236bc5cb0dad552e41f86710b221cb2aa4d40912c122ce459896aa80b0494a025547913625aaaa2c12110fd550e030945f8066517aaa0c83f0cd554e62da9538aa7f253c4b2553d8b961a3aa9dca01016d54e62d785b10b66448c8ee91b32046476412092e4a84f0904a135537807602daa9ad231120d54ce49f92312a2d54c600e80a0aa5f198c12b530f8d664c3aa96c2cd02c954ae459895ea5d300e42dd855726564ba429c531d84924c72a89c7e92a250aee29c8947129223bc44d82bb2a53002403f5527843209baa92c0f101854eae0da93aaaa4720549c555218c3e059aa8fc2fb078d54769ed951b84960392a8cc04f0b4a5342a8bc0670b76034a9a5c0390a6e01f42ff934aaa2b15c40515513859a4a229f1c56927c553462b294d0aa2315945995327a64e13d49ae550f86ca035aa86c1d5295e0742192c32705ad06460c88324a49b1704926550b8b5207fc0625509887a1ffaa83c42d06f55416338866d0fc620443e455038bfe14daa80c12529b52f5e27881d497a72f4c5eb854917b153960818349018d1b5e124866301ca03a42cb801d06e253940eb46c58d8a1b5c3e4532181e2) (ReplayFast.packedGroup 6 0x31abc7c59d0f1a17a299ec04926794f9e0d693e6af1b170cb4b54bd836a52f2963c06b01ea4b1aae5c04d0ad249029fec06b008e03149fe857b2b955a0e0829682af1707442c380e4a49f16749275789927e2524918889b07dd540ea8193dcade315acb785787a73200029e3c05f278d5e160aa802eaed316c4bb4578380be530aab3c98f08d21c6439953418a5e4d02a58c5a9042204c432e94b12acd54060ed9500af030d3c39a577f81e256dabbec56526495dee0cb94c583b65312bbcc0372eef0c0cb6453958ac64e52a8fc35f2a3d4e5636a9394aeeb1acc29f57738cba07d499c576f80a65dbabb8c6cd2d355dbe2d185630d9a150abb6c6cd0a7d510e2d19442aed724fc4a489432462226c4b2924500fe0e3c2ec55798b5255e2bb4c6990bad5d9e3c99696ab87155cae1568180a6185cb4057658b7e034abb1c5ff2d395d8602780caaebf170c2f5546180d603dcadb4763824a0362257c4af28c11d763b185890eb95d762d580caaeb704c40e757598c6a1a3ababc7dd07d15d2e3ea974aaeab19fcb4257538fd60574a7b559782ae565aba8c2e70e8226caba7c4470ffd5d3624882b507cd5d2e4038483104d5d2622392d8ae8f24dc4e292d8ae8b202c22e574388864b62b87c4df2e1d5d064038828ae7f062412c573d82e2067aaf7c7d9100e209caf7845cae7726c43b5556d8fa655b2b9cc079061d5cde23784ef07895cd63e687feae671f641f457318fa60f9ab97c44b2e5b1f9494449b5927626d2b95c157042d5ca60be824eae4f0c7c16a5725900a2152b91c4ef08dd5c862da9409a8124edab8fc93325e2214ab8ec7ff2e3720a44ac89c291d723ac15e55938f9a564ab8cc6730d6617fc29e5717908619c2b8ac80b10a95386019805f29c201fab89c44d0fd20b2c1fe57118d6652a2b87c80b0d022152a3dc5bb28f55c362608672925b24b44514903916a240c1b5570b8fd6057c95457098f165c12b83c25500f5565e05880ad2b2e085ab82c84b0e655286a50814aab2f055c2c98583089e08341fd95970fd619aa505ca0d141600ba9f2c23703e64f94062801d0af60392915c10524555c0e30d86429373218c121869281b308944dc922d01b15c0622a8432a97b0124a9894bcaa6b035ca9a839ea70b0cd49c256ff842a5b92b7ec1ff01955bee1f18baeadf300f4a4e56f790765b82b7ac303066e0e82b79c0e1005d5bc607e95c8addf0cd4b5356eda85e0d94b75560ba462582a4eac1e3043614040cb89d4ac7716fcb1d56ebaa6a0e72b72c0512dc9532e3e493550a6255fa4eac9d504de532c99556e98b3e042406256e780a20d2c06356e58696032ab71d5470bb95b8641887c8ad9301842ac96c8adbf10b419856c9ad9226fa997c5cb265d5b764378292a65f090499756db889e0fdab6cc01501955b5e2c7802e80c7018c10f80d2adab06d405156d3851e017c0c782192ab7556c03e56d18432063c14655b786e656dab67c21909f609ca9bec01126f95b362dc969481030204042814aad9716d402f85d92d93551c03f56c78ab226fcaa393b08bdf01ac2f7522b808e48aa92cc36524b202e2988c51926215b162d481ff2c9d08d609a823503a15b0e22683f6ad8316c42ed55818b5e5602abec57f2af95afe1e984dd12415af617196b8ad77139442b56b98d461ba2b5bc2232bfd5ad6110932aaba716ecae956b38f0a16742f446d98c52190a363c59d1096083439a86710db21b1c90153958b324e52b58c5b30bb15abe389891cad5b1b3c2d5834f285551ee0339231129651ec92256ab85aa0b4c14f83f30f915aa62d5835101915a9e28083a0ad4b167c08589b6ad4707ac05d56a18072156c29b569f80d603b49aed35d2b974c9cae5569d807e14dab4dc5650c2e58d2ae9c94b2462019cae180d30c52574ab4cc05f07de0ac498656978b361792390c5a70b221c84339569580c2153ab49c1d927c15a462ff9674ad1f0394148807100e64c0ab46c6cf0e5d5a2e08985ecad134b8c05a568790821cbaaa0c6570c13169caa046058c121e6c302568582f22662428c80510a15a0e2cf964ead0316942a0567f807602d450095e8aaf307fcabc567d812659ee22a81bcacf3170c31b56778492075ab04c7652c1159d632586410302494c3868419012606f2b39c3e3066a30f2b38c1ed03ce4492b37c55b00be16d444e88a12462095492280d300fe586c0b784e105c2111494c566d83ca47d2b35c0530a8d59a602f85b52ac3558403e5667836a192ab32c9d10c81598e030855700f959862dc854ca75301549d482d8acbf0c2495587feacbb02fc1ac55a58f2617921f5c3eb121e5692b2dc5f10c0d56964e195a4acb3285405a565783d2424ab2ac1dd2b71594e1dd870caca3255c4e1564f808e0312b26c55b0bad592e2e185e6ac9316cc3b385d8ac8f01540b3964580520b5ab21c19704dd590634c95aaac7f16ecae1563d8b6a175ab1dc225265558e60f680b4ac6f0cec05d56358b4214fab19c5c701c958c62d4820b019158be1098164ac5b1f443ff562b8b5208540654b939726174c5c755ff80be556c03f4e03824a00ecaff81ca9b2b36541f18e02ac530ce48c144c987b60f642645627a36a3ee2b12c83b10f5588e10684caac430cec8a5561f82fa0962b0ec03927fe586aafec15d2bf9586e2ad803900f9)))) (q (q (ReplayFast.packedGroup 6 0x2294477820d26b60f4c71b8cfb1c7e4bdc07a8db32b9e19447018553267a3642663c84b00b6169c199803f016e227491783d707a60f4471b8dd725ee36cc0ee8d6f039615cc718889f12c6573c2eb84bf095a12e41338cc6a5ef5e4c2ff95eb1c6315547184ce5869a339467dcdfb25ee33eabcccdd72f323892beec05b068e387abccc03f2f3124b605d892d092d5f6e0fa8237194e5f6600e80e4afaf1e2499d57d590961674be9c2012fa3197433857cf826207e402a83f102d1339607c8ce4a93b03d499e405baf8e1acca4e805aaf9b1644338405b80b6387aa4ed49d0d9e37eabe4c5ff0c115b0634c96c0af8f1e0ca5057c583625782be1c57f0b221cd2bccc3392f3224b405b55378b4e212c3395435a9de19ca02dc05b2f894db6adf80b4a647172c12080e8a4ff006401682d09adf0f5c1e9803f03ba5a240e2405b8f0e016a6b1c3ed05a5357e09881d699cf15ec2c4873499631fa49444bbd95e650d245dc7fb031210ca1e7c7f90e09016e02d8d5f070a1004205879d0f520f4c1e788bb00b6357c1eb83d307aa00fc29480a71c4a4c8c05b8b8b113a21f402e8bbd079249742738cb0977b0dc44c78dfb0e5e1acc9b648bb80b6357c1c2840108161e743d483d31ade0f3e15186cf06421cbc1e38371131e2e2c5be8bbd2a6e49fa02dcd5f00b61b3caab83210e5e0c5e25b82d280b7357c0578317079e14cc05980a70b4e212cb82872f0b12163c2c887190e2e1acc36588bb00ba4974072836f04320a846b18ce70ce61f2430985f900b5357e07d8dd71abe1b3ca5056b390d60f126afcd5f1adf38940f597c31bf5357e6af80a71ade169c42597050e5e16242c886b301d6017445d4d6f8432169c42597050b2219c46b1c3d707a600fc0ec8201016a227491781c51b65357e07d80ff062e0dc406e83ab1bae5c1438c88410e5e1acc6af81d903ce132c237979b1b21357ea548e370ab633ea6acc87d112135562d3884b041a4d6a468c1e10389175646885d499630f4c1e8857b0b121ccca0d898f2cd632c499185251bc533962e3856f2d650c5e3c384992f8e358c24c97c719ca5f246b783d7079e0f5401f8529014e0cec9b697c3016e1acc0ec81e503da07ac44e957d1ab235546af887d00ba0c5abe3c7872f9203dc2d38077070a100420583d307a24fc419697c7078e0f3438c837108d22df45d4830f2cd623ec5e08bc3139a5cd2be4c7872f915f2e01f8555144257a2be4c4992f92359a6b1d3f11ac55f2607b832d0a360f32be3c73301ee0f4c1e8832d28360f1c1e683712cd6263c5d44bb5973a1d245da57c58932359abe1c03f016a229449783d307a20cec9b6849b0d66208c39757af87e20b4abd6c0f724b957e621f95f891fb16fc47e54058b76501230ec5650c395ade2df96b6ac3b156cb0e49cf8ca2273a701c1e11c05552e2d3954aab2b1f34aca53f58b924fd2bd3c56f2f4d4bde01b92f6ab8716ecae1574d8faa5d32b1cc0432c715ea63e787fead4700ccb5141b3809206caaaec5ab2ab9555e3c39556aacb1694ab255b389ea56caa0dc343283504b61eb812c910b0f5c442429b87aa0a6abc8c5ab2f215cc621e9730a7cb03bc9f246758b7619d2b8ac4df2e295cbe2e19586ab8f16a4ae354d180ae5342ad6c5cd2b5952ee32f94baa6431734990556b8b5255aab7fc5a92dfd17be07c85eeae1712d4b85566b896e5cbaafec5a52cd5566622795fcaaab1f94acc52ef8e364bba726c5890e65126601f852901520f5c1ea8499066602dcbd7889c89331264aaa85a7007e14a4a158e4d2f5a5ea470f55558d661b3c6fd949d1c3d126605497c30b02164424c884b0f0e0d1c39786b32f5a22ee01f852907ae0f5443e9555127e076445d853caf871e1c24c97c1868e5c12a4ec03f29395efe46885daaf7b28842ec57058b4e5c12bddc10d2f7314641e64499893238c2bd8c87d112201fa9e4d3c905a54c8e19d8dfa9443288429c44999c4a126401f852901520f5c1ea80670b762204aaa88ad03b207b40698d9104324c8c6d954a1907e1cba9f8c32d0f0e1b3c9c8c5710e194db601f833b2f6202da971c7871ccf04449c84e5383f6530224cc49903ca3892683c113249d12661eb83d32b72227491781cb0c9a071410c88a5125e02a4294955500be019c97183d11cce341c2d38e531b2206b4103828d0ce213ec41184989ca70f5c1e995b9113a48bc0e5864d038a0864452892f07a24db4a5085ff031e19ac411849b09320ce427d93f11ca54b8e1eb83d32f72375c10d95b925c60712bdcc1dd03ca378abdbc65d03ea19c29b6c03f07ae0f449b695b8af6b13a41c057b390965e4aa4ed49d066e5ec645288ef2f455ebebd6887caf5302a41eb83d52f515eb60338e30af571e242f657a9910222b492653ab80924eaabd3c11124815e6619c9798a69701549a5526180924982aaac3d707aa00fcaaa95b8ae4f012cb9357a58472143c1474317826207549e684f1009206b411a8316af470f541e8803d05794db69b688a0ad275a74b4995b8af4314a44eb579f8f121cca007c8bf001d5e762d289b68d23014c348579b83f64c8a9a8c5a526a14bde1ea83d125ed5e661e983d103d65e62362c65b0d895e662808496a9430f5c1e8803b29415e5e030961aaf2b16bc2ac9694ab93166cae457938cba0804339579186a2) (q (ReplayFast.packedGroup 6 0x607c3355823807214e435996a10bfe5bfc2d485cd00a2065ca5397970002017417d839923b607a43d2826f07c2086416982d701ca02fc1ee829f29d719bca75866cad4f00e44b189410a725a843ed8961129625a448696ff0e720a8cc11918f20fa55ac19996a705fe6044bca91a0b04700e44b189410a721acc4b588e512ca09544b4890d0106065ca5397970002017417d91db0a0207a413787a504320f8490e82d306be0ccc1cf5821a66e3d22c0fc5a90cae502c31894cb906220eca65581da6aa55fa3d5c5f10f56596ac0dd5011e9160660b4802905b1605e09f887ca9d33454bb48f490cae4bbcc0b41f783ee53a2c0bc85f28164d7cb7bc6312ded26760558ce486c700e4b248963128214e429b87db12ca09544b0894b12d226b43b385b32f2e5a54ade86e30dca1aec0ce81950be2264c4ce89212d5e3b0444683630e9a213c316581593261aea4d3c039137e5b244b1896112ca0bfc4a0894b04aa14dc29c96952b7a529c3ed89b32cb625d64ba89a6b0271f6cc08d2131366267c4c9564584260fc429b85390bfe1accb17816908aa5912c07c0ed275701ac9d5580b897e0b5a913c04b0ae2489a9aec5cd26b95fe6bfc8facaa0f10a4a8357f9b01603b4bfc580d89d612e4293580b8ae260261939358b00f122c9514135826a00bac02d2ab0619600e1ec83dd05ad6006163844d097e0fdabffc57126b14d762b8935caffb1d9c50957fb8b6616bc8ff57f9808e16a4b2780c7042a0d523a2c7450d115fde19a83e31969069602481a5025e058abfac571171d0c8e191831308655fce2b8928683f307e40ea57f18c521902bf7c17d08655fae10e970cafcb07a49a94247848e5e6abf0c4ef06f55f663458874ac5f0fc4b17570d83be4d4ab7ec4f709d221d2a58d4b11a1e155c74554b18ab6155468548cf919e38f42aa8e34919f5bf4467970d29615efe2e582492fb2075a467d6fd1c72233aa03c1db280d5bf6bf096fd2f7d5c3668685571d0d5bf62aa8e90a9635f9446796fca6ff4dfc0fb85a90cba55acb8694b0afbb002c0a85799803a16a40ff8ca701b60312b7ed19d0aae3c829fed799106220ec9619578a403186ca5850ed8b525bf2467d7e50aa601acbf580ed008e4d649fe935d013a0c9c2bd85cb018e063c0ec80ed00d64eacbee9137240245c484f90ed008a0494a8088cf117a052c1f1821523155fb64c6869aafd75f947d457e986361bb438557e784025832bf2c55b0aaa5efc78f57e38b52195c10a866c85b70c5416d57e18aaa156c78f57bf8aaa154cbdf85cb2fc12136426874cafc34d747d357bf8aaa156cbdf8f1eafbf197433957bfafae03b4023855326ba15ec06385cd0b5a4ff49ac832700d615549d597dd238a155489991fb23fe426c87486990ece5efca8057dd83fa0d52bebc5551f4d5f4637692789197065ca8081db024a232a343c21d0ca21a1a2bcc0ab0ca215e4a8055e1826207e4af057ad83fe5e8e32e81d2af3316a40ff94dc998f02ac6634d5f8cc6357aa82d5050b2d546e2758526a6bb01ac076804726b92126a6e866d1092480aa7cd4dd29d720ec90154dd8ce219bc30c9202a93b1974a75547983d607b482b5475815e01ac02592fca7bf0dc407484eb07914ea616794dca67b0b4c95e83cca5ef0054a3a52dda226445ca7c90a8a54f07ac0f392a6a49f01acbd652418676451a76cc0712a353936124921d003a075a71fc519099d38de2bf85910e651c862d3872f0e421cd2718c1e503da3b62712c0bb25ba14da70fce1f229908fe07d8371047e038a70fc33b2321380e1a396869bf700fc6ebd53b0bb136ce2d985af22690636038824b0c6a04bc0d3818c9b23169c42597cd2f81361e2d394789adf169c39685910cd5359e6ed8dd929f5358e2bd8e4c99f716e4ade4cf58f16172c1b9871526911956098865527992886510976899cb16c4663c65111cd266e1f893a905a61ea60c782fb00011e960cb94a7000e052a3cec7872d19126e18e8d628933194410e81c8881b01ac07b80492481102e1ec83db099910261ef83db03a910062ad805505a60b6417d80292bc205a40c785ff00024f7cb50424581ca09149ed43d38aaa17620e2c98f03a901a624c8d6700d2171c0e280fd2fad071602d8069066600fc05b88a511de0714bcc833319c9071603485c71c3e03fc9274069998e01a471b883f00b60ccc01f80b707ae227491788a5125e169c24c840d0f4a10243ce83d307a25e6412d84011c4a126c41289d311aa5edc0e28db283971554af441c583960714328823288035e6401f8529014e0f541eb805b066602dc44e887d00ba169c0ec8e2503da0794be88d872b9e154ca4e855b19e901a601f805b066602dc452892f198e0f4c1e88e250802208c24d81e51c6e01a432e8db28803331c70f8e251c6e016c1a18333007e02dc45288ef0b4e37ec03497a30b221acc3c3872c80d3016c199803f016e22941e883d50f521e742058401081a126429480a707ae227443e80690bfe24bc2d383d31336208c24d81d90cd9266e02d8333007e02dc29480a707aa0f5c44e887d09321034200840b0f3a1ea41e880690bfe169c3354069807e02dc4508943114a23bcaf596a10a7a155403488f913360c3c15b86ba998f331cbee884b00b60d342d38333007e14a405383d507ae02dc44e887d00ba) (ReplayFast.packedGroup 6 0x3d2429c8ed926c24d1c49e824d086659ac228835717120acc5bb499b86c65be478a89a122d50d8e45288a1113e243412a89632bd2177479f913322d660bc13696f4848f277c1238362919f112c21943638f4a6134bfd803f0bb2258c4b2889f1282095405b80b52d3a14e419983390d663c94ae088cf06c6063cbcb91a0919f17fc89991252f2e266c0a2905a86c746842ec8963113e2bf401f89410a721accb4e85ff016a076405b833312c2252c15196c72d2a0bec3f994691b4a0d8a123c2a313be1e94059811f007e1ce49d782471d5e063c72d8339072a463c72591151c8e468479285af276233a4a3688930d3261444a091ab031a233a72dc5cd0e720a8c01f80b72bd6227445088a3113e252c12a894311c6258c29c8e5b0fb660ac000961b22664dd41cc805d21d203940ee95269d5f1ce41518eaf0672463c8d08f250b5e51b4b1798509d5f4bbc39c82a3007e02dcaf5889d1142227c4a582551286258c29c87db1cb660ac899976923f64d8401f80b7113e258cbb491fb1d223a4caf585ff2dee191272dcd1729d23c12123d3af0e7246842d7803f014e26849dc95e91a2a345c78281eb03ba079c4b18f351df23b9c4a080552c8a091a4efd1830f4a277c07a80b3281a613c1ab97f493bf1e94757803f014e14a488f91c51cb616bcb3a80b513ae52a49dc889f0bfe1acc3b289632ed2472c2b885cb0e1a1c0c32586410122024c4ef567583b207740f390d52982421a757d1a130a61e9401f80b30ae261541ab984f171e02dcaf588a1113e17fc4a189630a725924af486b31d5e1d9432581b52ce961562b89854b0a7614c8d053758b9a5da49ba91fab0a71e9403580b330a615c491a8357309e2e3ac29c7a500d600fc2b89853309e02dcaf588a10bfe250c29c87790d66192c0da81ab2cfa1c32c2ac06b30a700fc9138327036a6144450889f1286258c29c95e90d661d943865851a22a2bf483e5235809648d2c27c3372295611634c8a1caf1707d414653e5af164f92c21c5bd198d219632b8864ab5b06c4101c20302c11e963d291a6a58f172c12080ea8f4b1e947d695ad0ab615542a992c7008e3c7a963d2c71e3d56b63d28fad3086460cad69845309b1d9c8d7578b80220054077823703e65e2ac22c0ef2b5a4c6c02880112aa261142d885d912c62504b5085ff2c62612eb078354b08b00e48b9920706061d9cb6491faab8326848ff55ad81de4ebcad685cd26360044028955124ba0d7cae08e5d1cb66112ae0c0ef275e56b439c984b309a1d94b18835509925704c2781a900c23a4ac27c0ef275e56b403b95c1031e06e40d4961d06621fe43598704ab83082c07795c0b09b00e44d091fb0b6217644b1896912c22504486894b2d4214e41ce87db3061612e1999630b09346844d0c0392d9226fc18189a0b0871e94c218facb08f1fec3fb8466b08b2ef40d480ef263658c41058051052614541aa58439e4a011cc20c571258d60fe0fa93dd2fb560f61038162934f09544d34975acb625d434a583ba492224c44896af9282252cb5095bd28b317fca2c47118e225abac1cd75307f61f943375837908621eac1ac7bf10cd60ce337972d02c9503607a806b036e5032bfcc4e906f51e963d291a6a69f077c0cb83e3269d535610e97f888b7077ca6d849908b604aca6a5823831e05929b1c21d26c65402bfcc1df04dd5a9e4c0968491bf183c46f562f8c3658ba467c0550cae5914219824d10c91e96bfc88cf0f4a3eb293ec69505c6067493e567b832e5872ac2c6292815558e31887c8903b207423647a58f4a460aa94c6e52b094dbeaa3964c99d316bcb2689a180c216bc01c896312c225944a0894b04aa5a8429c9695134201fa4d3c94b2d4d237e09994ba8f4b1e9488a47ed842219b23d2cf250f4a1ee43d6842f083e1fe401c85331d261fb419886df1c360c0cb6487650e091fb667487ed05460d8c3fb842b083e5bfc4d385270eca21e23d2c7a51e4a54a49b797692c9246ac05788df30654dbeb249769229600e409d8197305e224c448892b1282252cb5085390bfe1acc9b787652ac65fec8ff92072b7a5a542e586570c521b8434786450e0a092cb3d5563aed246acbb485a90cae5f8cc11850103d20f8c19a9563093954a64b189412d4217fc4b2825511d200e4c17818f032e609cab58211066605941f09835060654a415b58358072258c4a085392d421f6c4b2825512c2252c70a8e1922d60d8cc155833a66e429a9b7d36f0bb160c618182ff22d660442d79694b05f5e5c000830322d560b6c15916ab04f41b4924909ab04b0becb64581f853e1ac2c0ec69923595a9eade9539aa725e5a4d3c5af00c2269a3d2cf250f4a46bc1518e491c8a0d8c8d048e1b05646823d2cf250b525a9cbb487a511c2428c753821129d74bbc30d94ea91c302bc46fd3371b4e607a3d2d76923565bfcbb4982303d214040cb85a900a202bc3d2826f043224f23d2c657032e00e446f88e10106250412a96a10a7200043d285ff0d660bec1f0866b29e60b5c41d94bb005a0f74c0e5823815e39bc8ef981fb03e4d82b53d6ff0b52258c4b2896b0106250412a88e52d4217fcb539823231e6094108940f304d60ae2d780612d2a01fcc14c2ff3021609e33692ef29f160964b588e5015e369c977982521461a64bf593fd209160966d385a90cae))) (q (ReplayFast.packedGroup 6 0x16d4afb924505f648ea068c03f0a72252444d893f24620ccc1028519307a03447a25435a02a3fcc1999434b0cb00fc29c80b3022e6194c618787040a3642c61c333234e034628c8205128625944a4889b127e48c401f95f70eca3c94a5596d101a138568b885b51c29619619990150166045ca1acd6b0f0e081428c9865317e5f0442585a70d961644a1a4e198eca1df4b58903a83df0ccc3598d591c3262fc01f98c30b6a02d444f81ef1c2938666ac86b3066662fc70c55498432552270cd14b05620ab409d803f014e469c79285b502e5385670c8e1530ce3c52c61d1711e8a630615894e082e714a402f817300fe224c4a0887f0be614dac17c787286d234e01f8dff305d07be15894e11e49034602f80d100fe0d7c17d83c4838317fcb07417380be01fc449887f2bfe07040b981ef025a234a6acc6b3066662fc80a41c180be57fc03f81c11ab162fe3c39686b17b212c39058bb8446545aa67c049013e533c05158b9b14e49a41e658b78dc215c438358b58d664e42c59c6752c7e545c91b82e7136625fcbaa58b189da1d82b6ac5712da962be29c85370d6617fca3458ad86b60f1aa3cd479231551b61ef946ca75703dc9d558ab8d660cb43c89390b1070d7cc4158a98ae248e2c53c3d907ba0b42c52c5cb049203929e7c51b279d628e3fc870ab14315b4b25589f8eca60de28d9836b13b079c0f58ee2b13314e429b86b30bfe6262c4dd2370e8219d2c4cc055067e0fc41099818b12f15ac38386e10cea3c7abfdc56b2ff5625690683c6b1230f3cc4856b58ad66052a57d79b293a52bcbef491580be1704b5a89152489624e411849cb123233c16b588f82e225eabfac03f016e228412a856b2bd617fc44186b32fe9233e1ec88ce9003171c40048c781fe1e4c2e3933a8ae753fc10d85730392034417084db118d62364218216b11702dc44f8963113a48c42da939926560994b1e5889ac5e063cb0e588784ba57dac42c94b1139620e3c8987ab1031e44382587fa5e22152be8c0732fa161f63c8870cb0f7146c1e258798c6a502a12ec5b512c625844b2889f246209549db932b04ba52aac3bc17d0379597e3c883caa79f0c843c883cc89370cfc24d451f81f64c8c1b88241308e554403985cb0a3d2ef6223965e8a3f06a45de851f279d4c1e28c9306b0eb001c0a85873928a22fc0a958718dbe1c2200bc01f002e0272c37c7e929ed61b69e58f08b05f60bc05a53e7863e4df408693e6b0d713bc1c1583d80be52ac986818f05f60a24c1e83c2aab7017caad586989560752c33c89311560fbac32c3d907b61312c31c5b52bee22cc06b58338362081c30d9832838b00540e258618cae574ac2fc79326e502960d680a4b0bb4cec10393dca7334c5c9cc94aab0a31464c28548f8d66523ac2dc7f710f161662da8dd6b05f170402f889d114248c412a80d3248a60bc03e58578f2a5a2ac2ac35f0789614e2ff95bbab761762c28c33f079946ce8d9828cb09b1a9c3f0870cb0931b4c3f282d28d4f1c3438586a70dbd60f610c835f01a160c610c828cb05f05bc270891586ce2452c16c89f12825a4ac15c791304f044c9b945eb8b0a15f42f558178cd64b0e30c92c2b02b1e3c2f657fb8f1e1c32af0c3f12bc15fd63c787a8afbf07ecbef578786065e1cb7c53f584824fd2b7bc2130cdd4c760fd931cadeb07940ee9124ac1b084cb0656898ae248d2b3ac1b5244d59160fa97a2ab83186c337553b89ce1296252898e9187067c46192bf0c0d549e0d882070cde0a34b358164825f04bc31b54e98362186cc1e53b18aae4ec2172d81700f90a6e030803f014e14a40f08125295202d44eb87db113a252c43e96cd05ca1a9414d98149d5f0774b448eaea9b714c414f802e8c8f18dc323546d87b2059aa06ce0f1c224dea327c7130c9e239a447c959111d4dd631b8640a3c319740eb4eaf83ba536a123c247234d396e1f18cb69bf71f8436f4ce9a5b2277e4ee8852934f06d4b17499b836a186c3254247848e15548d047a98c961ea4386496f84f6192a3d2d53b2bd119a601f80b72bd6227445085ff134d0d8e3709794848f091c8c14307841a19ba123c7a513be091c1b1899b2ff633a412d866912de37ec1838a01866e45aa4cdc03f0e723c944cd88a5113a2284477894b04aa250cc17969d0a72063c2ff87db305a60c419b930d00120adc1f08147304e2686103816492df19a44d0916b06065be419b925b114237ec1af82550b624c348fd805d258d19a679f8f152bd22804b7c43638546091c3d289df007e0d8cbfd86690eca1d9c8ff8f4d28da02dc19c88e123c119a6bfd825b1e4a57048d083078bb2258c4a0969d007e14e43ed889f016a259412a896112965b1c67d9797060e05c40a2819f12de596a1b1c2470f4a277c1b187651e4a19a419c918f11c31474c1b46698e720a8c01f80b72bd62274450894b04aa250c29c87db11c10d8e39c98491e49091e3d289df0166047c123866906c633a63b3917723fe51747a6436386c6266eb7c914a8cd3266cc278739007e02bc05b95eb114a2274450889f0bfe23bc4a582551286258cc178539031e1f6cc16983128ba4c3474991331d220024bb48197056e47ecc1383e126c2059446f86692995266e39c899b0eca4ebc2e6803f0166345468b8f3f1e0a3c542d796f9066e287445086991286) (q (ReplayFast.packedGroup 6 0x14a4012859d1ffa015419086cf0f3a629ca1683cf05aa4bdcc249017053a3b340528ff303d6275c05a85ff113a35644a5862919f6403a052c6cf0b3a50b419087870226555c1e3850f070500963c380b3014a096c08b8ffd00aa0c8436798a72aae0f1cc1783cf05aa13a4012829d28e20e0a052c7871ffa3fcc36782072a9501b6068833b066602943c9817300920444196856f2f4e0f1c1e698a3014601bc03684e908a662e470b93c482e7034419d803f02e607ac80a80b5113a228491882551e4a391472483ef0b7646820b9c0a50f26609c88a40a581a20cec199813b007e14a40b9832d014a07ac80a89d7295202d43ed86b3113a227c8d392311296258c2da80632ed225ecb1f8d7322d50296199833b035a0cb405291a7222a16d46b840a5a29602949f39114814b1d9401f86b30df614e40528943226e2594afb41ad865a01247fd8d831b0a401c08681ad014a4f9c37d93bc82e7034470f81eb02e5387e80a803f295202d444e88a1246209548d38f251c8a39242da969882e703440ec81e5202a387c792833b066600fcb1091a7222a39147238e4b1c920c842da978902e5387e792876500be469c86585b52f365524afb40d181a239b43c68e67066639b402d80d10b3a1e34c2e803f0a520e14737900b13ae52a405a85ff0d662274a19872f1296387c02a832125ee629cc2483cf1ab218a4b1f91889c3f387c78d98c111a539c637787049cdf07643c697b89cdb617406883331ce6409473787931cda3cd4088832d299d39b67368e71007e621ca5480b529c2227c15898670b76476ac43c1d92f7161ae2df955aae230764b885863866662fc42597c10d96102c71b86730c2633fca44585d81a21e4c10997b98ad6186cabad3dd2d2d533e2b783c7079a13a4a6753c1822600fcc2e933b0bfe16b470c8536a0471acc9ff4d59aafa408a0d9c1132f7103460688d59278206caa34c6b314414f0619993c128d21e1caba81d930c955d63c383330a52169cbdd90c103ba275caba94a8af77169cbc9c65d298320fc3385469807e53040fd9468a98300fca609469a1b252e48ed53c1865a0124199852927821e1ca3481d913ae52a42ff86b30e5e130c0da8167003a5fcab33c787066662fc42585a72f821afc365840b1c6e358c2ca858f0ce6184c71e8d86a78314a49e081d913ae50662ff85712ccd4f0601f93c1297246829e0d4c1219506ce6ac81b301a10a26c4d98b283670ccc19681b3231616d41448787221635c6024803f021a06b41e3809b06be017492288ab113e250405a853703b217fc9e04289a79644920d9c32d066635c40d987872f7644420d9c049226e3a747508205021a06b428c83c301360a2400e806f00da13d40d984329ae30ccc6b887872f2635c40ec93cf8f0e36426b8cd71065a0ccc01f80b5113e258cafb87652f7644526b8c333065a076488a810d035a1464bdd828907861d9410c835f30c535666b88d59201538563678d73a6fa59d26b8c0d100920ccc1968e151fee35cc8128d71021a06b43c393bd81364ef41e64e1586660cb480a87872f763fca307c89f30cd034605980d104b6045c1998e1523164f3c15180550642629cc3594190f0e1b3c3ce955705aa0f3cc24829d053e49a441787c90c66069c3078644a83316d401f8e711e6a39b4a35941930cd61ae8129823907e1e729e7c0d11c2a462c059825b022e0ccc80593cf0f0e608cc32d4a930ab1acca5058239e3651ae2da803f04ba378cb2653cfa316379c79a4e158166096c08b8333279e02cc12d81171ab238548d38f210f0e0ccc01f852928d652a405a89d729c21acc45085ff05f61cbc12a83cd295612f425b9822a8d31e1c19994689c2b0ccc70a878728d65e4ea5486b32d0d51ae19981d90f0e51a642585a7145b38dc5164e159e4a379e2da8333007e621c12e87652c7a386429c8de3016a538444f82b11c29378e13082692ab5356680a8de31ab252a26f1c787066607746b48d6b1fca62fc42585a72f821b2ca77979282e714e43598055315e0b5414e985481a303448c58333007e02cc0b982a3064251a47fb8117224a3bfc6f18de70b6a1e1cc3383c71c32227c1af8537016a58542ff81d9031e51aaa34c3210666463c3c3879d040e015419986cf05aa0a7cc2483cf314e06c4a34860f247561560d798550a1e0f32c2ac18f050e6154b0a523b905e1f220b9c0d102e6442a70cc93f129248c444d923a82e703448c5900b02e63c6c19987870b6a00fcc328539127e2524918889b253e578c1af82fb1c316196199805b0b6a00fcc3281d9016a538444f82b11c0e619ac32c6b32f8b1e1caa541738b6a0ccc01f915b1e6a05cc29c893f1292250c918889b12ca4a7caf195f706be0bec3b28e198a4a0f120b9c5b5027600fc05382ad056205cca7040d181a20fc41518333007e0c8416986b30d9e14e449f8949128648c444d89652f8a3864c328df51e0a44dc6f985b507dd61961f8805506420b4414e820530a24c1c28c84c50efa61aa70cc3211ff640cc70c9850af8b0fc4190805505a200a40598117040a5f12c1ed5f70eca48eabe6d4ab0b6a5b46b6880d2a86b212c2d397cd03df212c2d3873481a307bcc32943501a21e1c28d951f908221ea91dd5e32a3e4a7a068c03f0a72250c4b28949113624fc918833301a23c1489b805f2bc6) (ReplayFast.packedGroup 6 0x379c77e48f3b0564092443c3330f0e380c397943323b621148b342df866600fc29480a7070a017c73981ed1c321acc29c89491136578ca55819b027a221c15282df11e501b66f980d100d2009470f8edf007e02dc4508255113a252c91895eb273201b483b4e1f804a03440a0859d1c3e1acca5481d9279e167470f86cf1c29387e19987871c061cbca19884522ce3856839833b20bd37ce01f802501a205046f98e149c331e1cc1789aa9be73f5c6f98e1f0d6652a4c158e189c3f0ccc2ce87870e5e50cc422916720160cec7fe4141828257ac01f80b71142250c29c86b30bfe387c0684df58fb602dc4508255113a029c94c4141804a03440a08df5070a38a4892918b03da39cc7904e29828200940688df5224a38a28edcf1b06763c22812d89d03da3bfa739c03f0a5239ca714c33301a21e1c714986503da3c6a714c03f0a520e1473980d10b6a01a401f81d903da476c35985391c5240928edd7c501a1459e19082d3257a02941fd512581a23fde3c38da89cdf1e1c19086cf267a1e7270cc1e703da3fda6facdf306661e1cc3281ed201537ce6f987871c061acca5481e71fe537ce1998de78a321e1c2d3884b1c0608343ce95890d9638fcb8983fd014b0f1420d80a4828305040688025016655dc08b90790b6a0ccc3c3803f1dbe3864c2a85389b53380cb8893ce9b4b169c3978e372e2219c20a0c0251fad034606881410c1f1e4c73341418282469a0b9cafd2c7244920a0c02501a240540a0907d065a05cc30798b52951183e83e81e7222905ce3b295f712c6227c57e911482834f2c068c0250a52050473781731dce3c140f38afd2952275c44e889f2462252c4b1860f1e8a1e4c068460fac7a57dc1448f3e82e700940a08e6f007e14a4053838500be05cc3079399262e57ac44e88a12462252c12a894300fe14e422287db23b63694036909a8c1f1e4c02f803f0a520e1483e945f1be637d42b596971ce616b401f81d9204a540a0b9c05f004a02cc1c281170c1e05cca2f9167226d05ce6d2909f1b5205ca307c60f00be517c88a460fa0b6369484f8da91bce16d4a3593b70546183a737cfdf1daa3feca2f806120610506c158025028239bc01f8529014e0e1405b95eb113a228412a89430a721f6c9208f45213e4a669cc805f2bc611148ed524184b60e141f78f3f22cf00fc05b95eb1142250c29c87db04aa227429480a72732017caf1844522ce476e17281ad855206b28b3cda51b5259ba737c1411daa40cc33490308283009480a803f0a520e140a08e6f1e8a427c8c581ed1ce752a473989d69cdf00fc29483850b6a459ca5489d7016a2274450923104aa39bc7928e73816a228412a889d0fb6029c02f94e129560b941588e72a2cf41f40f6918ea04b017c01f8529014e25244a0889b30ce52acaf182a5027a221a0e0c525287d050629481410382275a739c19b035905068d38e731e4a16d41068519066600fc29480a700be409429c853720fa05140a094ab14d6224c1af887f078a0ab4190914aa04b017c49f89492462226cbe64e73807e1d943be8e73295202d444e88a1113e48c412a89632bee3a7c74d8f45240a1704b4c4e73a34e1d9401f85b52bee258c4b08965128248c412a85390a6e39bc0a294ab1e4939be7738da51b525a62736d2170e0939262e1986080db00fcaf1844500be16ecae196952a2e48dc3fa817105c61384036841529865a9a722c3c5014b10641c1406d888a017c94f80d305c20292012c06d004a00fc70ad48f1c29387e3c38d729c2b1e1c6ffd5eb1b0717fc6b9c83f1add35c632b82070cd924562b5972e8cd316bc33446fb8b4e5274bcd84f10df5234eaf5879f8bfe550237dce0308d2263c38c872c8d4b1b8438545738b2219ca036c02500da5064af543ef807e02dc45089430a72227c4b1889d129648c4af59859051258f2096d23112960a22036c06d004a4054792838500aa00fc9cc818f2bd617fc29480a7262e227402f82a311420954af189430a7211143ed81ad10fa04840b181d90be648bc918813b0c0e05b41eb844512da25cc4bb812d12ba232435d819f0f3e24542b941ad85be1a94ac14173a62e00fcc45966e80db009480a806d2fea1e4c01f80b7113a48c4c158f0501a303447a494c300ce3cfa068c56b0b8617942bf95d31e7d02960b784e1253101b680a8025027600fc03680a51e8a3c1405b85b5143a227445095eb0d3248c44a5894300c614e43ed897b2c7e3cfa052c13b007e4e6498b805f113a2284af592311296250c29c87db014a530cc45819512f658fc8fb40a59be644dc6fa966e80db01b4af585ff007e02dc44e92312a4e0864a8b8f3e80db00fc0539399262e017c45095eb04aa578c45089430a721f6c22285ff113a063c12d813b0a52081c0b2806d22e20aa443e85f302da230a036c89d246216d4ae780d32cd660c202dc1eb0169009603680d10666009419692e31c2a1e1c19d83331ffa016c0f5986480b70ccc19d878721ee0cb46b885bb0b6a459a012c33300da608c19980d1067601b4012805b070a02942ce817303d652a435994331e12234c8a64173814a0ccc068833b00da00943c390f727823c22052c0d106760ccc036802500b600fc05280b5113e49047848dff0b6a619a052c787067611c419981e521625274bcd85a709e2559a012c787007e))))) (q (q (q (ReplayFast.packedGroup 6 0x51ae88685592a8641d2a19ce7b001d38a689680f71e7647ac8498fc512ef1564aa149458aae550a007d195110a444407895c7231616a493293bd00c2155c022852b234e0d2406481ff218e003c29c8945117e4d3c83c400f83b2462c83c80ab032e0f8c09280810552003a442d433232a02bc9de88850426469c1a3884b08165182442c13b110a444409d918b1f52116e0308557008a16e429580a700d207ac4eb95b92952227445086b70d6a48bc4a582552d2a33ec03e807f0fe6116a442d18b00c2155c022852b226e3a6c74f8fcd1c524a64053889d1142275ca54922f1296095435b86b519f601f403f845b8be2596c0ca82a912ee25ec43e845b110951864258213068e169c3c398bf2f8238dc6b186bf0d96163c33986131b0d50ce8ca93bd28664442007c00f247150ce7d4942d8aae550c83c54198492357a9f3c0f124c94f3e03087910c82192c314818f0aa201ec37082fb0e154f0607b8f1ca77b03dc79053ab888e0c2299ec0f71d7110363f283fe81ef62a407b806b2b9610340368e2e881b01b403580af081a38b4296804d25f94ab60f2929899cb194410e81dd014e16f475780b5001a227444f891f19ca258c344873d2d814a6601e9636881b4eac2065243809a159c921524f8b1215eca3f5243a9f60272735caa105662ab2206c40d1cd548e602081e907c6052a735d3cb1cd540968c3833b228539ae07b806b2b9601b47359198857b0f8c15e4e6b865a1e1c73580f700d6572c0368ed90ae2028c0c794fb06de038c1e383cb04320d1c27d93911f4a443481288a311c609bc0ec9466a04b02dc57e8e149db33b647b280411f293b6601e803b20c923ae0f683e311d602ea6d3cdab1b4e10ca691c5cb1db101b6036840d865a5ffa036c40d1f5a4f2c0364ccd9a4634842194cab9a6634bc21949858096629a0ddc8cd130a1a22036d3ab01ee01b42a981bb0b8e5e3a194c9430a7906ee03694e5081a06ea122c8bf11d906eebeb8fa880db03dc03685c70ada5e3a036c0f711e64094a72840d00d603dc0368f991a5634a46558245065203dc0dd9514995753942068f7f0b12172c7cd869929ca34a46958f5f01ee01dc1c2832d0f0e15c473597c101463e4cb6d94fb05ba32ac6668cdf07ca4ab2036c06d0b961624a72840d01ee0cb43c397c11f023ea47b08fab1f461a641f1857101465b6c6665025a04a01b6927837106de539420680f7065a34cc697806ca04b172c03580f7065a1e1c7358571204a028c6b380e29cd701ac07b837101c613ac1e5440d8a6639ac2064ea78ada5722735c56f267937d63fd864481a300fc44f8941016a14e429b81d901a136461098d9097ab079c2d98afd2952227c359896317aa37d270bc83f10ed379630d86089acf05f4129440d8ae21032468c12511a12f563b285d89703212cbe9440da79603dc19680a3081a48e4735803f0a6637941b7837117021e1cc5194fb07b2359c38686b30a7225244538afd293236325c0c0a3253253ec1ec87b50f8a385c36f8bd517020acc5d64de581ee0cb4735803f1d4e1e1c1e383331bc93a9e73580f700d649742d6832d081a48e40538ea70666469c8d09115078e1d945c097cb27720ac40f3906c9d4f39ac07b806b24ba172c2d6840d1d4e427c82d984521453a9e2999239065a4a6473580f700d649742e585ad0146063c921803f222a079c05d889f12c64ef475393c122e259048b94ea781ee01ac92e85cb03ce02ec44f89631d4e16b407194fb09d60f2c3b28dd7234d3a9e75397691d394f0601f81e7017622844a18539117a22744a582f90dc2153c003814b05662e029ded1f72ed247ea735c5330aa639ac99ec5ef06de03dc2e3978f24725184196879325324e82971c8432fa549065c98b949cd703dc2a9832d014639ac92083470f0e628c1e3836f06e24b8a920c0f70aa60cb405192390a6649041b7837125324b8ea7d8e330aaa38e294cc7f90f5a1ee4c3852419cd6146c07b832d2cbd459e15992a2a24b56fc05b4e6b9cd603dc2a99239224a1e4419680b3315944962a9832d28c20dbc3c890d9b1464e82735c78701ee154c196803f00d6169c812925d078e161c41f8609272217fc33886b30a7a07644a488a71cd540961968787314651841b793a09db762748128eda9dc7184c09981629c3f0fc470f440187e21002718ce311de207847714e1f80aa387a102c20510965702857d6f521b207ac857508d80be529a831d52f03a928d60898a349fef59c482d81eb211939ce2cd8e49113a24fcb49446385a64bdcc34431d863a0c4421942398472118cb224e6f9dce079c7824e29a31607ac89b4e1f8a7214dc35985ff303138660d8962e9b53186cb064a35840a146451a41418a7214dc068c6b30bfe1c82036c57129f6028a012c14100da0344012832d0f0e00fc6d48de5816e22844a198b50a7136a619687871b5215c4c518df50d6652a40ec81e703da3794a334df5866652826f9d10b067643da012c0d100da4fc43c380251be600fc05b88a1128614e43598dfe9be73fdc70a4de7a0c607ac82548f3868639ba443c3e3189d0b7e2d795aa82834f2c036cdf301a2050401f8529070a01b416f80b72bd62274450894b128614e43598df50f0e625c2b589ab0bda0eccc1742df80da37cc06881410b3a009419982df110e1acca5481e711e6) (q (ReplayFast.packedGroup 6 0x529c4498891112e095404189411296238c4b2979519f626fcbb486e10c521d9436b852d27f2014caae81d903fe41042e586571a464c4ca9e868d2b52086412688170e3e09bc3e187c50d5e13ec09c920d2de60f2a36bc06101e2571c2d480af23a603241a491df2866475436b91eea3bf5a848ef93db8bfe55e28e9c197006a03c4ae385a903b207fc8ef943323aa0d24063801101ca086413784fb079a0cac8e986571a464c4c9ed8e091b7a4d3c73151d3806a45848e9934f21bd475601a916323aa4d3c87054338b9647bc1a4924ea3bf065c07895c72c3a5a8435985ff23be4104a16c3492afa18228efc0f71a461914c40832b0379410601a917321e24d3c8ef4ff78aa65a02736cde702e639b47fb955d234d3fdea19915e9cdb38f46f38533001e451a6f3c17301e2343e2d489b68a8761cc29b424b889e60e20b9c17304963ea2194c24901d5092e0b9824b27790a9e19488a08497092c0b9942d2221092e0b993bd054e05cc12585430daa46522a1c553232a01642d0854291e7154c19086cf0f0e1c32125c17320f2550c888817382e60a9c07b824b1a1e3b12125c1731bce0a9c479824b1a1f0c8439c83430d9e1e1c3ce85a705a64af4a0d83c50e2e39b2479c2a702e63c447c548d18b9654722a5c78b29410d8e3c58c8082e7379c07b82a702e63b7c2dc8555284a0c8401f80f7014e14ac0f38afd277252a44eb889d1142228c44f87650d6617fc917894b117a238c4b197691e223d24c1b85cb0cae1c1479a86e10a9e152c00386290c8a1a3c0c782190492052c1378ef908e623420b9c03f0aaa01840b9945f2b02227c4a093b7016e14e40ec81eb03ba0ccc359907d06424bdc16988f30f0e1e74abe92bd078a03740e898bf208105ce82683210aaa16e4aab85d91a1e1d94c1b8ff702e652a444e86b312960d8c382555792c6259444f894104aa4edcb5081452f2d52664e288d6a8ff1594c3e4de79bce0a9c7888fc501ee5262714c965137d379e1538de71c5203dc788947eaa930c845ea547f9b3e3cea788c343304538a62ac95431b3e41d25eac79117a9379e153910d1b3f1b54b4d4bd58daa159438642a781ee0a9c5ea8d9f20d2440478889451f31367e07b85551b3e3adc7af8f7f00c2065ca53961d11262244359894112965a84bca8cfb0bfe1b843148e291f39367e07b8d9f1bce3c544a2906c9bcf15543c38de719ee3b7467c81e7295239be3598c809bcf00fc2aa89452b02227c4a093b7016e14e40ec8de706661acca1a4d9f81ee3bec8828d0f8f0e32d62aa883f0cd20ccc6d24bd5854e14cc07b8bd5001e343c6f78d9f128a350a5eaccb517aa0a9c73780f71d8a092e03085551a9e352c7b58197294e587444882550d66252c4b2979519f65da44df86e10c523f3c3b285cb0cae1a3c382824d04964832737c7870aaa011407b8e6f19d633b441f8c8110e21acc36586bf1442480c761947f0c1139be3c380451cde347468f85552a5e5da47b485a7107e3204a7188710d961afca3fc60b28fd54be030855512c625844b289411296095429c979500fe1acc37082fb0e0939be0308555032e529cb0e889311221acc4a0894b2d425e5467d85ff0dc218a4714c78701ee1c14322832b037a10942188c80996b2f547c04c81907e169c6b795690e592f561538e292a0603dc05385b919020cec5ea8e6f1e6a627c9dc4bd59dbe15545ea4c81aa0601142aa80f70b721ce46eb80b7143a1d944508699128614e43598dff1dce39bc7a4983728d63cd41f1835b187a32d410b82492a7a320431e826517f9540e0538555008a14ac03095432b02227c4a080b7283a5a8429c889104aa1adc156894b12ca21f467d976902eb05d44bd4e29854e38a4a124b818b4e2e02a12c0f71df94f3e3598d6e9c5338a488a87870666155441f8da49c53155433442a79c520a9c8a380f7279e5dc478a53cf81ee52642ac90f72a86417a4afd4251e190a9e71482a7279e540c4af8333222a3c34a098ddb1bb2508a4afd50312be5dc47c5495f8ab200dc03085b90a56029c05b8dd7113a228444f88a7129609544b1979519f601f42eb873b02e2257c2fa86790c5a25f44c5869caa0703dca4c85592a86185c786907ca9c3185c3c5883f0c1235bc362c6590d89526639c85650b42185cb4d85411e1a1b4436080151a9e352ca4c54cf8c2e18229e7d111279e3ea20ddc21d2a0219440dd5499a4061e44335864b0c8220c40c087c9037a52ec20c8453287d4f3e71482a7279e462c76c91a6a79f185c01b85b906765a8c44e88a1129609542b293cea8ff216c3e4546b87fe1fa4a355471802a52eaa35c3ff07ee113438287b108361bba153ce29277a5dc415353c18d323392832c0f71e490a9e07b82a71d713b6ea7194bb10650a9e2d080f7054e185c7738f0515fa227491797e710863be4a71981a854f168476d86171a2e3b9c7828d151e6a2bf4452889d1142227c47788bd12c60a9cbb48f490aca5a6ca7186d10d8219044189562854f0f8c19d8617007a029c29585532c6a1acc47582bf0c960024005818f054d3c362d185652ed93b661a386cd317d38a607b8e291e1a457c83290fd12ee3e52714ced91c524f0403094330ab251ac7b28f85032e01f444888970f0e252c4718cfb0c5220fc43d84fb0a363eec0f4827504de1a6410c953d1f85) (ReplayFast.packedGroup 6 0x105c21283db07be527432e86fb037a075c0ec81ff040208643d385530f8609c467885591b3509c60ec8699007602d445188e304e209cc0cb84fb1a021abc333864a8f8703dc67585591a791e9e34c85b10f4e1f0c675819704e2238c4b397688f8700ecb2c47a799e2347450a93b68e8b07fc37d473d8cc65efa39dc66303ad023e10086fa8113022404792fc8e3f1f64ba046fb8cba1022205c21510960d4420546af87b60f6435786fb19ae11cc66846fb87b60f6423c848b19911abe1ed83d91996334c23f8cda8cf30d1c19086cf0f3a130c16946158d9e1c322bbc6cb1b0d1166431925283f304c423281f8867b1fa43e440c98242505a02dc45901ee003c77e8679001e032409d86af00b615dc19e8ed922290cf619980571be6445436d83210f3a504ca2198490c2a0cf2357c00f1f0119e602d8559001e032409d80af0cf21abc2bb8333222a084c3c3884b1b4a102c6f594608d5f349469394611f1519e602d800f0cf203222bbc033014e156403085b90a5615da33cc7390cf23e046f986af222919e62ac8061027616e42958f81014e00cc2bbc45f016e375c44e88a1113e252c12a89632f2a33ec03e85d70e7605c422288e7033e17d433c88c11d8218b202dd111001f116402d800e867b1e1c19098a70679003e2bb800f019203dc83287870df615546828d030dc91bee07b87390192003c83286af0df64cf48ed85a70f0e084cc3146fb815e03dc064800f0aee41943c385b90df61c7c39e8d051a065184798473d8f0e287434c8d9111a63cca38fc0f703d602e444f89632ed21c7c68182ab1e711c7eaf594a90e2717fc3598d728df703dc0078eb88dcb32046f286d78d965812357c5a70f0e015419083432836194e367871705aa0a747384577a77a003e0078459a7ce0322155c0af05550cf61e79488801f016c064800f23320cf41a387870b4e084c4258a2c867b0cf400791991f4a003c0648559230e07ac9db889f12c63794bb48657232d0cf602d833c88034fa4385433d801e46520cec6290bf905ce2d1934480b75444064400f81924f9c01c8557019204ec1c2805b08e2003c0b995030376560419e894111fe5a8429c897112621f6c35d87a70c0d05ce0ce84011f5a540c8a5400f80b614cc06486af0dae14cc2ab800f068e00e406482130e3d016e01c8557019205cc372805b2a06560444f80b503d6450202dc0c902e61b9402d819d8aae067449f89491296226c67d97970c52063c96f419d8072155c09d85b90a565a8429c86b30fb606744b089651296247c12a979519f65e5c0ca897b0d321164c218651043a1d1222cc7870df63dc20cec0390a721accb5085ff0bb21d946b9405b8072155c0ce95032b02456c44f805a833b155c7ce8fbf0c36067449f89491296226ca9c8cfa833b35346a480390aae04ecb5085390fb61ad42bb8713033a252c3d58cfa833b5a842ab80390a721f6c35a85770e2635346a480610b72224449489612f2e01fcbb4964d033a065417e82b105663f3c134826d263a127424b8f7b104a116444745779a9a35242ab813b0b7214ac39e894b123e33ec2f8965b12da223432980ab0aee3decbcd931d04323f3c34c884f0d11194e6a68d490276239c32786531f9e4c747bd473d9a9a35242ab813b0a5622444b097972ed206547e7897b263a56f47bd894f0156194c48d46e580aa1b941a1873906421b3c14fc2d5053e0a7437798808dcb00e42ab8fad2b02227c05a81eb231d05ce01c85570a6601842dc852b070a462c39e86d703d6275cadc94a9113a22843ed894b04aa5a54986807d0dca1b8c0ce800f02e6560a007d1711d42003a39ed18b0072155c03085b90a560e141518fa903d6275cadc94a9113a22843ed894b04aa5a54986952900f9100619f80610426100435998888e3f212c0a08949114e599c05b46d79a8622147cc46af8072155cc4c89491136116e01c855700c201f40c7962e8557172c32b93130cae169c30d88df29c621149a141bb8072155c05b889f2b0105ce29980c90276003c22d8d42819303dc0dd8efd037641340b981bb01e21abc931910d02e639b40dd8de721ee1abc0788739222a1e1cae3910b28d60f8c2d580c903b2031c00c80151bb2376c01b855900c202bc0ff90a9015604945c482ab0bfe1b5c2e5865729c652ec2cb884529111b5e2dc852b0e721b5c387947c8daf42a4889865101564b7448d893f11020ab429c46af869244520ddce6d02e603dc0dd85798ab21554126d4fd1e3906ee07b824d1dbe09340b981bb0af11756a7e8f3a8af303dc792955d1e390dbe2ea9500837709340b980f10b5203dc0dd80c906923c920ddc24d02e6379c07b81bb12c62504afa85ff0af23c2402189410a721acc07895c701ee1e441b783e301e2571c39c946b176115e602189410a721acc07b87651e4a0d24a50436fa85a3cd20ddc173049a39b42dc83d301ee07fc0dd876501e216a407b8f250692031c0088cff19fa3c8c41f88d10a4221ea0ddc6991dda16e429585790e7a06ea126c173049a0dbca7e907486df39b4126803906de41f43c3952e86df39b401c8173049a018407889bf2ed21d94357889300fe0bec83e8349078e0f341b7924f20f6195c69193131b2649a2357c03912825a8429c85ff0d6635cc83e424d9cda01840b980f12b8e379c39c80af032e))) (q (ReplayFast.packedGroup 6 0xe1420483530842105c29385d107ba0f644c2804b11a2046c19288fe930b00346ec8e270a0209cc1c28421082e149c2e8811f107e23fa480d8292f2923460068dd90a020f741ed83d9009651d45638add08fe2bfc192c72b064910262e8800d04e6376402c83850842105c29383dd07b20f7c713850108122e345528cb3023e046c0359475005e37f402483e31b250166139800d00b21a1e42783391c4d016613984230842105c2128cab001a0ccc4b381d9066e37f402c8e2d007e56e4450889f1286258c34396490a72393c359871503dd1a1e02c8e2d07b2156c2058cfc80b301641a68686911b4d849ba440b869a1b3c9cf4409815e4be2139c409008e2404056800d070a108420b8e471c5a376471982731ad201ac07692fd2f22149c2058e2684e715542d7838508461084066806706f209cc4569231129e258433a83d32ed2592437087651c824894727427387b60f7ca6180d304e62342205c50114051026204840b1c8d10260068409111925b639586de911b0e1421084170a4e376471385011119259e1ed83d9126321042664409920200341c285d107ba0f640288409023a24c416c86cf12cd24c61c2834f126110264808e2d08461094056805108124bf4006838524ce17441238074881300341c28421082e5bfc29389010ba2108c010896d069e10244c283791c5a0f6c1ec89ff13f6280c4fc8473071a0e446808e6900725b224c2c00d070a174449844098b1a0e1421084170a4e02fc08e8409048e37a46de8e6303be1404523496d920201441ee92ff001a0e142e883d905b2031c08e86cf1261259e00683850ba20474498c2471c59247e60c80bf16e5246e2ac94a69203511c72348ff87b60f6446fcbab176e11fc5e748d181a6086c6da488f9a120c0c706488d9bfa0cd41c28423082e0cc467e830307b60f6464f8ca3017e2dfa406c053069e1a1a006c00d1c8d1cee91995b884e31554012425d816616d42e880770066156408b825d04e2175c6f193b6857b0f6c1ef91e084e708640eb86631c8104a602082bc801b37640068e210846108420b842504e61cec6558d6903ba086c4468129066602e444e9231101904a60948dfd007a52e4719488d83ba086cb908cfc910b08641ed83df1a36348411181d70cc63512427c421082e10942118caa901b545c71944c79082131a39dce21001a09cc39d83db07be36d432e81d704322034a678e2c901b38cc2aa884f0aaa010ca8b88ab12822032427c0251a352036be485368e770f6c6c9949d1b691abe2aa8e328d0f0f741ec86db05b109ce7108dd9001a0d24a72827319fa35a434387451b691a1ea63956b1b2509ce13994e50d1109ce1398553243638b2139d4e5069209cc6ba8d030b6a017c343932b115a0954ab594a71b2d1a1e1ed83df0432086c1118dbd0e7639f2139c423084a539402980ad0a5a577a138c0330b6a2274450889f246209544b1983c82530c7c4c240e7913e250444d941c801b3764710800d01ce09c409486af0ab25a6c3668e9082531abc29680af04e6015c97e805d025220346a2852d015e015c97e805d101a0f741ec83df0c3e059c0c7868700fa000401b82fb270234a2343c5d1001e3544448894b0d0d203602b83d907be00cc30f816702d218be0c781d928ad04a629680af00ae4bf402e83db1a7a3a3401994191b8207749db88a104aa01f40c7812884e714b405783dd07be09cc3178d3d1b362bf40cb945f1142017400388bd005e016470692391cd23b64748462f84e6174400780610c5e351468e8d51294e0dcc448825512962594bca89bf0dc21d94912462f8ba2003c1ed95431b4236b41b985a10c2e195ca71866d1c9a6232139c0f70ba23444427893d0b42185c32b933904926234a71427181ce003471080f704e21f0c40682730c5e1aba139c3db07be34f474686572cee09ca317c0f7084a105c0de85af00c218bc68e94a7112622444a0894b2d4251642a6462f8846108420b84252a8636846d385a70cae18ba406c7c31a0634e46cb95431ce91f0e3448d030ab239d2344c55b120109c6073800d1c4203dc1ed949d04e2340c73e8d391b7a195c0ee93b7113a252c73a80f71a06174400785af00c215642a695851d0509c61ed949d0ba209c46a28d3d001e354467a8d4a8d0f01842d786572b0a1532138c0f704e6344474682711b8909ce07b82730b4e195c3578e330c5f156cc16958084e73a4468a8dc904e315540ee94df2b0104ae19d8e2681cf388407880e724ca364a094c3d907be5482073ce2101e203dc20b8425027606f4094979d0b4a498c1a283d919fa065c5a880e707c637f2073c5d11cd2039c2ac8b54825303dc2128417027606f407881292b6e01749908219025633f4716819707b22d442ad961b1126225c4a088e32bea052413784fb266504ae0088421084a5e6412941299c9e17440078e32801b38842e88421084a19dc1388253001a03c49909265025208746e6800f1b8104a642780f7082e10940de8b4f032e1f0a006cdb50d5e108c2108417084a32ac328821d0d3216c40198ce51d5e0774006812b02524edc44e88a3113e48bc48f8cc711c6258c24c86870d122034139976909a6214c2ac89e312fa18ba427c0f71a32003c68447c39b5a003c6cd427184e238823d3c3730b9a1c543bb875e8d5f03dc67e427181ee) (q (ReplayFast.packedGroup 6 0x4ac6ff406d80da00921d0c00d0a321022169ce4700020b4c05e86b3001a0764a54855b279633f2169c00d1c8e000416986b30d9e0e841eec55b0ee633f21d0ce47000202f401f800d0a7252a44a488a7016e04ac70282d983ca2d3c6da42d387b60f6428c83470989080e2e49348817b34bcaaf800c81130d0c19086cf05a5000672386af07420224710876700021b3c05e82031aa102f61ee83d90179080e2118421082e1094b568caa80031abc67e83a11c42391c35780890eca1b3c00080b306665a1c343400184060bec72386af07421d940448e210ab61b3c01f8767054600343e38425262e57ac16c845f114217fc12a80010f52063c37c86451d2a584c9fa86368407391c35783a10eca022436783d905a60ccc10142d98ab657ac01f93171142250c29c87db04aa22744a589012761080e2ad8dfe817b499c1a794a5017a0b62044ccfd0ab6003426481b10406213c3448d29011219a47064689801a06c4101855b0d1234f42d7983a8d1300340d8855b07b21a22427c55b001a06c410183d91a6a1a2604495eb0bfe2682264ccfd082e108c19884c91c421f1421186ef0072156c3b287671c3a3a5492490230e09132638a8cfd0ab61d9400685a7099220fc39687330d660ccc6fe80390a72252444d8689109e0f8c6ca92491b35213e72892491cd11a2601c8539128e23bc60c82be84070f641ef804f04050e863578e47011e21dc427868919ee01145b987c307411a2642786890d66156c01c8b730a720e846948949114e2ed2427c6cf0d131a244c182fb19fa00e450a46898d1233dc2ad803916e634a404487a51c191a260228b730d120e8642780891bae1e942d8896706be00346598e8d07423424963805d28dd259e67e89671c412ed604480b696e700341ec83df009e56b24c1c3dd07b2015416b49318b5603bc9364273869a09ca43bc6af10ee1a245e786af1c8e260c5da884f0d9e1a244988b73176d2ed6344893117ce02245db4983884621dc210837b0d5e1a24498800d0f820f64077932310ce260c2ec896312c225944a0894b04aa14dc67e8e3319465e54bcb8d93028e2ed2104c2092d512f3e67e8e4f2d6225849188d69285e388243bc6af10ee24c601c804319e121de357808f1c8e21dc00683db07b22f3c5f38ca504120d444984cb39a120e84b658d78994b1abc7238bcf082e108c198868907b232cc7068d9b074239a43b883e3194932ce39c86af19fa328e2d783d312c6250429b85390fb625844a596c92f2a0b8cc088c19860638825f3cceb1a6a34f4bbb8d28979f1abc344808f1c8e21dc39c82a3179e0d3c6758d351a3a34f4b6489bf05fe258c4b0894112965a8429c97950c0660425e7c3d90d9e5ab41698ceb304a34f243bc03f10ee1a245db86cf16e52ede01f87a51c652dce1ec833305a60bec67e8a15ad9238ca43bc03f01121dc443b87c31bad21de2d7887692cf0c0c92d4877882e108c19883d91a1239547068d9b0742329434495eb028e5e1a357ce470d5e21da3ddc5a70d66512a357c0310096259c6b487bb0d5e28525aac1b70c952d460db8648969f07d437d4a158b6a022405b88a11286375c29c86b30eca37fa4e9c7150b4e55fa3ddc7bb109d259e006931f0f8e10940db8571111f18dc3244877801a21dcc208d6890ef391c3dd84230842105c21288771956223c04486af07de38ca447c3d9081522362ff8885836e4fca43bc7bb1c421abc71986870846108420b842507de32aa3ddd3bf00191dce9e5800c898f03dc123440987b60f641a384c68743223c72a43258b46554a139c3db07b2212c10684cc811f5dc472340899c420cdc6fe400d801a391a02ccd1b04362212006c273001a0e142e8888d08121dcc02c811b01121e0c5d240899c9e0d946b4405980b21e0c0444059942a0c9402c8dd9001a02e4b7c81d903ba023c4b3834d1b6102262e8800d04e6376402c832508122104452890d0ee6227c4b196c11c8202bc1c284230f76169c9ad887709f612e41d08b95155e0bec08f8089274121dea8f83248ee722341928273001a0e142e887150ee621dc0478b4e90ef17440068273064a11c4446840910821dcc43b8739142a01646ec838507b60f6408d8b95177e2ec45d28be5069a201c3ec8d65104e5be44e9889f25e2258cad896c117ce217c6be4877870a0f6c1ec80cd02362efc5d88ba517ca136caf744098eca0c9442085a708121c5439686cd0eca102443b8e2c969f108421285cd130a1d8442f825288130c94047800d0ece285402c8dd91b9a077405c889f12c65dc474184090aaa3a52516c86710e10246048808b005d28764ec89c52a1126162e6898524392856139884e930b4cb4074488d864a2104211800d070a10841bd8771111a108c192800d070a10841bd87151bb209cc4689705069a21dc69c8e092df2227c4b196c1130922361928423001a0e14210837b0e2a1d94446884111a238b24ebc7590e1526169b08e7c911b108c006838508420dec3b28877864a210438a80591bb209cc0068385082e169cb82872d069a1acc446855511fe34a40228a211a8a217c49e935b301a21da47fc03f295202dc0ec95ce911b09cc00687c7084a34f4706803f2df222844a185390a7a154c2ff888c91a700e4a9748d18b461b343964409aed2234c7554325801a3764713850104e6) (ReplayFast.packedGroup 6 0x2d745b78c6385c2318a780c05b1e0151863fc8708a8b31bbc38453a18f224e822b9c5810ae542b6856918aa8af1a14b42544fa4ca0ed4ab553a1a7421fa43d683d90e1a144490653a1889e4a249d083210e1a1c2c1669421078d4e86227928906420eacba98a7524a64f74c51844f07f64a241ec870d0e161b0c901866d0afa4f34a1693a0a8971fdc438497982f21a144bc53a18ec24e82955d74925564eaaa1ec4eb283d50ce2338c23231950b63fb84ed119d508627487f905ea233a5a2cb45168e4ea2a0fd063049d506614181570379505e3d681b107f547868f08216a8273dec0ef8f8aa7e70fec3d98138a0c7418c0e753cd85e20bdc17651df80664e62612c4e7089e3094293898f24161e444384c2da7561f346164c678e926042631c7d1177930b695587fc984b09f414193f309ce30949e69274984b161c2c691de9847308c6128c630d0a31b2612c6810cfe319a611cc25184619f461653f980e658ca9f9c44f09ce0fec3d78468a7d34ea465842ed82b65e12174c2ed05d1334617580dd19a14f9e22a967d01265b7a9edc0512dd14ef6ae98890a77706dca8a539f831e19228efc57f23bd4e069ed85369c93155c7245379844661aa9b9d23329854d2e01f948b29854d2631497028fdb18943f64e738cae39ca9a2c039291a4c5a9a1c04701da031a99ec2231a2105fe2e6806b275e027404f86af02fe5c0291fc77926661924bf4923ea65b16d449f89432462252c4b295172c7e19fc2eb532b858e39f2174c2e9005d4c963a184e30ffe277442b53218f064e4298ec5a70cae20fcaa086710bfe0764bd047758eea54aa985c783057d4bfe2ce979ea5f30bac1c05251815e173492852dd907e19ba950c86309ea1a4a929c5812ae548ee3e9971b2a110afe15f948910721b2c39742bf8e621ccc36586bf24750ae601b807a800b0afc00282b8a49f042cb5a46ab8d560a82923c7af0f7a1b7a916c223043a3f9290ec80b10a5486e26984d5173d27963a188530eda26c44f24e9d841e3a728efd27508d204c43328dbca3b7109c20c8330a3b30894aff51d38b3e0414c50412daf4252a49dc889f025a474a8ead51711660b7a8e9c96305bd35c630d8d70a36307748fa889d2ca9456e30d937ea2b3019c71350659246378a820d481245a58ea68ec0611a391dce9aa8772a0471644a3d4fbf8b86179279ac07d305a224a799c1b705153a9e3c29372825b04b444e4ea18c32538a051c0a3013e01bca7d4e9d8b560d44bb04e8d8566601a741c7bd0f7e18dc21686ee9cfb1134b964ccb85d6332a415c82b0f2e20b2736c179045e52643ff4e6987b211342194e5589ee50f2283c50b0806141a728c5c70bc9393e2f2811898eb31341c78c749c9b1f4c95095089c8f015c0de4e27aed222cca614e1d8a5601842ac97b08b4b1694706c0ed2c9d38163b396c89bff00dc181924691bb087446e4dfdac52463a6f9c5a729811c7e23f871e909f0cdc42741c589920712007c25b001d0c5618a97d09bd315ac3254de78c36549a6a4c2793019232e01a88ca8cd3042433440f381e635225ebc13117ad378e26f974490cb166cb254243848621923cec2072b810d0e1a1879c9b9b111cb9a4dc582fa56ca6e0c0011d3903562dd80d49b7b02c4a734081806a0202363c34d0d8d36d6c0196aa9b630054a794dad9156227cb7c4da78b865692124c663049220f26d0c6172775366e32b95a69b2f48c44a598b29b2b18a42ff941f2c7d2376a80869903b6065c46e4d93831e02726c1c5c926150fbe2aa83ee9afb00fc2aa87a49acb15a49924d51898e03b49334d4d806e0c0c03f45778d7e15da6a4c0f1048d35162ec95472955350e2b2870a9a6b14943c8887a9a4756dc03883730efa4f7cc4a4d21a5ee4d2a68ec5af0ab25582651c5890e59015e02b8ca2994b16646524d198ac61dea68ac59b2de134462e0950e9a134de4457480181e62002682c5612d01340e08296c49a03166c964404d809a513a67bc10f0ade605267ac3d9089a2bca0bdc17b2c7d3396c0582d499b713d4b0f4cd78d5e0dea668c4f50701332e27a88ba854f00fc15380ba999300fca10853c998f5bac9224cb3843254ca651c561194532962b085e69947187c9ce4c198cba07ec3364be781f23a9a0fcc66503f12f3e07696c4976f49ec103812b2cd65702172c03505c92ed671b867097070d941cf4b79848e04625b9c0fb00b528561a8962a934322ac4a68963313657da39ed8a504921cf403997e101d1259e32b940b10be18c4a65887092b7092434949478ece16cc2ed4913806602ea480c21b2a2d0c361f389130619229e3f986a312b521de43b8339066e456243bd1b10676453a427c33b22f105fe0be817f01c91ea638b86b08ee714b42d0957e8d5f497427a80e486470e4c281413580960b542268323278a04d2344c5a7107e581a343c1e5067202ea12ec0330ab20974199988a8cd3167cbaf44c9820e571a0c2c5fb030a04e2262c05123b107160ff865d0b524c6408386712f4a071222fc05f2ec910265c18b7f07222de21eec00d1cf10e8638a919a85b3553cbca42d3831e071e2b2864a8257081c0d880bc811f23340e34001811e000471640bd8c360592000ce4700020b4c1ee83a1017a0f643c38089025600fc16c88a11286360c29b42d9801a0b6405a412b9c0a)))) (q (q (ReplayFast.packedGroup 6 0x30606085fd864e4bda04cd753013255542fe46b1858e59f406345fd8cba19aa1dbc6371845073e5b48b570d022dc204cc099184a0a8427581cf026e4a6c31b83b68a1f31ac6288c6d07eb1ff41e7c9dd2e290edeba9864081330ba461282a109d6074c227975b07f61fa43d887cb2db60a8c95e81bf00ea50b431e80990e6a0b1c1db81bd2be202543778b6b16ba2dc45ac8b6d05c2319a1dbc4eb09a2096c1438c2316de2d9c5ab8b59088e39b204ccc25054213ac227975b0186026428981bc8133113cbad83fb0fd2073c00a8095013203141ac8b96875b16ac396407583b20a842758c25075a0edcbad8075079e0fd40ef81e51f010fd67b881eb21510f3e7d190c103ba442a1ded26b231d056e049870880eb0764ba9866f015a309415084eb03b20edcbad815b01860eb421582e9285a5d4c22783d90fca5cb443794a524ca55ac92993a10b524f74a8982c305da19b49f68761010e480c35886e100ea0764ae680f3230e0f3c8cd83bd219e077c88c43cfa1ba077c89443bd8ece3c7416c9192876f076412543ad8a260a82179c57b0afe1a4a150c44f01860a82174c0c3089e13a4150c527282e233a06dc37929ae0dea061c44f2792030c2c1857d02aa036c9f482f301864f240aa857d0b06113c06d93e905420eb4b6d815b279a0ba4c4043ad8542030c9e4815501b615f42c1829d0a4a1782150c3f501862e1c31e8c2528324f240aa83ad0582036c2be85830bfa0e14ba9942d28660f3c1db83bd05420a8c5bb42a1889e5b6c94482ed0f620a821e7d42d079e0c84b358870879f50b406185810af61d849e481550afa160c22780db27d20f3c467850f0bc21ab438245e1889e0bb401796db009606f21fac0c30afa160c22793c902aa036c9f48b8707b20a1c1dd83c1012a06f417687050ff20bc493443ad818615f42c1844f2792055406d93e90af60f6407b83ad24ba03ac14383bb078213ac12981bd262a0bb493482f10e090eb6061857d0b06113c9e4815501b64fa4179c3ad074e508438240db970e18f4061857f0af650649e485fd01b60bcc039942d0d1a0e0c0748c231c861e621c1c27d09d6094a179c0c30b0215ec1fa84e9075a0bcc3cc95e507050fd6a0c87ad01b60a8c1fa85fd070a5d4ca3540db81862e1c06d85e1011a0a1c2d4811681b717f4a0c8b8707ea1eb41da80c326fa18f42bf857b0aa6549403980db285a1a3c6118a3e8f5b0fd422783d919624a243d6926905ee62023ccc4e905e6233a1fad4192ea60c84b35866e82ab113c0aa93f2858309f4a1e40c38f22030a070ca4105c228ea061c0e12cd62e1c438863d089e4a243d683d924d214443d78cb11772506406185fd070a5d4c90698810dda219c94b93cd0b1e295452e87d714761cb4158835b1479038615194190bfa0e14ba9879901c20c843eb40e187ea2ee40d88c2502aa5064a1e80af01c2113c1ec82ed27d20b0414e92690f220f3a1fac0e117722e1c31e879907ea0a8c0aa94190bfa0e14ba9844f07b20c843eb89e714720bb49f482c3053a50b461184671c8646ac3c38d5893cf0eac1d694210e0a27b49d440e186420a8ca0c85fd070a5d4c070937d076a42ba070cbb903622e1c31e815502b650642fe8c25089e544c4f383ab075a0bccc5c942d149a0384a1e4a4db08e308c72149e7970e18f4a0c80c30bfa279c27584ed1846119c2a98a3f8d6629324f3d7530bfa50641518c25177206d40d88b870c7a055406189e7147e036ca1e4a3f8d66154c36a856b022e01cca1688cf1846119c6a394a91cfd279e1c2946a8faf28ec52787d70fa250845de82e314ad1f5e5208a3b18c6293a3cccbb92832030c2fe8b870aa63094ba9863d18d6319462f8c5513ce50b463c867d147e1e643ed87d718de31dc1658c3914b6233c43787f92e2a31cc63889e30e7e0b8ca40c9a30dcd296e6378c6b18ca31e433e84eb08ce29367d586d50d9e52a48cc4a3f8bfa3094a0c8b8718aa279ca168c7918d618f4632867d2ea6317c09d971513c24afcb2d49e78bfa3094a0c8b8718aa297452d975318be18f46328c6b0362055409d829d05da01cca1e8c2902f25d5433f898113ce5c5463c886b18ee1f5c4bd4a39949a296c51c8c63147d50669e48b870506055ca0982172db616a404a89b6a827113ca0c40c3818613141da96db02b6032a9e4cc25293a2ee65c3844f0a4a2ee2857c3a328d517f63c885fca15707ac0f290aa972f5d6c0e792f72db52e4614e82d48bfb113c5cb8b9119621fa41fd85fd0d9e3094a4e944f0a4a42bc6a753a18afa163433645fd87b2113c5cb8b9119621b0c3f4920307f605545c381d92ea618f433785fd2dc149ae8579412972f0764ba983211cfa19ba5c8c3cf17211ab635686ee9723113c5c881d92ea60f6433787e52e5a4f2414e926897232e5c2be857b076e0e8c1d883b5172207645c39753089e19bc125972d02b60b3416182ed011a1c149e6989100ea13ac07440c3818649acb6d4b97972e07645e0d7530cdd2ee62b881bc972f0764227972d05860b3495e87e5076e0ec45c8975307b20f3c33692530b1a480c35893cd24d12e462c9858303b25d4c3364b87a7425d4c2c195970b2619b25bbd46b16ee2e1c5cb8c63172212045dc4b97972e12045e04b87973e12045c34b7796ee12045be547585c22ef2a35cb5916ca) (q (ReplayFast.packedGroup 6 0x109421085c304ae075c2b58b5b0842108c2128257082e38cc2ab8cab1c823764916810b16e901662b587c7026e3884210842507b22d8404489152f1e095c085805916b72d74012405980720f6468d8b5b1a7a349402c8d290b76321caff82b325d12d867488557004a493c6a54b5d8aae38ca5adcceb0aae34f25acc15903792d5e1da887a8f8f33f409bce210582399c09b93cb1c41158e973815d1c420b0451e815d0ac6105c2128e468ac705742b182c10f8e10944d586172cf2190a52dd23308bd2936160887a9493077410d8b56947b044c2b085ec8ccb042410445838b960904994444f81e2498a167d01b262d03a61bd80e8858b0dec99142c18f1e0572125c3650b82331a0e9d7470a0905760008e38826f003471c409f976611cc5e1408b89c205bc48b408780be587203ac59d2591007600e8075096a12dc227866f02ba092a00ec1b700ea12d4043801d0b06164cb8b40878afa1634b8b401d803a01d452683f101160b3c1628a3d0a1a146c25a849f096e00bc16587e907b21b3c36a86c32d1215c4043809f10e2628c0c281370bde131c8cc4137826e1f24332885b04ae074a0aad0931f8a079c896409f8f1e277c8cc4087a8421c2c3c7811b01ba19bc30597a3027100762278075149a0fc404582cf059628f4286851b096612d424f84b707b20074037808700d64f14a1682c120c61fecc23809f184639649af838102a928f603a84b30d61028e01f92eb0a79027e337863f013e028c0378a49147905565ae815516b51ece2be86708f630b3c16287e907b24ea43d987b114952936045844f036a4a52525c8212681292652481dd03c2362a524cd8903ce36ba51fca3f03ba07848264a3fa152079c81f4a3d999a349c0ed8d1e947314b42be87330dbd15ce2b9970493db373422392b893cf1f346e688052e35278e3e887fc919f04744678114826b012c09a49e18b6a156caad49df823e131c08d492589d613a42f048cf8b3e032a3ebc5b51a891ece2ca96d68f63164c2c6802e86270c4c38647ad80d603aa358c0472c5517e6c2791828627488c381408b80ea12d425b844f0cde0574045824b8a3a06f2045c075096a12dc33795990966012c045813586262e42045c0750a3a01d425a84b70cde5664025815d0966182c31f81350b26163432e865b0272022c358413580ea12d425b866f089e057431f860b0c2e18eca169599049612cc24f83d90ce215ec2c1857d0b02166c34688210bf207540e9802925ee13ac12b9727026a59f492f82471cfe39ec73b8deb0d322f4a2fcc04b00ea12cc09c85f90d6351846da45f98afa160c045c04b01165252287c0472eb906160c281390bf21902174d37d2469092e03a84b70966092a061c07301c901d622780c300ea109c29382e903624af21b6ca1313f20e3c4fa430b871e2e7a174c44f018601d4213852705062f020e1c4dd038508c633b823085871a04272972485431214ba041cf8ffa03069b5869c81334dac34f408d9492292c0174075813202340608075054213ac268842b05d250b40618c252ea6113c1ec82c32e5a0a8c0e787970f5a4c0c437850f0d620db43d88c2918f231bc34082cb06151ec6ba9850f0f2e1ac43d687d11842318462d970f0596278c61a89c52e91143e62c87d118d50db65b287d116dd073e06182c3257a026404680c100ea0a84275842b285a3094ba983d906da4c0c43781cf0a1e308c0da811f0c7a55d2287c1b5023e17443fe850f2fda272a2f0c06b01c50ede3a195b0839f073c1db8b6086db01d404c808d018231ac03a82a109d6026404680c1185250b463c8681184a315440582e91896113c161972d0546134421580c307b21784981886f18e627942e8836d16de0bec18545e198aa31e46258c292e1e27844928de30bc2310c19c838b1f5a1e0c63945e1985231e4340880b089e5cb4151932b0bc20a1c437830a8f5b1f3c3ed8c5e8f331e0c1ae45e196de0ede1fa8b7086db2dbc61c8093023d0bb66fe8fb88587026404680c11781092e3c1872e82ab0e1c5ac40c185065caa046c09902aa5d4c05685a901820a0caaa8a7502ae504c3d996db0096538c335858d011a178416180c7012a4dd2046c08d26e90306060828724ca092a060d753018221bc33740c185d201d404c81550b520304ab582ed2ea60a84268942d184a19bc6288c6d2656202c1b642ed8b5202b403a82a109d61344174942d01863094ba9844f049619bc33693a102764994ab5972d0cb20a1ca89932b05860a8ca52886f05da0edc04387ad186230d43cc8c388f5b1eb43d887d718aa31e4405830a8faf111cb1647b19386272c95f898d0c0a1a6c07985d102391eb66238c6118be317462d84470f9e4c921b6cc6d189231646358c69186e1f443a189df2e9d0c2e6148c79189631cc61c970f0e860b841c789e313ca0db447a85d1019a0c2c03b811c8f331f443cc43b78cee0eda3ccc7fd1382272497888f72e2a313461d8c7505c24eaa358cc1d18ae3154340885513c6271439b974918a60b2c61845fda3163cc42ac91d08183113c0de807707f61f2cb6d8051054602b435880cb018a0b0c04385e11482297451d82e10ffa111cc024099854213ac6129753013216042c881d32aaa19aa04cc2a109d6030c6129753013215fc0e981d714ea055ca0987e92db6030430483590bf9) (ReplayFast.packedGroup 6 0x431c34581e703c24f2c854468b8786079c0f090a903da076436387b9048e463c421851d036e15c432492c510ea1a2c27c973e8f7307843dc47c5ab7e5be2363c1d903da07840f390a90d8e1ee697390c28ef717fc3e346c7a18200ec629855521890f0e0b581e703c242a40ec8eed021e166c0db856d1e662f9cc50829309d65cfc32443198b0e4e6a139c56f021e5eaa0b5c1e703c242a40f681d902d609cc18c8d151fd10c6618c8d151fdd0c66425939b0b0e341c18385ff0b22185c68a8d5d1ab63f9c7f586c71fc60cdcaf585532b0d09ce18c81e1218d05ae18c81e1218e07840f690c1078615ac0ec81e10076079c854816b272a166c3bd87b90f8a29ac139884894d71fec6e18dcf0c9216ec1b2818f14d52126a6e88490c1620ca3e2c2730f8a155c6df8c7921c11f161398dc318f243a23dcc1e703c242a40ec816b272a1ee43e28c79198e43a42ab90e0998f07640f381e1215205ac3e287b918f21b0c2cd856b0ef64e5487081d903ce0784854816b0f8a1ee463c83c30b36017c01d8ccd303e1b8466d8941305a5a7432b90f5028a331c1b28a6a99b722ac4a6924d0cea43aa666c591305a22ac92690f4998f170466343c38ad607640f0803b03ce42a40b5939516b633d42cd805f019a333467e8113067e1464988964b051e063c10c8cdb01a60f0c45682fb2e0d33f6867855721a133d62cd8ccd19ea36dc63c90d499eb044c28c96d3262133362d685bb0bce044c8684cc78b7e43ca139c2731b9105ae0f0816b21613296066802482d703340f381e1215200ec0ec8ccd02d6329466390be994b017c67e416b82d6329467a90cc99fb0cdca314cf58b363462652cc6d217e044c6524ccd8aa6333467a816b269a044c85f4cf5a186155c8624ccd8aa6166c066807701660e14666876519ea05ac861945d218933d62cd8e4f2675333618183370aa65bb43bd90cc995717e498b4c7990961b1c2c8939a98ef480ca8246c58d8a5f0a633c51d2a3d0c660f68319231e07840f6831903b236e46dd87d7a8ce1e0caa5431983ce078485483190c2e583a2d8d3d92d350c660f08c790632079c0f090a9007607643eb884b1aaa000462990cf21be16c46338dd70ece438c28e930498cf169c3388dbf06660cdcbe194652165314e0008d551096169c18386710bfe1644af58c6706661d94be195bb0b62371c8699465066e42e23ebc31903c200ec0f390a918ee076462990d5007607848708fef18725a840a287d707165852629c5d100ee02cc63b8119016e227c6298fee98ef174412390e08633079c0f090a9007604ec0ec851906320ccc05b88a104aa31e463b8cab01f64c440c7807d00c24312655c0251fd531de05b889d246216d402f96d127310c664218c77195631e471f851921c200946e580fb079a0a3c18c8cf49957146471f8c770eca31e46558cc706e64cd497280fb078601cc17d8cf52d92370a663c025218532ae86190f50b66614c1834c798ab6430a63bc519068e212c71f96230f0e0d1cbe08e030e325c4cb9b47778eee562263ac519067e03ec1e64659883a106412b43e982920fa22c9c6590b26161c2bb48378b1e15f41a888370e65211e21e8e4c907320bc41c9340906f20dc423934098e7156c15dc039057531c68ed93a698df1f941fd4c6d860600dc5e9420981de0822635c215317931a62d480ca98cf00fc42597050e5a0ccca474c6585c20e3c9d54c6185ce1d244d94c5f82ae5b6a62ec1810c6d316e275825698b3263c905887498af1354ac94c558b3214fa629c5b5278d31461a4975c989b172449f90230bdd312e2ff9774989307ec32e979b17ae095a227c341089d311e2ac945a98871d9461dc83f1b4a0cccaf5871311fd30e602f85b50072156cbb54323887e0c8a0e1c807038530de22882eb06612ee606e92ae947f575cb1d45458daa15942a2408fac7608943288125011e22aa2f7c5552ba624fa07cc0f9222916e6099805504260fc4309816881f303e419b86cf21ed03e619c8337066603e214dc56128e503e65dc910b03de1c5488b80f91dfa2e048549435042641348878557053503e68858b8101f104d62c8813481f3442c0f785911bb6376407c81d9147e62f409ad4b529dd03e607c910b10961cbc3b281ef0e2a445c01f80a7221e16e405a93b9113a444491885ef24123fca07cd0f7026a442c425872f0eca07bc38a91170b12029c1c2837d06f65f8403586af09d203e4265911103b216cc9dc910e9773376487b910b1bb62ee48864c358d5e094a618c03927fe578a614c34f2ad53096b2498112f29308e2b88708983b1e0ca3e4bd380be578c454924c978715a49d94bc18b9a348a5dcd443284607ba5dac3f108152ece92e8071078e4f7c18e4b9f80a203125cbc143033e4ac4a844b878f9a5c7212fc44304be566a5bbc44304d65644b164b7589ea5fba5b8c7d909160f9a3d1c26d0a09181e3cb87a30c0d2dbe9f382a3254506be1ec801d096610b421896db035e4bb25b6c1cd01ba09424fec1cd13f92dae0c59602896312c4a914b6981e226da5b3d4a50b521b6ca2194230cce5e025b2c84b17692d8610a96a896bb00540e84b5b80b2158c71647c78d66028a1efc5570049016600080591c7104de2ab969480b33884160982700b1042e2a9802480b3388446387c71c4201641ef83db0b0e))) (q (ReplayFast.packedGroup 6 0x15245048a0b269e27cc13395931fe611c4245828f1c7e0a42506c701140a1e0c1d191c514061bdc5088e7b0f06152450d8a1714124cfc221934f0ffe27cc4e6893b243228329b5c4430a1224dc4e287ff0f9a1f3c59e534f8a5e0624bec8636a2a314b48a991510aaa453a73dc2a30dfa1bdc50d8a11142e283c50187cd08861a8c3ff96510d752ef624892a293af149443d43a3870a286c3c88a170f9a1ff44e489b107462814509876f0ba628321d1c3a31436285c3e687fd1382267c3c88a130dfe1be45078a112ea227e41d3887a8c0f14c420782e105c64d8c4fc8a11143e485c39c95a08747286c4fa87911426285c6e687cd070a21ec438851b0a424d3c4f589d7140a4d8c5de82a307461bcc50782b313f64a243f58607140d0e8e50d879110f621c450b87cd070a27d49b18bbd074627e45098dcd139226c450887410ed50e8e151879113ea163c2be85310a5a0e8c3ac89f70e661c141578e7b0dbd4d8e29882e105c627e43ac8a1093af285c4fa83850aa656d44eb82e113f14d3e50d879110f61494290802d005600640108a0b13ea284c50b8dcd13864afc4e08ec10f9a4a0c9a68a050ba637344e489b1070a1dba9a6c63f0c7a281c50497552cb627cc09d9876a67f14c429687cb0faa1f3436f8b3aa50700640109282a67705f462d4b298cfe2ca299ac7cd2e9e2014272868530fe2702995c48b08f22b12994c4d308f2140a98aca8b09162a3a4f2c4e313c9097612d825c91d7010447552f58aae5602327c0a70c9d292e2768a4aa5d700e4b31482f8e3220ba635c20d2e2d033e27080ce8fbf0d4463543e98fbe0fa25b6c27716d94b6e1a3970897730ebc5dc4b6788764b6a406c80d16cd4b8601f8538838712140e1528589064a12356c2f10d591dd62e28774a5a3166c9c94cd18752334218ac3750629035601980d4a57315fca7c425d819a0972372c7830dc9150e021854291d70cec47552b1864e5032327c5af277116f62de864ea55f00dc9a752a983b64d8a94dc74527f939ae123811c93af14c44eb417788e227ec4fb81770972050c4f742b59cd62a5c54582b5150d4a665078a050a6a281a59ccb3916294a5e11290a8847b16342c2823d2eb14a4e0168019004200ac52982851415292e2c7858d0856139c5255271963a14d459e4b1f96262cfc29a8b1ea4d729e429a8a70a4d32c2c37b8a90a4c712b49054b398a6a2caa58ccb390a6a2c620a4cacf02922c527ddd26302d63eec0f18f74a4c7422482181e51ec9497e3f486dea4ab0c8493f4e41a416390291ac58f0b0a13a4c58520d8afa006406283b50195434e2be801921a547460628358a24b14b48cc48218b1e1634297842b09da139c41092cea1a7032c14280c68ea314c43a892169cd739ac15782b115a143469058ae8a19f0064010929298a74034629917aa173000473c50af8fee203c9a04b71886e2dc243bc8771f763ec419a8f94a0c700cc2ac9317113e03526dac58d1b69391e2c685850d25295e7238a7704da29b2528ca570a922942811c7671bad406e918894b31353fa6033934a85df0bbc3774fe794221cfc50f4f338ae2047a73ece7d089a544c1d64e918fd60ffa73dc7e913f539b6563847f15b9393ea7a8af09c9b393423a847915653936552848315fd391e132826315e9390e7208aa115b2120c5624e419c822a8c2488aea9c8311ec23f8ab29c7f317c4fd4e338afa006406384b90189380e5018a1b091627ea1e9c76707a5378e00582b69bb315542dd803f0a6e57acadd893f0716576a096c5550b76029c09695b89b9f1b3ca154dc98fb60bfc4a589631849115e0d484569b8f06dc2b895d09b8748cca174dbfa4664c5a6ddca4715ba121457f4db983da4a626dac02b03a212b40eb482d8c1619aa3cbc79710a91b1e9b98afc88ab115436346079386256495f89c912ba1d9443d882d104a112c23887a10c0e1aec09d8db49b6f1f3440288289b6b0a8c1fb43818832106c06e8659070219dc39c885084f313ac13c85269b5f051c0bb4d8b89d20eac6c4c28725d92dce27d87650732102207fc0ff16e5256e33185cb12b51a5e0c0817d0d2d360e25a92a8986f0e9c61b4d5b839a11ba50eca1d0e3d12c60e684f109613566260932a93fb12b44fe4d4b858e5b0a141c28325d90ec622883b10a4d351626a85029a7b112c25985269a4f0b8c187479b82f219fc12f8443126e27144be879a9193185c33748c1889205c4b9e88c111923b044e6879b8c5a1e6c3ff4d25a6f615c4aea4d23a75a03aa115c889033d05de21d9732819f033c0bb822a9a3f4b440b58d1f1f090c363ee82b30619347e0ed8f749a371fcc173808a9a3305bcb5f4d15808a56ea0d1c1a30039341e3fc82f5086533f697a951a99eb1d6c17a876099b700f419d80b6863b10cc18e927905e20b42313c77d10be4ccc6c1875d0a2214842c886ed30f210ca1c1c17d070507ee0fd933e8c27184c3139386999b166c9704cc79152578a417c783105e1cb263cc8072475314e1b2919a8bf317e47d64be78ff61922535c5870afe179a3e3c59324a11ee6012878d0aa65a2a363c2eb16e91a2e9b292710c46495209ac84b026915ce32d88110ce504d6b8281350ae50f0e32d8672851b090414641c78362187c0e341e18b6a44920b5c1e102d60f0c77643078c2e0c1a1e1c3c303c2) (q (ReplayFast.packedGroup 6 0x27d40d182ed01b6286c1b689f906b2280c1c989f7142e1f3422387ff138625641d1875310ea10149318a03142e27fc40384d32452564c3809507140e096c357841b16b110162388479241627fa1acca1714361f340d789f5088e1ffc4e092f101b60e8c0168019004200ac4368a1f14160b0c4f982af2e2a27fc1ac89f713ce1254238849113de09e422589fa86b315f400c835886db00b400c802100560e34501886d143e282c50b84e3088e1f343ff89c125e20b0cb9282af13e50d6625089fd23a10bb63c180da83e7155c9cd41a3943606bc4fa80db005a0064010802b0f06285c22392d91382270c4e692f112b224ec3038c2d141607cc4368a1f058627cc0d189ff2e2a0abe33b867d273228220d1ca1b01b621b450f8db7054606bc1d1852d08e2068c6e3925f248e11aa0d1c4eb003200ac225928907ee149c13c87eb0346058a0f9c02d005600640108a0b054606bc4fa8a17088e286c1d18a0310ea48644f9932913fe0abc701848d03e627da157c2a322f2141c13589ef080a12a44fb82af13f507ce2be80191036129c23580c506b9036e06d887a82ef0b343af40db8afa163c06d81f309661ccc24f802b0b1a12d40ea8e3302ee0e8c28e89ef223e3ee40ee90d483e707cc06d844b07b206bc1d185310a4e109c52592350fd239c20f9c0db08960db40f98177074615f400c80c705da27da0f9c1af01b60d64225836d02ee0e8c0f9835d13ea286c4fc82a305c230b450b41f381b60d6422581770afa49b41fb83fb03e60a8c3e589f928ea285a1acc0db08960d621b6c58f0afa1cb4a89873286b305dc06d81af0a6227d450d8871142e4d8c3ac8c2d0e0a0a8c65841f3835e27d20bbc1af13ea286c06d81af141a112c1d1858f0b1a15f4509836d072a13a44fb8d3d0966544c3968177231e27fc24289ef2e1619aa0bbc57d003249d41ac81f30189036e0bb8a1b266206bc50689f51426285c4fd974f072a270c4fb895901b6128438f89fe81b7285c50d89fb01b62ef49058a1f0a17201491d40db82ee06bc4fa8a13072a27dc506836d09d227ec50d83a30b1e00842c2847124be11fc4ff920b13fa039406d8cf506f905de0d783a31cda4ee415189f51436284c50b89fb26620abc0bb89eb0a1611c492f8e0308fe0a0c27389fe8a1739b49dc82a31426285c50d9331035e27d44fd82af02ee27ac6e689cd127627dc9418447074614c48bc850b0e164afc4398a030eb235144fc52bf8b1a15f425c97168a1706bc4fa8a1b142e37344e192bf13823b040168019004200ac43d8a0b0a2e14749a64177835e27d450d8dcd13824bc430389ed139a24ec4e1890f139226c44fb844713f60e8cada8a050de64f148bc884702ee065c2858a02a78b27ec50d83a30a6214bc238847f13fe0d54365876b251a3f9a9dcc1af13ea286c50b89fb2a122704978860718594e6e2aa8f2aa62b1f4c1f5525f943627ec24989eea36b4c5454e4e7b967a2b442458af69cdb06bc016801905ae163c2be872d0746455c0d78dc793ea27ec1598a0e955f1a044f94a0d93ea284c1cc8a0292af2abc2488ad48e0300842c287008ebf14c4296925e867b14c429783d9067906be0d7939a880b15f400c84ad018a0d5a148d32b1cd906be3af83a3080a30dc2748a1b0522163c2be80190042255c39687330dfe285c04e81af13f6283423884a1177b48ec40389fe941b13a400c8021013a39ec1a9495788a230dc274802112ae38cc6e3852692af0d5c5064455a31e46d4afd9626880b286c151840505920b2c50b89f7177a27ea202ca1b0ebe0a442988455080a255c3ac887292af0a8c4f58a03141e284422087d52426255c4e197a9142d10162c782910afa1cb49e2875f05d60e8c29684052f6a091c8de91f32ffa47aa202c75f0546286c1488531141e10143ac887088ab4f142c782910afa1cb46e0875f07464ee42748454880b1f5439c8a112426285cc088957080a270c96c445585d6163c010858501b64da4af28454a7734f142c782910afa1cb46e0875f05d60e8c01088730fee13dc9dc53c5852217aa9dcc45501b51d7e148875f14354eb68bf836520211d7e010802d003200ac4fc8a131416285c9d687cd1426163c2c287390ebe1be43fe8a051392174c4d88768a75b1f341778a110e821ff44e089c9133e26c4ba88a0f0dfe28149d3c5d30ed10bbe29882eea7370a4443d43eb887a0faa9ccc52f031218da9c3cb4d0cfa2cc29bac4490ffd4dce224844115f54cc63ec87cd15ad39ee2be8019018a38cc1414e3f8e9256c2357c02d003200840158a03141609b44f5429185221abc4368a1e8d5f0a4450d87791c7e139c37e86f70746201435792f91422283c4fc8c610e924cc4ad846af87461aba71fc29108a21bf437b82c110da287c71f8b4316962cf45758b350e6e27044cf92f118c25c54b878ac30cfa2a0c6658b269c7f1bf4148845110da287c40286f7058200b400c80210056284450b8a0f13fe282c26f87371382267c9788c6110aa0b0c4fc867d13e6332c50446af8042161492e86af0ef24da2506c5f913ed1c0666b837c85231de41d180210b0a0a4492e86af26d1117640384d308f21172148ca031cf61de43c186fd0e021bdc1d1802d003200840158a0d143628445028a17141e4cfc22187ff1382267c1be89f905ce13544d996b906ca) (ReplayFast.packedGroup 6 0x2321c0c1c310f20e040e1887a87030e040e18aef30b614c429790af107220cc3f28ac90bd611cc8c7438183862bbc5868b0f0a6214b41ec83db0f6a01645648adf07220e5c2398abb154e1d6495182a312da1c0a0e1c1c310d6070c4378381038602642be802d003200842c2802b0bca2c3c25d83b707b2105c2108ac91b12149c21e8a2b04b609fc1428a6f011a05bc5cb43b783862c4c5868b0f0b1e161426d84f515761d843a1838f07162a4455382ef1ab22c2c56482e72a1227044cf92f10dce1e841db44f583860e042c2857d0bca2c1c58684bb0d2e181c22884f4897702642be8019097a12ec420851d0deb032c4ef4607961a1a5c0e18b070b0a15f42f28381013214c400c852f00421bd226dc1c316262c1c58685850afa17941c080990a620064297802109b61a5c30386f5b14620e441982471b1613d4050852302391a5e29887390e7e485c585460788a2163c298852f0b0a13d441995e51cc113d62748b0f0132362c2938a2b04fe112496c8a6f13821a0497896ba89b7070c5898b0d0b0a15f42f287f10702163c298852d0a5e2aec3b087431cc2397c41c8833048e407c26d82fb05de1c0c35987e118621b7c1938f2e89b72c3c58680990a5a2a4486c984d05c2111c20d84270546149c6c48c6504fe28ac478808b14dd0e060e18099070a0f041d583bb161a2aec54882e12a762b7c26d886b16261d0c1b5c80b2b6224141b541c381322c441c08b0f03860eac1dd86071522249c4e28dcc838713d45888381161e1f3443684ed01321a5c6c48a2b26ea270449181c30a4e1144376870a838702642c6802d00320084015827f050a29bc04681d10386488456f46ed8a6214bc20e841b0c6e217c377469796222c3c3e684710d2e28ac9ba89c30d5f2564415469789ea15f42c6930089eb2c441c08b0f10da2c342c2857d0bca13b43fb80990a6213d458587591576192414385e9152237341c782e1138201644f6892300ee181c08f811d25da20dc1234607957602641da851b154e4a142f5d20b15bd13d61c0886d0b0a15f42f284ed09ea19242f4c0990776163c2be8093050e4bb408e811f048e0d4439944f58dc20e04436870a87032c4458380990b1a00640108585162620142f48a910bd61a34582867d0c0e2c2c58788710f9a0f043fe89c125e238fc27a97252e2a2aec53784d115be09fc6e2838116da037429380a10942233a303c5eb16262c1c582867d162220145878871088e1d4496c8abb1382138cc3f45eb96222c4c4028b070bd62c2c5878871088e1d4496c8abb1382138c9788855058619dc9cc8a6e8bd72c445898805160e026458788710f9a0f043fe89c113864bc44ac8e3f05862aec53796fd04fe0e0429384711b6d17a65888b13100a2c1c17d84510bd22c341609269161e1f342f5860713824bc471f82c31576332c5374607aa124dd45648a2b030200722f5cb0f0f9a2c1433e93a5100a026471f84f510a22aec537873919a117a63b2887089eb13943429724896f1c2c1bc86ed06f9129e3938176894b2c6c24acb0f0a6a2cea242c2c90dbd104e164896c874711ccab640db87b21f943e440998132280c06d883f01b6104c3338a070a6214bc41d8831074627ec21b848508e627fc1ed84b1251a1f244f98a1f0ff628244bc8a16890b036c421918e8827036c4f78843107e0e8c4fd8489231d101656d867d15990e8e06d88311076210c298852f07b21f2420f8c6f0746186c6fa43a38b1a15f4aaa923c86db2cfc90e8ae4855f199ca8487ff0fa22b2a13ecaed08ea2ad212fc4d909a62bb20d1c5310a5a1c9436f40c1939a4b6204cc25f01b600b400c80210056281c0d1825b055e0304ba992bd10d627ac09d8a1f142e21bc2248a13141609f44608a090c7228142e9809925b10306016802b0032008406d81a3141627ec12d886b143e09f4060836c855f036c157857d00320e8c0628471096e12ec4fd89f7109617e415192a3142d068e06d825f140e1f8c15788430a6214bc41883eb0f92105c0d143eb883e10ac29342af8032097c06d858f0b1a14c4016852f00421614015838510de21ac5ad8a071416287c50987e304fa20c43e487f92bca4c4c15743a78fc642ba1d1c0db04be199c503436daa12285a0a4c14914a50d6620982ed9d82266212fc25f01b600b400c8021005621bc4358a13143e282c50b84470fa209f499283f513f227fc27484a4855f3f9c756427d855e2aba12fc5ff01b600b400c8021005627d4228825f10d60bbc1768a131fce17ac5058a170fa21ff44e089c9133e4bc44d88359141e1f8437f80db005a00ac00c8021141621ac7f385310a5a14bc50285d31d4a3a8c3b691ed0c82192c41988390f920e1462e8e470302091c40a84eb04fa09e4a0f435985de284406d886b143e00842c28c61136627e420783a709d24be442b82af01c90bb643780da84bf036c43789f508a217fc2c7858d0afa14b401680190a5e00842c2802b142648d412f875b0dea1be42f49299140a282c2e98e7924461904325869713a1097e43580da835f2cac5988acf0f9e0faa0d1c4210a4d036e0d7928301b6068c0d789f514360db44fc82ed005a0064010802b142e111c3e687ff1386272c4e68959131a24ec1ac8a03074627bc247825f13e613d4505875310ea09ac414869d100619dc43343a3835e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc12d826704da2a0c6b38a36847b110c4348385241e2acc11e9731108e0acc09d8a9d04ee141426a84d31586070c57542778132096c1368b6f146d08f61e8899f08860264010858508e21404244847314be2bac40d81c308d62b0c54180eb071a2a7437b8b4305ce346c4d98a3706ca0a047f941cd858202340e68aff074e0ebc72741cd95ea023457d87ef0292026441187cd047a2bdc29a873715e2270c4e589cd12b222240e68add04f65d2c3f59741154a11c46dd829114ea057c13b8a291a9629b49b981a11a320bfc547423d8f9a208c3fe89c312b208f40e6c81b09e620ac238846882930b042c6857d0a6214bc0a48afb039a0ebc57f87cd0ffa270c4ac823d251a0c3e3f3866a847b2bfc3e68add047a5d042538e4c847b2b1c38f8adc839b052457a808d15f60b0404c85310a5e2bdc29a87cf15e20e9c57f87790e6e270c4e58959111207343f5830f251a2b74ba58aa52e8211c46dd975304ee057cc008a2914da2a3c03c93730341073657a82c10a6a2bc41d38737139626344e18959121e2bfc3fb8099158e09ec0e6843d2e9a13cca1c8aa5077208f2187c2c1074e2bfc57d87cf0a6214bc3f5928d15ba5d2c55297410523026401584711b765d4c0af80bf23c24d3c32441cd85820e9c57f8af50b1a1614563827b103613cca1c882b08e2124c9c58a47039a29b434782650c7628a213dcac715ba0a4463c41c38132206c9059723177236d20a4c08d013214c429781c304b621a413d8b31166a110c3e681490ef22cac3ff8535139a2c5449d932915c64a343f58acf09163a346a28a95157e0efc17597e082932cc44348b350f9a110c16087f701320dfc3ff8b1513862734487893b26522b8c40d84f3067a2b3c24597332b3e140c6a28149145e135c55f8a7701ba0734b94427b84f6070c1338a7f04da28cc0be826b14ba096c27c80990f221e0c3c7824713be07fc127427b838609b4133826b011a0b04434825b0fee0264298852f08864b644e489cd11ee24ec13d8381076e13e41ec885b0f921fac3f387910f061e3c12389df023a01dc04c802d00321924a7d809305ba0b5c1879151147602fc15a43d989f21e443c1878f048e095c0be8648876f110c434858d0b0a2a0c347932914d21de4a1c4381a69e18ec511427b811a110c96c89cd1276272c4c689c312b227044cf81c304ce21a4297827b0de20e043f48641269e27445418a7114f6299c33b848b0d36140c9148555081e1e84374438185821fdc298852f0f92216cb32427b811a21a40e182670c0e49aa0e1c2c1011a070c598844304f60dfc58a87d10ffe273449d8380875f1f8485743818a0e142423884d324162b8a1bfcb31088614c429783a70fce2cd494687cd15c61ffc95a932884f72cc422182c1165614d43e78b15074e4dac3ff840f09ae13544e08a77157e267c9a7875116420dfc59641c390d2070c21f844326e610dc54d8b4b14662b5c0e98ae9100e11e4283893512b248a458d9599058e0b2c558974b1675074e3fb85310a5e206c946833d0fd612920e1c8690386141c90c850908e2135426981d31586299455c848f103611ac52041d3811a21a40e185070a12134c0e992d913962634268921905821fdc04c8753075e08f4a1c8a69269e3714324423d8cee1a7c2aa855b22363ca411e937b219d074e23890d08387023449b89a3138a23d496c81c3011a2cec29881d316821bdc3ac8a9b0f221e0c3c78ac11026156c8e441d384f6155cb5e81d284f7349c0e9ca9b01320efc3c1878f048e4b0456082e72d7215548e441c3926e271496c8939131a23d43788b410dfa2a6c171830f0ab61a82046cb0703862bbc1c081d3161e110c13d886916220edcba3802d0032008401593290a0e486456f8471091e29bc40d846b01190ede5888aef161e110c0168019004200ac1358267011a29bc27c92d9139a24ec9948adf1036356a13dcaef160e2c3c221802d00320084015887504f609ac133826d011a29bc515955509622b241578adf256a265a13dcb1309b22c1c5878443058214c42978509126e2714b168b0304f60edc3fd88330f2245e21dbc93325e224dc4e28b0f160a19f43cb87fe84f70f641db41d383860e040e98aef160e2c3c2218869162213d42f592d9139a24ec34b827b14de566c238848b2ea62b2213dc1c315de0e040e9886909ea17ac2c6857d0ce205f404c827b02b2136a34bc099005a0064010802b04b609ac133808d14de05640be84dbacfa2a441c684da8bd72c3c5778443160e2c0cb1689cb131a17ac1338a6f0c0f4d3c32045eb960e14bc34e86772cc913d63258aef10d22c44298852f09ea122c23c8ac915be1fac94644f5960e2c3c5778869162228ac13680992b2a315c53784db97722aea0e9c2c115de2c1c58984d9161e21d422184db09ea28ac13681d289eb2c1c58980990b1a14c401680190a5e00842c2802b09ea2c0c333863b011a1a34582826b0cfa1e6c8c68a6f106609ec6f844f5888613640168019004200acb168b7713822734046893b2b3a099c53784b120ca2b7a26dcb13161e110c160858d0a5e16141db83d9160658b44e08ec127425554564847315be12c43498a6f13a2515c58243d988e200b400c80210056199cba9808d09122b221dbc531005a006429780210056192c3f18be70f92205456f84770cce) (q (ReplayFast.packedGroup 6 0xebc02c80cf011a0ebc1ed8ae90fee203c19e8ad7168e1f842be85310a5a161443585e516622bec2e98399072e11cc8c58a9b1562210424240dd81ba4b5a065c149019e02342c6857d0b0a179443d84ed01962d2459a85d302be08f45a587d32a12270c487843d08e20f9c43d85850afa179455992a5153a17a40ab415f89da462c720837f01320ed46c48019004207c2065c0cf10f613b42c2857d0bca05240468099003200840658b312a12270c487815f03860ed46c48a2f039e124c529929303a5073e19986b30132462c6d7855506fe028c05f8fbc8387163c2be8733155612448c7415f88e20dfc2518c7915c5032e0a480cf10f616142be85e503862d1c21e92d9138625640af851b0a3a073c04c858f0afa006439989df0196128c38f8ae682bf033c0e18b47029210f496c89cb111221ec1f0858f0afa057c118873312ae463a118c08d0ab6033c2768099076a362451881a114fa09fc29383b10e161bb432441c3819e16142be85e5029202342e981c30462462c23f90d0846321ec2c6857d0a361474118823d897219c2118c0990b1e15f400c87332c56277a0e1c149011a54244e185d302be25640e141cf89720dfa0e1c4711055055e151887b0b1e14c41bf84b902ae28e20afc0cf10f613b42c2857d0bca052404c80190042462c249847f1c820ed46c4815f03e229120afc5310a5e4a340abc7e70c950526067808d0b1e15f4298852f0b0a055c0af84ed0bca052456a9331159e2b5c2e987fd1392270c4e589b112b226340e1918b039e1ccc55084830ede2b1419a928d0da645c20e7c099003200841da8d89144a073c52181f1850a074e05f83b10142047a0e7c2690d41070e0e184b90942290c1508ac48387147428d84710132163c2be80190e66277c06588270946201c56241498b0a033c2be815f0bca1fdc04c858f00320cf442d88590292112c3f492892a260b2c0e190d91d0610b400e8648839b106c22690d882bf033c43d4157819e1fdc2988b4916962b6419e815715fe217442c844302be11c40e6875905de2b0c54e83911a8a4ad4ba441cd88e22d2c2218b490b1e15f45a181c302ee4b6c385936915860e443a08d45136a1daa0afc15f0386544c226870a83871fa42c7853114720b2c385415f8fee0cf442c8aff10362bac5a485310eb21bbc1778ac308360e44a8983c51c9a45e20abc7f7067a206c57587e9019e2d245a585310896055c23892892a260a8c1658ab3153a1c2c24083950eb2297c561970b18c62c720abc0cf1692023404c858f0afa00642c28b350bca174c8c581498a36147425984b50e661bd2067c86d039a08f40ab848b08f2033c56b81d315d1033e046823d039a055c2458479091e0acc24681490a0213f427f847110d21d940af932b154210fc40d84f3244211ac0e189c1037e299c55b899f11aa0e3406791b50dee2b4c17381cf13661bf473d41cf8e72092c118886682bf1f3416087f70a6214bc0f887ff13823b040e787eb02be5d4c3e483fb10b609ea0f8c7f70a5a0cf440d8277059a2a8a0e7c7cd011a14bc59c83bf103611ac93581f10a6a073cbaa867713a22c8a0f8c81b08d648841c280990042161455480bf03862af4075838d15266004163921103e21e2408d42b38fee14c42978a43148a206c946833d0fd60a420abc381047a055c99881cd02920e143fb85310a5e0fa422e8b3115ae0edc574928d0fce2cec21b8477056620aa21bc4f31036073426b8d5b14fd0ede2698469167611dcba082b3886e02644ec89db122224ec5b88505076e0a8c159825b14664f9c54d4477886e04ec0ac97571466243c49a83b688d30b04298852d0a5e1f9c3e4827705462dc444589db2e81117611e81572662073422187ff13861abc11e443fae862b5a1f4c57d0b1a4e0a13bc783248d055e11e808d058207340a48157070209dc59c843f1636110c3e687ff13822734491893b08ba0efc40d83e8887f023424a87d108861ffc4e089c3139a248c4ac893b08ba48a41df880307d312a4235926b07b3099cacd43bf95c214d457242778fee14c429787eb251a1f24401885d10b209dc3f58385005a00645988ae91676134c3ea882913b624ec1db8a3314ea566425f8ce515624da41c48ac0876f4dcc3d1438190d20dfe2c687b28523293c29a8a5482af21a42c6857d0ce207343fb833d10b2206c42d88030fd208f40a4829106fe055ca7b9713097e2a6c1c98ab086ff2ba42698b31070a14bc519937304da141449a895924522c6c0af97130c922a6c31b838d2a0e2b02148c7f7067a200c13bc443170d08f604681cd10d205243fb8b4b166a110c96c89c11392270c4e6892312aa243c49d823d0de22d0c148837f15d6134c282825b04d6099c1368a5f150628dc27c934f164e15241c08ad9067a200c42d827687030e1404c9731108e0a8c09d93e7153a0e4c1818ab30aba1c9c05f85d113bd0dfe2218869070a1fdc04c85310a5e206c946833d0f961f9c56c8b1d108e0fa45b3813b14be28dc1408b6f153a0e4c1c68ab303862b0a148c86908e20a4457584f318b10a462398e4d094e2b6211ec08d058221a45a58b3508864b644e6893b1386243c4e089230fee14c42978b3d0a6a2c7411e8ad90fd64a343e48aeb1006216c42e827708e211dcba98a5f02be0fec13dc41d111d09de26992fb0a0a) (ReplayFast.packedGroup 6 0x9ac3b081cd07f65fcc0f8426b8afa1614964824705ea0de4274887884bf08c4c51857d0a5a1614c26883900024b2471c423d8856108441c42318462036c04585310a5a21c43f0883f0dbd08c606080cb01b6022c367832703e321e404c857d0b0a17941238b7921a60472060c38500b215f4065858f01821ccc41c80993146022c1dd887881830e1402c80cb01b6022c298852f04d607c411e87e90ebe628c38582a30f92200c1188873078a205490b873904be111c060893b11f64eac13b840f16022ad413e832284ef111c9d5840f19d1097e5a68afb15622ba412f847510a64bcc191423181b607c411e87e9070a0164298852f011609acc5187c910061d7c151870b011a02642c780190042161401583ab0ec21bbc21682dd003a02849558b45169a2b04519874313ca01e42aa8f4083e3022c06d826b070a0164065808d0132163c298852f0b0a07c454d8a9f15321fa4c51870b0f9209dc43983ab0ec22a243a1823084ef200c54c838501322054546827707562a5454485d313c909de26f8a87070a14c41e28a8f242e110c23a87392e3e140a135c0990a6214b41dd88730fc20c8436f41f18a5a00b400c8a8705a22a6c545984d153a12440f8423d8196022c296802d00320bec168984d10e1032e045887901b614c406587e10a5a1cac36f82c93146022c04c858f0afa16141da85e5048e08f486c8761246a12da11ec5310a5e108cb7041c38116070c43842318afa1614964823083e32a7454f850b1515070e04581c310f1068612380990afa277c08e96e506960c9c0d041c38afa161428d85e509750686261927e81bb0d9401f949a81b7036c3c7858501b615f42f240db81b6022c04685310a5e06843f180dd038621e4160815ba9625b8206ec0dd02b602620e7c7e30a6214bcb7040dd81b606843f185310a5e5b8404580990b1e1614160870d019e024c3b08059070a108c212808b0b1a14bc2c281cf01ba02620adc7f902b62f9a0e1c08b034220fc04c858f0b0a21bc38680cf077608f20d0c1a10116036c04c858d0a6200b400c858510e221d41e087830ef2091c13581c300ee07c431d80930d1a1c2499d86ef085a0b7400e82d704ee09ec13c8b3b16462cf454b933514f109ee56c8ad7159e2a2c533933f05862774ba742798fba09e454e8a9b152a298c9d282c284f310e41864277969a2cfc56d9167153d092e1258b3716522a12125c24b14ee19f4539424b8d021a1459041f1811621d4438826b03e2022c43a887103421e0c135824b0a1a463a135c0990b1a15f44f8424b811621d404c887107821e0c228858d13be149c10a87b2847b091c9668760846348142aa91fe83e3006401080a130fa070a0d0c1a108e2022c06d80990b1a006429780210b0a21c443a82c10782070c1bf81d30142114429382790852073a0e9c0991b12186452541cf8d26223a0e1c099023e04743c180f28343022c0afc0990b1a15f44f8887481b7022c06d84a5011a49c43e68b1f0ffa270c4ac88051049036e06d808b0a5e599404c858d0b0a25bc34940db894a023406d886f1c9e110c59c82c101162c7c2c6852f0b0a052441c864b0c82274433b869302be09ac148955509620abc1e783be82bf44cc2aa878f226d05263fd864081b7022c58f84a5011a163c2c28b1901960524727844309b2033c39c95e50ec2057c29a97a91382270c978890f10a6200c40580db077e2b2c257920f1551057e26c8443162e278c4e092f110a60db440184af01b62ab45688397090e55b20a4c0cb011616142be85e50132163c0678761075612ec6c5864a819f1c341778702819721c4045c08b019e05242be85850bca074c43d84ed0bd2192a045c0cb0b1e033c2be81490e5a1fdc04685310a5e16142f2887b02be13b40e7824703a611442f4870306261d64177873910b21f243e587eb0386192403b818903422cc45978acf157e29dc51787ef0ffa0f4421e89c11392022c4d887690ed615541b09030834307c45a38ad714fe28cc9d3843b034223144d741f18ffa27244e589b111124e9c5188a7d089206820e9c0cb019e1c320e7c0cf029221ec06596530131070e0e185570aaa3d120e1cf3f0ab647da0abd37b0e1905260a480cb019e1fdc046857d0a6214bc2c285e502ae057c1d3883316322ce42e9918b08e6482c1df415f8b0a033c2be85e501960234298852d0a5e1094211870d0e061bbc42f863702be00345a887c282bf023404c8e870aae3434049864882af05243fb880f01b6032c067808d0a622b4456a853515960e9c02c83910e061d6455b41498fee203c06d814910d62b1a06dc5310a5e036a0a4c0cb011a05241d3886b1c9d052604680cf019615f42c283db10d6179457a8add15f2393c2e9815e8197033c0658157029221ac57c414981960ebc1ed80cf02ae2b9c3fb880f067a2b540a4857d0b0a11cc00085e50385055e067814901960ebc02c87f7101e0cf43f0857d0a6214b42c2815707320e5c2f28001039e2a842098a8a839f023474385571a1a266c210842507b63a1c6ce85571a1a070c23983e325622a320e1c7e10a6214b4951918b0546210436f415782ae0234067814901960ebc1ed87f7101e0cf42be852f0b0a2b1c56e95091396179457a898d0ba6057c32089d10cee1a6a0afc6671086291c23e918a82af21ac06541498196))) (q (ReplayFast.packedGroup 6 0x161496491e31cea059c9a080cf005a1924015885b106221c2015c52d004e449c04c858d0a5e00842c2802b273218dc8f2841d08521a645178a7714ae088c10e902721b603ac0eb84650756149a016c52d0126009c06791271cea059c9a0857d0b0a4b248f180990c7600b40d7808d05de47a48f28699165e2cb43b38741236e0ea455f40cf804e14b40498e7502ce073c0d140938afa161406785e5004e14b4049802d07ba433c0e1402d8e1a1f9c385857d0b0a179431d81670b1e1634298802d003214bc9a0808d035e436490b842d0836109ca1f801d02b206d40e787b310e24a340d081d309720b4451c41d381320a1c01581d3020647820d0c099050e15f41c1933b2fa603dc0e9415981320a1c31d9341011a1634298852f0042161401581bd02b20684075838303f2075432a928d10e1068604c811d241a045a049c57d0b0a033c2f281670132163c29780930386068415f8839076621ec3968821050e362441b811e834315f42c280cf0bca026404981a0835f0264298852f0b0a21640d789bd1066362c43c41a1804e14b479d855923d5033e2be85850bca009c2969195019e15640d041c3804e14b43e18e78819f15f42c285e502ce009c04c858d0a6214b400c852f004200ac05095ed244e0cbc1968619019e1b7c85c93410c3620e415f87b3034621ec4388d49017e12e440d91e0819f009c2be85850bca059c04c858d0a5a14bc0678703038607c431b933310be1a4c275827f07ba488a0f8c425039d070e29781af26c2070c9a041af90b24d7a0d1c09906fe0a1443d41a1804e14b478e416782b614b40138e770fee1fe43fd80990c36616c4388be70cce3664421828714a239940f48dea82b72c34013858f0a5a16143fc87f72bca2c2c589873f1d09025e013852d2171009e013809681b716bc16f953f0a9d009e01380990bc61e0c2b881a10f22056c10581ae812f025c43d80970b1a15f4338809901b60f040138783050a056a06dc0db012e02642c7857d004e21c40d782852e1607c439681670346056a0f8c0db004e02640d7970b050a025c0f883b5017e08c604c857d0b0a4b2479941f18fce163c298802d003228e437f82d0835f163404b87b283470eec1d5987b231e482c721416781320ed425c965c82bf216c967415b813215f42c292c904d5038604c858f0afa0f041da873281b7025c065c58d0afa19aa060c41d26e1025e04b856b004d025e065809710f203843c180c10342082c1184097812e21bc06d409781c212f404c8285004e025c1dd84511cd608f429340db81c212f404c828501b60e141f5815b047a07c441c415b8132038414280db070a09ac01340db81c212f404c8285004e016406d83eb107209aa06dc83f0a2202641da80cb00b2038414280270a6214b406d815b01e6057c0b387e10dbe49fca2792bc82cf163c2c2809907561d841da8531005a006429782d531021bbc216863718b6092c8b9415f813203cc2c2858d0d261a3431a86392af2093a0adc5210a221614065809907560ed407084bd050a009c2c6802d00320084015815b26261a4c34688bb031218f417c86390de60b54692966b022e059c4ad821682b702641da80db075603841428027004216140ad939902bd036e15180db2cd60ad20adc15b01320ed407081a30c8a555492a917282b716140658099075614841da80e1050a00840ad80f701d64e640d1864504be05f4aaa81bd24aa04ec06d82b5035e4c54202425fa70e2c920d1c66701c1056e04c80e1050a056c01340e1819602642c6802b034620fc12f887904ee0e1490683bb0756146ca86953b077a298452c8a4101c229143a184e306d509de0d18027013220fc135c5711cd5097e41f81a3018208c604c87911cd507c620b8059070a149a0e1c4250c6d068e04c81a30202006408380ef00564e84a74858d0196161401386390d1a17fc2a98831107e070c0f8825f0a6e08c472c8e57265a35b212fc58d0b0a1a347458d7b1d3214dc659824a846314dc1188c391b0908c66858cef265a344a0f8c039008633ca0e1c5311b824b0a0d1c0c10132068c41f852516f1068e0658879107e068604c879116f105de3a485f1114d057e075815b8ae2045a06dc5310a5a37ea065c83b0196370485740cb8fee057441c40c18ae2009a046c58d0b0a216c346408b8d9e20ba013c0990afa006401080db01821e4401387250dfa1e3c0458177011a028406595550de9022e045808d0197030406d86fd219d023606080db0f22009c29887e10f1e0b04046852f02b5022e06080db0f22009c39285310fc21bf40d1802d00320b443c782470ef21bc416080990b1a14bc010802b13be068405f950d06fa49dc93c808b08565b82045c0c101b61e4401387250dfa006401080990f1e39ac05082470582022c2c68585005653ec0d587fb2626507c1258ea8804f15f42c292c901821e0c04c808b01b6009c0af80cb0032277c2c6857d0a6214b401681c305a20c3c36f41c3813202fc1bf40278196036c045808d0132006401380210056070c0bb875f03e21ec4a5880a1219e4a1c4ef86b130dd07c606d81c30ebe05dc3f480c10582022c04c802110ea292c24f844b1b12149c91390d316f1070e3c180c08197030437e80da8183022c43880cb0b1e08c406d87e104be49fc30a870b0182070c04580210b0a) (q (ReplayFast.packedGroup 6 0x31349968f88835f1c543c385cd0f4e57940d741a1847a009c01b81d3221e16bc2ac81a11f020ad415893171bae227480d82b3aee20aca158c2b50ab23e0401285d100ee045c3c383331fe60ac4366910c856b1564bb882b485870beca3f42b1806e01842ac872f0586406c448807f05f60f1c1e6835f10d6585c456894f2f2a1cfc5cd82b117c10b0e01b96c9172a0ac45ef42b59f1a009489742b39e9e00947fc423da9fa08f488a42af874a19b492993dd2c02480a150c03712c625844b2894104aa14e429b807f05520b9214ac1e3011d08f60e983490d1200640e983490f0e16a40138037221e16bc2ac800d03420a5415085d9055e406c49f97c70d6614e46f5823c855f00641a4956b0f0e01842d78559001a37e4897905d055e1acc2c994670a7230c40ec81ff127e4cb417d90a9246248bc4a5913d0aea48dcade85ef04320d7c3148d632d66119a157cdf9001a3202150c0a9006e01842d785590a56258c4b08965128248c44a5817d04aa48dca8b97952b7a01fc17384e102f21fcc1828415124226044d482a10e8e239c2fa86830c590a8689786950a710a5600c800d1ac25f1c11ec83f05420afa0f8c67f2b79009e0f880272a92074a0d0c1d30342445a013c23d1efe443c6e98dd103a60e140138ff120c60ccc0f8800d220a37544af4027847a3dfc0f881d3221e068488391050f4e0c943708333004d08f611e81f1a21a07c488a421d8b2a16044b341f183e23c440e941f183e2074c8878559001a37547bf8025220a06843c391070f4e06be37581ae83e30a5489681d321ee0d0402890ed215216a426281d9136e03c4ab58295015a443c0f8821c84d7195c4b385c9262507c63b280390ab200346fb905b1ff6049451f913b12ce07c489f421d807202ac028826b043907c60f881cf8642073a150c59310590a560e9828721ed0a462d785592f7a56ec0e582d92d921a8c3ed896505c60954ac1844525d50a1e02885ab06921e1ca0d83212d5a194a0e9c1d3222909fe32b940a84fb55ac31282112a5a4d920e9c1d3221109ee1a9957c84bf16f43d541d383a6443c6238f81288e074c12f910e84ef00646f585590b5e252cade92310b4e00343b889d3225619fc22f8c810f8e3fe212fc02d1126250418180370ab25b243b2910d0a721c4c29b41d3a21e074c87c825f27ae446212fd0f904be3e0c13b8765196909de01980610b5e15644df96c90f4a271cbde896312ca555c17d833303b21acc4a082551a42413a12fd0f9049f0d3c36797c6843b01842d785590a5626fcb6497bd12c60bec359955883a7097c887821d03a600cc01a8f7f295a3d720e9d10f04be087412793d7107e074a127c55904624f5c7bf421d84ee08742d785590d9e093c3b281f304f31c54a2641f38ece1d940f98c3b1f19093e10e80610b5e15644df896112ca252c12a95bd00fa18a40c78231049e3e1213bc0610ab243f47bf816101f2227444f946f2bd637249a241d38eca074c38a88d084bf443ca23855904ee097c3b28767107e09e41a7968c84f309dc0068dd521fa441c38a83ad0d661afc29c81af18723fc213bc039006a43f4614905284bf26fc4b180610a565b2417d825f00a20d3cab590ed215202ac1a780510d9e0b5414a887f04d70494826425f8ab216bc4df8961129656f4030896504aa01f40c7862921fa093eab795ba84975ef4c0995ba847b5df487b423181f21e9210ec03300723e120fbc2ff184907ce89781a31f0907c635981d78a72406c49f41d5860638120e9d1070ece43e20e7c2d50d5a1c120e1c5af0ab2072cbde95bb05b225844b287db0d460b8c4a582550d76604467d92eb132605c417641af80321c542e680af0b4e1f1c9cb41a381f2408a0d0c5d100b6443a0c3c0f71e023c1a0c0c0f50bc105f61ea83d710f9059e973902a82c303e4b0c4153842255ac056865d02a5056ebee812882a70064098804f03ee07445eb82570cb205f40c3949307f205820a7c1f32382156c794400382a6000c0a741598c5215acb8140e18f7614e2067c8b32679032e87b8afd20be186c87b965521622bf482f914b0b4e52bc42597de81330d4c985409782361eb408f408d8dbe158c2d093d924061844336402f80320bc417b802e805b15646ff402b83ba51244804027af2a621498b401980561e0c0158027003202642c7857d011a1ccc05f887b01c200b2046c83f005500b61428230804f14b40139199107e0dfa015c0272249008610a9716803b156475e40198032009c296878323310066015858d0afa05242c285e5003a0064335401d805a00ac013852d03862d541ee4019805614bc00c93410fc2190432589d1030211642c6858510f21a4c22984eb062500662978531106620e43d7880f0056026429680190a5e0084320864b10f227440c08e4708a60a1c00e8d8b09d6149c1dd83b5063a1a9a016c02b0afa14bc2c28b0302b6023458787d10bca025c9a08641005a274485788150cee2c4c1fa8ade811b20ec016c0cb0057009c2c7857d0a5a00ac01687cb0fc61f9c3f5862116222c3c3968b09159210f43ff89c91386424c4ae89590d7a1ae41f187a1104d00b6046809702ce00b49a0409388924b62046c57d0b0a1792016c61b106200ac588858d0f6614c42978b0f10f621c46c1928d1592287456f402b8c32009c29680930afa) (ReplayFast.packedGroup 6 0x47c221fc83f0b520d243c58e370e66512cab4866a882b01142aa85af073a003420a8459087e1a64022883f0f06512c64086b32f7a1d9c8c04459907e16a421f86991e9640e43c184538ae2011c9a180ed10f64d6450a8451924a0ec221fc555107e0b7c4b189410a6e14e42ff86b30f0635ba20ac0450aaa018420a843d0d320ebc0e596490eca39643728c81210a1accb3d443d8aaa16bc16f8d1d12c625840c796ae882b607420b42dd882a10e4a7e82dd1e7910ee6a687672dc510e6a2391be882f00dc03085590b5e347406d82df032e258c4b08965075e25044a5825514425a84ade807f0d6e25d220aced725ce40ba071c8451d4103061ce85d129fa108c06094e5082a038c34c8437082d038e802805b22e903061ce842329fa16a4056800d0ba220fc3c1944b10e221ec3728c8109da1acca338867042a07fc14187bf0182149c12982bf070218dc20d80bf0b9e57b4324837b0aa6038c02e91431e12234cb0e9769032e41aa21bc0610ab216bc01c82df01b634744b18961032e25044a596a10a7215343ed94d2884700340af44179d96016c78b4415a2ca016c801415f907e55043c1944b10e2182c0af8c80882703dc7d0440f88960fda202d02d01ee46f21f4c5d107d10fe6023902d1d025a7a1fad03b098e47ca1f4d199098e40521f3d007098e458a094c00b02510c960988bd706490f76a68905e87b753447ef43d7a9a2429a1ead0872a3246f21e7c5c92bce4c4a1e6c19726f10f1e76a83c580b63d321e0c05b235d0efe2aa806100723474bca807f24fa14e2043d2e904ca021a1ded51712f622b44a795c2876f5a8429c802d1b2e22421dac0152a6109e61a48278876748c44a5901b246e018c33a963f05ce56321d7c03900c215542d7896312c225944a0894b04aa5a8429c95bd2f2e529c35b988e875b406c44843ab8dd61ea216ed3e31d0a011c2d5857101da01acc07935926865e4404e90950636352c8eb94fb0a020f8c4928baa831b01ac2b897f313760c6c006818d05b905fe2e695e5008e03b40bf4301989e02fc5d64191866a14040f483e32dde4e149a9849704ea127418082e109c2201c0c8417582ea21f21d4c84b0e590e76013910e812f172c035800d0ba20bec197831b073a53b41af809701c90e9e3be870c85bb53c416e42c98daa5842013c2c9004d006600c8572874b006463b41838032060a1ccc01916d5024600c8090872f006492843838032274a1c0c0190aed0dfe00c93a886db00646c3436b80324bf21a5c01910210cf600c957e864b00646de43238032492a189c0190b2d0bb62b3947285bb00342e894ed13090b5642c9816856715c43854231909607ca013d11505ba009c176884b221a07ce0f983331afa57ac47f87650bfe4f3a0f9c0d112c6072c3b28da4830f0d34b464027a21a0b5415980270ba20b740f981871e0a131c1384187830e1c542d3941a830f155401385d1030e00920f9d1151dfa07cc189823122f2413c19181ed025a3fd2189c23122f20c8c1898ff4864708c46f0800d28ed08c638a803f0aaa03e411888830eca1eea18ec32705e2046cb6a41f3807e155488485af03e608c2178c06b2ce90b5688682d5063a0acc0138f8106463bec87d904b01ee07b417841cd839a0fda13dc0190ee2169c928859304f50c7688682d5004e0b7418e832386460be478243238aaa01b40138eff067615546218d7c863b3bec87d80f71fe20c4e09681e51ca642a217cc55500d90bc60968ff085bb0acc7c042d585660d4c2d78f812212443488a803f01f215548118883222e1acc2d3942a85670acc0138efd29ca4452159c2c905650b463b382f88567443c2d482dd05a2593c0ec96c521520acc16a8ff305e2445217bd5d728a90bc600c80ad24ce274c38a910d21ee0bdc02282f0861f0bbc5d6430da46e0cb4c4142c78b6a0b1a16ec2dd02060b4217fd4dd257220c4961866c85bb0acc2e8811d008e0b7450a911485f30d94ac742dd8566174408e92e705ba443a177c3ff18be186432542dd85aa0b7488a910d2d5a0bba17bc1cb12c247d488942ef80321c5405689d321ee011417782f18eca1554889932d01c10bbe00c80450b5e155405689d300ce1ce40e58d152f7a25846cb923123aa036c91b82190dc2444c1af94550ee21d74854920b2f590bb62aa910c85bb0acc7f942d5856636cc7f99117221a443c88482c7a41222cc1e942b3804e509416382d10b9a4c9c16a82b300d64ebc0068ddb24850b56163800d0ba20acc16882d500325b142e6932728a602b44e9825308620ac216bc81f08d90b56123910c85a3009c77e42c7858e0b260138efd27c64452163c2b324ca16a46d980271dfa443c8849115222e443482680472d8a01acb2792672f220f4c02190a903b243dc8858963024a0f8c041814b0ae2364a159c02705650ad63c1944c856703b477e42b180321c542d592510ee2164ca264279aefe00442e680f10efa2f0406385812bc909de2d487ec804f009c88a423dab7a159430b86d883a7252c12a81a1ab7a01f42b28da081cf25340738950804f08f401381d3221e1564006878703421c54be081af04f2009415897710e2a00dc2d7855922420cec66d8a19113a09dc2c5947a856315641594279847a00340e981a1035e1e1c7a79771047a009c01b910f0ab23e1413c86b30a72)))) (q (q (ReplayFast.packedGroup 6 0x31606693370c364dfc128956b0422499409d87390ba201dc08e838506920ee41a2918f018a0c3c10d81df184e3084302973b12e5031606685d100ee04741a4855900ce051c7139172817b0e7400680bd018a03840bf81cd08fa17542e692e70ae20fe20e6c39d015a0e0c00694fd07821dc46bb902b1fb23b4434c80470ae2285481083e30d123204a3382ef017e2eba0bfc39d017a03140708477073a003405683830b5253f41e0902b1fb223747f581ff2f250386006817f01c253f40e68e811e764d7481641cda9fa0f0480640e18ab20184070417f8422499402780f118a211f2070c07724ca0e7400685d1023a186c9bf933729fa0f048f790e1237a1a646a6889711c65834bf5918e818b0e7405e800d0aaa073406280e1008a17440bf9015098e3c920bfc5a9015a0e0c1a4827929ca50aca348ed281c302f402285a9015a00342e880e1048e3b546c2857102fe1a6481b877912cd05fe2e88247203a3f7c022855505be258c46689410a6e17fc0bf90372a0255e47f7417fafc60d5424a40e18b5202b400687150ee20e0c0708699055e15c40bf8d7f107e123c9af86bf0dae0b52157c0ad0706344c1588ed281c31dc438a855505be258c4a080e0818b155439c85af082e1a641d781cb057e0e143b589af12fa10fc15780610b5203ccbbf83732b8e00448c780c503b20f9ca53819707c6224c44885430106252c91c95bd024626621f3cdab0c4e428a15fc739082e1a641d781cb0eca01842aa80ad057e0e0c1f38893294e00b484243e7808a2504b5087130a710afe2e88247055f11ac7ef41cd873a186c93282112ad6051c99b821124ca013c30d81cd034b15c40da81a51dc6191a0e6c48518a203c476a41478e7201dc20b86990cde0ebc41d81cb0eca16a433695e7001a0abc24240bd801a53f405e81cd2006382c15840bda9fa16a4056800d0ba2155405e83590946011c1f38571142a1c543b8838329ca05fc80090051ffe3f5428081e90d325da4021896312d62884466892b1282239435982bf0a6e09d43968333028e624a1acc5550e7216bc0308039086e0d6434c82910ed612844d794a7032e25c444988912c3a25044a596a10a9e180c90944a39e2a3b2c67c82b086b315542d78061086e1a6425094a7032e224c44882552c3a25044a589652d42153c2a68603242630941ac8992894341b41c1906a8923452c1c19148838700e40e196c8817b53f42e89265042255ac248848507ce15c40da87150ee23a742408e7d017912461a480f1200d121600685d11cd604741e0c7150ee20ac42e695e4877b140495440c78086019c2aa94a7032e224c448961d2cd225046cb95f480330e7400683c10922031c00c84848193463c1ff81e9110d00660e6848900ce16bc2ac8037003209b4a6394a7032e224c44882552ab6020c80d896504321774130830f03fe03249bc865d267247ba064c1ff0cae55e406481d0861f53f4870426da9fa424a00cc0cd0b5202b42e8861b009e084499b85cf00324664725861c839b53f48b140c787820e740e685550b52452c063826d02064994ae3964f231e41f4180c3e30ae20c3a136c3b303ae01142aa80671c4e16a47a48657266e3b9c1808021231e0f8c0f483bd203622e4494893f0a6e17fcabc94e31df2208c092940524720ab4136849c877b15542d78d15039617fc4b095792462240477c43018aaa475416f821b12c60ef477c40c7873a0f040e6914b0766075c3598045058e15540338e270b52003479691cb008e15c432b9337210e0084250876520360c0449f80c72d2214da250c5550b5e34540e585ff12c255e4918890121a90ef64a093808767075c35b855500ce389c1d782df0396406c448893f294e5e5cb50819504ca0ef21d6c043058e155403394a7075a0a420e6c55500ce389c903865722ee4cdc06d90a7093e1d94010918f07c60ecc7a68571039a0c045d684950206473a1d9c55500ce389c2d794a709260ecc44840218b520082180d18f07c607a40e68300893f15542d78d15039611a46cb8960892b011c3588c69231e0bbcbfb44938aaa019c04394a7187222446cb96a089230f0406680ad001a17441c0c83f02be1e0c10fd44b0b9e21ec247887109da60d41c041d7808a15540eb846881b715540338e27008a475416f80db043e258c4b089412462252c29b8539246e58fc35a82e7133225fc373448f907e512c640448d80b6091a244c5d525ce4662243cd4d112a1172242d4fd23e5120610894bc878b131c1e243c181820f0423b447da9fa40b223bd4fd233111ae022855500c2529c0cb88931a3a020c4a086992d4240dc2ff97e32af2463c9578fee878303042e890150782091a1e2c3c5048d11a62d78555008a5ef220ac5a90829119636691f088bb1d9c18196ee88b34f8c81742dd88a6172c32b82dc88a716a405684398cae172c189441580a61b34a08869085bb1b34afe931328450afeab585a9008e4d0c8768fd5200a54047f140c18b520e7400680c1084620fc21f841508720afc34c94fd0f0640ac2298f38857f00341ce843f057e0b7221cc00d0b5e0e742ac80610872116434c9447232d116600682bf887e20fc2d4878310f621c4a258c8109da1afca338867042a1efc29382bf083602fc377837b17b62f643a08ba2887310fc21c8d4d04aa25942eb8699288e) (q (ReplayFast.packedGroup 6 0x500c792417f9e76040c8de40f382fe0e7404a847d24ca03cc13e8103203a019c7139337239509f623e926501e63b540338e27304105fe02793bf2632025478c416984fe40aa04ac17f08fa55ac10885a9009e02b40008095233218949b286230d920b340b4813327ba392c1d240958032000413e809502fe11f4ab58333009e4c6c8168d8526ca1acc3458077070a401c20a8303112623a400283e1025509f604a807724ca17441c280cd023a05fc23e800104fa4664725868a84fb025403b92650ba20e14066811d02fe11f4ab591990c4a0e14c254095812a11f4792980f20290256066817f070a11f493285a90ba2121c242811d09124664599809504f91226a019162890b4efc792417fa4ca11f4079901502fe122423e85a918725a842ff8211281e0b1c8a58e4b29d646ba0bfc48508fa49940799015277e00341ce847d00ce0b1c71391af02fe46aa24ad3bf003112262d782a30032121c9248893112225044a596a12b7a17fc31481b10c89121e1518019277e1216792847d8422013ca528a15240216a400c931b08ef35c4235cde7144e60ca21fcd6b0fad10ee000842f99fe1f5a215c85f232d108e16f83b7807230e41db4415a03a3b54016900688271744202d17b048e40221fdc66106250ca6636900c85bb00e416c96c90606067214fc5d104f23f4c7e28fb9058e3d62063d4fd018d09ee2e58328810b018401a8197010a246a0e7c6232dfe1b540289365001a1744406834f04f610c420f842b085e43b420a82dd07f60dec12985892b5e03aa063c0510b52031c1a08b692ad643b4143839d039e3c942ac829f2126531c870429f86420a8c21b80870d660a7a0e7c38505463b548168fdf00c200e40cb82912c3a1d940e740c785460e742e88405019a04749329267018e46f48e78f2d075a421a063d199058e429c0638f4c880b093c158901487f315542ac8ed087cf1e0491243b9869a5eba1d9c5551f490e5e2e882471f490b5621b80392d42021c3ed83b285631744157c2472331021604294c484f7359436a805124ce0d3ca52811d2aca1e1c1a18089064219e495e8c6f172239120e7c6b3039d09e61578fc484c300e4510419d807215642d796c905c6092a06dc39d0032036c0c84157a9761dca06dc0db001a055c0ce85af07723f147ac85a125ce53447628f6b0ab200dc0cb955b26f2086449e8fce833b173405785af03ae353c7e285a10c2e4b9c2b294d12d363b142a08f6b0d821b442ac8061002a246c90188912b52252c0ce935483af17342d387150ee206bc1cb95e503ad055e1308f9c81b7155439c800d0ba20ac402280db0d320b5432b85c9262609ec13c85ef093e574c29c85370eca224435986b707660f9c2b89333127a09fc275863502ad0f9e0af8ec487671a642aa80c7295609940ca9517075325ec0bd42d5828e3f3a13dc5cd015e195c1c19313048e0dcc31340db801a0ac402285550e72174416f80db082e258c4a085390d660b5413d81471eb109ee2e684c701ee169c38a87712bca09ea16acec51d6233b42d387150ee206bc13dc72d109609ea158c1471f39075e13d86d70751064600c8fad00320ee40c88019073a0ac47e98f9d07660b1c0eb8ec531563ee2158c0670aaa389c2118faa832306441ce801905623e3c2e883e71fa63d647e28fcf00b64b9c34c8fb91d8a156416a43e780320ee6bb88fa486b31e0c0e642d580c210ea15fd7711f8d064600c8f5300321744157839d00323e3c1588191082600641ce85d1057e016c7d041918aaa0e7400c82b11f1e003416a876708d21ad42aa85af1a2a1f6c1e9896b11ca25a44868963125623341ce835903210ebe3c1848e832317fc2d38d2d1a623eac7b086992a0218047b881912f663e8a1acc00d1a661b9216ac0451fa25da44b188cd128214dc1ac82d51ed90d662ff95011efa0d1632e860885ab354c37242bf9d8e3f4434c841685633e3c15882bf1eb25dc47aa42bf801a0afc973815f1f890afe32b85cb262600342e8815f1fa63b147e2805b0ab201842d086170aca5a6c7dc85410d82121c00a8edb231d0ac600685d104f2057c157c48d1fa509e60af8f5884c35dc47ca4019817a00620d2c4051e7506760ce95bc82ff172432b93130b5202b419e871d0422184c92940e18782091a062c1032c9d02f61ce80bd018a038423b800d028f1dc441f944b028d038603387390b5202b400685330aaa389c070817f01b6011424f8765034a428c75480c71e92011c2b882610bfe182c30c853726aa1a9c49f923128f624042c390f100420cb41aa90ec84c355e432090f10c5205ec48041a58b5202b4135417f80ce155471391730cae1724ae9896103961d9413540e180ce15547138739015a003407081a501b6127c3b280ad070605fc0238571142a463413085ff04f1098602280ad07061c5429b893f246251ec48095170b0e098413282af07c6150a157c5a9208e07fca6042798292073664086d70c1105fe689817e834b02b41c180670aaa389c709877102ff20fc0a3cc8126be1afc36b885925861822070c38300ce15547138739018e0d646d180db0ee239bc04340c5817a03341ce85d1018a051c244861b266e0844932804f01c1051e99b8211009e186c033839d0aaa389c0a381a51e91051e99b821124ca013c30d80cd0ba2038662881a50239) (ReplayFast.packedGroup 6 0x6fc2d485d1049e09b41518b9f023a096c07081d5237a3cb402180ab05210756066824f04da038414385af03aa0a4c16391ae852747cc3b3960b285d07562d4808503fe1d140ea40e18b52013c0709086815719b42ff95f5127e4cb405542879e760b1c7a68d17010a1d140ff865d0b5219b42ff860b0c3257d4191932d1e9109f61db936e84db02140ff865d0b5219c442183552db25432127c08503fe1b7209ec13d10fd05fe3668f2c8157406c0554179a7963b9a063d3cb1e3902ae918894b02f1021604285a904fa02ac1498b69050e3fba055c29304da02ac03b80c704da0e74055808504fa0a4c1278035032e4de42d48001015a5ab46e5817f21e1093e027824f20910a4e00c826d84fa0214aaf90ca815709f4055808504da16a414989b702060b4477c429381560214136801884fb02ac04290be84db4efc1058eef29463be2126d2e7210108fe2d489b7020609320e7c1e307c62d7cb6d83f708960a4a0bfc78112cd02160bf825b0b5202cc06d8051047e073c227979d02064f5c136827d1daa021436a940084fb531c15041cf847e05fc12d80b301b6014405585a9009e073c8438d650daa0a842a385ff010908fe0bf825b0166036c00085a9009e02b411f8b69136e040c13e824f1fbe361476a80c711ba1df44b3903684fb16a412d80b301b626dc0818901115622b44a08255049e09f4a638f2484fb096c05980db0546013c8498ee7018e1ce416a424f84b602cc14380da847f02ac2e8823f080a05fc12d80b3049e036a11fc0ab02fe096c05980db0ba2033448088ad2462253c4b086750dc208fc08e827d237a072c1938765056509f648088ad129e19d437083270d9e308a11fd267230505fea7e839d047e082c9df80ab0b52013c1518051098a529498d8f2d210e46f480e803502fe0a448e58d9b0bfe0a5cafa423f873a08fc17b84c9296508fe1ce827d061e08fc17b955f202a4cbc8d5423f861e19dc17b93192abe004480a823f2efe14943c8943e85ef082c00080ab05ed0c3e0f18125012a02ac0278471041616a4187955f020e452c8d583e31b364d6c5af87e307fd0c3e00082f7a306388c3eb427d809e02ac1ce90712abe41f2117c2151c1902aea7e827d2dfe0a8c11780ab073a16a4027824f231e0c3c17b904921c23fbc1d68493086d0c3e13e824f070a0ac217bc39d01c2275480a40e1809e03847ef422f84fa08bc12790ca85a35ab4063422f815608bc13e8385039e4b9c150c5330ba9073e02985a9294a1b6c1a794110e2a073a13ec0ab003108be0558019070a174411782af001a499c07683c1018d08be055822f0032405405585d1070a499c08e834f00a202b419396ad0d9e15c45c892f726fa536ca2c422f815600341ce80b3019a019c480821b115622b4466894f2c7e18a41179501280e036c32682d10ba209f48d7940b235509f6056827d07060e0213ed6ad235908be05585a90166036c070c04f20fa0bdc1a78dce815702ac0708533061e082c13e80e18156000410593bf070a16a402785d101c23be487090491b96091c7f782c721ea0bfc97782a081c30ca410594a50156000411790b1005a09544b283850ba2430cb2480e1219908be194820b294a02ac000822f054235743eb42a18152018429590c321620b1c1508422865302ac9df8eec84fb1a449ea872b119102aea7e80aa84db14cc027826c8157082c05594a52332082c05594a500a24c6c2d48277235e0b1c80a42778002075672592ef05fd02ae1c285d104ee0abc13b81d501564efc8cc80431e4a452c181827d17a6405213ec0610a560a84211901484ef0754000820b04fa09dc71787d684ef03bcb1883330002082c9df82771c021f5a13bc1250156096c295842f00c200b418182a1112231cc13b899d0d661c3c15a427d8002082c21f83d503aa082c9df827d229a0b1c8a1427d84fa466c1948f1c87ab075410593bf015a0f5421dc001087d0f561c183d51e12450c0bf849087ab01042d7827d232e0e9478e427d80ce0494055825b0a5609f421d41d58416013c0ea94a520f907561c2804f0ba208bc0ea824721250756117931b006200049df804f0782417c76f81d520fd08be000820b009e08bc6ab87d71fbd0e9618191d8845f013c83e822f05ef41d4163907e845f4efc02780ad0706019c83a8edf20be08bc4549248859b03bc933429983525a3a117d03f28aa41ea0bcd517246e19d4b1f84e105ce05e4117958b11ad0a5e49f894b2f2a00e40308949113601fc171961b0b5e56f40b88c3920365632144c23f038109f60bf82a104ef0b7c01c80610b5e492418196491122387434e894b05320a5c4c594810a9d05fe0928039012a4cb411296a1028a2782097c8ab129a258c14481ca812b019c17b404f812a154c2aa8559009e006410894a516663cec1938480809f08442d4804f1ae2186c0d894e90c863b8c0974095a2b60252079d56b0b5204ac3ce84c108ed025610885a901660b340bf80f3059a09f4000809508fa39748de93650032188c364920304ed09f603b827c859b03cc04a847d009e04ec98c90d507aa02ac027931b012a11f498c901d00c216bc2958039266e472c112963b265a556caff88ab2d4214e422294e90fb606b4aa2427d88fa084493285a901661744735817f898a036a079c09508fa49942d480f302fe))) (q (ReplayFast.packedGroup 6 0x51c7ad8d5301ea1f5c103820d1eda0c047e041f781b6025c2aa80190ba23f4c0c081f7111a14da0fbc55500324cb46268fce839f032c0e78019012e07cc16e8eb8839f025c06581cf01b507ce00c80cb0ece5de475c80970196036c3b381cf808a16bc2aa888d2b75068e00c8f5283231e0c6b94181848e3d62083d619113e258c4508255113a252c2aa95eb11061f6c0fb93b08197060406580970aaa00fc083819107de0624199838b072a48dc45588ad1282095497093b10d665f1c78a4191820e025c2aa85d1031a091c8034107830216bc04b8555007e5be419b88a11bae0fbc12a87651876041a0c0c0970aaa06048a5818d907e07ca0c4c5550b5e072c4b09231129648dc33a83610495060606585af012e155401f96f9066e227c6eb83ef1106258c3b286b3187657ac2ff80010a6617441fa8247110a0e74bb4903727224ccc13f893d065e0c6c27588ba819716bc04b8555007e1d9c16383d320462594199833706720954065810700d225844a585af0aaa00fcadd85ff2f961f6c359864f03b2029c29598bd1e16381caab82d919f6070c371825e820f17441238414819716bc04b8555007e408c19b83d312c6227c3b395bb111a032a04bc107012e5dc48c14107a2f6025e0c8810703125be404b83370b5e00f481185530ece22749189209031a00040c0919902be465a0c0c0012df2227c4b196c1073a06dc5f3900d01ea4eec17d832f0636496c579835f030106460838189031a0a8204bc18d012e466a0c6c10703124b9c62397711e4906268a18107012e45343b385af2a224b9cbb8906d04da3c542ac8061138e517c0d1977302d5041e06481c525ce00640838559018218a42b286170c81041ebb88ec4819300647d240c18b5e00b4a0a95bc812f09dc1018107012e006480c8e2103ae104a04bc019201a073c1ce800d03ae0a4c15896f91146238c060818d0ae200340eb87791336062404b85d323de424c9b082491076210c10b80c883130f3c73f40978ae2266c3bc96f9114a243419b800d03ae17440c48097032242420c4c5710ef25fa4421935f260a218427d851729f60e7c21995ed06be06244c2418d9d0247bc32b818d107a0554b67933281835be444e922f066e15c400681d70d32266c0aa90932a0243841ab8c3f04020bbc06042b1801a075c8b14097a6c2025cc2641cf852615c40db8be71c5a073a149c019054238240eb82928543311c78e4293a2c6311c79d42778406041ca88977125ce0a4c8438f2d04ee25dc1ce42938aca4b9cbb880190ba209dc08f984f06ae2e3c2ac8f2484ef00042b285a10c2e150401880112d361b0436892e72ee20524901933903b202d44508255082a1734a1d837506ee06a4325426d806600ec78a81731db9093e314939e810b090499993f52786021429185130c6a341a11fc67b11cd080e083801904063d5469c81d71f89080e00c97711f59073e07a9491065e4eea0e2c0191f1d041e083800125ce051c8cc419186ba46340f683e318820bbc65c417f8b4e212c10694670e59041e08381911c4205fc0a391bc82ff38842e88019019a046403395112ee25a6c2b286d10d8205fc72e90870ab2480ca2f839d2ee64ce40b5820d2cfe11541ae8b928323064400081c5188e051c79d41c5800206440a391628323168430b95112ee25a6c2b286d10a8200540098001032207146238f491a2e055a0e2c6171c36055c8b9419180ce064462383371dce273c3638ef92ee60e720c8c0671e2a41b42ac945f20820e74bb990ba820f006406d8fa10032041c69c81471f89041e2e88019019a04645db85a10c2e5dc4b4d85650a82052436886c1002a004c0188107032252ec6978772832300647e74107aee600642d781070ab23e741d28f7a820f5dcc6758eb31d6a480c092933903b20252042c779010903160db923e8183396c8c740bd92c6259444f8255262e0e5498640ab806615642d796c7137e375c4b083872bb5021641e85910405013e9e3839c803302ac00c8051068243b404285590aaa08fa00cc0b3009e0062029c84b0eed013e059820b01b5006606d80ab0b52031400c804f0ba2041c26481c5010a156494785550bfa3bcc0e78ee4803302ac0298019068243b47fb8084803302ac9378018815702ac2aa85530166064405e93bf01b6093c05580bd032203042aa93bf001a02b406685d107024662127d809201906467fb80aa818302cc05e93bf01b65ab405580bd25ce15548cc40bd8af202ae04281ff0cba16a4a60824f0ba202ac20280ab010a07fc05e8191277e09b4a5280c084db02140ff8191179e093c05e80ab0cba16a402785af04da3f5a0c8c24f010a07fc2d485d1032252945cf827705620472143d657231d09de2d4808503fe0644a52824f017a02ac32e85af27ca0a1c136c66d0bfe40b481d87672be5064604280e1049e02f404280b304da4f940c840bd817a02140ff94a50b5209da143c04f1fbd02f614393bf01790a1e042828727ca02f2143c24f04da02ac04281ff087509b6055808503fe19742d4804f1fbe4f848168415008650a20eac67128ce1f8c30588352a1a1f2401483aa815702ac04280e183fe5eea055d18301c202ac0ea8d65235e0b1c8cc41d58156075404280ad0b520cf438d8e4b253507569df839d22b246aa070c4950157033404281ff0cba) (q (ReplayFast.packedGroup 6 0x41b204bc5550b5e2274450894b04aa250cb4a93b12f2e5a7497082e3088a1a8c3ed958280db023401680530aaa0094036838500b2174478a809700b606bc78b4097811a00b4029855500da55dc78a408d805a014c2aa8025007e029c2d785d10a56025c007808d00c206ec07392f5082e25dc2a6889f12821a64b4e92e1283a1adc15681751121023601685d100a615540128097001e01b41c28059011a336c00c8f2503ae032c79b408d805a17440298555004a01b400c889f12c6072cbb48765001e096c1c28059018e0f140468f48818f075c0af8f4a812f014c1ce8097018e00b40298555004a56e4b0c80fb027a2edc83e80cb1c2904f60ec8061007e15540b582372fb61974145857b031e3cd2063c0e70aaa16bc030854d014e14ac44e88a104aa250c9d897972d3a4b8418282a902e217c435b82e51185025e04b802d00a6155401280fb176e55dc0bc4097805a014c2aa806d012e336c79280cb1e35025e0298555005a0094036838500b22274450889f1286258cb4e82df039617fc07d983f02d6147c04b8125018e55dc7a440c78eca252c91785af29b2086433f92e50a9a01741444097aaee3be2029c097018e25dc02991430b420f72063c053018e450a046c3730119031e9738f08812f014c063802d070a2d6c1ce809730d904d63608117841a212204bc5590066025a063c053228503061a395c4811b0f3c3134053811a00b4060833b066600341ce8019018e097409a81172332169c0299024826b5dc49738f24822f00f4a5c825d019a17448cc87871e3a0cb42b898a3022e019c199803d0b5e088c36394b703b2409409a9074818f00341ce80c7027a5dc4973951120fa25dc792413da332075c80640c7873a174406385a12ee24b9c1e3897707ae016c1ed40c7818e1e1c806805b07425f048eb40c7a3e6016c81640c1807a02dc44e9231011a00341ce80c1018e52e4c5d8147019a174408bd77102be0e0405890de818f0304bb8803d016e227c4b1808d001a0e7401685d1018e045cbb481472ee20ebc0af846500b640aa08bc00d0ba215641fc805b035e3cf2063c0f7018e057c0b340c781ee00f40a397710ba211649e08feb01620e02060c08d005a00642e880c125ce031c06681170aca1e44920983706b5031e2b285a10c2e150400980152d361b44973803d016e227c4b1800d073a16bc09e9769029205a406381571e9105a64508255113a252c03081a0827b4b9c2ac813d018e1df42b285a10c2e150400992e7001a09ac791413d807a02dc973889f12c6228c471800d073a19dcb6086990eca031c2b285a10c2e1504009969b0d821b44a8892e7029260dc3258641240662740c789d10c6609d40de84fb065621e46a187570eaa56a2063c5d1078d030601e80b7113a252c046839d005a16bc060806704ba3cec2b8832d0f224e4415986a70dc21f9cbf88550818300f405b889f12c6228412a889d129602341ce802d0b5e03046eb97690eca031c03089772d2a56f403e86e10c52063c09e816906e610ac3ae413d8ba240b402d92df2129031e1c281a481830e142ac81a4811b04f4bb880c1027a00b43c3808d070a031c0c083330b4e40941068b64818304f4bb880c1005904f60469199027a00b20e2c3e303da000a09ec56502790606033803d014e16bc29580b71bae477ca37889d20360c1417e9231129605f491b95170cea13840b787f3120504f61c28b5b007a0064b4d86170da21b040a492032672076410680b5113a48c491b835f0a4a1e443258281027903062ac80c6811b00b4abb8181011a00b41c28b5b007a030404b919883230e145ad851f01f614944708879287e13dc09ec35b079103061c28b5b0a3e03043b2813d0b42185c2b281490a8208ec0088288827b03dc79d409780c216bcb4d86170aca1b44360814924064ce40ec93b7113a074c450408d805a4f2c0c080971daa01843b2803d070a14944eb985b2c4a20c4816969b0c2e1594360808d0c5e192a04bc03d014e16bc29595e91bae025c4b1896500c25b244e38255205a0a9403e85a1027a0f6a0c0c02d0ab206040c881cd0ba61e1c0e241cd818206469e597711da106062ac802d0302064401685d30eca071607d8bb7070a2d6c28f852513ae2384c2d962510f22f1c1ff8bdd047650e472a921b175e110c1d18bba8323174c2a98765070a2d6c9e58ed119de1684b4d8b330c2e1b0476482ff11c2192c1778ecf05025bea0c0c559005a025c060c0fb176e0e145ad851f0a4a1e444eb88e130b6589443c8bcd10620ffc5f1823b28722ec42218867177e13441d14097a7963b52016c097005a030406d80191f2206040228d371c4215540c887650fae076410381f5041a3d8c7b9917907c604941d781cd0d6617fca188538832300647c881810aaa16bc2348d150d6617fc0c8418180323ee2065c5550461030606080970aaa0632060c097005a14cc00c85d1080a17e41f7402d805a032c0e2402d812e032c0f981cf0eca07dc0c0800101b60064060802d028e3b1a016c5550b5e09f401640c18aaa000400c81471eb6354c76387d7005a030446981d9040e07d4449862905be3db47be88cd27a604947e8867f29b106062aa80190ba23b140c088d3084507de0e7876503e6025c02280cb01b607dc02282030aaa06dc4428d952bd9080e2aa80010032) (ReplayFast.packedGroup 6 0x1d9419f80010ab216bcb4e98990bfe059416f925327a257943708bb32d2a03ec4a8839d113605a20b2c175070a059c00682710002555c0b68dab04760e720aac00d019605d42ac800f0546174412384051b020594083839502aa4ec40ec8843112619bc4a0976282eb05d400e80c71e4905fe19c8f1a817b0b1c2ac8067001a02ac61c8dd9017a0fbc97082df072a365c44893b082eb007478e416d801e0a8c4b28255086e05a6134979682cf003400782a3012e56e20b2c061001a00fc2aa80a7001e0a8c2d7852b0bb256ecbe582d912c2555c3ed87f3033a1a8c4a581c304be59820aac00d2b72228412a864f0aaa003c1518061261a0e5404b412f8ae2266a037d45115f9014e0ec81b500a6269c72990d680a7159c30f930902ca2a0416583b4805f00bc377401d803a003c18f8bd5001a05b400e80f702cd00760b6801d001e00342e8806f1786014c0ec812f237a10142aa803f13420fbc4a083331c3e37f2097c00f178604bc064406f82da0004006800f00a605548438e5d02d607b40f3918f00de0e720aac00f1786014c0b68001001a00640978e81212605540b581ed00de463a029c16d003a003c5e18053233104be0b6801d058e0fa2029c00d0ba2193c09687670809007600e812f02d200341c2807725ce014a0b4c169003a003c18f86d50ad20e9a0b4c01d001a03dc097816784e24662097d3f1001d007600e812f235e007400783270ad20b220b2c61f036a0592097c2ed001d03fe66b925c803b0074064c16d2331007600680c701920fbc07f91cf1bfa003c9778e5d001a04b401f8001025e0e7400e908702d601be11c8327009615c40db92272baa01bc28a83ed08ad04be72e94b903ce43540bf908681ff00341f7803f0aaa003c19382a303121d941c59237115622b44a0894f25c219d435998b681930fa4063c555031a0032047c339230d021e3678327264101b619c9190803b269c007400d801e367c00c808f003a04bc064816900ce03fc12d800d001e0a8c00c8e27018e10dc01c83ad00da070c043807d052e065413296a12a2e1f6c1d440c79d8a057c761408f801e023c9f880c6811f023c07f825b001a003c00c8167053d05a60ba81a3011e174400c80ff04b609e400681688303169cbd9412f80323ebc047c17500320ecc047812f003203fc0338e271f5504be00c8fa5011e04bc0c08765032203fc00c8eb911a65da47d541818302023c2d785d90efa234c0d04191803217440c841a1870a03fc00c81a501ee068476141a581fe00647ab81a18d3216bc2ec89611296259412a8963128204bc39c80ff001e0a8c00c85d1077e3ae40c8c4c71ea5023e00c83b3011e06040d180ff001e064412d800d0eca0c541e7893d268e1484a76419186e603dc00c8eb905b21b841f34181803204bc1cb8f5282ff16e4be781f9274505f64258213069a0fc426684cf09ce11ba0bdcf612a023dc20bcc34d03dd03fe00c8fad01fe04be38a800f0d9e0ad207fc0191f5e05b41ce8179070a2d6c07f800f00323d646cf8fc50aaa00640078d9f1f8a019c0548385054614ac9e58ec5007201b414895e32956406c222893f087a5a8429c812f0fb606b443f8121027e3dac02a94e881ff003c19080ff01ee0e1415180191d8a05d47e2803905221d9429283cb06e2147c0e0417982da05e40bd401d8ba200720bdc00f00323ee47ac82c71b3e3f120bcc5d1048e00647d281759b3e003a0b6c00102d3003c0b3c6cf075d039e38c83fa811f24f413f82190c5205eca8b40539e9a473c17c91f2805b169c30d8c1908ed003e00c802d001e3e3a016c053005a003c04740db824a078c0a8408f811e031e00c8fac811f0e145ad815e80db15644488255203638a2029c00f01b6096c02980c7011e01b4054803700c215642d7852b265a14e40739231129605f40b392372a2e5a54ade82df0452089c3f982e70d06258c4b2891904aa1d1c03f89b3060a22da073c559006e4cb429c96a10fb602a4030852b11222584bcb807f05be0c14154812f10fe05b409f85f31185023e007801901ce023c7e1802d0032003c7e8877d00a615641c280db16b61494b1285a11a8e5444b4d86170aca23847b486c10c9646341ff83e305fe0a045d6408f81ce031c029802d001e036c00c81690b4e1e1c066838516b65dc415f8d3b0e2a05fc0ba8f7508ee3d947dd808e82eb1e1c1c28b5b0e2a05fc2d381f50cba0754abd4169818e003c06d8053006e01842ac802d003216bc292816902ce22447e2807d0c2e0b4a0b4c0610ab200642d796690bae063c4b09231129608f4a8b945504325e2c7ba4167a462252c0f8951681cf003c06d802d2aee039a0abc65b0625039e00780191f9e003c06d8739018e014c2ac802d00321e4429288e110f20704b129439083213e4b22983325123f148c78f7b1ed615941f18225190d031e016800f01b6039cabb802d0f22031a073c02d001e036c00c95771eb1031e0168385001e036c5ad80190a4a616c11d8190811b0e145ad851e80db00647d54053805a003c06d801927963ae2007c02d070a16bc2e880530aaa00fc012808d00da018414880972b72031c00792f5086e2504134969d25c21dacb0d89af112225c44a5921f2d29031e0468053005a0e1403680972b7258642aa8025073a03ec09e80c701962edc70a40c7976e))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa04cd17f002f005c1139195002f005c04c93bf04d102660b68017802e01ac07a96890131005e08d8289018a046c04c801705821d94193800d00964efc05180b7066606948d08e35041a212c20586cf0e420fccaa68178816f00fcc2c80b70aa62274918961700ba4a420a0c339231d046e80880c5007e02649df91a9233a037490483330672469c455918b1282083442581410aa60c9c367811a81330264121c2272329026604c93bf04d202640b6d3bf1f510266121801702da1de40a8809882db005c3bc878302d908761f181ed02950266006803f140202dc44e9231043a083428e903123fe0264688421d801a00fc50080b722d6228445e889d2462221409785ff043a00fc81891ff231e49341f181ed30e905b69df816d2c32227491891f704be40ca0b6c16d1f990a26006900e84870544123421d801a426a0dbd2331a21064606b818b86ca3eba0b8cf9f06ca3d420b6c33722e105463c18016818b1de400b40a386ca468a04cc2192589007e000815e802f4efc00f80990002057c00b4099813209f400f4099a5ce04bc00f80171b8200347e5800d23ce003498f909b1d2640c44708571110a03148c785ff23fe0ce40f680a30ece05b492c401fa77e45fc00b8099003e35040af4099803e005c973931f1aaa169c41f97b70cae37cc103918b2a820ce432b80cb01c6182c0a88099007620fca25833901961a1c44e923102e2041c71c948882e347b414491e2803f472400f8fcd11c2462c19c8017263e481481991f701ba4b9c8f54151a1de43947f680dd21b9026685090971fba0374847401f802e4c7c2e483cf1c72217c121821d0321005e00b826d27c609b40a88001036e15c4324864b039e007c5f385f70b4e02620a8c26d036e032c2d3883f28961e74bdb8291231615c400f86490c9621ec080887102e217dc2ff88670d661afc31b87c110323a0c17f818b261627c415981d9013a0ccc17d803105260a9c86e908f02a2457a149cf771ece05447cc42918b4e31ac28e820d0cb646cc70b428f820228b2144d1b9241240a2141d1c904ff00348e2427d801a45f213cc20322fd09de0068fb284e33e1485591208043197401040cf8d32033a0d0c571064e1b0c386401f864e012c0db92270ae24a0400f81a0819f033c4a341a18c960684324410190f613b443840178202011c05681b70ae22214af68017034317dc0d0426da34e09ae00691a084d300347d34261832e4aa212fd20924090976492828282a30f8c09281510009096620e81b9111d068e01481a2849700348e14249a34a0916006919e847b12e443d416d8d6605b211dc5c129fd08de01c855b2f7908c62d3803f2c3256e419981d90e5e38dcb8c422b96c208541a8850f023908a60f293b6844f00348c94203801a46da0fbc33903ed07e618196ec83ef495cb0c4147807a051a0f9ca5b262d07c617d817e819303248be41bb881207c45b981ba83e32f341c68ba483c32efc5f2847f1761075e2bd8ca283a718c40e941d58ab609820e9c5cb2575068e00a81a2839f1e0c63341cd8b4e3072071c5a701c5072e30d96f683871fd43d541c1888a5ce20ddc38f1741060e0c182588237012c174937d2522046a0d7c39d226106968c4917d06723e9a0d1c5fb03430e6431b419d97322e2423f8b8a832b00fc712419199ea0de43b0409f91be027c23c848b175106361bf8c6f0e5d06260c4846f031210642739295099d062626684cb08964a520bfc05f0b7e578c454924481cb30d40724147866e0782065c147019505d620d8526828f00040a3417186a61cba0b3c3e303da059a0b6c2fb272105a6425830682a309140a841679bc605420b2c5ff02ab1acc29d413d8b4e0ffc3f588450ce504b61119296820f169c396877b0cd5032e71c8146819300348bf40c78aa6550a05ec3270c2902ae01d81e72882530a04bc335228d003e2d59342801b003c6cf800c809f05fc78c400d801a032200ec719258500665c0816a801b05d42ac800d012e0334012800d012e04b40ec80cd02ea00cc2ac801d003216bc2e8811901564bd402740ab82ea025c055800d113e031cb0c8dfd001a05d42ac89412d3a17fc44f96190666025c055812d018e02f40ec8033001e387c84397e702d502ae0068033001e0a8c0558290812f05d42ac800d001e0a8c2d78097070a059c0658893129a4bd49d897972b7a5a541ce844505c600940b880fb061204f40b240cb82ea025c1c28167001a00cc00782a30522032c44f80c7231e09c4b1c81eb03ca0e74865899520f9031e0ba8559001a250497086b3113e586419987650b4e55f4c164097819605d400685d1012e227cb0c80c702a9025e2ac800d001e0a8c2d78893129a4bd49d897972b7a5a540b8844505c6041c8bc8097061258e40b2c22b11f1041e2d7800d0ab2258c2ec88932762003c1518395020d05568c783390809032e00681750066003c1518155070a09c41488765019625244a0889b25ea4ec41ce82fb18e9032e0b28175070a059c0ec800d0066003c15182910eca0cfc06582710002156497098990d66126c0b480fb0a32614409e9311051e0f241888dab16e905a62e8839d091a25dc8534165801a09c40ba800f06e605944a4894111364bd49d8839d05f603ec9834165801a032c13883730b9a05d41c2816703b200cc00782a30522) (q (ReplayFast.packedGroup 6 0x300423c8bfe803711c412d821b03be006c67e811a869b140410d81df06833424688433f8446086c7bc40c586ca3e82000c0010189025e0008096867b00049d6432f80024dda196c00121590cae00094788653000474f43238002462a18fc0011a810c560008e888623000489c430f80023a6a184c0011f0d0c1e0008f76860b00046f7430180021dba17ec0010d3d0be60008f4485ef00048b842f1800247da177c001213d0bb6000855e85d300047a142e5800247aa171c00122510b7e000908e85b3000483c42d580023d9a168c00120ad0afe0009082854b00048f6429780023d1a144c001223909f60008e3c84ef0004822426b8002431a134c001216d09960008ef484bb0004790424b80024672122c001222108f60009010843f00048d44203800238ea0d2c00123f106460008f0282c700047954153800245ba0a8c00122a5051e0009100819f00048a340a3800241a204ec0011f31021e0008e0e804f00047084017800240d2006cfa9000309ac2e880cb02a2021c013825d007e000434c800d002e16cc0b1809d0ece4db43e281e7228a0bc483b409d810e09740068163002e03dc067400184d600040af8087001a097474782a4804f17440b1801701ee02dc0138ded04ba0a94043c5d102c609ac13494e5016e0e7402385710002285400b806b01da603c5e7815f013a063c043800d048a43148c483bd20ed021e0b185d104d609a4a7280b7002e03b42b89359008e28542d5934308a2021c3b29570810f058c135826929ca005cc078bcf0002057c12580870b6617440b180b7073a1a648be90bf20e215541b74017802e0a22043c1a502c6021c07b8202810f005c13581a502c64064a728f54803f1f6c15f401782c6005c043826a803b210411e401b923e31fa00bc017001a174416c826a802f028c3b2826b002e20fca2582a501461d9c168825d003a005e00f80a30ece1d9400b80cd04d600042e880cb05d2006c41f821e819f395c15240a3819e0b8c00b85d104d6032c00f80a302a6064413281470d323ab41524265801a174413580cb22d9064600b82e3019e007c05181530ba209ac06581a522ca0b7c8f841538ba2003413580cb238d028e00f80cf002e09dc0a9819104d6058c0238a15001a16d42e880cb23fa47741118501066a028ca9a4191819e005c2da85d104d6032c7e882232d822584918819082a709dc00f80cf002e096c06685d104d6032c0b18f9f22ea011c50a869904465b049ab8152819f0b8c00b80cf052e0b5413e40cf802e00342da826b02c609dc1b280cf05da0b940238a15003e46342808335270a54d44848907121a086c041923112d249342ed800704ca48e4873920121310b9600b8277019e003417242ed802e09dc067801f229109de13582e3002e096c0668277003e460434c8223107e0a4c12887831931007e00f826a85ab051cb7c8337114a2274486923105a90b8e12e801d05c50b9e425878704610b8e00b82e704d61e1c17142e982c609aca72826885cf058c13594e5001a1a64172c26b0002057c7e442e384d620fc1718b5717b50b8e135800105590a9613580010f0632041ac86d70549007613585a702c60cb43c3800127220074391823681b70f8c06d42df8d32051a16ec21b296d052e1f1803f0006052c29a800b11d50b561b28d1104ce0e7a149c5a90525054e8ae970d2fca42f40a9906e8527197414942d385ce22d200bc01707390b460d2917a852707fc33841038206343a086d1e900ce40ba00bc163034a174400b810d02c606942e893b5002d089e05f8d6282c700348d0977102c6089a145c6630625078e0f18ec283ab0d948d7418383fe19745ae950a82c707541354029840e49ec30d81b1176e015496a81630516532401484eb030507de28081f6836f595410d81b683ab00340ea8f1e83c73acc75d8eb503c6576211bc83f075e07343c186cb0d7e0ccca259203020d075616e82d503aa0a4c16885b30ece08dc359855b007256ec2ff87df073a00348c4800d0b661d9c11b86b30ab600e4add85ff0fbe0b7c1a7805121da4314a5282110a0241dc1309541233d0b4613485d10196082c00682d31d2e0b42169c20b0072156c2d9876705a50b7e2ad964912d22434006918908ba451216ec00d0ba20b6606591a285ab00341498fa685a756ec2ff92dc85a300043eb42938ba2032c168898705250b462ad931c85970bac69142c98d660eba163c38b072a331c94f42bf857e1c4448c874d0e962024351891c857f1fc43f9874e854b182c15242b19dfe3bc475d8ecf23624632156c5a700390aa60f28eec83c738c475a81e31d650a962d3883f26160ebc3c183330e46041a150d5510b064c8c039938e85270a4c0ec82a0852700e42ad883f052619bc3b298528543156c14996092b710a7e32b8de483ab09f45ad81d50b5209ac1a4801d8f1620fc2a587331c6e512c33586a900390a5e006914483ab09745ad826b02be0a5c006878b05263f2469f81d50d660d8a14bd57707390a4e2ad8c3a852308349c9427f8c2e168430e94710b61097e0ee93b684bb089c0d2c00d2ee246820bcc12d08bd05b62b293d90a7d054600691a2823732bc62280bf174103d62b8878326424364395841b084e149c43d409b80d6114412e809a818b0ce47e640b7a5ce005a04cc2771f69005e0a88099002e) (ReplayFast.packedGroup 6 0x48c03e41358f1218242c383a68247088c8d8951721d60d148ff40b180c62bf444e92310746079c01e8cc90d6602c411195171d2a47fc069c789091d02c603183a300fb00f48d68915235d018e57e889d2462344410c81b7267a48241b2942f2342170457e88a5135a00f42ce8f1f233e43142b685c30cc63efc058828b0d261d94387884c807b0f3c031803d003209140f38243052e092a032c16105c5018e1d1821f00c60064122406380c6048c13680cd0192033c479802480c7032409185c115fa22749188063114a24bc136806903ce033409a832306760f8c09f81bf02960664032822104c6125c24e880708c2249c1258203246e0d9c45a4065819a048c57e826d026a0c8c0a5819907c60cec2e0889d2462018c45288ef00d201f401d951701a6035c18a800900ca0da448b94cd056d04fe01d824b297209aa09ac34715fa2274918807d04ba0c34125407d827e0e8c00c8145113a48c403e8197062250bc144407d807a04fc0a2889d246204d4450825500be01dc01d807d029e017c0a288a104aa00f409f889d246204d497583a3249a069209ac135285e09e20a2c13f00324c5c57e8380827f0e84091c03d048502d60f3803b05b900f6bb8826c803304fc05a803d0646006476c826c803302d401e8323027e159400c81690289006605a82390b82006409193f70505048ebb8813e807b048c01e4145a7660bda091c2390032017c926923302c500f60f6813f0472170405a801900be096c01d81231b720f8c19d88a5113a2284477892f2462095445e929f06ce05140b38329061e34d4411803c82cf3c3436685ff0586059a0a2c56505063c3436687830bfe1c3417d81668247048c14193d702a1048eaa480ce807b12740a28123032600f20a2d2732bf24faa09fc13f016a092a09fc2390b8202d400c80cd027e22b494f827f0aae009419e413f8a5608e400c805f007602a412a894304fe4bac2ab93b12d3a066c09f8145035a220213fc0b5048506b614b94a92f421f6c0d64239816a0f3a09ac3a30549045e2ce95870f0a1b3c4d240b58ad60b6c05a85c30cae4c4c00989152331004ebc682c10b36170c30b939d29c6004c1a5827e816b60ac11c859b074615ac00c83752ee6185c9ca963502d6052435980b5239a3aac8ba83370606244c45288ef000a0f8c09a918c816b15ac1ba8617029258d49ca982b0472166c05a8b5b22aa1b0408b918d0252063c6f4437585b660ac11c83a3237602d48f842dbb05608e400c82db06ea471448a91c286eb0a448c042db84720e8c00c80b5046a0b6c14891ac85b70e8c48a91fc8523155c7394239852208e4bb982db305645ea16dc2db052308e405a829085b7166c11c957b0bfe07d432e801930560b6c2ab97a103da5c5c8bc42dbb05645f211cc2390ad600648209857217d08e605a82388523166cbdb883f046908e600c90410746433211ac3a3235d02d600c805f249a22ac44f894106ea02d498b820d0b3600ec1998337052256e40b58b4f0cba5edcabd8239046a17fc29e86b3229619742318e4b05b50a468cc859b00325dcc30b9395052245cc82090ba816b0dd400c805f249a22ac44f803b170202d21bac01900be4934455889f02c625048c78375078e0f54adc808e87ab0ccc2cd803b03b205ac37d97b72af621142ff860b011e14f43598e2b0b361e14a4343c780be36fc926437582c60a6cbb9816b12260cdc8a0416383da0dd200cc16319ee0f2400c83d502c60f1c1eb829b1e3e3c2478c92091156227c6dc8f1a87af1e3451e401980323c72060c1130f1a03021eac1cf078d0f4e9e580b6879f0e8c10f43cb99ee3c921e4c3a31e4d0dc61d18f4c86c31e34b454019803260ac0b1c37104b9006600c83711e3100660b1837106c20f1c0b183711e3e013c00c8296878f3c941b8d3cb07590a5e39d920882c70f1c14b93cb19ee058a14bc3c70746033414b83711e5d0f1e1d18385078e33dc79343c7816e0a5a1e2c323224233dc79843c186725a8a1dfc351001d0ef62e5873c81e303c4ae343b7a0fa46ac82090ca8767080499c43af8ac2166497381150bcd08c64258230834f53240d38c48856356e415482b0875b33dc05b43ab9e7e5e0c8fd43a9840e186c96842598c6e0964b6f43a78b3627a21d1c3a3019615ac1b743a5a77a42321d1c39904d90e86066928b00490e7e08a96b481ab60b406a439d84164f6a1ccc5c50efd0e5e36391968717420436391ba870f02dc122438382ba4b0a04ac12503b6025216bc81d05ae0c4a0b1c0b702c50e0607c8288857b59b4a224257884a108412b82bc86ff045443243438b364b8a190ca491dd900d601b80351ebd029685280a522e902f63c280bc859f4cf490490988037140400d428b8b860a2a0c6c36501f20b3a052c1292319022619087870d9e02241a1867926fa4bdc0c692bd01490de633192151abd0dde1b2918086eb0ce448943738ade5eaa1b8c0250aa6615a04dc4b90135059e19d816683a73a7490041a38cbe074a011c02303450dbe3ba80ca82cf00ec0b3431d816e0c7205ac16b01690d8e6d6942e86c3037478f421d9b5a48220e2c2192f3604b2094c33b1b72229445088ef117a071462581290079052e0f680251b72527c0a5403d807a08721adc7250bd90d562e280ca83bf140419a839a82eb13a40ba411b980e))) (q (ReplayFast.packedGroup 6 0xf60718029009e017c08c963b1156227c4a0803d0a52595498b95b911fa0ccc0f2870f231e16743c687310d664b842a9855706c2448a01ec029022600f4095c057233100f602781190052044c071982b00ae186c01e963b115e238c45588cd113e077448983330256398c156412b83ba244c19984990c36048c23a94d5031e37d40958e090dc904ae30d805528da0ab208cc0293056013c05280e302322274918823b22250466114918c8227038c0df8029009e02942e08019019a044c1288119231a41640f2821b281104660df80b3042e0064b1d88ab113e046482896552112158430b93dd2ecd0466b1d88ab119a1944112803303ca0af40e4848308f611d46158c1b2566307a089d82b0051038e027801901c62274918963b20f6044c02780a501c62274918823b2c7600a451a91128227013c05280e3113a48c4b1d942f2301038e01480e3305636a408980192099044e12f804e821b00942a9976681c7038c06680b3022a5ad401440e3837e038c70c8029009e15ac06a83b681c700a402780e3040a32aa071c01900ca15ac06a96f920d90356106884b0632561a032c01920e100a602780190166033412480e3021a58ec455889f022604640148065176e5be415f4065809e0434124963b1156227c0148123064602cc06681130232035400c825100ca0b4415f81dd066e244a032c2132a2229240328288805302cc066811302320924027810d2c7622ac44f80e301aa00cc00c80a302a200a43438251028e0c8c1098a488227038c0678249009e0434b1d88ab1282227c11281130149048e19d81e51225044e1c28b5b0b825024956931703b2077419183330226185c2d0826d109605a433983050d89044e00c826d05ce0b7c10282e2821b035413540e380320b6406a826b04920354027963b1156227c136861b295a038c19181e52b72090a071c5a7042605f442583c281ab092402780a50b82033406a80b50c3607140d3845f00aa22ac44f80e3030209b2071c3232812336c0f5814681ab006416c81f50cba5274095879d17ae12ac4c740b580320b62027c25d1e3e3c9407188ab113e02d406a982b2c32073c02740d581c602d4455889f01aa02cc066810d022a56e40ec80cd0c3607ec33782510552212c1908efe821b038c05a88ab113e0354066878d016607ec6c882b0816b02d478e40e39e46038c03394c31df9038e052920901aa019c2b5982b2b0e161ca8b945504324fbc77740d580323b7a05ac0a50032015c14d8edd016a087477040b58032015c6798cf129c102961d180b5014a466a05dc84b039502961d1821f074646b41e483a3014a07ec05d80d501c607cc11290cc81c7038c19c918481c7464410291ae81ab0e8c05281fb01a902ee0fd80cd0176035686691b1222d02ee0898028816b0e8ca8880190c2e3c3485340a5803241fa037d1cb285e481a02cccc9261e000a01dc3a3226900661d1801900b200ec88b403d9e1a443201dc5c10076016401e8019014a02d41519395031a01ba05ac019019a02cc01d8077014a045402c803d0ad617b43b28785223e441407c81f8814b016400c910f0076016400c80cd07be0294bb8911481570f7c88740a580b20064886406f807a166c01d807700b2006405980cd1bbe377488d8115223215ac2ab8a6b01a900ee02c803b00323bf201dc06f00b200641d180a5222e4b9c0558019016a006401d813b0166446490480f91156227c05d8d1f03da2e041e240aba5ce0064055912d016b442407c80dc81570e8c00c9116814b183c01e406f8032443c02cc06f00b2029403392e71e3d029603780e300b200f4052939525ce02ac363918d06763c4a055d2e701563c8a052c059014a19741d940a5814a170405a806f01c6016436392e71ded01be07180a500de016401e805f032e158430b93952ee21e4cb4b93dd021a08042e080b50d8e4322086c03d0ac216648c781290d8e45ca03ec07d1f7e1e3479f40e3807a01642cc806f0ac2369a052c059007a0294009c5c30cae4c4c2b08012814b038c02c81e7074602948fe8f410b7e088ca0440a5874600f42cc81e7007604ec2dd80672972158430b9395273a005436394b721e63d2c10c8197194e080405240e3a5ce0162063c3a323350166091806f00b2031c033803d0b360444c508396818f016478e812300de01640338397007a1e4c063819700ce16ec0f3803b0b863efc2bf8afd28122274450821912960954347807b0c520bec200406f874601640f3803d0076038c086806f028a479c9ca92e714023cfc6e180ba828b0164071810d00de00f400c80b3019a464c09fc59b075e185c2b092e70b0e315408a835b0cd501be1b2806e824701648c9410d80b204fc071812300b200f401d80cd23d204348f894b90156438c19c834323ad048e01e801901660334091413f807a006405980cd0b860ebc8cd40e3807a016400c80b3019a038c09f85c3075e314c037413f81c6019c02c803d003204ec05980cd0716048e973839e81c7016401e8019016603348db8617026a4712031c0e32911016602c806322fa016403180670d8e460401e80b18b86340202cc03d0c1e00f4031805901621e3465285532a56162411b40b1819a00942a98afd113a48c401e87932f1a0eac03389450d8e3d2203ec1113141018e1d18afd113a48c403180b10bfe) (q (ReplayFast.packedGroup 6 0x42e0858f1322c24554a1788ad0ad609544a791690aae4bacae1908d031e18a4b81906a8217042c8a1810d20c2084430d956b0cde4f7439489aa821b4cf44558941021a363c6c68edd00721e24833848f06b2155c0b2410d8422186c96e410b8216453c99e88ab119a20fca8082932165042e0858f0f2f0622ac466950101c242d2085c22301f2545c45588cd2a02038477540f98086155c1e640e38aae466206ec30303bd031e3308817062503060848ea6817b0424b5a40b98b864b2205ac785122a15acac397fb286e476c1a883b1287d01f61a7807c815700647c040a98f1e0aca047c6292b85022620d90d880fb15ac08b406d831e0eb43248de90c5217dc2a882590d49019600c8fa080bf15ac3c286cf03ae561a02ec365285e3444a4b8265016e04b201dc147035e0a2492482e280570e6c17d80f48053022408e401f801a006600c8029003e245405a801900520a7c00f4019805600a400c80cd00760a0c17782f900ba5444172405d87be0bc201dc02b0052007c00c80cd0b36004c01d805f03f601747968f051e763be4012803f0aa652e403e405d819a00a400f802b01520a4402e91c480bf004c843805d212500ee6b8803b210d01762e1810c805700ac014801f0032017417c8ee70752004c0fd8f051e7606dc77c405d84da0e1402e8029003e02cc06683a90ad60dfa02ec029003e006402f801321260a4484d403bb0560bba015c3a3005600a400f83cf0b861e4c4d5402b8056096c1e78029016603341cf402b8052007c1e7801900563ba41d48f06805700ac00c907f079e015c8cd402b803241fc1e78029003e0a441d4803a805301b4307802907460064015812f00ba019483f801901ba0cdc82f405d825e0064047805d20e1023e09783a30032427202ec12f0056006482f806d025e0eb402e80192df222749189055122a0b3a036c12f016900ae00c802b05b201742b680bc80570174055859d0ada023c1d68029018200ac1b2806d0672586406e889d221e48c40fb933d0eca3efc8cf406da21606dc72990c080570e8c0369619113a48c41d191a3222e3fa40159517235a02e486640c18156023c1d180c1230902e610c80b8818345e41d68029007e1704884917d297207ac03390bf296e086411191810173170c1bc40ab81660c72052c3390191023e5da805d814a394c1d6805d223e00a401f90d52972471202ec05d075a08d405281b5005202cc0a080f9036e432caf085f880bb09b42b683ad046a02940da8029074603348c1836501ba5864452889d121a48c49268d1100ba4a1c17d839b2266098c133837d1811017e00c82ee805300a401e8057003241f49f18029807a46643c2803d0b3a15b40148fbf232d014e2b6899a807b4b9c12140298052006401e92e705bd00f601482432806168c136402999ee00f40148057237a02cc027c0cd0c3604d201eccf7009e014c67b803c80a7006482993e320b5013e00c804f25ce41d2027c04f267a22ac44f80572df2014c44f96f900ae023c02b89a72285014e05c81dd03d6014c8a1404f80ae031a01ec057221900a600c824c803f017c00f9183019a013c02f80c107be00f487480ab03f600a2060c0290156015c02f803d03f64382055c05f014b006483e405faee200a4071805f018207ec00f806480bf038c01480cd0f7200a43c680e301821674027805f014a170400c80cd022602acbc1934b044622ac1999409113e25040ec8123025604c4085412b83d6167432e96930aae422a091c0e301825f5401440ab81c6013c06680aa821704ac0858122825716242c8832482471674399950d0b0e561a089c04f01c603341ef919e818300a401e804f014a170406081230f1a04ac08990c8825703343dc41138066017c854812d02f24d2ca0488ab066607649538941199a16440894123803e00f485f40c1803e00f485f803d21920d1c014878d009e00cc0918361018206cc2a9835f03e1048e014878d009e05e4455889f128208c2071c03d01c6430a08cd43f07764362071c029003207ec83a401f807a00a402780a5003e02a407181fb003e046400c9074823302940278029007a007c05480e3070a02cc0669773027d038e00c80e320860a6c1b1903c81c7015c86140a9803204ac83e401f809e0294014811903f600f486580a5009e00f40718069218a50bc455889f2df24c5c29488ad129e22c44d6894100660d942e080a9003d046608c942f1156227c98b8339003241ca00fc5572b8618ac970969d058e007a08cd42f1156227c98b96f9115a09541b287390032033483e8333070a0df482f811905f60e541c987850d9e061c18b8cc082334ec483b40e3807a00a400c907b03f6432201ec04f006602940718119231a00f4a1792330d0d00f60718119231a079401e8029009e02942e08019210a015c8dd95b9113a48c41bb929e823300f40718029009e00cc00c963b1156227c08c8123231e1a1c84380572379048e052804f0052038c01e81192c7622ac44f8019024605149ca808f078d0516027963b1156227c01980190052038c01e811902461a1c0df80b3019a5dc443b9089122611ac0ee8270824745e4091814520c2015c8a74145a72a45ea08cd63b1156227c4a0803300be14a498b95b911fa07640f2870f231e0ccc3c481138b3a1cc4359853d25c217fc2a993dd0bc9) (ReplayFast.packedGroup 6 0x17602e830703b60b5202ec16b03ba09da029c5a91c190146009823c808b03dc0644035aa0209aa00ec59b0bca161c2f68111005620fc33880350e72007201bc0131ff500ae0099014803b162441f92ff10f6040400e83b1005500a641f8028806b043c2f640298b12161c6b18333020d008e0099008803f06c4a7480230c89006ea8c824280331e54307859b0ad660acc2f92c9003600646f486490c1659e200dc429085a046200cc1bd2cfa0222009c01b0032167c009801f0052177c41f8587044e19c2014c01b0ad6006cac38012803f006c75380138036007c00c802900264714796810523a633dcb6292652396447c86a8095210d004e014801b006a0f2c1d180190036004c1b8913f020a474cb629265240e43d404a90a68027006400d836500263c14082968323a65b1493281d9227642a43b1905a80270d9400d801900264824458890d1e4a0414b41856d042a17b48c78765270900d601483a30032006c8ff8f3f06ca0414b4191d32d8a49940ec91fb21d2576484d4029a34200a400f91828053006c00c8d05002600a42e1803501c631b201ac013060616ec01b8019003634141d191f3240e155cb5b95ff227e08641128109030643d2014c01b0ad6004c18185bb006e006468283a3003e167c2f39199021249242ab889118da57fc9188e49227e088c037401f8036493c00cc0191f5a006c00f982b003600a400f878d019a24547538257005f20fc5ab82ac805b10c420f81bd17cd00a600d856b0036007c3c683612a56161c2c497c10052186c10b8df28053006c00f878d2a56161c304401f8036167400f8029041a212c338858700e900a6032801b003e33dc1d1801305460064066802d00522454bb8802f06ca078c636803510ee0cd42ab8fbc806b006c00c8cf71d7e4934458890d00260c0c1b28785073613ecab8402f80323f047638f6d1efa0a547e84029803e006c2ce883f2f6d007e00d891500323e0400c80291f6e004c00c80cd003604fc7d880450446007c8bc8e21107e1e2424781351f660e9c35985ff0c36358c7b1833303d20f8ca8b88ab010623a40ad4029803e00647d180191f5614040098335003e0e8c1518028805703d40e6402984460064066837d06a6062c63f9389195d007e1d180191f5e02ac00d8019003e02ecbea8f631ee63ecc01489151f6d00a609281db0032031406c401f86ca170400d801901765f5400f833f01ae22ac466817b1f55007e48a801b803e004c136802b0b560a8c00d832310963a741a88b810ce2196c0c497c280370e8c10f802901920334151801b006a4efc01580290b5620fc96e935b2f6e17fc02888ab005d014604182d904d6010406d402fa85e0174174401b848a00acbdd80cd0052096c115801b064500ae0158215064607fc014801b819a0e8c1be821f067a03241358335003500ae105824480530d241c28b5b0559004e015801304da007ca529267069e02b41d180cd041655ac0178077005100bea52820b048a0974028834f21da09ac028834f2dfe0e8c0818323043e03241a685710d9e0c9c0c7937d014100ae009802b00fa468401596a50b3e00bc08296e7231e0e74082922b06660e8c2b685ed0eca460c02985012229014e0ea95dc805f3c94015859f0172019c01596a500a6472c1d1856b2efa0e74b7f920700de47bc89d918f005e22c445685570a021d9448682551706529c199956b2145014e3c7939500565a941ce96ff231e0e8c2b58053115e238c01791bd225a088c280805f21260a1cb21405f84225ee2017c8ad129e019c2dd85570a9e570c3708629005d014ebc19237223e0d9489f402f807222ac456894104aa52ac03f818f022500ae00c802b0b364e547e2802f1f723f2c2b5982b0f26399c7c58fbf1d8a3f3c01c85572f0603e49bc88ad1ed6063c4a7808f2e0500be01580191f9600ac00c93951f8a02c41c283a31fa615ac90488ad04aa253c0178ec525d6093cae1402fad6a1e3c965856b00960c9c09781a101524364017842d084e0ed40c2943f06863622027c6cf01a500ae41f805e8027006401580cf002624547ce40138056033c2e1891523a64cdc32b80131e2a41b48b1804f220a45ac2ab83a4809f167c084964b0cd2082c6cd935b0c7e5b72015c02b019d00d60e980f2805700640298f9d1f3600d47bf802b0f1a399c75b8f972f0622b412a894f2ee215ac7ca80f925d6570c7af818f269100ae00c80351efe088c1d18f9f019a3e440b8933d115622c4466890d009e3d7ca808f6f2faa3e4c28081e90682065c41f87891d6e0e9c6b183330055013e027803580320334c158f91006a02ec0164035803233dc75b80351ebe0e8c7cf85bf1a5634a4a1788ad129e5dc42b5878501aa3e547cb8f930aae04dc14a8bd30dc23dbc17d870703ea519a029d24f0216014c05e910480a7493c08583a322ee45cc8ab933d1156233408b8f151a06014c85d950120d9045e927810b22e6045c83682110f1e5ee208bcd0522c603e48b5410baede0e8c085917522ca3a9c0848105220e3c5c8b69783115a253c12a80f925d6570c837818f02b1042e0858117018243e208bc10b021a17041b28ea7021243f48818efb007250bc45588ad0ad61e144a08255129e43fc97581372b86155c0c786e10c5205fc089c64305f617fc0aa87068217042c086c10506e5)))) (q (q (ReplayFast.packedGroup 6 0x2fac9f3800b186500861c2825b18024f9c64f800b8606057c0054015802a000a00bc0110012025c001850101c211c419783ff081a103cb6d87af08da005c05f80150235005e0018beb002b065c16c40118012025c001850101c211c400880151a96103cb6d8b7f16a60c0c0cb80a2802b20fc00485010006038423885ab002a2eac1e8832f16c60e1404b801100ee032c00280ad013e32ec16b846d244249d427787d90b961efc3d787bd10062f44214842723b606ec5d086370dde2dfc393826b178a2f2c1818bc902ee009a00ac003070a01dc12d80cb08e231c441f802124ea149c00b841b2ff20052010c25b000601dc238838518e2139c2748017002b00545bd838f1739005e3c181e0802b005423f8b85071e2e9a00ac30b16f900462388b8d107e103c94e819c8017028c134826102a50026a23800b0e321ef43d787c10f7e1edc00285ab015a196c41a836d08a6171c19180f106a208bcb158b612dfe08540f780150062002433985ff0d6600142e3820904863a7412e82d92516090c29d893f129248bc44d8249006a00ea005c0050b5602b4005832306a23a74b158b612dfe085442580150022161c2c48ce700120622008c00b06460d44b158011000a0854b7f8e9d00420c8c42580170e42008c26684cb0fd6112c1fe4023ae4611bc27880ea802f0c8c42581888017200400240098626037c0e8400781fe01c412980e8800b001400380cb002d001e2d5800706aa4b22003c0bb000b01449278087000a001c06b400580a2001433280590096011401185ab015202540cb884b042a4d6c04797d501f2094491681db25520e2460b4007808a008c1818051000a199402c80870e720df40548095032e08545b0800703b65f5407c400797d24f9c617400580a2008c0268045010e016406080f5007202a404a80d7032e07a4181833507c6001c0208005056e14d4004800b01010166043804b008a013401180510b56024403f86b301ae0c0c19a805881233a7407a4087809601442d586cf00ff1e14a1b92c8808b012c022806e809701440608051021a008c025834f00a21ce405a404b809601bc181804d06661acc02cc2bb0aae0272026c0512ede03ca025c34f01ad012603080390a02242c03f4045a456014201fc59b2d6a4b246f4828127b9009e01e80270146021ca4488cb08a6054a01ec00306460974028804900d602bc01e80ed077e0444263820f03fa090c2b3860d2efa4d44026935906361aac0d58139012100f612e8051007a00fc0018b81064500fe12e804904b6186c02e803f001a097497382430092186cadc889d245e0924135950105b100fe12e805125ce090c26385a7009202bc2e580530cae039c38b9313070500f6263803c801f05d4bfc400384ba003c0288049022e033c089800d0196087c067825b014a154ca398243008a07acadc88a311c6228445e8121009217fc15386b3113a00fc03480a70a52046406585010226012c028806b01ee11c419380a104060b640c78059298a0534001827504de36c414e826b024e0f9410c8ca723c21c44bf0827b01d609242d6823e814b0484024811d01490486089805101ee026a08ec113009217fc00681eb0329046630d8048822f131c052411380a201246a880a58c2e090a04dc0a50019014e0578438801f003c30d804904b9011ea888242801f09740ae805104b64b9c12184c708e20a8c0248e9101ee044c029804701da003c04d82d907c6045c28080c8822f03b45d54113822607ac0f482d4822701449738243098e012430c860b022609f4a4441138092044c333847100a203dc9738243098e169c15185ff06a61cd43598cc90019044e0288471054603dc1a9805101ee01ec9738243098e11c415180491d2217fc61e83e305aa0b24153411180a21694b2782430b56131a03dc471109e0cd404c404187c607a402083350606065c0038003056e22fc004889700f5001e0cb88ed11de22fc44c9239000e0ae2087cbff2b463002009c0130459042e00982328213004c8184107802640b2082c0131ae9040e0098fde81f3004c7f240f58026402a079c0132019038e0098fda81b7004c6bc40d98026400a06bc0131ff9034e0098ff8819b004c7a940c580263f6205ec0131fc102ee0099016802f004c00b40b98026408205bc013205d02ae00990188153004c7f9409d8026403a04ac0131fad023e00990128113004c815407d8026409a037c0131d99019e009900680cb004c6b44049a5ce090c02482d900a2131c13e815d0dc9012602880f7016e012403292e70486131c033813b068a085a033c04900ce084c16c406780920764037820125ce090c03380512b72227491784c71096169c135950129c60922037c06500190126032800d00920114032805101ee02dc0378323065600f4263807d05460b641a982a32ce604f420694832f8501f601e8051098e033c367832700a24c84263406fa5ce090c02884c700de0604135406f809200f403780672caa227491782d92a020922037c03d00a2131c32b953680934b9c024824280cf014407b83868093014426394bf02660484930806b015e01241b5806501ee02dc2d380af048a09f4006826b007e3abc12485cb0cae0c4ca5a9488808b0114028406580a200f4263827d00d602bc023836b06b1017e19c809c80bb0174184816b05a1) (q (ReplayFast.packedGroup 6 0x185c2cd88430cd5005e9738004802b01440028617007d001600c805100561e3400a802f000a155c7338012800b001401280cc802b006400b801500a1006600b803500a2006406280d3015600740668107004e09cc009856b01aa02e419c891300a209cc0098785020a013c4508255113a252c028808900fa15ac03085b701560364181806d0571009e0b581ed170202e200ec005020d00660158005019a01443c2802900e9005e028825b003a00640138103000a005a013c0510ada00ec02080bc80330144307801300320074071855700a2009492780cc803b00ac00c801d00a2009c2b6800500720332013c00500a2096c00b401d800a0334028878d1cce00bc4a28012803301441cc8051020e096c01a801d0f0a15ac00c8026803b041c028856d06de02dc3c4801c80831e3c00e403b8732014201cc59b0f1200a42f2402f81b61e342b5802f0bd900d60588050802b60ac069401380de09742cd8022800302c4000805080175174067400180022d6c1c28421001603f40ae400b806a09042e580c3058900069e9803b00160904c238035263e172c12d86770c6a023401c863b0c725a3c07780010026005496c89c91386272c4e68955121e263449d82fd19262fcc0208783048e0bb403c8c7b23b61bf464b804b051a323c022844d1912483c641835d08e212b40214045859610ca020d3d3007218ec12080010cee096c2e5931f006a611c005803b0c6a023431c8013002a4b644e5898d05fa2fcc64989c912aa010412382ed00f231ec8ed80450097148c61b8d22808b012c14640438a0a134c6464041800219dc12d85cb04824c7c01a9847001600ec9e98635011a00e431d86390026005496c89cb131a0bf464c89c913625a3c07781cf06020c8c02183531905005633b85cb04824c7c01a9847001600ec9e98635011a00e431d863900025a3c077825b19362fdc17e898b1222254c00a9303051a32440208331089a322c022804b8cce21ea022c7830dfa327490783571909010664a90d918fa1e0c03c824705d9004eb4780ef04b610d400982fd131627144a9804117ee0054222844126060cc46544041888e542439b87fd0892110c5fa87cd17da2fbc5f892d317f1004e5f984491935000612098470b964f4c01c863b2d1e03bc31a8639011a00ec005803504b619dc00084350806101c08588d711b627144a9899105fa004c28e93030646521400a83530136542465b4013802633642248c0c802711042218c1280030904c2385cb27a600e431d968f01de023401d800b04b619dc00092d91382272c4e688d51112263449d82fd0082004c60684d72b361424238804306a6300a021c07b00bd004e33b816f0216004c26884e509ba135c0df8cdd256e334a020d68f01de096c291851d050a0c8ca42809b06a632dc6018c3f028605bc0cf400180820904c2385cb27a600e431d968f01de18d431c808d0076002c01a825b0cee0004662804319b21474191809b06a632fa021cc1302de135c08588d711b223144a98939033e0054acd813b08e23a4466784732fc23352000c241308e172c9e980390c765a3c07786350c72023401d800b006a096c33b82fd1316254c00a93030001005620d84271a46341c9b4870b0f06091c2fc8357197a3014650807905d9000633b825b05fa262446a8041011a00d4000810b09a2135c1bd8cc280034f4c01c863b0cee096c17e89911276010412098470b965a3c0778639011a00ec0058035082205bc6078c0b07b214240008783002a43644319368800311c4000835d1809010612098470b964f4c01c863b2d1e03bc31a8639011a002c98f825b0cee0d7c27092c700e64c0c020840702de010c96c8c13181e0bf44c8893b07b214242388391071230543cc8c04808713844e589cd131a24ec17e8c0d2b3614242388391071230443cc8c028083138402088d711b623644e288f5132224e417e804500865d241708c1319b2337c1c681c0808b27148ed8e69066210d496c8ccf19b20f44022850919c20e4437b8ce2808b1fcc1694043995a024c5fd404189c2042a01cc03b011a00e40d18241308e172c05785650c9601040b68661018e509a020c1b90aca068c12098470b9615fc17989b910b606a469193d905d60bd4384403b8482611c2e580fd26465a3c01d92a109ee0104233403b81fa0904c2393f90b960a62005c00b0075010631e8a6a80770104021803b16b642e41c282468077010c01d93d30c7601041209847263e172cb4780ef01f62de4172404380764f4c2fb808d0482611c01a86570b4e0a8441f805313e2293403140418c2e00ee2a2808d007355041574035810a00840ae4031885a01c407f40278b3a39442f680050229008e2e392c880430b0403285c71355005e08a8ea6802b1e0c43c400b8b8e4d9a001c2d90012001400582cd24ce03b400180e1288e090c2d58b690086091413580c90a02098412480151126020c3cf977a802b0024002800b059a499c0768003048a065ca23824325d6092a001c0030321002e005824502ba09f410587d68017002c008c0c906920574156400b8012038412d84710b560054001807702ba0e1428080970022005c00583eb271a20fc01080bf17fa301c23f810f0f7e4c2a010c2ff0e2e1afc15a400b8022002404b80030a020e14070825b002a05741978021017e) (ReplayFast.packedGroup 4 0xf4a888243006a155c015801907825864191833310960344449845a803300ac00b9511048600d40348245007a155c02a8033016604ec452889d114224bc4a5825512864ec497593fb25c20bec0c785ff0d661f6c1dc89832992591c1918037065a0f842808339130e127449695bd2d2a201c35181c2802f005c02a80010c36007a00bc02b002e071c1e980130017002c1214017838e005c01c800c802f00d417240078032005a002c019000e0012007c019001d00fe13d80048077039400240399262001201bc2ab000900d60028019048d00c600c811e805f01cc002402d80320d4a015c019019100a60358004804f006404c40258b8e0012011c005003200c200ec0050b32008a00cc019305609b4abb801980320094065801c804b00641364015802a219c40b81568043185c2d0866a803b001410f805b049500664638004802f0ef40024015815e0016002861b00a2005410393dd0ad6561c0154015800a04bc02880050c3615ac0a4802106b2014400a80130ad602cc0028057020e1e3c2f6811507be042200ac00500a2186c2cd80cd04224f749644005802a001400b86171e1a00da00bc017002a001402880210c2e158401696351e1a1b4436092030206185c028859b1e1a158468280cd272a004c0cb801900ce04a48c7401980a2))) (q (ReplayFast.packedGroup 3 0xc7a000c0110b4e002c0658003107e0004080801310e1000641f800b0006032c2d3800126b6003c0038216801f20fc43895710202002c00180cb0b4e003c009c28f002a022c0168d62801f002c00180cb0b4e00049ad801b001e085c009803e803701dc01840138052004a00cc00b00b9005e2cd800c8023009403a400d804a4b22005c24b001600340138011006a006a006c0172a32003200bc017048a00f412180350aae032c00c830324922264448890d12960034004833501ba012410f87412d9900660678243006a30a4006c00d0017005c122803d003200ac005817304d9006600c80cb006a011a00cc017048a) (q (ReplayFast.packedGroup 2 0x74000826c8007000c002859b0485001600682428007000400b803480031e0c00880012a3e000428e82450002143428e80cb08e2002442585a7007a006c5c0800309724d6c6f9858700460014017803a80070004238800917020064425944b0b4e38dc399872f0cd6008438c87170d6617fc12192c31992) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39980 : (runProg 6 (evenMask 217) (s39980,get4 s39980 0) p39980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h52 h54 h85 h99 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s39980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3077 u44 44) u52 52) u64 64),Z7084,(R u1 Z3 1)⟩,⟨(R u110 Z707 110),(R Z4006 u8 8),(R Z7809 u54 54),(R u110 Z707 110)⟩,⟨(R u27 Z1362 27),Z4955,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2126,(R (R Z6352 u21 21) u85 85),Z2126,Z2126⟩⟩,⟨⟨Z165,Z3321,Z7228,Z165⟩,⟨Z814,Z4246,Z814,Z814⟩,⟨Z1508,Z5209,Z1508,Z1508⟩,⟨Z2392,(R Z6560 u54 54),Z2392,Z2392⟩⟩,⟨⟨Z390,Z3536,Z7403,Z390⟩,⟨Z1000,Z4552,Z1000,Z1000⟩,⟨Z1620,Z5986,Z1620,Z1620⟩,⟨(R u116 Z2692 116),(R Z6784 u99 99),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3722,(R (R Z7573 u21 21) u85 85),(R u91 Z548 91)⟩,⟨Z1199,(R Z4789 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1892 101),(R Z6157 u54 54),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u128 Z2894 128),(R (R Z6933 u21 21) u85 85),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3155,Z7118,(R u65 Z27 65)⟩,⟨Z732,Z4054,Z732,Z732⟩,⟨(R u91 Z1383 91),Z5064,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2159 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩⟩,⟨⟨Z191,Z3375,Z7270,Z191⟩,⟨(R Z878 u85 85),Z4320,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1528,(R Z5324 u124 124),Z1528,Z1528⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6620 u54 54),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z406,Z3579,Z7434,Z406⟩,⟨(R u116 Z1028 116),(R Z4624 u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1650 128),Z6038,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2781,(R (R Z6810 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R Z590 u44 44),Z3786,(R (R (R (R Z7602 u21 21) u54 54) u85 85) u99 99),(R Z590 u44 44)⟩,⟨(R Z1227 u8 8),(R Z4815 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6214,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2923 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3199 128),Z7177,(R u1 Z43 1)⟩,⟨Z759,Z4136,Z759,Z759⟩,⟨(R u27 Z1400 27),Z5098,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R Z6430 u21 21) u85 85),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩⟩,⟨⟨Z293,Z3432,(R (R Z7321 u21 21) u85 85),Z293⟩,⟨Z911,(R Z4412 u124 124),Z911,Z911⟩,⟨Z1544,Z5538,Z1544,Z1544⟩,⟨(R u116 Z2570 116),Z6723,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z466,Z3633,(R (R Z7490 u21 21) u85 85),Z466⟩,⟨Z1133,(R Z4700 u124 124),Z1133,Z1133⟩,⟨Z1760,Z6070,Z1760,Z1760⟩,⟨Z2813,(R Z6854 u99 99),Z2813,Z2813⟩⟩,⟨⟨Z619,Z3858,(R Z7652 u99 99),Z619⟩,⟨Z1247,(R (R Z4846 u8 8) u124 124),Z1247,Z1247⟩,⟨(R u37 Z1974 37),(R Z6258 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z6990,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3246 128),Z7203,(R u1 Z92 1)⟩,⟨Z781,Z4188,Z781,Z781⟩,⟨(R Z1473 u21 21),Z5164,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),Z6488,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z343,Z3471,(R Z7359 u54 54),Z343⟩,⟨(R u27 Z941 27),Z4480,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1570 27),(R (R Z5844 u112 112) u124 124),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z6752,Z2594,Z2594⟩⟩,⟨⟨Z506,Z3689,Z7526,Z506⟩,⟨Z1154,(R Z4756 u8 8),Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z6112,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2856,(R (R Z6904 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z676,Z3882,(R Z7730 u54 54),Z676⟩,⟨Z1307,(R Z4893 u8 8),Z1307,Z1307⟩,⟨Z2050,Z6304,Z2050,Z2050⟩,⟨(R u121 Z2977 121),Z7051,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z3117 57),(R (R Z7095 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z711,(R Z4020 u8 8),Z711,Z711⟩,⟨(R u27 Z1367 27),(R Z4972 u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z6362,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩⟩,⟨⟨Z174,Z3337,Z7238,Z174⟩,⟨Z824,Z4260,Z824,Z824⟩,⟨Z1512,(R Z5240 u112 112),Z1512,Z1512⟩,⟨Z2406,(R Z6571 u99 99),Z2406,Z2406⟩⟩,⟨⟨Z394,Z3546,(R (R Z7411 u21 21) u85 85),Z394⟩,⟨(R Z1011 u52 52),Z4568,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1631 u64 64),(R Z5994 u99 99),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z6793 u21 21) u85 85),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u91 Z557 91),Z3758,(R (R (R Z7579 u21 21) u85 85) u99 99),(R u91 Z557 91)⟩,⟨Z1203,(R Z4800 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1896 101),Z6172,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u128 Z2899 128),Z6941,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3181 u46 46) u64 64),Z7129,(R u65 Z31 65)⟩,⟨Z744,Z4080,Z744,Z744⟩,⟨(R u91 Z1388 91),(R Z5070 u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,(R (R Z6407 u21 21) u85 85),Z2170,Z2170⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3382,(R (R Z7294 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z887,Z4336,Z887,Z887⟩,⟨Z1532,(R Z5370 u124 124),Z1532,Z1532⟩,⟨(R u121 Z2519 121),(R Z6680 u54 54),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u1 Z417 1),Z3598,Z7445,(R u1 Z417 1)⟩,⟨Z1032,Z4648,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6046,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2794,(R Z6820 u99 99),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z598 108),Z3792,(R (R Z7610 u21 21) u85 85),(R u108 Z598 108)⟩,⟨Z1233,(R Z4826 u8 8),Z1233,Z1233⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6223 u54 54),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2927 57),(R (R Z6963 u21 21) u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u110 Z3203 110),(R Z7185 u54 54),(R u65 Z63 65)⟩,⟨Z765,Z4150,Z765,Z765⟩,⟨(R u27 Z1404 27),(R Z5108 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R Z6439 u21 21) u54 54) u85 85),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩⟩,⟨⟨Z297,Z3439,(R (R Z7327 u21 21) u85 85),Z297⟩,⟨Z922,Z4432,Z922,Z922⟩,⟨Z1549,(R Z5591 u112 112),Z1549,Z1549⟩,⟨Z2577,Z6731,Z2577,Z2577⟩⟩,⟨⟨Z478,Z3641,(R (R Z7496 u21 21) u85 85),Z478⟩,⟨Z1137,Z4716,Z1137,Z1137⟩,⟨Z1773,(R Z6089 u54 54),Z1773,Z1773⟩,⟨Z2824,(R Z6875 u54 54),Z2824,Z2824⟩⟩,⟨⟨Z642,Z3862,(R Z7664 u54 54),Z642⟩,⟨Z1251,(R Z4853 u8 8),Z1251,Z1251⟩,⟨(R u101 Z1998 101),(R Z6282 u54 54),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2945 121),(R Z7004 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨Z113,(R u128 Z3292 128),Z7207,Z113⟩,⟨Z790,Z4208,Z790,Z790⟩,⟨(R Z1495 u85 85),(R Z5174 u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2375 110),(R Z6498 u99 99),(R u110 Z2375 110),(R u110 Z2375 110)⟩⟩,⟨⟨Z350,Z3489,(R (R Z7367 u54 54) u99 99),Z350⟩,⟨(R u91 Z964 91),(R Z4504 u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),(R Z5942 u54 54),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2618 u52 52),Z6762,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z510,Z3694,(R Z7534 u99 99),Z510⟩,⟨Z1168,(R (R Z4761 u8 8) u112 112),Z1168,Z1168⟩,⟨(R u116 Z1860 116),(R (R Z6118 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z6912,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z683,(R Z3974 u8 8),(R Z7739 u99 99),Z683⟩,⟨Z1330,Z4907,Z1330,Z1330⟩,⟨Z2060,Z6310,Z2060,Z2060⟩,⟨(R u121 Z2981 121),Z7057,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z3136 121),(R (R Z7099 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R u110 Z715 110),(R Z4032 u8 8),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u27 Z1372 27),(R Z5038 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 Z2148 110),Z6372,(R u110 Z2148 110),(R u110 Z2148 110)⟩⟩,⟨⟨Z181,Z3351,Z7252,Z181⟩,⟨(R Z828 u112 112),Z4276,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1518,(R Z5265 u124 124),Z1518,Z1518⟩,⟨(R Z2431 u112 112),(R (R Z6590 u54 54) u99 99),(R Z2431 u112 112),(R Z2431 u112 112)⟩⟩,⟨⟨Z398,Z3566,(R (R Z7415 u21 21) u85 85),Z398⟩,⟨Z1016,Z4584,Z1016,Z1016⟩,⟨(R u128 Z1641 128),Z6010,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u37 Z2712 37),Z6798,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z566,Z3764,(R (R Z7586 u21 21) u85 85),Z566⟩,⟨Z1210,(R Z4804 u8 8),Z1210,Z1210⟩,⟨(R u101 Z1901 101),(R (R Z6181 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z6947,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u110 Z3187 110) 128),(R (R Z7142 u54 54) u99 99),Z35⟩,⟨Z748,Z4108,Z748,Z748⟩,⟨(R u91 Z1392 91),Z5076,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2197 108),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3388,(R (R Z7307 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z896,(R Z4360 u124 124),Z896,Z896⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨Z2537,Z6713,Z2537,Z2537⟩⟩,⟨⟨(R u65 Z437 65),Z3613,(R Z7453 u99 99),(R u65 Z437 65)⟩,⟨Z1036,(R (R Z4664 u112 112) u124 124),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6051 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,Z6829,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z604 108),Z3829,Z7633,(R u108 Z604 108)⟩,⟨Z1238,(R Z4834 u8 8),Z1238,Z1238⟩,⟨(R u37 Z1960 37),Z6238,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3232 u64 64),Z7191,(R u65 Z67 65)⟩,⟨Z772,Z4160,Z772,Z772⟩,⟨(R u91 Z1425 91),(R Z5131 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z6450,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3446,(R Z7334 u99 99),(R Z321 u8 8)⟩,⟨Z930,Z4448,Z930,Z930⟩,⟨Z1553,(R Z5636 u112 112),Z1553,Z1553⟩,⟨(R u116 Z2581 116),Z6738,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z484,Z3651,(R Z7503 u99 99),Z484⟩,⟨Z1141,(R Z4738 u8 8),Z1141,Z1141⟩,⟨Z1791,Z6094,Z1791,Z1791⟩,⟨Z2839,Z6887,Z2839,Z2839⟩⟩,⟨⟨Z666,Z3868,(R Z7688 u99 99),Z666⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4858 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2011,Z6293,Z2011,Z2011⟩,⟨(R u57 Z2949 57),Z7029,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z7215 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R Z799 u8 8),Z4220,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1500,(R Z5184 u124 124),Z1500,Z1500⟩,⟨(R (R u110 Z2379 110) u112 112),(R Z6523 u54 54),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩⟩,⟨⟨Z382,Z3508,(R Z7389 u54 54),Z382⟩,⟨(R u91 Z977 91),Z4520,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z5962,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2674 116),Z6768,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3710,(R Z7543 u54 54),(R u27 Z522 27)⟩,⟨Z1182,(R Z4767 u8 8),Z1182,Z1182⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6126,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2886 116),(R (R Z6919 u21 21) u85 85),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z698,(R Z3982 u8 8),Z7761,Z698⟩,⟨Z1350,Z4926,Z1350,Z1350⟩,⟨(R u57 Z2067 57),Z6332,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7068,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3143 121),Z7108,(R u65 Z23 65)⟩,⟨Z724,(R Z4042 u8 8),Z724,Z724⟩,⟨(R u91 Z1379 91),Z5059,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6391 u54 54),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩⟩,⟨⟨Z187,Z3357,(R Z7260 u99 99),Z187⟩,⟨(R u1 Z840 1),Z4300,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1523,(R Z5294 u112 112),Z1523,Z1523⟩,⟨Z2444,Z6612,Z2444,Z2444⟩⟩,⟨⟨Z402,Z3574,Z7424,Z402⟩,⟨(R u116 Z1022 116),Z4608,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1646,Z6022,Z1646,Z1646⟩,⟨(R u101 Z2734 101),(R (R Z6806 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z577,Z3780,(R (R (R Z7594 u21 21) u54 54) u85 85),Z577⟩,⟨Z1219,(R Z4811 u8 8),Z1219,Z1219⟩,⟨(R u101 Z1932 101),Z6196,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2916 57),Z6951,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3195 128),Z7165,(R u1 Z39 1)⟩,⟨Z753,Z4126,Z753,Z753⟩,⟨(R u27 Z1396 27),(R Z5085 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),(R (R Z6418 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3412,Z7315,(R (R Z271 u8 8) u38 38)⟩,⟨Z905,Z4376,Z905,Z905⟩,⟨Z1540,Z5439,Z1540,Z1540⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R Z6718 u21 21) u85 85),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z455,Z3618,Z7466,Z455⟩,⟨Z1109,Z4680,Z1109,Z1109⟩,⟨(R Z1735 u38 38),Z6062,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2806,Z6843,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z610 108),Z3835,Z7644,(R u108 Z610 108)⟩,⟨Z1243,(R Z4840 u8 8),Z1243,Z1243⟩,⟨(R u37 Z1970 37),Z6250,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),(R Z6979 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3239 128),Z7197,(R u65 Z71 65)⟩,⟨Z776,Z4176,Z776,Z776⟩,⟨Z1450,(R Z5158 u112 112),Z1450,Z1450⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6476,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩⟩,⟨⟨Z326,Z3465,(R Z7350 u54 54),Z326⟩,⟨Z934,Z4464,Z934,Z934⟩,⟨(R u27 Z1560 27),(R (R Z5735 u112 112) u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z6748,Z2585,Z2585⟩⟩,⟨⟨Z498,Z3663,Z7512,Z498⟩,⟨(R Z1145 u85 85),(R Z4752 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1825,Z6105,Z1825,Z1825⟩,⟨Z2850,(R Z6898 u54 54),Z2850,Z2850⟩⟩,⟨⟨Z671,Z3876,(R Z7700 u99 99),Z671⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4884 u8 8) u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6298 u21 21) u85 85),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z2953 57),Z7043,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z161,(R u128 (R (R Z3315 u112 112) u124 124) 128),(R (R Z7219 u21 21) u85 85),Z161⟩,⟨Z806,Z4232,Z806,Z806⟩,⟨Z1504,(R Z5191 u124 124),Z1504,Z1504⟩,⟨Z2383,Z6538,Z2383,Z2383⟩⟩,⟨⟨Z386,Z3514,Z7399,Z386⟩,⟨Z985,Z4540,Z985,Z985⟩,⟨(R u91 Z1598 91),Z5976,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2683 116),(R Z6776 u54 54),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3716,(R (R Z7567 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R Z1195 u85 85),(R Z4785 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6134 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z6927,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z703,(R Z3996 u8 8),(R Z7774 u99 99),Z703⟩,⟨Z1355,Z4935,Z1355,Z1355⟩,⟨(R u121 Z2100 121),Z6344,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7072,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3105,Z7085,(R u1 Z5 1)⟩,⟨Z708,(R Z4008 u8 8),Z7810,Z708⟩,⟨(R u27 Z1363 27),(R Z4959 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2137,Z6354,Z2137,Z2137⟩⟩,⟨⟨(R Z166 u8 8),Z3322,Z7230,(R Z166 u8 8)⟩,⟨Z815,Z4248,Z815,Z815⟩,⟨Z1509,(R Z5215 u112 112),Z1509,Z1509⟩,⟨Z2395,Z6562,Z2395,Z2395⟩⟩,⟨⟨Z391,Z3539,Z7406,Z391⟩,⟨Z1001,Z4556,Z1001,Z1001⟩,⟨(R Z1628 u64 64),Z5990,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6785,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u91 Z550 91),Z3750,(R (R (R Z7575 u21 21) u54 54) u85 85),(R u91 Z550 91)⟩,⟨(R Z1200 u85 85),(R Z4795 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1893 101),(R Z6158 u54 54),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z6934,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3158,(R Z7119 u99 99),(R u65 Z28 65)⟩,⟨Z733,Z4056,Z733,Z733⟩,⟨(R u91 Z1384 91),Z5065,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2160 110),(R (R Z6404 u21 21) u85 85),(R u110 Z2160 110),(R u110 Z2160 110)⟩⟩,⟨⟨Z192,Z3376,(R Z7284 u54 54),Z192⟩,⟨Z883,Z4324,Z883,Z883⟩,⟨Z1529,Z5341,Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z6622,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u1 Z408 1),Z3589,(R Z7435 u99 99),(R u1 Z408 1)⟩,⟨Z1029,Z4628,Z1029,Z1029⟩,⟨(R u128 Z1651 128),Z6040,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2786,(R (R Z6813 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨Z592,Z3787,(R (R (R Z7603 u21 21) u85 85) u99 99),Z592⟩,⟨Z1229,(R (R Z4819 u8 8) u112 112),Z1229,Z1229⟩,⟨(R u101 Z1937 101),Z6216,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2924 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u110 Z3200 110) 128),Z7178,(R u1 Z44 1)⟩,⟨Z760,Z4140,Z760,Z760⟩,⟨(R u27 Z1401 27),(R Z5099 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6432 u21 21) u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩⟩,⟨⟨Z294,Z3433,(R (R Z7322 u21 21) u85 85),Z294⟩,⟨Z914,Z4416,Z914,Z914⟩,⟨Z1545,(R Z5539 u124 124),Z1545,Z1545⟩,⟨(R u116 Z2571 116),Z6726,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z471,Z3635,(R (R Z7491 u21 21) u85 85),Z471⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨Z1761,Z6072,Z1761,Z1761⟩,⟨Z2815,Z6858,Z2815,Z2815⟩⟩,⟨⟨Z621,Z3859,(R Z7655 u99 99),Z621⟩,⟨Z1248,(R Z4847 u8 8),Z1248,Z1248⟩,⟨(R u101 Z1986 101),(R Z6260 u99 99),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2942 121),Z6996,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3247 128),Z7204,(R u1 Z99 1)⟩,⟨Z783,Z4192,Z783,Z783⟩,⟨Z1476,(R Z5165 u112 112),Z1476,Z1476⟩,⟨(R u101 Z2317 101),Z6494,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z347,Z3472,Z7360,Z347⟩,⟨(R u27 Z945 27),(R Z4488 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1571 27),(R (R Z5847 u112 112) u124 124),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,Z6753,Z2606,Z2606⟩⟩,⟨⟨Z507,Z3690,(R Z7528 u54 54),Z507⟩,⟨Z1157,(R Z4757 u8 8),Z1157,Z1157⟩,⟨(R u116 Z1856 116),Z6113,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2857,Z6905,Z2857,Z2857⟩⟩,⟨⟨Z677,Z3883,(R Z7733 u99 99),Z677⟩,⟨Z1324,(R (R Z4898 u8 8) u124 124),Z1324,Z1324⟩,⟨Z2056,Z6305,Z2056,Z2056⟩,⟨(R u121 Z2978 121),Z7054,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3118 57),(R (R Z7096 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u110 Z712 110),(R (R Z4022 u8 8) u112 112),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u27 Z1368 27),(R Z4976 u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6364,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩⟩,⟨⟨Z175,Z3339,(R Z7239 u99 99),Z175⟩,⟨(R Z825 u112 112),Z4264,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1513,(R Z5244 u124 124),Z1513,Z1513⟩,⟨Z2427,(R Z6572 u99 99),Z2427,Z2427⟩⟩,⟨⟨Z395,Z3547,(R (R Z7412 u21 21) u85 85),Z395⟩,⟨(R Z1012 u52 52),Z4572,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1632 u64 64),(R Z5996 u99 99),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u116 Z2698 116) u124 124),Z6795,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R u91 Z558 91),Z3760,(R (R Z7580 u21 21) u85 85),(R u91 Z558 91)⟩,⟨Z1205,(R Z4801 u8 8),Z1205,Z1205⟩,⟨(R u101 Z1897 101),Z6176,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u128 Z2900 128),(R Z6943 u54 54),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3182 u46 46) u54 54) u64 64),Z7132,(R u65 Z32 65)⟩,⟨Z745,Z4084,Z745,Z745⟩,⟨(R u91 Z1389 91),Z5071,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2181,(R (R Z6408 u21 21) u85 85),Z2181,Z2181⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3384,Z7297,(R u37 (R u1 Z212 1) 37)⟩,⟨Z888,(R Z4344 u112 112),Z888,Z888⟩,⟨Z1533,(R Z5375 u112 112),Z1533,Z1533⟩,⟨(R u121 Z2523 121),Z6682,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u1 Z424 1),Z3599,Z7448,(R u1 Z424 1)⟩,⟨(R u116 Z1033 116),(R Z4652 u112 112),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6048,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,Z6821,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z600 108),Z3823,(R (R (R Z7624 u21 21) u54 54) u85 85),(R u108 Z600 108)⟩,⟨Z1235,(R Z4827 u8 8),Z1235,Z1235⟩,⟨(R u101 Z1941 101),(R Z6224 u54 54),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u110 Z3204 110),Z7188,(R u65 Z64 65)⟩,⟨Z768,Z4152,Z768,Z768⟩,⟨(R u91 Z1421 91),(R Z5112 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R Z6440 u21 21) u54 54) u85 85),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨Z298,Z3441,(R (R (R Z7329 u21 21) u54 54) u85 85),Z298⟩,⟨Z924,Z4436,Z924,Z924⟩,⟨Z1550,(R Z5601 u112 112),Z1550,Z1550⟩,⟨(R u116 Z2578 116),Z6734,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z480,Z3642,(R (R (R Z7498 u21 21) u54 54) u85 85),Z480⟩,⟨Z1138,(R Z4724 u124 124),Z1138,Z1138⟩,⟨Z1786,(R Z6090 u54 54),Z1786,Z1786⟩,⟨Z2829,Z6876,Z2829,Z2829⟩⟩,⟨⟨Z643,Z3863,(R Z7679 u54 54),Z643⟩,⟨Z1252,(R Z4854 u8 8),Z1252,Z1252⟩,⟨(R u101 Z1999 101),(R Z6284 u54 54),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,(R (R Z7006 u54 54) u99 99),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3294 128),Z7210,(R u65 Z115 65)⟩,⟨Z793,Z4210,Z793,Z793⟩,⟨Z1496,(R (R Z5175 u112 112) u124 124),Z1496,Z1496⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6500 u99 99),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩⟩,⟨⟨Z352,Z3491,(R Z7368 u99 99),Z352⟩,⟨(R u91 Z967 91),Z4508,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),Z5954,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2621 116),Z6765,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z511,Z3696,(R (R Z7536 u54 54) u99 99),Z511⟩,⟨(R Z1170 u21 21),(R Z4762 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6120 u21 21) u85 85),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R Z6914 u54 54),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z685,(R Z3976 u8 8),(R Z7745 u54 54),Z685⟩,⟨Z1331,Z4910,Z1331,Z1331⟩,⟨(R Z2061 u112 112),Z6312,(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u121 Z2982 121),Z7058,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z3137 121),(R (R Z7102 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R u110 Z716 110),(R Z4036 u8 8),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u27 Z1374 27),(R (R Z5039 u112 112) u124 124),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2150 110),Z6384,(R u110 Z2150 110),(R u110 Z2150 110)⟩⟩,⟨⟨Z184,Z3352,(R Z7254 u54 54),Z184⟩,⟨(R Z829 u112 112),Z4280,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1519,(R Z5270 u112 112),Z1519,Z1519⟩,⟨(R Z2432 u112 112),(R (R Z6592 u54 54) u99 99),(R Z2432 u112 112),(R Z2432 u112 112)⟩⟩,⟨⟨Z399,Z3568,(R (R Z7418 u21 21) u85 85),Z399⟩,⟨Z1018,Z4588,Z1018,Z1018⟩,⟨(R u128 Z1642 128),Z6012,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u37 Z2714 37),Z6801,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z567,Z3775,(R (R (R Z7588 u21 21) u85 85) u99 99),Z567⟩,⟨Z1212,(R (R Z4806 u8 8) u112 112),Z1212,Z1212⟩,⟨(R u101 Z1902 101),(R (R Z6182 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2904 116),Z6948,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3188 128),(R Z7149 u54 54),(R u1 Z36 1)⟩,⟨Z749,(R Z4112 u124 124),Z749,Z749⟩,⟨(R u91 Z1393 91),Z5077,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2200 108),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩⟩,⟨⟨Z247,Z3390,Z7310,Z247⟩,⟨Z898,Z4364,Z898,Z898⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨Z2541,Z6714,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z441 65),Z3614,(R (R Z7458 u54 54) u99 99),(R u65 Z441 65)⟩,⟨Z1095,(R Z4666 u112 112),Z1095,Z1095⟩,⟨Z1712,(R (R Z6052 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2803,Z6834,Z2803,Z2803⟩⟩,⟨⟨Z605,Z3830,(R Z7634 u99 99),Z605⟩,⟨Z1239,(R Z4836 u8 8),Z1239,Z1239⟩,⟨(R u37 Z1961 37),(R (R Z6241 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),(R Z6973 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3233 u64 64),Z7192,(R u65 Z68 65)⟩,⟨Z773,(R Z4164 u112 112),Z773,Z773⟩,⟨(R u91 Z1426 91),Z5132,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),(R Z6457 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3451,Z7338,(R Z322 u8 8)⟩,⟨Z931,Z4452,Z931,Z931⟩,⟨(R u27 Z1554 27),(R Z5656 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2582 116),Z6743,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z485,Z3654,Z7504,Z485⟩,⟨(R Z1142 u85 85),(R Z4740 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨Z2841,(R (R Z6888 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z668,Z3873,Z7692,Z668⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4861 u8 8) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2028,Z6295,Z2028,Z2028⟩,⟨(R u57 Z2950 57),(R Z7034 u54 54),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 (R Z3312 u124 124) 128),(R (R Z7216 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R Z801 u8 8),Z4224,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1501,(R Z5187 u124 124),Z1501,Z1501⟩,⟨(R u110 Z2380 110),(R Z6524 u54 54),(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨Z383,Z3509,Z7390,Z383⟩,⟨(R u91 Z979 91),(R Z4526 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),Z5964,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2676 116),Z6769,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z524 27),Z3712,(R Z7558 u54 54),(R u27 Z524 27)⟩,⟨Z1184,(R Z4770 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1879 37),Z6128,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u128 Z2887 128),Z6920,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z699,(R Z3984 u8 8),(R Z7766 u54 54),Z699⟩,⟨Z1351,(R Z4930 u112 112),Z1351,Z1351⟩,⟨(R u57 Z2074 57),(R Z6337 u54 54),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7069 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z3144 121),Z7113,(R u65 Z24 65)⟩,⟨Z726,(R Z4044 u8 8),Z726,Z726⟩,⟨(R u91 Z1380 91),Z5060,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6392 u54 54),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩⟩,⟨⟨Z188,Z3359,(R (R Z7262 u54 54) u99 99),Z188⟩,⟨(R Z852 u21 21),(R Z4304 u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1525,(R (R Z5295 u112 112) u124 124),Z1525,Z1525⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6617 u54 54),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z403,Z3575,(R Z7425 u99 99),Z403⟩,⟨(R u116 Z1025 116),(R Z4612 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1647 128),Z6030,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u101 Z2738 101),(R (R Z6807 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z579,Z3782,(R (R Z7595 u21 21) u85 85),Z579⟩,⟨(R Z1222 u8 8),(R Z4812 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z6198 u99 99),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u57 Z2917 57),Z6954,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u110 Z3196 110) 128),(R Z7170 u54 54),(R u1 Z40 1)⟩,⟨Z755,Z4128,Z755,Z755⟩,⟨(R u27 Z1397 27),Z5087,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2253 108),(R (R Z6419 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩,⟨⟨(R Z272 u38 38),Z3413,(R Z7317 u54 54),(R Z272 u38 38)⟩,⟨Z906,Z4384,Z906,Z906⟩,⟨Z1541,Z5462,Z1541,Z1541⟩,⟨(R (R Z2563 u52 52) u54 54),Z6720,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z459,Z3619,(R Z7480 u54 54),Z459⟩,⟨Z1112,(R Z4684 u124 124),Z1112,Z1112⟩,⟨Z1736,Z6064,Z1736,Z1736⟩,⟨Z2807,(R Z6845 u54 54),Z2807,Z2807⟩⟩,⟨⟨(R u108 Z611 108),Z3839,Z7647,(R u108 Z611 108)⟩,⟨Z1244,(R (R Z4842 u8 8) u112 112),Z1244,Z1244⟩,⟨(R u37 Z1971 37),Z6252,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),Z6982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z87,(R u128 Z3240 128),(R Z7199 u54 54),Z87⟩,⟨Z777,(R Z4178 u124 124),Z777,Z777⟩,⟨Z1457,Z5159,Z1457,Z1457⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6482 u54 54),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩⟩,⟨⟨Z331,Z3467,(R Z7353 u99 99),Z331⟩,⟨Z935,Z4468,Z935,Z935⟩,⟨(R u27 Z1564 27),(R Z5736 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,Z6749,Z2586,Z2586⟩⟩,⟨⟨Z499,Z3665,(R Z7519 u54 54),Z499⟩,⟨(R Z1146 u85 85),(R Z4753 u8 8),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1831,Z6106,Z1831,Z1831⟩,⟨Z2853,Z6899,Z2853,Z2853⟩⟩,⟨⟨Z672,Z3879,(R (R Z7702 u54 54) u99 99),Z672⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4885 u8 8) u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6300 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),(R Z7044 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R (R Z7222 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z808,Z4236,Z808,Z808⟩,⟨Z1505,(R Z5201 u112 112),Z1505,Z1505⟩,⟨Z2386,Z6540,Z2386,Z2386⟩⟩,⟨⟨Z387,Z3515,Z7400,Z387⟩,⟨Z989,(R Z4544 u124 124),Z989,Z989⟩,⟨Z1606,(R (R Z5977 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u116 Z2685 116),Z6779,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R (R Z7568 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R Z1196 u85 85),(R Z4786 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1889 101),Z6140,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2891 116),(R Z6929 u54 54),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4000 u8 8),(R (R Z7788 u54 54) u99 99),(R u110 Z704 110)⟩,⟨Z1356,(R Z4945 u112 112),Z1356,Z1356⟩,⟨(R u121 Z2106 121),(R (R Z6349 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7079 u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3106 57),Z7090,(R u1 Z6 1)⟩,⟨Z709,(R Z4012 u8 8),(R Z7815 u54 54),Z709⟩,⟨(R u27 Z1364 27),(R Z4963 u124 124),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6358,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩⟩,⟨⟨(R Z167 u8 8),Z3323,Z7233,(R Z167 u8 8)⟩,⟨Z817,Z4252,Z817,Z817⟩,⟨Z1510,(R Z5219 u124 124),Z1510,Z1510⟩,⟨Z2401,Z6564,Z2401,Z2401⟩⟩,⟨⟨Z392,Z3540,(R Z7408 u54 54),Z392⟩,⟨Z1003,Z4560,Z1003,Z1003⟩,⟨(R Z1629 u64 64),Z5992,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6790 u54 54),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u91 Z554 91),Z3752,(R (R Z7576 u21 21) u85 85),(R u91 Z554 91)⟩,⟨Z1201,(R Z4797 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1894 101),(R Z6160 u54 54),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u116 Z2897 116),Z6936,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3179 u46 46) u54 54) u64 64),(R Z7125 u54 54),(R u65 Z29 65)⟩,⟨Z739,Z4072,Z739,Z739⟩,⟨(R u91 Z1385 91),(R Z5066 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2161 110),(R (R Z6405 u21 21) u85 85),(R u110 Z2161 110),(R u110 Z2161 110)⟩⟩,⟨⟨Z193,Z3378,Z7285,Z193⟩,⟨Z884,Z4328,Z884,Z884⟩,⟨Z1530,Z5348,Z1530,Z1530⟩,⟨(R u57 Z2497 57),Z6624,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u1 Z411 1),Z3591,(R Z7441 u54 54),(R u1 Z411 1)⟩,⟨(R u116 Z1030 116),(R Z4640 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u128 Z1652 128),Z6042,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2790,(R (R (R Z6815 u21 21) u54 54) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z593,Z3789,(R (R Z7607 u21 21) u85 85),Z593⟩,⟨Z1230,(R Z4822 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1938 101),(R Z6221 u54 54),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2925 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u110 Z3201 110),Z7180,(R u1 Z45 1)⟩,⟨Z761,Z4144,Z761,Z761⟩,⟨(R u27 Z1402 27),Z5104,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R Z6437 u21 21) u54 54) u85 85),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨Z295,Z3434,(R (R (R Z7323 u21 21) u85 85) u99 99),Z295⟩,⟨Z918,Z4424,Z918,Z918⟩,⟨Z1547,(R (R Z5569 u112 112) u124 124),Z1547,Z1547⟩,⟨Z2573,(R Z6728 u54 54),Z2573,Z2573⟩⟩,⟨⟨Z472,Z3637,(R (R (R Z7492 u21 21) u85 85) u99 99),Z472⟩,⟨Z1135,(R Z4710 u124 124),Z1135,Z1135⟩,⟨Z1762,Z6082,Z1762,Z1762⟩,⟨Z2817,(R Z6860 u54 54),Z2817,Z2817⟩⟩,⟨⟨Z639,Z3860,(R (R Z7657 u54 54) u99 99),Z639⟩,⟨Z1249,(R Z4851 u8 8),Z1249,Z1249⟩,⟨(R u101 Z1987 101),Z6274,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2943 121),(R Z6998 u54 54),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3257,Z7205,(R u1 Z100 1)⟩,⟨Z784,Z4200,Z784,Z784⟩,⟨Z1483,(R Z5169 u124 124),Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z6496,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z348,Z3475,(R Z7362 u99 99),Z348⟩,⟨(R u27 Z951 27),Z4492,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u27 Z1572 27),Z5882,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2613,Z6754,Z2613,Z2613⟩⟩,⟨⟨Z508,Z3691,Z7529,Z508⟩,⟨Z1158,(R Z4759 u8 8),Z1158,Z1158⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6114,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2859,Z6907,Z2859,Z2859⟩⟩,⟨⟨Z679,Z3884,(R Z7736 u99 99),Z679⟩,⟨Z1326,(R Z4899 u8 8),Z1326,Z1326⟩,⟨(R Z2058 u112 112),Z6306,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2979 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3123 57),(R (R Z7097 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u110 Z713 110),(R (R Z4024 u8 8) u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1369 27),(R Z5005 u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2145 108),(R Z6366 u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩⟩,⟨⟨Z176,Z3341,(R Z7245 u54 54),Z176⟩,⟨(R Z826 u112 112),Z4268,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1515,(R Z5251 u112 112),Z1515,Z1515⟩,⟨(R Z2429 u112 112),(R Z6582 u99 99),(R Z2429 u112 112),(R Z2429 u112 112)⟩⟩,⟨⟨Z396,Z3550,(R (R Z7413 u21 21) u85 85),Z396⟩,⟨(R Z1013 u52 52),Z4576,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1636 128),Z5998,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6796,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z560,Z3762,(R (R Z7583 u21 21) u85 85),Z560⟩,⟨Z1206,(R Z4802 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1898 101),Z6178,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2901,Z6944,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3184 u46 46) u54 54) u64 64),(R Z7134 u54 54),(R u65 Z33 65)⟩,⟨Z746,(R Z4094 u112 112),Z746,Z746⟩,⟨(R u91 Z1390 91),Z5072,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2193 u44 44),(R (R Z6410 u21 21) u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3385,Z7299,(R u101 (R u65 Z227 65) 101)⟩,⟨Z890,Z4348,Z890,Z890⟩,⟨Z1534,(R (R Z5400 u112 112) u124 124),Z1534,Z1534⟩,⟨(R u121 Z2529 121),Z6684,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z429,Z3602,(R Z7450 u54 54),Z429⟩,⟨(R u116 Z1034 116),(R Z4656 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6049 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2800,(R Z6826 u54 54),Z2800,Z2800⟩⟩,⟨⟨Z602,Z3824,(R (R Z7625 u21 21) u85 85),Z602⟩,⟨Z1236,(R Z4828 u8 8),Z1236,Z1236⟩,⟨Z1958,Z6226,Z1958,Z1958⟩,⟨(R u121 Z2930 121),(R (R (R Z6968 u21 21) u54 54) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R (R Z7189 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z770,Z4154,Z770,Z770⟩,⟨(R u91 Z1422 91),Z5114,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,(R (R Z6441 u21 21) u85 85),Z2276,Z2276⟩⟩,⟨⟨Z300,Z3443,(R (R Z7330 u21 21) u85 85),Z300⟩,⟨Z927,Z4440,Z927,Z927⟩,⟨Z1551,(R Z5610 u112 112),Z1551,Z1551⟩,⟨(R u116 Z2579 116),(R (R Z6735 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z481,Z3644,(R (R Z7499 u21 21) u85 85),Z481⟩,⟨Z1139,(R Z4728 u124 124),Z1139,Z1139⟩,⟨Z1787,(R Z6091 u54 54),Z1787,Z1787⟩,⟨Z2830,(R Z6881 u54 54),Z2830,Z2830⟩⟩,⟨⟨Z647,Z3864,Z7680,Z647⟩,⟨Z1253,(R Z4855 u8 8),Z1253,Z1253⟩,⟨(R u101 Z2000 101),Z6286,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),(R Z7013 u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3299 128),(R Z7212 u54 54),(R u65 Z116 65)⟩,⟨Z796,Z4212,Z796,Z796⟩,⟨(R Z1498 u85 85),(R Z5177 u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u110 Z2377 110) u112 112),(R Z6521 u54 54),(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩⟩,⟨⟨Z380,Z3493,(R Z7374 u54 54),Z380⟩,⟨(R u91 Z970 91),Z4512,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),Z5956,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2627 116),(R (R Z6766 u21 21) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3707,(R Z7537 u99 99),(R u27 Z515 27)⟩,⟨Z1173,(R Z4763 u8 8),Z1173,Z1173⟩,⟨(R u108 Z1862 108),Z6124,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2884 u52 52) u64 64),Z6915,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z688,(R Z3978 u8 8),Z7746,Z688⟩,⟨Z1344,Z4921,Z1344,Z1344⟩,⟨(R Z2062 u112 112),(R Z6316 u99 99),(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨Z2999,Z7060,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3138 121),(R (R (R Z7104 u21 21) u54 54) u85 85),(R u65 Z21 65)⟩,⟨(R u110 Z717 110),(R (R Z4038 u8 8) u124 124),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u27 Z1377 27),(R Z5051 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2152,(R Z6389 u54 54),Z2152,Z2152⟩⟩,⟨⟨Z185,Z3353,Z7255,Z185⟩,⟨Z830,(R Z4288 u112 112),Z830,Z830⟩,⟨Z1520,(R Z5274 u124 124),Z1520,Z1520⟩,⟨(R Z2433 u112 112),(R Z6594 u99 99),(R Z2433 u112 112),(R Z2433 u112 112)⟩⟩,⟨⟨Z400,Z3570,(R (R (R Z7420 u21 21) u54 54) u85 85),Z400⟩,⟨(R u116 Z1019 116),(R Z4596 u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1644,(R Z6018 u54 54),Z1644,Z1644⟩,⟨(R u101 Z2729 101),(R Z6803 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z570,Z3776,(R (R Z7589 u21 21) u85 85),Z570⟩,⟨Z1214,(R Z4809 u8 8),Z1214,Z1214⟩,⟨(R u101 Z1903 101),Z6186,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u128 Z2905 128),Z6949,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u110 Z3192 110),Z7150,(R u1 Z37 1)⟩,⟨Z751,Z4114,Z751,Z751⟩,⟨Z1394,Z5079,Z1394,Z1394⟩,⟨(R u108 Z2203 108),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3401,(R Z7311 u99 99),(R (R Z269 u8 8) u38 38)⟩,⟨Z901,Z4368,Z901,Z901⟩,⟨Z1538,Z5433,Z1538,Z1538⟩,⟨Z2551,Z6715,Z2551,Z2551⟩⟩,⟨⟨(R u65 Z443 65),Z3615,(R Z7459 u99 99),(R u65 Z443 65)⟩,⟨Z1106,(R Z4668 u112 112),Z1106,Z1106⟩,⟨Z1726,Z6054,Z1726,Z1726⟩,⟨Z2804,(R Z6836 u54 54),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z606 108),Z3832,(R Z7640 u54 54),(R u108 Z606 108)⟩,⟨Z1241,(R Z4837 u8 8),Z1241,Z1241⟩,⟨(R u37 Z1962 37),(R (R Z6242 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),Z6974,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3234 u64 64),(R Z7193 u99 99),(R u65 Z69 65)⟩,⟨Z774,Z4168,Z774,Z774⟩,⟨(R u91 Z1428 91),(R Z5135 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2296 37),(R Z6458 u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3460,(R Z7340 u54 54),(R Z323 u8 8)⟩,⟨Z932,Z4456,Z932,Z932⟩,⟨(R u27 Z1558 27),(R (R Z5690 u112 112) u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2583 116),(R Z6745 u54 54),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z488,Z3656,Z7507,Z488⟩,⟨(R Z1143 u85 85),(R Z4741 u8 8),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1819,Z6101,Z1819,Z1819⟩,⟨Z2843,Z6891,Z2843,Z2843⟩⟩,⟨⟨Z669,Z3874,(R Z7694 u54 54),Z669⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4862 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2032 u38 38),Z6296,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u57 Z2951 57),Z7039,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R (R Z7217 u21 21) u85 85),(R Z139 u99 99)⟩,⟨(R Z803 u8 8),(R Z4226 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1502,Z5189,Z1502,Z1502⟩,⟨(R (R u110 Z2381 110) u112 112),(R Z6534 u99 99),(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩⟩,⟨⟨Z384,Z3510,(R Z7395 u54 54),Z384⟩,⟨(R u91 Z980 91),(R Z4528 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),Z5965,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2677 116),Z6771,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z528 27),Z3713,Z7559,(R u27 Z528 27)⟩,⟨Z1193,(R Z4774 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1881 37),Z6130,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2888,Z6922,Z2888,Z2888⟩⟩,⟨⟨(R u110 Z701 110),(R Z3988 u8 8),(R Z7771 u99 99),(R u110 Z701 110)⟩,⟨Z1353,Z4931,Z1353,Z1353⟩,⟨(R u57 Z2076 57),(R Z6339 u54 54),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7070,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3149 121),(R Z7115 u54 54),(R u65 Z25 65)⟩,⟨Z728,(R Z4046 u8 8),Z728,Z728⟩,⟨(R u91 Z1381 91),Z5061,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2157 108),Z6394,(R u108 Z2157 108),(R u108 Z2157 108)⟩⟩,⟨⟨Z189,Z3372,(R Z7263 u99 99),Z189⟩,⟨(R u65 Z859 65),Z4308,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1526,(R Z5300 u124 124),Z1526,Z1526⟩,⟨(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z6618 u54 54),(R (R (R Z2458 u44 44) u46 46) u64 64),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z404,Z3577,Z7426,Z404⟩,⟨Z1026,Z4616,Z1026,Z1026⟩,⟨(R u128 Z1648 128),Z6034,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u101 Z2740 101),(R (R Z6808 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z582,Z3783,(R (R (R Z7597 u21 21) u85 85) u99 99),Z582⟩,⟨(R Z1224 u8 8),(R Z4813 u8 8),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1934 101),Z6202,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2918 57),(R Z6956 u54 54),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3197 128),Z7174,(R u1 Z41 1)⟩,⟨Z757,Z4132,Z757,Z757⟩,⟨(R u27 Z1398 27),Z5089,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2258 108),(R (R Z6420 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩,⟨⟨Z284,Z3415,Z7318,Z284⟩,⟨Z908,Z4388,Z908,Z908⟩,⟨Z1542,(R Z5470 u124 124),Z1542,Z1542⟩,⟨(R (R Z2567 u52 52) u54 54),Z6721,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z460,Z3620,Z7481,Z460⟩,⟨(R (R Z1117 u21 21) u54 54),Z4688,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1737 u38 38),(R Z6066 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2808,Z6846,Z2808,Z2808⟩⟩,⟨⟨Z612,Z3840,(R Z7649 u54 54),Z612⟩,⟨Z1245,(R Z4843 u8 8),Z1245,Z1245⟩,⟨(R u37 Z1972 37),Z6254,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),(R Z6983 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3241 128),Z7200,Z88⟩,⟨Z778,(R Z4180 u124 124),Z778,Z778⟩,⟨(R Z1469 u21 21),Z5161,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6484 u54 54),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩⟩,⟨⟨Z334,Z3469,Z7354,Z334⟩,⟨Z936,Z4472,Z936,Z936⟩,⟨(R u27 Z1565 27),(R Z5737 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,Z6750,Z2587,Z2587⟩⟩,⟨⟨Z501,Z3666,Z7520,Z501⟩,⟨Z1147,(R Z4754 u8 8),Z1147,Z1147⟩,⟨(R (R Z1843 u44 44) u52 52),Z6108,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2854,Z6902,Z2854,Z2854⟩⟩,⟨⟨Z673,Z3880,(R Z7703 u99 99),Z673⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6301,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),Z7045,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3317,(R (R (R Z7224 u21 21) u54 54) u85 85),(R Z163 u8 8)⟩,⟨Z809,Z4240,Z809,Z809⟩,⟨Z1506,(R Z5205 u124 124),Z1506,Z1506⟩,⟨Z2388,Z6550,Z2388,Z2388⟩⟩,⟨⟨Z388,Z3528,Z7401,Z388⟩,⟨Z992,Z4546,Z992,Z992⟩,⟨Z1608,(R (R Z5978 u21 21) u85 85),Z1608,Z1608⟩,⟨(R u116 Z2686 116),(R (R Z6780 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u91 Z544 91)⟩,⟨(R Z1197 u85 85),(R Z4787 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1890 101),Z6150,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2892 116),Z6930,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z705,(R Z4002 u8 8),(R Z7789 u99 99),Z705⟩,⟨Z1357,Z4953,Z1357,Z1357⟩,⟨Z2112,(R (R Z6350 u21 21) u85 85),Z2112,Z2112⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z7082 u21 21) u85 85),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3112 57),(R Z7092 u54 54),(R u1 Z9 1)⟩,⟨(R u110 Z710 110),(R Z4016 u8 8),(R Z7846 u54 54),(R u110 Z710 110)⟩,⟨(R u27 Z1365 27),Z4964,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6359,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩⟩,⟨⟨Z172,Z3327,(R Z7235 u54 54),Z172⟩,⟨Z820,Z4256,Z820,Z820⟩,⟨Z1511,Z5237,Z1511,Z1511⟩,⟨Z2404,(R Z6570 u99 99),Z2404,Z2404⟩⟩,⟨⟨Z393,Z3545,Z7409,Z393⟩,⟨Z1006,(R Z4564 u112 112),Z1006,Z1006⟩,⟨(R Z1630 u64 64),(R Z5993 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2696 116),Z6791,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u91 Z555 91),Z3756,(R (R Z7578 u21 21) u85 85),(R u91 Z555 91)⟩,⟨Z1202,(R Z4799 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1895 101),Z6169,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2898 116),Z6938,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3180 u54 54) u64 64),(R Z7128 u99 99),(R u65 Z30 65)⟩,⟨Z742,Z4078,Z742,Z742⟩,⟨(R u91 Z1387 91),Z5069,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2162 110),(R (R Z6406 u21 21) u85 85),(R u110 Z2162 110),(R u110 Z2162 110)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3380,(R Z7290 u54 54),(R u37 (R u1 Z201 1) 37)⟩,⟨Z885,Z4332,Z885,Z885⟩,⟨Z1531,Z5352,Z1531,Z1531⟩,⟨(R u121 Z2516 121),(R Z6678 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u1 Z415 1),Z3593,(R Z7444 u99 99),(R u1 Z415 1)⟩,⟨(R u116 Z1031 116),Z4644,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1653,Z6044,Z1653,Z1653⟩,⟨Z2792,(R (R Z6816 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u108 Z595 108),Z3791,(R (R (R Z7609 u21 21) u54 54) u85 85),(R u108 Z595 108)⟩,⟨Z1232,(R Z4824 u8 8),Z1232,Z1232⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6222 u54 54),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2926 57),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3202,Z7183,(R u65 Z62 65)⟩,⟨Z764,Z4148,Z764,Z764⟩,⟨(R u27 Z1403 27),Z5106,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R (R Z6438 u21 21) u54 54) u85 85),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z296,Z3437,(R (R Z7324 u21 21) u85 85),Z296⟩,⟨Z920,Z4428,Z920,Z920⟩,⟨Z1548,Z5587,Z1548,Z1548⟩,⟨Z2574,Z6729,Z2574,Z2574⟩⟩,⟨⟨Z475,Z3639,(R (R Z7493 u21 21) u85 85),Z475⟩,⟨Z1136,(R Z4712 u124 124),Z1136,Z1136⟩,⟨Z1763,Z6084,Z1763,Z1763⟩,⟨Z2819,Z6861,Z2819,Z2819⟩⟩,⟨⟨Z640,Z3861,(R Z7658 u99 99),Z640⟩,⟨Z1250,(R (R Z4852 u8 8) u112 112),Z1250,Z1250⟩,⟨(R u101 Z1988 101),Z6276,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2944 121),Z6999,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3263,(R Z7206 u99 99),(R u1 Z101 1)⟩,⟨Z787,Z4204,Z787,Z787⟩,⟨(R Z1494 u85 85),Z5171,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2374 110),(R Z6497 u99 99),(R u110 Z2374 110),(R u110 Z2374 110)⟩⟩,⟨⟨Z349,Z3477,(R Z7365 u99 99),Z349⟩,⟨(R u27 Z954 27),Z4500,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1580 91),(R (R Z5902 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2616 u52 52),(R Z6761 u54 54),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z509,Z3692,(R Z7531 u99 99),Z509⟩,⟨Z1167,(R Z4760 u8 8),Z1167,Z1167⟩,⟨(R u108 Z1859 108),(R (R Z6117 u21 21) u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2869,Z6909,Z2869,Z2869⟩⟩,⟨⟨Z682,Z3885,(R (R Z7738 u54 54) u99 99),Z682⟩,⟨Z1329,(R Z4900 u8 8),Z1329,Z1329⟩,⟨(R Z2059 u112 112),Z6307,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z2980 121),Z7056,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3132 121),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u1 Z18 1)⟩,⟨Z714,(R Z4028 u8 8),Z714,Z714⟩,⟨(R u27 Z1371 27),(R Z5009 u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2147 108),Z6370,(R u108 Z2147 108),(R u108 Z2147 108)⟩⟩,⟨⟨Z180,Z3347,Z7249,Z180⟩,⟨(R Z827 u112 112),Z4272,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1516,(R Z5261 u112 112),Z1516,Z1516⟩,⟨(R Z2430 u112 112),(R Z6584 u99 99),(R Z2430 u112 112),(R Z2430 u112 112)⟩⟩,⟨⟨Z397,Z3564,(R (R (R Z7414 u21 21) u85 85) u99 99),Z397⟩,⟨(R Z1014 u52 52),(R Z4580 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1640,Z6000,Z1640,Z1640⟩,⟨Z2700,(R Z6797 u99 99),Z2700,Z2700⟩⟩,⟨⟨Z565,Z3763,(R (R (R Z7585 u21 21) u54 54) u85 85),Z565⟩,⟨Z1208,(R Z4803 u8 8),Z1208,Z1208⟩,⟨(R u101 Z1899 101),Z6180,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z6946 u21 21) u85 85),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3186 128),Z7135,(R u65 Z34 65)⟩,⟨Z747,(R Z4096 u112 112),Z747,Z747⟩,⟨(R u91 Z1391 91),Z5074,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2194 u44 44),(R (R Z6412 u21 21) u85 85),(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3386,(R Z7304 u54 54),(R u101 (R u65 Z233 65) 101)⟩,⟨Z894,Z4356,Z894,Z894⟩,⟨Z1535,Z5420,Z1535,Z1535⟩,⟨(R u121 Z2532 121),(R Z6702 u54 54),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u65 Z434 65),Z3603,Z7451,(R u65 Z434 65)⟩,⟨(R u116 Z1035 116),(R Z4660 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6050 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,Z6827,Z2801,Z2801⟩⟩,⟨⟨Z603,Z3828,(R (R (R Z7630 u21 21) u54 54) u85 85),Z603⟩,⟨Z1237,(R (R Z4831 u8 8) u112 112),Z1237,Z1237⟩,⟨(R u37 Z1959 37),Z6236,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3225,Z7190,(R u65 Z66 65)⟩,⟨Z771,Z4156,Z771,Z771⟩,⟨(R u91 Z1423 91),Z5117,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨Z317,Z3445,Z7333,Z317⟩,⟨Z929,(R Z4444 u112 112),Z929,Z929⟩,⟨Z1552,(R (R Z5635 u112 112) u124 124),Z1552,Z1552⟩,⟨(R u116 Z2580 116),Z6737,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z482,Z3645,Z7502,Z482⟩,⟨Z1140,(R Z4734 u8 8),Z1140,Z1140⟩,⟨Z1788,(R Z6092 u54 54),Z1788,Z1788⟩,⟨Z2831,Z6886,Z2831,Z2831⟩⟩,⟨⟨Z665,Z3866,(R Z7685 u54 54),Z665⟩,⟨Z1254,(R Z4857 u8 8),Z1254,Z1254⟩,⟨(R Z2009 u99 99),Z6288,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u57 Z2948 57),(R Z7028 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3305 128),Z7213,(R u65 Z117 65)⟩,⟨(R Z798 u8 8),Z4216,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1499 u85 85),(R Z5180 u124 124),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u110 Z2378 110) u112 112),(R Z6522 u54 54),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩⟩,⟨⟨Z381,Z3495,Z7375,Z381⟩,⟨(R u91 Z971 91),Z4516,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),Z5960,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2646 u99 99),Z6767,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u27 Z518 27),Z3708,Z7541,(R u27 Z518 27)⟩,⟨Z1180,(R (R Z4765 u8 8) u124 124),Z1180,Z1180⟩,⟨(R u116 Z1863 116),Z6125,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z6918,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z694 u46 46),(R Z3980 u8 8),(R Z7760 u54 54),(R Z694 u46 46)⟩,⟨Z1345,Z4924,Z1345,Z1345⟩,⟨(R Z2063 u112 112),Z6320,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7065 u54 54),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3142 121),(R (R Z7105 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z718,(R (R Z4040 u8 8) u124 124),Z718,Z718⟩,⟨(R u91 Z1378 91),Z5058,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R Z6390 u54 54),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩⟩,⟨⟨Z186,Z3355,(R Z7257 u99 99),Z186⟩,⟨(R u1 Z833 1),Z4292,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1521,(R Z5292 u112 112),Z1521,Z1521⟩,⟨Z2434,(R Z6596 u99 99),Z2434,Z2434⟩⟩,⟨⟨Z401,Z3572,(R (R Z7421 u21 21) u85 85),Z401⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨(R u128 Z1645 128),(R Z6020 u54 54),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u101 Z2732 101),Z6804,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z576,Z3778,(R (R Z7592 u21 21) u85 85),Z576⟩,⟨Z1216,(R (R Z4810 u8 8) u124 124),Z1216,Z1216⟩,⟨(R u101 Z1904 101),Z6194,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2915 57),(R Z6950 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3193,(R Z7164 u54 54),(R u1 Z38 1)⟩,⟨Z752,Z4116,Z752,Z752⟩,⟨(R u27 Z1395 27),(R Z5081 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2222 u99 99),(R (R Z6417 u21 21) u85 85),(R Z2222 u99 99),(R Z2222 u99 99)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3410,Z7312,(R (R Z270 u8 8) u38 38)⟩,⟨Z904,Z4372,Z904,Z904⟩,⟨Z1539,(R Z5436 u112 112),Z1539,Z1539⟩,⟨Z2561,Z6717,Z2561,Z2561⟩⟩,⟨⟨(R u65 Z450 65),Z3616,(R Z7465 u54 54),(R u65 Z450 65)⟩,⟨Z1107,(R Z4672 u112 112),Z1107,Z1107⟩,⟨(R Z1734 u38 38),Z6056,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2805,Z6837,Z2805,Z2805⟩⟩,⟨⟨(R u108 Z609 108),Z3833,(R Z7643 u99 99),(R u108 Z609 108)⟩,⟨Z1242,(R Z4838 u8 8),Z1242,Z1242⟩,⟨(R u37 Z1969 37),Z6248,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z6977,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3236 u64 64),Z7194,(R u65 Z70 65)⟩,⟨Z775,Z4172,Z775,Z775⟩,⟨(R Z1446 u124 124),Z5137,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6460 u99 99),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩⟩,⟨⟨(R Z324 u8 8),Z3463,Z7343,(R Z324 u8 8)⟩,⟨Z933,(R Z4460 u124 124),Z933,Z933⟩,⟨(R u27 Z1559 27),(R Z5691 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,Z6746,Z2584,Z2584⟩⟩,⟨⟨Z497,Z3661,(R Z7509 u54 54),Z497⟩,⟨(R Z1144 u85 85),(R Z4751 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1822,Z6104,Z1822,Z1822⟩,⟨Z2849,Z6896,Z2849,Z2849⟩⟩,⟨⟨Z670,Z3875,Z7695,Z670⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4876 u8 8) u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6297 u21 21) u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2952 57),(R (R Z7040 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z141,(R u128 (R Z3314 u112 112) 128),(R (R (R Z7218 u21 21) u85 85) u99 99),Z141⟩,⟨Z805,(R Z4228 u112 112),Z805,Z805⟩,⟨Z1503,(R Z5190 u124 124),Z1503,Z1503⟩,⟨Z2382,(R Z6536 u99 99),Z2382,Z2382⟩⟩,⟨⟨Z385,Z3512,(R (R Z7398 u21 21) u85 85),Z385⟩,⟨(R u91 Z982 91),Z4532,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2680 116),Z6774,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u27 Z529 27),Z3715,(R Z7564 u54 54),(R u27 Z529 27)⟩,⟨Z1194,(R Z4784 u8 8),Z1194,Z1194⟩,⟨(R u37 Z1886 37),Z6132,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2889,Z6924,Z2889,Z2889⟩⟩,⟨⟨Z702,(R Z3992 u8 8),(R (R Z7773 u54 54) u99 99),Z702⟩,⟨Z1354,(R Z4934 u124 124),Z1354,Z1354⟩,⟨(R u121 Z2093 121),(R Z6340 u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7071,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3150 121),Z7116,(R u65 Z26 65)⟩,⟨Z729,(R Z4048 u8 8),Z729,Z729⟩,⟨(R u91 Z1382 91),Z5062,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2158 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨Z190,Z3373,(R Z7269 u54 54),Z190⟩,⟨(R u65 Z866 65),Z4312,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1527,Z5316,Z1527,Z1527⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6619 u54 54),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z405,Z3578,(R Z7431 u54 54),Z405⟩,⟨Z1027,Z4620,Z1027,Z1027⟩,⟨Z1649,Z6036,Z1649,Z1649⟩,⟨(R Z2748 u85 85),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z588 u44 44),Z3784,(R (R (R Z7600 u21 21) u85 85) u99 99),(R Z588 u44 44)⟩,⟨(R Z1225 u8 8),(R Z4814 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1935 101),Z6204,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2920 57),Z6957,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u110 Z3198 110) 128),(R (R Z7175 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z758,Z4134,Z758,Z758⟩,⟨(R u27 Z1399 27),(R Z5095 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R (R Z6429 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩,⟨⟨Z287,Z3417,(R (R Z7320 u21 21) u85 85),Z287⟩,⟨Z909,(R Z4396 u112 112),Z909,Z909⟩,⟨Z1543,(R (R Z5491 u112 112) u124 124),Z1543,Z1543⟩,⟨(R u116 Z2568 116),(R Z6722 u99 99),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z463,Z3632,(R Z7486 u54 54),Z463⟩,⟨Z1132,Z4692,Z1132,Z1132⟩,⟨Z1759,(R Z6068 u99 99),Z1759,Z1759⟩,⟨Z2811,(R (R Z6853 u54 54) u99 99),Z2811,Z2811⟩⟩,⟨⟨Z618,Z3854,Z7650,Z618⟩,⟨Z1246,(R Z4845 u8 8),Z1246,Z1246⟩,⟨(R u37 Z1973 37),Z6256,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),(R Z6989 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3245 128),(R (R Z7202 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z780,Z4184,Z780,Z780⟩,⟨Z1470,(R Z5162 u124 124),Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z6485,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z335,Z3470,Z7357,Z335⟩,⟨(R u27 Z938 27),Z4476,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u27 Z1566 27),(R (R Z5771 u112 112) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2592,(R (R Z6751 u21 21) u85 85),Z2592,Z2592⟩⟩,⟨⟨Z504,Z3670,Z7523,Z504⟩,⟨Z1148,(R Z4755 u8 8),Z1148,Z1148⟩,⟨(R (R Z1844 u44 44) u52 52),Z6109,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2855,Z6903,Z2855,Z2855⟩⟩,⟨⟨Z674,Z3881,(R Z7724 u54 54),Z674⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4890 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2047,Z6303,Z2047,Z2047⟩,⟨(R u57 Z2956 57),(R Z7050 u54 54),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3319,(R (R Z7225 u21 21) u85 85),(R Z164 u8 8)⟩,⟨Z811,(R Z4244 u124 124),Z811,Z811⟩,⟨Z1507,Z5208,Z1507,Z1507⟩,⟨Z2389,Z6552,Z2389,Z2389⟩⟩,⟨⟨Z389,Z3530,(R Z7402 u99 99),Z389⟩,⟨Z995,Z4548,Z995,Z995⟩,⟨Z1617,(R (R Z5980 u21 21) u85 85),Z1617,Z1617⟩,⟨(R u116 Z2689 116),Z6782,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3721,(R (R Z7570 u21 21) u85 85),(R u91 Z546 91)⟩,⟨(R Z1198 u85 85),(R Z4788 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1891 101),Z6152,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u128 Z2893 128),Z6932,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4004 u8 8),(R (R Z7794 u54 54) u99 99),(R u110 Z706 110)⟩,⟨Z1358,Z4954,Z1358,Z1358⟩,⟨Z2117,(R (R Z6351 u21 21) u85 85),Z2117,Z2117⟩,⟨(R (R Z3076 u44 44) u52 52),Z7083,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39980 ok39980)
