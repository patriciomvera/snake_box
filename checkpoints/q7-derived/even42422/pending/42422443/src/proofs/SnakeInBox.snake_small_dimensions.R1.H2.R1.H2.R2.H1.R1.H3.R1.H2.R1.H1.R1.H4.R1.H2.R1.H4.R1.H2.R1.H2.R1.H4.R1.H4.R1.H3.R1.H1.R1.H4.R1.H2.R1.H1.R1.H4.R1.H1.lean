import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s33532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 70926889590897) (lf 90117) (lf 90117)) (node (lf 33538393350181) (lf 878297596123529256) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 9372081002112122585152) (lf 876611) (lf 876611)) (node (lf 13208400238163494748198) (lf 7231817312605183361044) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 149538950479886) (lf 3244315) (lf 149538950479886) (lf 149538950479886)) (node (lf 9002857884217955877012) (lf 1026927930309902400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080978823360118984) (lf 16576282666) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139104127590573) (lf 8707755000186771390490) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860077) (lf 8265006121918684200988) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711753881) (lf 1112518863621029958) (lf 16711753881) (lf 16711753881)) (node (lf 2056439) (lf 936852081955274800) (lf 2056439) (lf 2056439))) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (node (lf 106115624304824) (lf 7379562415175108132908) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843297) (lf 882783596853936142) (lf 1843297) (lf 1843297)) (node (lf 16846119099) (lf 8707863105269526151228) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 106663500726406) (lf 141304358969569) (lf 106663500726406) (lf 106663500726406)) (node (lf 91277957943850287122137102) (lf 878304193461829676) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241787981) (lf 9150621006130030886998) (lf 6241787981) (lf 6241787981)) (node (lf 132506789404873) (lf 1071938082557001748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980840616371656237074) (lf 3162411) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564823) (lf 963886881576763476) (lf 1564823) (lf 1564823)) (node (lf 12544308438262509879364) (lf 114354578415664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192058031) (lf 999889283538354212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572230805) (lf 3195229) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399665309) (lf 8264952079822667284510) (lf 103916399665309) (lf 103916399665309)) (node (lf 14967070931) (lf 135805257089116) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 990900775847247920) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413499043) (lf 878294296514854936) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 8265006131814288850990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 1062927584633159694) (lf 141302345490641) (lf 141302345490641)) (node (lf 139105067049149) (lf 8707854102468317904964) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11342651527) (lf 9482770506747171569856) (lf 11342651527) (lf 11342651527)) (node (lf 7583703087) (lf 1035935128356700206) (lf 7583703087) (lf 7583703087)) (node (lf 5436465223) (lf 882803942785318926) (lf 5436465223) (lf 5436465223)) (node (lf 9150634525732254580904) (lf 8707800032884510294036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5838675991) (lf 3522869) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 1080987068958376032) (lf 8120639513) (lf 8120639513)) (node (lf 9003002017000365523092) (lf 140749501890608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186161) (lf 9445669804630327558180) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 52228882915343) (lf 3539301) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 8855446048566051340318) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105181121531399715726917660) (lf 8117234003248553295886) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1040503) (lf 1153042459476590640) (lf 1040503) (lf 1040503))) (node (node (lf 11745435815) (lf 878288799225069596) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9150611976940543574062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930162520133) (lf 1044942875219492878) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445872510601273245884) (lf 1044957172628963398) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13691617436) (lf 3260687) (lf 13691617436) (lf 13691617436)) (node (lf 1466515) (lf 1144021519816441908) (lf 1466515) (lf 1466515)) (node (lf 13893165199) (lf 98416625844250) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 882790193923751962) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253527) (lf 3350935) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550665754) (lf 1135043458626453624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14430150809) (lf 1112503470323793988) (lf 14430150809) (lf 14430150809)) (node (lf 141303419314385) (lf 127556502716458) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362330137) (lf 3441009) (lf 4362330137) (lf 4362330137)) (node (lf 12953575583) (lf 9150368779262130241576) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001951) (lf 8707556835206096961550) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956185273) (lf 9445615774628938547260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637749925) (lf 878294296917508126) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 8265006138411358617658) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644037) (lf 8191345238716696985614) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099734106334) (lf 8781650092559614853200) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 286727) (lf 70926889525313) (lf 286727) (lf 286727)) (node (lf 12684992677) (lf 900827139132686376) (lf 12684992677) (lf 12684992677)) (node (lf 1679555) (lf 9371954905720602493000) (lf 1679555) (lf 1679555)) (node (lf 131407277777063) (lf 7674584206371291693076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 1135014321366990912) (lf 516119) (lf 516119)) (node (lf 5839167571) (lf 114361222430762) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 8707800036183045177370) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286173) (lf 3260753) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8855193846986918133790) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117010369560772760) (lf 999913478498795600) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056403) (lf 1062952873400696880) (lf 2056403) (lf 2056403))) (node (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (node (lf 140750441922744) (lf 7084360467899201519662) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510338129) (lf 999877188910399502) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492573) (lf 7674737355146901635140) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 1035935128222482476) (lf 130854635823270) (lf 130854635823270)) (node (lf 7315628109) (lf 9150666047623862812768) (lf 7315628109) (lf 7315628109)) (node (lf 136905372803301) (lf 7674692292762348781588) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516071190675) (lf 3309867) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023575) (lf 1080980471888609364) (lf 2023575) (lf 2023575)) (node (lf 12544308438262509764628) (lf 120958292295728) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372026984762366017742) (lf 1153011673150652452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021021) (lf 7822284265248361283614) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846119067) (lf 129757942800492) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 1071965570347876400) (lf 7852433461) (lf 7852433461))) (node (node (lf 125906229502117) (lf 878304192119652376) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 9371810776238875213870) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17248821457) (lf 7305757407988951777294) (lf 17248821457) (lf 17248821457)) (node (lf 141304224653533) (lf 1153049061110054980) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13423018118) (lf 3162371) (lf 13423018118) (lf 13423018118)) (node (lf 7583703085) (lf 1144021519413788718) (lf 7583703085) (lf 7583703085)) (node (lf 6375989319) (lf 990890333842407438) (lf 6375989319) (lf 6375989319)) (node (lf 7449976939) (lf 1044956069761875988) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3473719) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 1035953271707844708) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248672326) (lf 936852088599216188) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13577380161132323242032) (lf 108856349163562) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 122606218076303) (lf 3457383) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 9371972897029367824414) (lf 4362592315) (lf 4362592315)) (node (lf 139103053766869) (lf 8781316789903305113614) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 1153043558988234800) (lf 2089207) (lf 2089207))) (node (node (lf 15503515811) (lf 878300893853155356) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426148) (lf 7674737325460087685134) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 115457138711704186634747998) (lf 1071984267951456326) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 81605370723245044522893318) (lf 3178773) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 64325524299797) (lf 963877535123947578) (lf 64325524299797) (lf 64325524299797)) (node (lf 8781650092566125265038) (lf 1112519960179884058) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 999883785980215322) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 8412426949922274918424) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711868617) (lf 1062957276212330564) (lf 16711868617) (lf 16711868617)) (node (lf 1153054011731804368) (lf 1062958370958917674) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 237593) (lf 3391859) (lf 237593) (lf 237593)) (node (lf 17114325179) (lf 8855337967672552390696) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 6936714440123032567822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615723) (lf 1044943977818144828) (lf 8389615723) (lf 8389615723))) (node (node (lf 58827831894059) (lf 878304192522305566) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638077641) (lf 9298167921729048674362) (lf 15638077641) (lf 15638077641)) (node (lf 134706081079461) (lf 9445723835731228196878) (lf 134706081079461) (lf 134706081079461)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548899) (lf 70926620958785) (lf 548899) (lf 548899)) (node (lf 129754989961380) (lf 1026927928699289640) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794255) (lf 9372026963314640552008) (lf 1794255) (lf 1794255)) (node (lf 9076870068535266394278) (lf 846758097833033748) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 3227941) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 1008916274136809483) (lf 1564857) (lf 1564857)) (node (lf 14698602707) (lf 103366105989168) (lf 14698602707) (lf 14698602707)) (node (lf 62129856897071) (lf 90163175047204) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 33537051025429) (lf 3490133) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 6862972508620426952734) (lf 68723570810909) (lf 68723570810909)) (node (lf 6376104027) (lf 1062963873282097232) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 936856480001851440) (lf 1728691) (lf 1728691))) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 8855247898978539700270) (lf 581699) (lf 581699)) (node (lf 8657838173) (lf 1152999578522697742) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419772) (lf 8781541999571487998020) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1237127) (lf 141304224686273) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 1144021519279570988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712333) (lf 9372063005305799114848) (lf 1712333) (lf 1712333)) (node (lf 136904835899561) (lf 8117450179329202356244) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136316053) (lf 3178801) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 1008923977362178134) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785941) (lf 15570722864) (lf 121510330785941) (lf 121510330785941)) (node (lf 1974385) (lf 8117450188125295378468) (lf 1974385) (lf 1974385))) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 106115557073053) (lf 9150449838557864919070) (lf 106115557073053) (lf 106115557073053)) (node (lf 68725718605909) (lf 140754066145408) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 127557308121136) (lf 16712114357) (lf 16712114357))) (node (node (lf 1026919682631049378) (lf 963877532842246168) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 9150539919346505515054) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 1044938477172916238) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527037) (lf 8707800060372300988486) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 7583834161) (lf 954870335466537012) (lf 7583834161) (lf 7583834161)) (node (lf 6375989263) (lf 1062947927880466446) (lf 6375989263) (lf 6375989263)) (node (lf 15906726115) (lf 738675004505620506) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642899) (lf 3391803) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 1144039662764933220) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 1062952878165819452) (lf 14967038163) (lf 14967038163)) (node (lf 141303419363565) (lf 15569649706) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 855771350710796430) (lf 3244397) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 6420241649148895789096) (lf 4228341807) (lf 4228341807)) (node (lf 139103053717661) (lf 693632411162066958) (lf 139103053717661) (lf 139103053717661)) (node (lf 1693423836756623476) (lf 1071986461069115440) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10920724719606218145828) (lf 963877533110681628) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 128108474425541) (lf 8781541969884674048014) (lf 128108474425541) (lf 128108474425541)) (node (lf 115457101795695841518534718) (lf 9445804931310846591046) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 113260302033030) (lf 3293461) (lf 113260302033030) (lf 113260302033030)) (node (lf 103916265447589) (lf 1080971125435793466) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 882803944261713956) (lf 6510223433) (lf 6510223433)) (node (lf 110016824881924623227781164) (lf 1153006175592513562) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 85231410240267290920763402) (lf 3260741) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548349) (lf 9150395792063801491480) (lf 1548349) (lf 1548349)) (node (lf 16711950549) (lf 1153029268759904324) (lf 16711950549) (lf 16711950549)) (node (lf 1007699) (lf 127557308121130) (lf 1007699) (lf 1007699))) (node (node (lf 794649) (lf 3375481) (lf 794649) (lf 794649)) (node (lf 1581121) (lf 8855464068462118993960) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 8117306060842591354894) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114833147) (lf 8117504244514963456060) (lf 17114833147) (lf 17114833147))) (node (node (lf 90068884532266470469812234) (lf 1008913529518686238) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647245) (lf 9298113881832055013440) (lf 647245) (lf 647245)) (node (lf 9003074085041039229092) (lf 9445732842930482954254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023841377) (lf 8707863122861712195676) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 1597575) (lf 1597575)) (node (lf 61026184060971) (lf 1135014319756378152) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925339) (lf 9150611997831264501844) (lf 1925339) (lf 1925339)) (node (lf 136904835916005) (lf 990873288056373268) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3375401) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 1080973874818842696) (lf 1564851) (lf 1564851)) (node (lf 1744981) (lf 107760126033968) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 882795691481890852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187765) (lf 8855220868584682405918) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967087323) (lf 1153035865829670992) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 1062957271447273520) (lf 8121131109) (lf 8121131109))) (node (node (lf 88255274414894044026257412) (lf 3277185) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 8412553062806469427246) (lf 1859779) (lf 1859779)) (node (lf 123710025212113) (lf 936826793187737614) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224768221) (lf 8707800059272789360708) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11208351879) (lf 141303956119745) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 954870335063883822) (lf 3288719401) (lf 3288719401)) (node (lf 15906611405) (lf 78068748517390) (lf 15906611405) (lf 15906611405)) (node (lf 132506789159081) (lf 8707754996888236507156) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 954862087250813074) (lf 3391797) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 1135024766928781398) (lf 4362543129) (lf 4362543129)) (node (lf 16443416773) (lf 130849266098224) (lf 16443416773) (lf 16443416773)) (node (lf 70926084202577) (lf 8191291207615796346916) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2080563215) (lf 3375461) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 9371846796239801221150) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556701) (lf 666610813397794830) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 999920069864292400) (lf 16443547861) (lf 16443547861))) (node (node (lf 6912548903) (lf 1080971123154092056) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 8412724199592309817390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 7305793436785970806798) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131196) (lf 1044956073117319238) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409180) (lf 3547567) (lf 1409180) (lf 1409180)) (node (lf 417827) (lf 1035935128759353396) (lf 417827) (lf 417827)) (node (lf 16040730831) (lf 135799618535444) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 84665616908314) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3244349) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399019) (lf 1144040762276560998) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798001593970114710) (lf 891820490371940420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363537) (lf 882808885621522474) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552427150) (lf 3162479) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 7895990182247599030312) (lf 8523341871) (lf 8523341871)) (node (lf 9298154428528259072156) (lf 7674539167076483022862) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283625) (lf 7674728343549600366652) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1333096279248805924) (lf 1080971123422527516) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1646791) (lf 9298023803242437673012) (lf 1646791) (lf 1646791)) (node (lf 125909316706469) (lf 1044949472289357838) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358887647) (lf 8781641085360360095824) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 401423) (lf 3408153) (lf 401423) (lf 401423)) (node (lf 6936804533563976614036) (lf 900827140743299136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353743) (lf 127555362652196) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091621) (lf 7674728324857902694426) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311931) (lf 8264852999531353325596) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711852185) (lf 1112503470458011718) (lf 16711852185) (lf 16711852185)) (node (lf 2056437) (lf 130857453862954) (lf 2056437) (lf 2056437))) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (node (lf 8657575997) (lf 7084360466799689891884) (lf 8657575997) (lf 8657575997)) (node (lf 9371954918371161194702) (lf 8781388847497343172622) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114816747) (lf 8781587031169715273788) (lf 17114816747) (lf 17114816747))) (node (node (lf 59926672416811) (lf 1116999920575774750) (lf 59926672416811) (lf 59926672416811)) (node (lf 745551) (lf 9298167925027583557696) (lf 745551) (lf 745551)) (node (lf 9003074085041038983332) (lf 8781713106670514438158) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70927023808577) (lf 1062977070307311710) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 878300894658461736) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 9371900862525073948744) (lf 876635) (lf 876635)) (node (lf 13208400242012120989734) (lf 7674539170375017906196) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (node (lf 466983) (lf 1035935129564659776) (lf 466983) (lf 466983)) (node (lf 1080987069898670284) (lf 107764152565802) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9298240007368016167116) (lf 8117504225823265783834) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570860061) (lf 9298023790048298139676) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117015867253227720) (lf 1112519963132674118) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023651) (lf 990895278289027120) (lf 2023651) (lf 2023651))) (node (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 7822284272944942678060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690051153) (lf 891790796242894862) (lf 53332690051153) (lf 53332690051153)) (node (lf 9372081034554964132026) (lf 8781650081564498575420) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2483200005) (lf 141304358969537) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 878307491996762156) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315529805) (lf 9150612004428334268512) (lf 7315529805) (lf 7315529805)) (node (lf 132506789404841) (lf 1153002877057630228) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83418980840616371454885892) (lf 3195179) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2023615) (lf 1008922877850550356) (lf 2023615) (lf 2023615)) (node (lf 12544200348022960848916) (lf 114361222430768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203907735727) (lf 127554355068964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12684861595) (lf 3244381) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 9297996769550045495326) (lf 139100906021045) (lf 139100906021045)) (node (lf 16846151899) (lf 1062970470351863900) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 999907975236206640) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413531813) (lf 878296495538143256) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 8412580084404233699374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305041) (lf 1071934784022118414) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719085) (lf 1044957172494745668) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13490135175) (lf 9482770506746634698944) (lf 13490135175) (lf 13490135175)) (node (lf 35737416605737) (lf 1080971124630487086) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 891811142040076302) (lf 6376005711) (lf 6376005711)) (node (lf 9150666052579047833768) (lf 8781587009179482718228) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838725143) (lf 3359031) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 1117015865977405536) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 140754065293360) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 1153049058962571300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87421577519247) (lf 3359079) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 9371954882630858309662) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 105181121517887267174711324) (lf 8191020979543525720078) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 974951) (lf 127558247759920) (lf 974951) (lf 974951))) (node (node (lf 11342766215) (lf 878294296783290396) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 9298185929530488422446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 55531981545509) (lf 8707745986390446866446) (lf 55531981545509) (lf 55531981545509)) (node (lf 2089087) (lf 8707863110767084290118) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171471) (lf 3293455) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 878307492936286266) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 135800021188634) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429645) (lf 891797393312710682) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12416393365) (lf 3375425) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1144050657881211000) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255881) (lf 990899682174271556) (lf 15101255881) (lf 15101255881)) (node (lf 1153054011731837160) (lf 1071964470836232234) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6509813785) (lf 3457393) (lf 6509813785) (lf 6509813785)) (node (lf 17114341567) (lf 9297942731852075089960) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 8781343811501069385742) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854497302812360888) (lf 7674737350748855124028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15637881001) (lf 878296495940796446) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 9298023806540972556346) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 1044956069359222798) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106302) (lf 9445732879214366670928) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286731) (lf 70926889394241) (lf 286731) (lf 286731)) (node (lf 130304812884133) (lf 954870334661230632) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 8855464086054305038408) (lf 1794253) (lf 1794253)) (node (lf 128108608413863) (lf 81367082024980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 1144021520621748288) (lf 319511) (lf 319511)) (node (lf 14430150867) (lf 135803645329450) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 8781587012478017601562) (lf 1957999) (lf 1957999))) (node (node (lf 1946378261) (lf 3293521) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311917) (lf 9150341752166807830558) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117015867253129368) (lf 1112511167710609488) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2056371) (lf 1071960072789655600) (lf 2056371) (lf 2056371))) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 7822230230848925761582) (lf 140750441906360) (lf 140750441906360)) (node (lf 8657838175) (lf 127552878624782) (lf 8657838175) (lf 8657838175)) (node (lf 70926889492541) (lf 8117459212916736180292) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 141304224751857) (lf 4764852231) (lf 4764852231)) (node (lf 130853629116558) (lf 1080971124496269356) (lf 130853629116558) (lf 130853629116558)) (node (lf 14027432133) (lf 9298240000213807661152) (lf 14027432133) (lf 14027432133)) (node (lf 132506789388489) (lf 1044938477575569428) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525670547) (lf 3326251) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361316282518) (lf 1117009268907638868) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832804051) (lf 135804450734128) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 7231970443788607258660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14832607389) (lf 3162463) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138605) (lf 8265006123018195828766) (lf 106115557138605) (lf 106115557138605)) (node (lf 9224371956933029675162) (lf 130857454428270) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 1153030364848504880) (lf 16980582645) (lf 16980582645))) (node (node (lf 810742502202319010) (lf 878307490654584856) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1026937276696404162) (lf 9371846805035894243374) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1153045214564942032) (lf 7674692289463813898254) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224653501) (lf 8117504250012521594950) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13423149190) (lf 3227907) (lf 13423149190) (lf 13423149190)) (node (lf 4362477609) (lf 878304193998700596) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 1112510063769780238) (lf 7449731143) (lf 7449731143)) (node (lf 7315742763) (lf 1044957169273520148) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268893319) (lf 3506487) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 1080989267981631588) (lf 12953526441) (lf 12953526441)) (node (lf 12618104422856248672278) (lf 1112503469786923068) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13577380161132323012656) (lf 114354578391082) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 122608365592731) (lf 3539303) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 9150620975343705309214) (lf 4362592303) (lf 4362592303)) (node (lf 139103322218709) (lf 9445399576558056931342) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023655) (lf 129757942218800) (lf 2023655) (lf 2023655))) (node (node (lf 15503581351) (lf 878304192388087836) (lf 15503581351) (lf 15503581351)) (node (lf 180325276262470) (lf 7084387492795500675124) (lf 180325276262470) (lf 180325276262470)) (node (lf 13134604253569890156580) (lf 8117459183229922230286) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 115457138711704186634747966) (lf 1153049061244272710) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 96217938911367) (lf 3195157) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 1008913531397734458) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 98417296883748) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 127553683980314) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 32437673631771) (lf 3178821) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 9297870665461944008728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430052505) (lf 1112518863486812228) (lf 14430052505) (lf 14430052505)) (node (lf 1153054011597586640) (lf 1071965570347876394) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 4362313753) (lf 3473779) (lf 4362313753) (lf 4362313753)) (node (lf 12819226783) (lf 9371846801737359360040) (lf 12819226783) (lf 12819226783)) (node (lf 123710025195735) (lf 7231862345302922264590) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615675) (lf 8707755018878469062716) (lf 8389615675) (lf 8389615675))) (node (node (lf 90067113590792198824411146) (lf 878307491057238046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712329) (lf 9298185936127558189114) (lf 1712329) (lf 1712329)) (node (lf 130307497435301) (lf 1044957168870866958) (lf 130307497435301) (lf 130307497435301)) (node (lf 2105473) (lf 9445795929609149972560) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926084087873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1035935127954047016) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 9372062992111659581512) (lf 1925327) (lf 1925327)) (node (lf 9076843046387410583718) (lf 882786895388868628) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3260709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 1008916280780783688) (lf 1515687) (lf 1515687)) (node (lf 14430134419) (lf 135802302988336) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 882795691481841700) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129237069845) (lf 3539285) (lf 51129237069845) (lf 51129237069845)) (node (lf 95507501207548606221221916) (lf 7084333437505344225310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241869907) (lf 1112518864292118608) (lf 6241869907) (lf 6241869907)) (node (lf 9224480056518695862450) (lf 990899676335603760) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894275589) (lf 3473791) (lf 55528894275589) (lf 55528894275589)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 846754799298150414) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 8117504248913009967172) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 141304224555201) (lf 1368199) (lf 1368199)) (node (lf 26941189365801) (lf 878300895061114926) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 9372081019704308629600) (lf 14832738501) (lf 14832738501)) (node (lf 128108474212521) (lf 1044942875622146068) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 3211569) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825639449) (lf 1026938375871692886) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 16577790000) (lf 14832804037) (lf 14832804037)) (node (lf 70926084202605) (lf 8707745998485074772004) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080595983) (lf 3342687) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472877) (lf 9298023791147809767454) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555767885) (lf 5682263785514463297550) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980549861) (lf 1062963868517138480) (lf 16980549861) (lf 16980549861))) (node (node (lf 1026919682631073957) (lf 1008913529116033048) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 56630151028807) (lf 9298113871936450363438) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 8707709957593427836942) (lf 15772459235) (lf 15772459235)) (node (lf 139104664395965) (lf 8781587036667273412678) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 221195) (lf 3326211) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191848) (lf 963877534721294388) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7449731087) (lf 1071955127135223822) (lf 7449731087) (lf 7449731087)) (node (lf 16846266603) (lf 7231862351899992031258) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 3440955) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 1080990367493259366) (lf 16711622825) (lf 16711622825)) (node (lf 14430134471) (lf 1112518862949941308) (lf 14430134471) (lf 14430134471)) (node (lf 132507192107217) (lf 129749620228138) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999886538786652302) (lf 3260781) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 6641611585233067819048) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811344076) (lf 6936669404126758780942) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 13872528070710259515448) (lf 1153051255569743920) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1333091880732508196) (lf 1008913529384468508) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399367) (lf 7822284277342989189172) (lf 14027399367) (lf 14027399367)) (node (lf 128108474425509) (lf 9445624756539425865742) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985967) (lf 8191345275000580702288) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 113261375774854) (lf 3227927) (lf 113261375774854) (lf 113261375774854)) (node (lf 103916265447573) (lf 1116999922454822970) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 1112496871106445348) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873069) (lf 7231970438291049119770) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 85232590831888008332066826) (lf 3293509) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026805) (lf 9298023787849274884120) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101239449) (lf 1153057307447263300) (lf 15101239449) (lf 15101239449)) (node (lf 811091) (lf 1062963868517138474) (lf 811091) (lf 811091))) (node (node (lf 6510092313) (lf 3408249) (lf 6510092313) (lf 6510092313)) (node (lf 8657575999) (lf 8264925065921484406828) (lf 8657575999) (lf 8657575999)) (node (lf 122610245099679) (lf 8191093037137563779086) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980599019) (lf 8191291220809935880252) (lf 16980599019) (lf 16980599019))) (node (node (lf 1417261) (lf 1026927928028200990) (lf 1417261) (lf 1417261)) (node (lf 745549) (lf 9298122889031309770816) (lf 745549) (lf 745549)) (node (lf 8707908163813707907236) (lf 1062977064938602510) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70927023841345) (lf 8781650099156684619868) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 1144021519011135528) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053962173398220994) (lf 8855446079352376918102) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 128108608659657) (lf 999880487445331988) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801187861) (lf 3457321) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 1117002671837872200) (lf 1466535) (lf 1466535)) (node (lf 51132995624981) (lf 135802839924784) (lf 51132995624981) (lf 51132995624981)) (node (lf 110621361578709332567638062) (lf 891802890870849572) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187757) (lf 9371729702649489375262) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832853203) (lf 1153057308252569680) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 1071964470836232240) (lf 8121131093) (lf 8121131093))) (node (node (lf 88255274414894044227608580) (lf 107215269134347) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 141302345490653) (lf 990869989521489934) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768189) (lf 8781587035567761784900) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355835527) (lf 141303419248833) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 963877534318641198) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810637) (lf 98415820537870) (lf 1810637) (lf 1810637)) (node (lf 136904835670185) (lf 8117504222524730900500) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 954862087519248530) (lf 3424565) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705081) (lf 1144031966183538774) (lf 8120705081) (lf 8120705081)) (node (lf 14295802005) (lf 130853897093168) (lf 14295802005) (lf 14295802005)) (node (lf 70926084202545) (lf 1044949473765752868) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6375596055) (lf 3391845) (lf 6375596055) (lf 6375596055)) (node (lf 139100905971869) (lf 9371900839435329765406) (lf 139100905971869) (lf 139100905971869)) (node (lf 105181121531399715726983244) (lf 6936642382528994508814) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443547829) (lf 127558113525808) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154436131) (lf 1116999920173121560) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821735768159698950) (lf 9150593962542034059310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 7674728318260832927758) (lf 15772442787) (lf 15772442787)) (node (lf 9445872513900345000124) (lf 8707854103567829532742) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1671324) (lf 3383707) (lf 1671324) (lf 1671324)) (node (lf 1482931) (lf 1080971125033140276) (lf 1482931) (lf 1482931)) (node (lf 14027448463) (lf 882803943187972116) (lf 14027448463) (lf 14027448463)) (node (lf 68726792478821) (lf 936833390257455130) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3825410069) (lf 3277117) (lf 3825410069) (lf 3825410069)) (node (lf 33539064422427) (lf 1117024662070427760) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101255893) (lf 1112497972765573188) (lf 15101255893) (lf 15101255893)) (node (lf 141303419347177) (lf 891816085010481194) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080612377) (lf 3211631) (lf 2080612377) (lf 2080612377)) (node (lf 8523341855) (lf 8412499016312405999656) (lf 8523341855) (lf 8523341855)) (node (lf 9298167940976408625308) (lf 8117261024846317568014) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249018101) (lf 8117450201319434911804) (lf 17249018101) (lf 17249018101))) (node (node (lf 11342766245) (lf 1116999920441557020) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 8265042163909842763828) (lf 15638012103) (lf 15638012103)) (node (lf 134706081112293) (lf 8707800029585975410702) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358887615) (lf 9445723872015111913552) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 663567) (lf 3490073) (lf 663567) (lf 663567)) (node (lf 9002857885867424759972) (lf 954870336271843392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 135805256630308) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 8117450182627737239578) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 8855148809891132719132) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950537) (lf 1112511167039520838) (lf 16711950537) (lf 16711950537)) (node (lf 2007267) (lf 140753058660394) (lf 2007267) (lf 2007267))) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (node (lf 8657575985) (lf 9297969755648862617644) (lf 8657575985) (lf 8657575985)) (node (lf 8265145767599913156766) (lf 9445471634152094990350) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 9445669817824467091516) (lf 17114816731) (lf 17114816731))) (node (node (lf 33538124898341) (lf 1135014319085289502) (lf 33538124898341) (lf 33538124898341)) (node (lf 876623) (lf 9371954901322555981888) (lf 876623) (lf 876623)) (node (lf 1892455) (lf 9445795893325266255886) (lf 1892455) (lf 1892455)) (node (lf 70927023743073) (lf 8781713150650979549278) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 286725) (lf 70926889590849) (lf 286725) (lf 286725)) (node (lf 59927477755949) (lf 878304193193394216) (lf 59927477755949) (lf 59927477755949)) (node (lf 99740291233317385855844362) (lf 8486511190180933402696) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 131407277777123) (lf 738671705970737172) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1543675923) (lf 3293467) (lf 1543675923) (lf 1543675923)) (node (lf 417831) (lf 1080971125838446656) (lf 417831) (lf 417831)) (node (lf 1080987069898670280) (lf 108863664209962) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8855504637150434525356) (lf 8191291202118238208026) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981886983818403986) (lf 3211601) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221977645) (lf 9371846795140289593372) (lf 35738221977645) (lf 35738221977645)) (node (lf 1008923978503880856) (lf 990906279244038224) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023603) (lf 999902477677985840) (lf 2023603) (lf 2023603))) (node (node (lf 1017911383462019235) (lf 3416479) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 8412580083304722071596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70925010329693) (lf 936826793187688462) (lf 70925010329693) (lf 70925010329693)) (node (lf 2072701) (lf 9445732868219250393148) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 141304358904033) (lf 4630683653) (lf 4630683653)) (node (lf 131404458745999) (lf 900827139401121836) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241755205) (lf 8855473106447699329120) (lf 6241755205) (lf 6241755205)) (node (lf 136904835915945) (lf 7231970434992514236436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371656237060) (lf 3244331) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1368215) (lf 1026937276360065108) (lf 1368215) (lf 1368215)) (node (lf 12544308438262509879316) (lf 114357195898928) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773485231) (lf 1062939679261065252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 103916399599773) (lf 9371783745845017919518) (lf 103916399599773) (lf 103916399599773)) (node (lf 14967070875) (lf 1112518865097424988) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 127556636950576) (lf 7852564565) (lf 7852564565))) (node (node (lf 125905692598437) (lf 878297595049787416) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9150449847353957941294) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821469) (lf 1152999578522746894) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719069) (lf 1062977068562481220) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490266265) (lf 9482770504547611443392) (lf 13490266265) (lf 13490266265)) (node (lf 3288703017) (lf 1116999921649516590) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 936847138313863182) (lf 7449747535) (lf 7449747535)) (node (lf 9150666052578913616040) (lf 9445669795834234535956) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 84023517438318590189256710) (lf 3408183) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 1135030264486920288) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 882808893070671932) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926083956785) (lf 103358119936042) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 122606218076311) (lf 3408231) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 9150611968144450551838) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 105181121531399715324264476) (lf 1044916486940033038) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 974935) (lf 1062971565098647600) (lf 974935) (lf 974935))) (node (node (lf 15503532199) (lf 783712101566103580) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 9371972905825460846638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930162274341) (lf 8781532962685419290638) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023824991) (lf 8781650087062056714310) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 2080497671) (lf 3326223) (lf 2080497671) (lf 2080497671)) (node (lf 33538930286613) (lf 900827140340645946) (lf 33538930286613) (lf 33538930286613)) (node (lf 14966972559) (lf 936847139119169562) (lf 14966972559) (lf 14966972559)) (node (lf 68726792429613) (lf 936833390257504282) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253525) (lf 3440961) (lf 1253525) (lf 1253525)) (node (lf 138001394393243) (lf 1144052856904466556) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711950551) (lf 127556503625796) (lf 16711950551) (lf 16711950551)) (node (lf 1085498367919587536) (lf 936857579513495594) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 532511) (lf 3482023) (lf 532511) (lf 532511)) (node (lf 12819325103) (lf 9371729708147047514152) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418591) (lf 738668407033200654) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 8117459208518689669180) (lf 2056315) (lf 2056315))) (node (node (lf 1044936279962468516) (lf 878297595452440606) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646789) (lf 9371846811632964010042) (lf 1646789) (lf 1646789)) (node (lf 128108474179749) (lf 8707854072781503954958) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099733975230) (lf 1062977069367787600) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286739) (lf 70926621089889) (lf 286739) (lf 286739)) (node (lf 15906218149) (lf 963877533915988008) (lf 15906218149) (lf 15906218149)) (node (lf 1925325) (lf 9371972920119112007752) (lf 1925325) (lf 1925325)) (node (lf 131407143297191) (lf 891794094777778196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3326241) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 954873085252239432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698586323) (lf 15570722858) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929895) (lf 9445669799132769419290) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311901) (lf 9371702681051725103134) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117015867118911640) (lf 127557308932176) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1859795) (lf 1153024867290284080) (lf 1859795) (lf 1859795))) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 8264952088618760306734) (lf 1597507) (lf 1597507)) (node (lf 70925010313297) (lf 1062927584633110542) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889361469) (lf 1044943978355015748) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4764917767) (lf 141304224751841) (lf 4764917767) (lf 4764917767)) (node (lf 130854635823246) (lf 1116999921515298860) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832771277) (lf 9372026976508780085344) (lf 14832771277) (lf 14832771277)) (node (lf 132506789388457) (lf 7305793440084505690132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 99516339658901) (lf 3440943) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 1135023667417153620) (lf 1515577) (lf 1515577)) (node (lf 14295916741) (lf 122057803939888) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762365821102) (lf 7674692301558441803812) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 990895282651873428) (lf 3211615) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557138589) (lf 8412580075608140677150) (lf 106115557138589) (lf 106115557138589)) (node (lf 1810525) (lf 135805659840622) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 990906273405468720) (lf 16712114405) (lf 16712114405))) (node (node (lf 1026915284316102818) (lf 900827138058944536) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026937276964839618) (lf 8412670156396781273134) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 8117414147233648443406) (lf 6913040483) (lf 6913040483)) (node (lf 141304224522429) (lf 8191291226307494019142) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 109962438312070) (lf 3260675) (lf 109962438312070) (lf 109962438312070)) (node (lf 62126769446953) (lf 878307492533633076) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302181903) (lf 999897533097164814) (lf 5302181903) (lf 5302181903)) (node (lf 7449960491) (lf 1062977065341255700) (lf 7449960491) (lf 7449960491))) (node (node (lf 14429659287) (lf 3522871) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 1117018065000661092) (lf 12953526425) (lf 12953526425)) (node (lf 12618104419007622332438) (lf 999902483382517820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13577380161132188794928) (lf 120952453464106) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 122606218043535) (lf 3178861) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 9371981904228622581790) (lf 4362592287) (lf 4362592287)) (node (lf 123709890928797) (lf 6051225688587089690638) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023639) (lf 130857453862960) (lf 2023639) (lf 2023639))) (node (node (lf 15503515783) (lf 878307490923020316) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 8264979113515059462196) (lf 114912455614661) (lf 114912455614661)) (node (lf 13134604257418382180388) (lf 8191246159524894654478) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 115457138711704186634616894) (lf 8781713137456840015942) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 113811198828687) (lf 3227925) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 1026927929907249210) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965263) (lf 98417296932900) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630434348) (lf 1062934181702926362) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 32437673615379) (lf 3195205) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126003273486450842) (lf 8264925054926368129048) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711868569) (lf 1071964475467087940) (lf 16711868569) (lf 16711868569)) (node (lf 958547) (lf 990906273405468714) (lf 958547) (lf 958547))) (node (node (lf 532509) (lf 3539315) (lf 532509) (lf 532509)) (node (lf 17114325167) (lf 8855392010868080934952) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195679) (lf 7305649321597894688782) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523833451) (lf 8781541995173441486908) (lf 8523833451) (lf 8523833451))) (node (node (lf 90068884478223274941366282) (lf 900827138461597726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077641) (lf 9298059838636526469184) (lf 15638077641) (lf 15638077641)) (node (lf 134705543946405) (lf 8707863079980758712334) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841401) (lf 9445804936808404729936) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204359) (lf 116061638510497148122693696) (lf 1204359) (lf 1204359)) (node (lf 34637904994347) (lf 1080971124227833896) (lf 34637904994347) (lf 34637904994347)) (node (lf 1794243) (lf 9372081006510169096264) (lf 1794243) (lf 1794243)) (node (lf 9076870067985174806694) (lf 891794094777827348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 1026930679290298440) (lf 1515671) (lf 1515671)) (node (lf 14698569875) (lf 107756703342640) (lf 14698569875) (lf 14698569875)) (node (lf 69826438324271) (lf 936838887815594020) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 51131384569883) (lf 3359063) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 8264925058224903012382) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6241869851) (lf 1071971072536854608) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 999906875724562480) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 7822257252446690033710) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 882783596853985294) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 114852565098911132447113276) (lf 8191291225207982391364) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 35737416622125) (lf 878307492130979886) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 806234502782550030) (lf 15906480325) (lf 15906480325)) (node (lf 136905372803273) (lf 8707745989688981749780) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 810733705035423890) (lf 3326257) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120639541) (lf 1080981571400237142) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 129754385449008) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946257) (lf 7674737337554715590692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 4228112411) (lf 3490145) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472861) (lf 9371810767442782191646) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057749) (lf 6051198666989325418510) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 1071971067906097200) (lf 16980549845) (lf 16980549845))) (node (node (lf 1368103) (lf 1026927927625547800) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 9371900848231422787630) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 8781496933888400261134) (lf 15369789603) (lf 15369789603)) (node (lf 139104127525053) (lf 9445669823322025230406) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 434227) (lf 1008913530995081268) (lf 434227) (lf 434227)) (node (lf 14027448519) (lf 1153019920428040206) (lf 14027448519) (lf 14027448519)) (node (lf 16040943843) (lf 7674584209669826576410) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3178813) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 1117019164512288870) (lf 16711622809) (lf 16711622809)) (node (lf 14967038151) (lf 1153024870713393212) (lf 14967038151) (lf 14967038151)) (node (lf 141303419363561) (lf 130849266073642) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581552459926) (lf 3309933) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 7379481348182792060968) (lf 8523341883) (lf 8523341883)) (node (lf 8265136760400524181660) (lf 7231817309306648477710) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1693419988264583224) (lf 1153052355081388080) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1333096278779019300) (lf 1026927927893983260) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027399367) (lf 8265006135112823734324) (lf 14027399367) (lf 14027399367)) (node (lf 130307497681093) (lf 8117504219226196017166) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358985951) (lf 1044956073788407888) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 113261375897743) (lf 3277079) (lf 113261375897743) (lf 113261375897743)) (node (lf 103915996881045) (lf 1135014320964337722) (lf 103915996881045) (lf 103915996881045)) (node (lf 7584096337) (lf 936847139790258212) (lf 7584096337) (lf 7584096337)) (node (lf 139104127639781) (lf 7305757414586021543962) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 85232590957989897477251082) (lf 3211591) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026797) (lf 9371846792941266337816) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711852233) (lf 936857586157355078) (lf 16711852233) (lf 16711852233)) (node (lf 111830139851395718072385586) (lf 1071971067906097194) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 794689) (lf 3424633) (lf 794689) (lf 794689)) (node (lf 4362575921) (lf 8412499018511429255212) (lf 4362575921) (lf 4362575921)) (node (lf 140202699612319) (lf 1044925283033186318) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599003) (lf 1044949475376365628) (lf 16980599003) (lf 16980599003))) (node (node (lf 26941055131685) (lf 1035935127282958366) (lf 26941055131685) (lf 26941055131685)) (node (lf 876621) (lf 8855446067257749012544) (lf 876621) (lf 876621)) (node (lf 9003056068993060733092) (lf 1071984264193359886) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70927023808625) (lf 9445732885811436437596) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1597587) (lf 141304359002337) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 878297596391964716) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 128108608659625) (lf 127553281327124) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83417800140907063963435012) (lf 3506473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466519) (lf 1135017070347386952) (lf 1466519) (lf 1466519)) (node (lf 51132995510293) (lf 108863664209968) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192090799) (lf 936838887815643172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51131384569877) (lf 3490135) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 7084360459103108497438) (lf 106115557187741) (lf 106115557187741)) (node (lf 16846135515) (lf 1112511168515915868) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 1153029265336860720) (lf 8121131061) (lf 8121131061))) (node (node (lf 95119098552483) (lf 878287699444989976) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 7379562416274619760686) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321425) (lf 999877188910448654) (lf 15101321425) (lf 15101321425)) (node (lf 139105067180253) (lf 9445669822222513602628) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 9482770506747171700960) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 1008913530592428078) (lf 4362477615) (lf 4362477615)) (node (lf 1941709) (lf 78073311920142) (lf 1941709) (lf 1941709)) (node (lf 9150666052579048063176) (lf 8191291198819703324692) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087519273109) (lf 3473717) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825541145) (lf 1026943873429831776) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 130849870561328) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856716849) (lf 8707800041680603316260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112399) (lf 3457381) (lf 4228112399) (lf 4228112399)) (node (lf 139100905906333) (lf 9371909846634584522782) (lf 139100905906333) (lf 139100905906333)) (node (lf 105180088500219139439820828) (lf 7231790287708884205582) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16443416757) (lf 1062970465587003440) (lf 16443416757) (lf 16443416757))) (node (node (lf 6912598055) (lf 1135014318682636312) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 9298167915131978907694) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8634112179769926238370) (lf 8117450176030667472910) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513899808129212) (lf 8781641079862801956934) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1671340) (lf 3162383) (lf 1671340) (lf 1671340)) (node (lf 1532083) (lf 1116999922052169780) (lf 1532083) (lf 1532083)) (node (lf 14966972615) (lf 936847138716516372) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930661) (lf 990876586591207450) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1261038683667218452) (lf 3309885) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 67624059232299) (lf 1135039060579942512) (lf 67624059232299) (lf 67624059232299)) (node (lf 14430150857) (lf 936856486645727300) (lf 14430150857) (lf 14430150857)) (node (lf 132507057856721) (lf 936852081955274794) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 253981) (lf 3285391) (lf 253981) (lf 253981)) (node (lf 12953575611) (lf 8486285992607378423848) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 8191048001141289992206) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 1044942878306500668) (lf 16712114409) (lf 16712114409))) (node (node (lf 15637749927) (lf 1135014318951071772) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 9371846808334429126708) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 8781587005880947834894) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358756543) (lf 1044957173300052048) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 5436219407) (lf 3162395) (lf 5436219407) (lf 5436219407)) (node (lf 9002857885867424759956) (lf 963877535526600768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906966728) (lf 1062947929356861476) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104396091565) (lf 1044942876024799258) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120407194837147) (lf 3260747) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 9150341751067296202780) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101141145) (lf 135805256908870) (lf 15101141145) (lf 15101141145)) (node (lf 2007251) (lf 882808885621522480) (lf 2007251) (lf 2007251))) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (node (lf 96718788228421268288241712) (lf 7084387488397454164012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371954918371161129118) (lf 78068547141646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 8191345264005464424508) (lf 17114816699) (lf 17114816699))) (node (node (lf 59926403964965) (lf 1144021518340046878) (lf 59926403964965) (lf 59926403964965)) (node (lf 647179) (lf 9298239982621621616704) (lf 647179) (lf 647179)) (node (lf 13208400242012121219142) (lf 9445804900524521013262) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 70927023743041) (lf 9445795937305731367006) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 155655) (lf 70926889525345) (lf 155655) (lf 155655)) (node (lf 59927477723173) (lf 878307491728326696) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 8855446071655795523656) (lf 1695949) (lf 1695949)) (node (lf 131407277777095) (lf 7231862348601457147924) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3326235) (lf 1812111379) (lf 1812111379)) (node (lf 516135) (lf 1116999922857476160) (lf 516135) (lf 516135)) (node (lf 1080987069898653896) (lf 135802974158890) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007368015970476) (lf 1044949473094664218) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983952621714) (lf 3244369) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738221977629) (lf 6420223629252828135454) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867253227672) (lf 1112510068198965328) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056419) (lf 127555965780016) (lf 2056419) (lf 2056419))) (node (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 9298023798844391161900) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510338141) (lf 990869989521440782) (lf 6510338141) (lf 6510338141)) (node (lf 70926889558125) (lf 1153049060573184060) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630814725) (lf 141304358904001) (lf 4630814725) (lf 4630814725)) (node (lf 104465350049934) (lf 1026927928967725100) (lf 104465350049934) (lf 104465350049934)) (node (lf 7315497029) (lf 9371981940512506298464) (lf 7315497029) (lf 7315497029)) (node (lf 128108608430249) (lf 7305757411287486660628) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321931657363) (lf 3260715) (lf 86321931657363) (lf 86321931657363)) (node (lf 2023591) (lf 1035944475614822484) (lf 2023591) (lf 2023591)) (node (lf 12544308434414017740820) (lf 135803645329456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773452463) (lf 1071946878650023972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684861589) (lf 3293533) (lf 12684861589) (lf 12684861589)) (node (lf 139100906021037) (lf 7379562407478526738462) (lf 139100906021037) (lf 139100906021037)) (node (lf 14698569883) (lf 1153042462899437660) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 1062958370958917680) (lf 7852564533) (lf 7852564533))) (node (node (lf 125906229469349) (lf 878300893584719896) (lf 125906229469349) (lf 125906229469349)) (node (lf 954875284611965122) (lf 9298023799943902789678) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 141302345474257) (lf 7231970431693979353102) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719037) (lf 1071984267817238596) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11275534470) (lf 9482761497348356702400) (lf 11275534470) (lf 11275534470)) (node (lf 4362477613) (lf 1135014320159031342) (lf 4362477613) (lf 4362477613)) (node (lf 5436465167) (lf 1112503466699915278) (lf 5436465167) (lf 5436465167)) (node (lf 1925227) (lf 8191345242015231868948) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3424567) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 1144037463741677664) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 882808889044140092) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577380161132323242064) (lf 107756703318058) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 105014032031887) (lf 3424615) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9298185920734395400222) (lf 1564735) (lf 1564735)) (node (lf 123709890977949) (lf 8707529813608332689422) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 1071978764487606320) (lf 2040055) (lf 2040055))) (node (node (lf 11745419427) (lf 878297595318222876) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 9445615749340171108366) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70927023726687) (lf 9445732873716808532038) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 3154370575) (lf 3457297) (lf 3154370575) (lf 3154370575)) (node (lf 33538661720085) (lf 954870335869190202) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 1112503467505221658) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630988) (lf 990876586591256602) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1515673) (lf 3522881) (lf 1515673) (lf 1515673)) (node (lf 855787295844221082) (lf 5829873772398985314328) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101255833) (lf 135805256892484) (lf 15101255833) (lf 15101255833)) (node (lf 1153054011731837136) (lf 127556636950570) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 794655) (lf 3359091) (lf 794655) (lf 794655)) (node (lf 12819325087) (lf 9298023796645367906344) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 738668407435853838) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 8191246184813662093372) (lf 8523849851) (lf 8523849851))) (node (node (lf 32438747504683) (lf 878300893987373086) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 134706081079493) (lf 8781641049076476379150) (lf 134706081079493) (lf 134706081079493)) (node (lf 9445881518900173848766) (lf 1071984268622544976) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 548883) (lf 70926621089857) (lf 548883) (lf 548883)) (node (lf 15906349229) (lf 1008913530189774888) (lf 15906349229) (lf 15906349229)) (node (lf 1695939) (lf 9371981927318366765128) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394310) (lf 936830091722571796) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 963880284506996808) (lf 1515699) (lf 1515699)) (node (lf 14295916691) (lf 130853897093162) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574823) (lf 1044957169676173338) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 8412490003615593103390) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 135805256990800) (lf 1794139) (lf 1794139)) (node (lf 1859763) (lf 891820483057057840) (lf 1859763) (lf 1859763))) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 8412526041208705155118) (lf 565315) (lf 565315)) (node (lf 6510321745) (lf 1071934784022069262) (lf 6510321745) (lf 6510321745)) (node (lf 68726792364093) (lf 8707755023276515573828) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1171591) (lf 141304224686305) (lf 1171591) (lf 1171591)) (node (lf 1071961176664227982) (lf 1135014320024813612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906513101) (lf 9298276029010826690656) (lf 15906513101) (lf 15906513101)) (node (lf 136904835899593) (lf 7674728321559367811092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525703317) (lf 3522863) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543157) (lf 1144030866671910996) (lf 4362543157) (lf 4362543157)) (node (lf 14295916693) (lf 135804584968240) (lf 14295916693) (lf 14295916693)) (node (lf 9372022478413690945710) (lf 7674728330355460833316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302559) (lf 3277151) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 8855301933377975222302) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555817045) (lf 140753059078272) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114389) (lf 999913472794427440) (lf 16712114389) (lf 16712114389))) (node (node (lf 1026919682362613922) (lf 954870333587488792) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 8191201123528620867598) (lf 7181475939) (lf 7181475939)) (node (lf 139104664527069) (lf 1044949476047454278) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13423149208) (lf 3293443) (lf 13423149208) (lf 13423149208)) (node (lf 7583703081) (lf 900827139937992756) (lf 7583703081) (lf 7583703081)) (node (lf 7449862223) (lf 127555362471950) (lf 7449862223) (lf 7449862223)) (node (lf 16040960235) (lf 1153049057888829460) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 3359035) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1135032463510175844) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248573974) (lf 1112511166368432188) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507192107241) (lf 122052099309610) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 122608365592719) (lf 3195245) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 9372080983420424912926) (lf 8523358271) (lf 8523358271)) (node (lf 139103322218653) (lf 693632410759413774) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 140753058660400) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 954870333855924252) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132963) (lf 8707754993589701623822) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711701987074490430) (lf 9445795924111591833670) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 95668115988614) (lf 3277077) (lf 95668115988614) (lf 95668115988614)) (node (lf 93091568007182266614972436) (lf 1035935129162006586) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965261) (lf 135800692277284) (lf 7583965261) (lf 7583965261)) (node (lf 110016824868412175078228012) (lf 1071941381091885082) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 7084360455804573614104) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101239497) (lf 1112519962998456388) (lf 15101239497) (lf 15101239497)) (node (lf 1007715) (lf 999913472794427434) (lf 1007715) (lf 1007715))) (node (node (lf 532505) (lf 3252619) (lf 532505) (lf 532505)) (node (lf 17114325151) (lf 9371954888128416448552) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862871) (lf 7674584203072756809742) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 9445624781828193304636) (lf 8523833403) (lf 8523833403))) (node (node (lf 90068884532267570048622602) (lf 954870333990141982) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1908937) (lf 9371846814931498893376) (lf 1908937) (lf 1908937)) (node (lf 9003074085041039229124) (lf 8781650056275731136526) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023841393) (lf 1044957174105358428) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335431) (lf 116061638501487749844697152) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 1116999921246863400) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925315) (lf 9150593983432754987092) (lf 1925315) (lf 1925315)) (node (lf 132506789404901) (lf 936830091722620948) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46731190542357) (lf 3326245) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 1035937878545055816) (lf 2023609) (lf 2023609)) (node (lf 8043744303020015894674) (lf 107764152565808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438291503) (lf 846766893926055972) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (node (lf 95509714830349899516968988) (lf 8486285987109820284958) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376087579) (lf 1112519963803762768) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 127556502716464) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8264979110216524578862) (lf 1728707) (lf 1728707)) (node (lf 15101321437) (lf 891790796242944014) (lf 15101321437) (lf 15101321437)) (node (lf 141304224768237) (lf 1044949475913236548) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10134610055) (lf 141303956250817) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 900827139535339566) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679557) (lf 98415820488718) (lf 1679557) (lf 1679557)) (node (lf 136905372803241) (lf 7674737328758622568468) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 954848893111279762) (lf 3375413) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362543145) (lf 1117010368419266646) (lf 4362543145) (lf 4362543145)) (node (lf 14832803989) (lf 135805524607024) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946225) (lf 8117504231320823922724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6375596059) (lf 3514795) (lf 6375596059) (lf 6375596059)) (node (lf 103915996946589) (lf 8265042151815214858270) (lf 103915996946589) (lf 103915996946589)) (node (lf 68725987057693) (lf 666610812995141646) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 1153035862406725680) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154452519) (lf 1035935126880305176) (lf 3154452519) (lf 3154452519)) (node (lf 56629748359175) (lf 8855401021365870575662) (lf 56629748359175) (lf 56629748359175)) (node (lf 15772475619) (lf 9445579720543152078862) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345131228) (lf 8191345269503022563398) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13758734493) (lf 3514795) (lf 13758734493) (lf 13758734493)) (node (lf 483379) (lf 1026927929504596020) (lf 483379) (lf 483379)) (node (lf 14966989007) (lf 98416223191060) (lf 14966989007) (lf 14966989007)) (node (lf 16846282987) (lf 8117306067439661121562) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1135033563021803622) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 1153057306910392380) (lf 14967038103) (lf 14967038103)) (node (lf 132507192074449) (lf 140746078683178) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459918) (lf 3342701) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 7822203205952626606120) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976811278492) (lf 7305604285601620901902) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1693423836756623416) (lf 7305793462074738245692) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1333096279248805926) (lf 1035935127148740636) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 15638012103) (lf 8855301945472603127860) (lf 15638012103) (lf 15638012103)) (node (lf 130307497681061) (lf 8191291195521168441358) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358985919) (lf 8707854109065387671632) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 927837191354310790) (lf 3375385) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702859460773) (lf 1144021520219095098) (lf 134702859460773) (lf 134702859460773)) (node (lf 101553901350691461298487368) (lf 1112503468176310308) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 130307900350637) (lf 7674692296060883664922) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 85232590957988797898440714) (lf 3457353) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 7084261378811794538524) (lf 35738222026781) (lf 35738222026781)) (node (lf 14295834777) (lf 936857582130823238) (lf 14295834777) (lf 14295834777)) (node (lf 2023669) (lf 1153035862406725674) (lf 2023669) (lf 2023669))) (node (node (lf 10625756967207314882584) (lf 3449251) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 70922862567473) (lf 6862999537914772619308) (lf 70922862567473) (lf 70922862567473)) (node (lf 140202699579551) (lf 8707601871202370748430) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980598971) (lf 8707800054874742849596) (lf 16980598971) (lf 16980598971))) (node (node (lf 33538393350187) (lf 1080971123556745246) (lf 33538393350187) (lf 33538393350187)) (node (lf 647235) (lf 9150593972437638709312) (lf 647235) (lf 647235)) (node (lf 9003074083391570215076) (lf 1153049057486176270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70927023808609) (lf 1153049062720667740) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1597603) (lf 141304358969585) (lf 1597603) (lf 1597603)) (node (lf 61026049810447) (lf 878300894926897196) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448837) (lf 9150611998930776129622) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803303) (lf 1062930883168043028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 1144024269602144328) (lf 1564839) (lf 1564839)) (node (lf 64327672045589) (lf 135802974158896) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203907735783) (lf 990882084149395492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537361557) (lf 3178845) (lf 10537361557) (lf 10537361557)) (node (lf 103916399665325) (lf 7379508364282998194206) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853147) (lf 127558114238556) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 936857579513495600) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517145063587) (lf 878288798956634136) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926090784102505085681668) (lf 7822284274044454305838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821471) (lf 127552878673934) (lf 17248821471) (lf 17248821471)) (node (lf 139105067180221) (lf 1044956072983101508) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 9482770506747171700928) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 1026927929101942830) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 135799215882254) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 1044949472692011028) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2080579607) (lf 3506485) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 1035951072684589152) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 135805658841136) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 8781587017975575740452) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6375596047) (lf 3506533) (lf 6375596047) (lf 6375596047)) (node (lf 7084401006900703232156) (lf 8412724190796216795166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 105181121531399715726983196) (lf 7674512145478718750734) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 991351) (lf 1071977664975962160) (lf 991351) (lf 991351))) (node (node (lf 11342766243) (lf 1144021517937393688) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 9371954891426951331886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 8191237152325639897102) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 9445723866517553774662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13691617436) (lf 3211535) (lf 13691617436) (lf 13691617436)) (node (lf 1466531) (lf 1135014320561684532) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1112503467102568468) (lf 16040714439) (lf 16040714439)) (node (lf 62129722662957) (lf 846761396367917082) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10268893333) (lf 3326269) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1144046259834699888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711868629) (lf 936856482619195460) (lf 16711868629) (lf 16711868629)) (node (lf 141303419347153) (lf 936856480001851434) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 253977) (lf 3342703) (lf 253977) (lf 253977)) (node (lf 12953575599) (lf 8855220874082240544808) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701911) (lf 1044919785474965518) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249018089) (lf 8781532987974186729532) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416524453) (lf 1144021518205829148) (lf 12416524453) (lf 12416524453)) (node (lf 128107132035269) (lf 9298167918430513791028) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307766132901) (lf 9445669792535699652622) (lf 130307766132901) (lf 130307766132901)) (node (lf 140203773386943) (lf 8707863116264642429008) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 663601) (lf 3195163) (lf 663601) (lf 663601)) (node (lf 9002839869819446395028) (lf 1008913531800387648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229322191048) (lf 12012879914) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127590605) (lf 7674737332057157451802) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 7084333436405832597532) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711950489) (lf 1062958375723958342) (lf 16711950489) (lf 16711950489)) (node (lf 2007219) (lf 891816085010481200) (lf 2007219) (lf 2007219))) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (node (lf 141300197744829) (lf 9297996777246626889772) (lf 141300197744829) (lf 141300197744829)) (node (lf 9371950412022486253726) (lf 846754799298101262) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846250171) (lf 1044957171957874748) (lf 16846250171) (lf 16846250171))) (node (node (lf 59927477723179) (lf 878296496611885096) (lf 59927477723179) (lf 59927477723179)) (node (lf 745539) (lf 9372026958916594040896) (lf 745539) (lf 745539)) (node (lf 13208400242012121219110) (lf 693635709696950292) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 70927023611969) (lf 1153051262549229676) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p33532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c0bb514f87f60fc4740866d229b253c4c088b304a6073c1f5804aa2870dac035821307f60fc467c8fb119ea39fc33681490286253c7d68981089e22cc7d98eeb84a6088c0e782ab1dd3039c0234c85a24601fc89c843f07f60fc4074802f00e6084c1b583751c1a32140aa80c9008e073c12988b313023ba44a7866c990b01fc89c843f005e01cc10983751c1a448c8a1902106d604bc0a68c849dcf0b341c04c85887e00bc0398211190a1a2c11481db00960fb47734e0d85b6449c643c315114225fc46a4c85887e00bc03983fb07e23ba46428c871dd619b4111894d055625fc0ef887d008e43740718e0ca28703a40979142a297449c77251498b0a1502896c3fd07f244b44548ee912620b6c44280f4a24f0ff41fd9126a28f41444a651459f56415c71b50dd87fa0fe486e514387fa0fec1fc83f11f6239fc336894d12fe21f407a82db1dc94506218805aa27f16042c584830db23f3a89ec5870a8144ee0868e7ea27307cc10290211f6144de4a98315226b257446d51338a3210ec094859b226312dc2aa512f93022482896c3fd07f6084c8938ee8a257254c894d04f0a81449e16d81eea24b14643ec859b0af9448e21f911ca243046c2a0511f872610dc2f283a8a23b00bc038511b81161494080511987f60fc47e18f67040a19b288bc74d0e9215fa88ac74d0e9215e2889c083016d1e9e4ae88828f371e6c3d38712a22312ec05b510f8cda44368808926a2171024884c26104be00824aac93112aa19b2883c75b0e2544160f180e30099440e21984bd074d400e0dc9002a20324c44aa50ff886e018283dc413083215ea3f2c74906d241ea18fc7490fc90b9e19387770f7109ee12e831f04fa09ec17381a10116008287ec3e5075543ee12d80ad058e09f2878c25d21e143e636c8482a1ef09cc07180b4a1eb0794023490192021012879c8ed120943c61b382e6a13f13fc024498ba13e262a877c981129d43b631b90e2a1d70d8c4138388a1d30b34165804685c3095c07582e0a1cf095c17050e5852a0a440a8498d931a262a871c74705a61d8a870c517028203ca86fc2a10711437604380f291db260447650db8e86400a86cc0e5009122ee4bb88baa1af026413648cf931a233a86ac5651229434e0e0822705220792868c6232199433e7988f2507923c5a866c1c50c2542fe1af90bea197173c38950c9813238ca863c0c309121332862c87904d941de3a39076a1870cf4342507785a641da860c7490ade1f9415084d8a17f070411350bd8e8e18c43b150bb8d8a1b0435d8fe8a1731d1c83b50b787d611fa85ac4ab0e2522e639f82b5117108c61b686a3038208c2859c74705a61cac31b8762a16318dc84050af8e121eea856c36d0d55423e399908ea157039405c50a98596429e1b18382a14b02c42aa49158e7e1c6c80e87551183427c48a485990b22302136c25504d9428e3a487710fc142864c2890ca133426406e48c3851a1d54461909f931a25c284bc2bf0e7e425a44dc96511350bbe12e877d05dd427633e87bca13723944bac97712e9426642b897a8503096c140509783ae1d5484ac89b12ca25e2849c25b058609f2848c67d0f71423e33c87b891731d541358879a0fa25ca0abc36f02a1054e0a982a102ad215645c885510f20372846c7370f75239e42c88e6a117039405b5089878e012a843c5a30aa5421627c804c929325944a450838e8e1cb483f82930ec542063a3873105921d8a4b3c98510f1216e42d89670de921de8328876a0ff16c4309507d930a22e283dc77d0fc941e642d88c30519250e4c68942a0ef1cac3b1496392ca258a43dc3e90901215e42b887aa0eb09743a4877d0e2541ce12d827a84ff096c13f50719e321e24789506f81ca0132836c76b05bf095c16f506b87de012a834c1d71286263444c506789fe0132832c98d122908b63b887e2845708ac14f822c90df257443747c18a3e040213cc25b04f11ef63e086f90f79418e38385f08bf3097417345f38e6a1efa1c5c5f30df617e21c3c38b05220e1a830c7390bdd417e26a83bea0bb083482dc43d00b941664a888ef92de23ba267c745099d415e21d812900b522b6110828d115a25dc46343c1872a0f0282ac43700b9406603880730096012406a836b05a24062829c05503d941464bf88a0a09f2574492504d871e17141d0504b871e109c2e280270741214642888a8a093193c20d504791e622564988894a08b1484389504386d60aaa451c9811145408e81188a2a083149420d503f88b21b5c240503d8c9a08640f6503b85a2079281cc98512d140de2188480a06b005c02550338d6e19aa818c64b0cd540be14688b7131a230a816c1e1009540ae21786d320531164240501b86de1dc480d485d92fe2172813c97f10f9409643f90239302217a810c43100b922464b78890a03f116c0394487881a104c23f4485890a101c2434935926e24d280ec4890995406e3a48571103a1f92053c0a7004140663a581c50555405e1b4877d05d54056392865f2011404e3a284890e4a0e7426685cd122a263449c5011886e0ea2353c7490d4e403e0e58614a01b0714308500b89b2033428650098b5a1722803c2af04aa0644182826a98431d0c3a28c2097370d241a58b9aa00b0abc179837ca00716b42ff5001833a00823a8c73f0ea12bc615782b915e1) (ReplayFast.packedGroup 6 0x112c6ee8c45188e10ec21f831505ae38e473a8d589c73110422686a585b636122a4c43b070e1124220843f07f60fc43528fe31fbe1e2c1bb82050cda25344a9897f12ba21f446d911d025e1524084810d022e38e47428e3d0a3e022c2aa8061020a1cd417345498892112c2208fe1087e0ff41fc8315062e098c7de851f1d0a43740798e3d010604a405d854916053ef616b8d0b1a1210ec77782db1d0a39d60928b03139a04142aa841b01221cd48aa46a5870e110473a83750d4a3eee0fb8ef28d4b11042258fe90a3210ec21f83fd07f21a9409781491d12043477587851ed23dbe18a80f51edb409c46a4f6985b63bca775c10d088210ec21f85570252390486e8885126222a467f8213224e3bca352c57d00ea1a8c3528a85083539d628c8441087e0fec1f88205110619b44a6894f12a625fc4c0895d10fa22cc46d911d025e053c0a4814d1cea415c7b24e7586ea110421f831520ae389c7408c671dd5389e22584411d16437472148838876110421f87850f16155c0848129024a3914746911d19fe04bc10990dd1dee220c893895d114d169e25f844b089a1124220843f1c4e3f7c6ed8fe9224a0dd409781491d12043421d91330b4e39043c290dd10fa25fc77988d503ee3b6a713c4bf089611342248441087e0fec1f882051c4e19b44a6895312fe257443e88db087639d46238c451bae377428c912506ea04bc8998d3f022e437418a8d5905ae04940828557003a02443d291569ceb0fc41fd82050cda25344bf887d0892110473a8d091eda1e647b48109021a045c7428e3d0a3e022c08287c106ce0ba27b4c43b087e3da27b3d0571ece38f27b6c441089210ec21f8e391ed3415c71e911d025e3d9e02d90dd024a3a1273ac3f107f60814336895312ba236c4a78981116625344bf887d0896110421f851906ea39d43ec91250af204bc0a78149029a1d348998f65062a3a04775cc65005e33fc1098eea9ecb043408b8e029d03437416d8e0e9ceb10fc82b8e43223a045c097814921ba3a2a713c4bf089611342248441087e1e1421d8e271bae377428c91589c4f10ec3c284bf0892110421f8e2706ea00bc88e8cff00b601741b581250422055477785f920023a1271cc109021a155c28f8e849c4f10ec102844b088210fc28c85a70aae042409481251c863a2c88e8cff025e084c86e88851262321645491271de9169e2d38149224913763ec8e80897f38e425f8f6b190a13747b287891ede10c421f8b010b423d9c2278f6d0db212041f68f6889bb38e421684bf190a1e1426e8f670b46113c7b6843f09061b5c7b444dd885a10fc1fb83f10b3214642ab855302121264094812508fe389c73a83c709ba04bc86e887d12fe23ac2598f57004a0e7a7dcc14922353ede4a7898112093a06421883d059e0e040a782250afa10643564e39897e01fc7b145a7a24a053c24544bf990a169c7dd84bf1c723a042d48fce9d0312fc64285a71c7210c47dd843f0f1e3efc2d08fb7089e3ef436c848107da3ee271ccb01097d21ae4c0886a960310c48b245a7897e32148b18b011f921e2c2d38fc0960312fc2d184bf20ae11ac89c9163085a321421f84831f823f0c71c844f1f9a1b641c38375227e045c58081251d0233fc09b912c8b4f169c6e984511f8d3f266e784511f853f06216843f09061e2c7e08fd10dae3f2a7e0c42d087e120c36c86e11f92113c7e0486d92de21b28b1d163097d459e2169165887e42da8b1c43f0b3210b485b516190fa457e4bf88ea923325dc48c44dd89ba15ea25fcc850f0a10fc03f8fb11f8a08143c5843b097e3eb42288dc906ea00bc88e8cff00b601741b5812502aa3b942fc82111cfe400614a80c9019e0b6c1c0804714c6400225fcfb5087610fc28c859b0aa6155c0848129024a38dc73f84bf223a33fc097821321ba2214498914b9152452a25fc59b0a3210fc6e484531f6644943ec84bf0af1457636a875f1079456e017804a911b23844465159a24a1f642ab85530af2049425fc0d502a20d8426f8840896304a42ac89cd097e12c48abd1550835122e28c859b0fb2154c2bc874d0916137c25a884107020a3c8aa841b07321c4c2fc8782a2ab195c32a87129f771e2c3c68fba9f8b3ec43c78faa9b53449c16d88a70f4e03d26abc9671f66113c7d64967888a110c7e2490d92ce2432642cd57190a01e46d4515387d612128a8c01d0835453e3ef857ca29b1f6435651438e561efa6abc07f2286355a8a2c77705d144f61cc87129aaf32146ab820500f2373a6abcc8500fe10fc1fd83f907e201e46e48dcf1b0610c4336805b12a6257446d8925227a355c0928dcb0a82160485b513d86ea3b6e16d8314990b01fc6428f6308623dac21f83fb07f20fc488e902100b607cc084866d12a625744928edb1cea05240928f67227a3d9276dc3f107f632147b5807f1ec640840f9866d129a25fc450887d0862016c084843f223a00bc0398213025e0ff41fc80f3001a07b476d4c8580fe32148a1c1092282446608b811b22893f467e3844f1fa1235e4c088d6990b10fc6428cff805e01ca642d123190a0dd4097807f2272084c035836b228610c4810805b229e05240a18125229a33fa680c6d90d3a1ef4544841a99ff0fec1fc83f1223219b42278d0119fe3eec7e685870446150415582111242077c4c080471116)) (q (ReplayFast.packedGroup 6 0x7b435884dd0f0a44940a68149029e3ed4173843b06ea090445a802f19fe017411182110556077c02382cd05aa21127dfc851110932167df844b1f6a10fc7f48c850212043425f8e8a9c4f222416d8ef4990b112c89181491d1604bc102843f20ae389c4428cff1262084c64248cd851a23a44664fbf9f6a166c0f686b1087e347489282e709ba04bc0a487851eff44ec7bf4fb588da07b27d9c843228621127c2c78d0f1e3faa7c1cfd70d823f6a43fc98110fd3da61738f830d823da47444f839d1a39d44444f81a1763fb27bfce7f1dca0dd48554f7d9efa3ec43628fce9efb1b043618fb49a3b34747d884451f99347635b86c31f650ec61c9842b074d07b61d88109228207b225fc525029234721d8c3b103da12fc225844920023e0c7f98f7d1f023fd421f843107f60fe41f88f850b023efc218843f0db212041f68f7e9f0b3df47c084830db21ef47c283871fe13fce2d18ff29feb07cc8104ff38892112c7c1843f08623fca7dfcf850f123efa580c42b16013fce24186d71efd3fc61bd85910f122fe27b0c39708350ea61c983a89eb73d6c3c48f609fdf097480b4e4d94fe2a2c3fb8a8687ef00941fc83f707e212742a1839f124b24944ae88f09a3b15240804d018ef60c7a5f9c78f0cd92c061ee847e9143393424e8fa48923457c45043b183da12fc225844d089210fc8009131076237846f68def040a046c88d85810b2237c436c8fc0876307b48959131200207b425f844b089210fc1ba843107623fec7f884910b520e1c3de8ffd0f1a2ff436b8ff889233fc424186d9070e1ef45f98ffc876307b421884bf0892112c800913106ea10fc1028b010b02446c7f98d1d1fde0e1c3de8ff50f16447467f83b117fa340406a849109b13fbe218843f0db212041f68feea27300bc023513183da168c8b381ec85d709741b382ea91b7195c46d512d824a016a895c10922812fce3c68bf2a00307b42ce9000a2370fec1fc83f10f1e3efa855c2db1111400658081ec9f8310c42414fbb8b221502706c25d05d52fce2c88bf8928f1e2c3c78de891b7005408382e984ba0ba21d8cbfd17e611ec1d88bec916b31947068c88896325dc4a3448b91c222d2173c2051f7507b625f844105ce3ddc0f681f91db907b625f8441089a0b9c6d584491ee607b4258848b1ee121f62cb91308963042408781191cee3ee4714448b888211346d584491ee6236c0a48e77021612c20f6c4bf08820b9c7bb84491ee611346d5843f07fa0fec1fc83f11f8204bc0a78149029a39dc24590010cda25344bf887d114203cc00681eca00311047b8844d1b56112c7bc8f7708923dcc6658cc9087e1e143c48f7b0fb200bc67f822305563dd4740ce8103c60b340234fd182ea15020f6ccff042607b476e4fcb886e415402d8211025a3f260ef8fc781c6011a740c6d51d01122e17384bf088211247b9844d1b563f040a48e77025e3ddc1fd83f109161e14336894d12fe21f486e84b1a0ae38a2245c43b097e112422082e71ee614642268dab1f82052473b814d029e04bc2258f791eee332c664843f07fa0fec1f8848b1ef60e1c1bd84b11c52437443e888512fe24c44a688a90cd616fc0178cff00ba084c111821105563b740ef81ed008e05e416381ae9f8312fc17388da9f7f44ac3364e818ec220fa4b4c59f22b9236e220843f089a44746d546a592d21bd2173c4bf089211041fd83f907e20b9c3528fd31fbe1e3c08d820506ea19b44a9895d11b6249418b854304c612647df8e811c7a12747de8f949f7f0dd418a844908823a147b7c2db1ddd3da67b4888987fa0fe47b746a5897e1104352844d1bb60b9c44481491d1204bc7dd8fd7023610fc1fe83fb07f23da407a8885126222a467f821303de3bca444c441089a448c6ed46a585ce12fc226844107f60fe41f8820506ea22246ea878f023619b44a9895d11b6249418b83150a86098c24c86a51d0234fc24e8dbb1f7b0e4c21b8f6787ca0e9a740c11f011602ea352c44d08821a92444cf6708820524444894f821a046c74148899ece05340a4814f025e0dd41028441087e0fec1f88fbd111219b44a6894f12a625fc4c0895d10fa22cc46d8315005e33fc109822304a6073c0238e8118ca319c07382aa9d030394740488986ea081421f83fd07f21e143c5878f1fb63a0c71c80f510fa25fc45888891faa1b5426e858102ee035c0178cff008e084c0e782529f7b0dd4102844b08820ff41fd83f907e23f64745878f0cda25344a9897f12ba21f446d89251c4e03cc18b85430106098c24c90aa9ecf0dd4102844b089a110421f83fb07f20fc47b391231baa37743c7866d12a6257446d8925062a15042c085911bbe1f642be85250d4b1a946ac4f678212043408b811b1d06446c71d4e759d1a0b6c77b4e399d060b6c77645a7802e06b22a4c01500e10b9e25f844d0892110421f83fb07e210ec2d385491fc63f7c6eb878b040a19b44a6897f10fa44740978e390212043408b8e851c7a147c04584b7020a01842ac80bb0e6e0b9a71cc43b089211047b345498b2e1522579cb3302be2bca2d3c5a50a9112c621d84b08a9312fc226844908820fec1f885a7070e10ec2a48dd71bb6377c28c820506ea1e2c336895312ba236c71c8109021a045c2ab85551ab234fc39a808b0f721ddc0824e39889211042268dd70a32) (ReplayFast.packedGroup 6 0x3d9e28889009de7145407a4eeb8bb217b43894ee9893a0e8a740c00d032d266601a83d100952616813851501e6003c4634983810e03da2e9c08b020110ce21984bd075916f62e986050b79260630383c08013414c004806892ff118401d807092ef00bc80c496f8e9a402a45cc71d117125b6231914e92d71d14863496780a643824b2c7432005257622e905e83d701540f541f180aa07c2300c7430c01180e3a186028bfb1d0c2fe45ff8e8617fa1cfc38f073d07be02a81ee92b3015481e43a3871e0e8a1d0c38f074113263a284c889971d14265493d8e8a40723abc73f0ead1d4e39f87528eab1cfc3aa44cd8e8a13323e6c7410f991f3e3a087ce8f931d043e447d18e821f423e5c7410f950eee1c883ba81e3014c07840f780a603da07ac05301e90ee61c883b881e7014c079426b84aa09aa137c25504dd01a60288068926f0d2480248e984ba45122fcc8e90bf112fe23284be91d311044b348e188c64492457c8e9115d227e474889e90e725dc439485391c2214a46fc8e111bd22ae47088aa912f238444b488791c2221a432c8e110c9232e4c088ca923b24dc48e4911926e244249dc9651279219e4b2886691ef259447b46a5930a1a92498c985130524ae4c2893a91a3261446848dd92622372062c95d018923fe4ae8998909b25bc426484b92de212a463c97f118d21264bf884891fb25fc4ac48fb92fe24aa37ac96d0de923e64b586f4880b23f420248cb91f61012464c8ff0809231e47c8404851b232c146487591920a32439c8c70519031643a80c4909b21cc0624013909a004a429c8530025213e42780129097212c00948499092004a71cc39321f938de3a590cc9c4f1d2c868422d8e9208b26d4c2d32179186630c90829aaf1d2c83f4d1d904e42a21e2c39507890ef61ca83bc8fc31d243f04af185762bc2176c25d05d91fa63a487e88fc71d243f14497872e125a3b1c7470ec50e9e1c983a68fcf1d243f3409384c2024a13ec25b04f9184e3a5861299f31d2c80746158e961852307c74b0c1d33d63939006990b1d2c80646118e9618421e1c39507850efe1ca83be8b7b0e642de43ad87260eb21d5c3930755061612f818489b31d3426c422588ce0892633c3932205308622d911c96cf20ac859494f8e7e3082497c3932021220e4ae892e8a3b14744414921880e10442aa45e18ba2178438948c58f8e1a6a45ac433072612cc7b348a9806200cc15547618c921a6a26ed0590cd50fde39987b887e30e4c21984b3074d07b63c7854080d701ac1f881ed1eee1b047bd8f6308923dcc89181491cee137403583f103da3ddc3608f7b1eea332421f8f6308963de41128ccb08923dcc891814f029a0aac3b081490d621f64454802f03c63dc47e58e811eb2011c025878501c60f1c1fb8e2891533d8c2248f7308963de43ec859b108a0b34165913889bb043c0858f71226638a21fec1e103590fe614686f5207223121f8c1ed08821b0c7b542e787fa0fe46d442258072088c039406b83da089426e85f905ce10fc45488b507e211247e9837502363f74891812f124233fc0a181470892342c684822300d60aac0f180470096038c1e383e71c7a0fdc7ca49219d0a3dbc444488b8e661efa246c48d0a550fc626e88b50bf20b9c21f83f907e23eb467a8cf91f56161c1ba811b0a823ebc490898111164474097817701ae00bc67f804706d6088c0f18f7f11b7050c15548b59f8a11247e9878f1fbd22a6891812f03da089426e82e7116a112482b843b1c7a22a48968e849153045c21f90dd110a33fc49882131152449c77748b5a24604bc0f6822509ba0b9c82b843b223238dc45a912d1cfd22d621f90dd110a33fc49882132295220e28d87128bf3355c224844b1fc1137622084430d863f0a112c1ed087e13747be8441044a04240868117023612fc70190571f0508960f684dd1efa11042258f8105ce0dd41c3843f1106253c3de8b8716062a24120824f174e2d9c02b8223044a17e429281490836236c03845f9970e084421f88b50bf244740ef8be3029a0aac73a86c11a25253e21f894f024a12fa4a7c43f06ea44740978f68910707b426e8f7d088210fc7c28f830a32253c44181490b2e15f2441c4411f0a3e0c17385970a3210fc2be812f1105253e2208f851f061464173843f223a04bc0a4857111071e1422088831dd63a2226ec43f190a3ed426e8109097e253a26ec43f03da34747da82e7190a389c097814f0292053426e858106ea3ba471c8241116a33fc1118c669dd30ff41fc8ee91de60b6c07a8885126222a412091269de73a0c3c78e889dd33bcc3c78eec89bb389c0a68149029e04bc21f81ed0d6234747da82e709ba1e141ba8241116a00bc67f82231fe63ba27fcc3ef00913fce1738ff31111319e017837505ce0fe41f88541124e2484498898111ba222c18a817701ae011c7fc8c670556078c7434ff985b6322c15581e31de13ba663382ab1dd23a1a7f9c02f05b6322c1558ef11dd3078c7744ff1a21a19ba71cce831c722222713c43f03da1ac468e8c850b3e01c400a8075044a1f6426e857d08161494291805b1f6617cc0968381059a0b0c05c4d1d9f6a32140f68d1d08963f647f4811b06ea08143c79123025e05247138e8a9f9f078c1554c85990a04247e6c43b00b532162cd843f0a3232143ec85790e9a))) (q (q (ReplayFast.packedGroup 6 0x1e4a8fbc32d0709434601d90d0a3eb1d9c3e551f38e420ae418490d6a3e300d41df84e7009147be40d836d0d4608b28f6c69f0fcd47ae21583a8a3d30cec87d42eb81f60baa8f3c771063d479636e842f08f945262889148a3c71464231841aa3c3160c23b51b986de1fa22c6c58d0d7211da665c5a51995156e2aa855b0a1e1e148cec8c722af2534336507ba0f615e41b787e2a17b226c45e45d3a17a174a826c51f0aa9405e25584b50ca13eb62928f77823e174a7bac51f02093dc623190169e03084c03a4e77810e14547d64e298cd6332444bc89712ad332e3d48552999305ec0cb44bf872a455a0a1c4bf006a050c0848cc9199638a47808407081610ec7b8810f1cee022c2e9810506ce3dd41ed9105077e0f0406a860b05553dae0138491209938a60a1810923c238a27b1c015009912fe25f919c9e03050c084805a9dbb14940ac44bf9ec60e440a18109005e016c203841d081210ec21e8cff1ee23ddc1098119021e12fc7148e7701163c04010806b02f23b7402a864b1ed646e2826c4272099478608c8fcd1ee1461632786ac9ef31cec7bc41438286467401791849ff303947fc4e0d8eee38328edc20323b5477e25d83e3074d47760729138a3b719248e7918aa307014c3258901110e22ac8c151d9886e3f12823d047032d475e0a68070a3ab005405c5183a30603ca8e9c5230a4217528e8c64b03f219ac8e7d101119147362328070a397148c20d51c9804e17141d151c78c96231a8e2c03507b243628e1d1ad000645fa8e0c11f00b543861f7804e90fb1464094887c9ef306a48394f738c96232a7acc3e722753ab63ec86a89b57047c2de41439992332c6d583c7233a00bc02580491eea03847e791bf080e46746658cc9005e36ac1e3804b02863d644bb8f631eea01240708fcf237e119c7bc814f1ee611241c78e2900b63ab473b90e1024a3dc476e8425093a417c2888055232946fe88e836b19fd053e232814f223946f602491bb81c23f3a8abc45f22ad46e632581f920a546de3259052a36b04b402d51b387b225da8d6c425235a0e7a4bbc461006a25da8c8c035072a0f644ae5183801a414a6d5c1431eb238a48c191911b56467c7b991af1ee246c621d912ca35f109424e8fcb235b249482f51ab8f1216442a251a9856a1d4a8c1ce77232236ac8d4843b1d5a460a8bbc2a504513ab602e805302863d641c78e29087e11942338f731ef245b428b88850f4e21448708405084e3ddc1068ead22ed46a67148e77010e050c7ac8f71025a3f2c28a805b11d6101c813911d025e03ca8c1d1911b56447401791a90192460a8d4d11d19fe0dac0178cc919963dd41f78fcf009545de0f99176a34f16dc1e251a58aae155439a87730e25468e1ca83d712b945b6043916ca3431df41b487e2a17b0d9c0824fcb804a42f2756cead1db9050e6648ccb086e22d47b88fcb233a00bc02d805d025a467c7b983e5125e012c02481a505a246842338225223a07940a181471f9d4686497843700ba16fc0f98f791e0246847bb913b1ee946862149033221a417a8cfc465029244723c8c9310f2146768c88daaa337087c8065199a09e417a8cbc5290a4e17562ea85e70e2546568278404a327020c16b8104a32301e4780518f879e0e9a8c6c5e5035d462e2e29032a313165c2a95187839e06528c2c0e523073fe47ba51718556038c89c50338c9240ca841c393086a0ea41d385d5210645c483f4fcf83ba3f3a8c0c0e701c20aaa8bfc51522da161c8138f7ea2fb035c024517b8a2e45e622788c692ef0efc4bb83c082c7058c04f51779e02256476e517581ce09f28b9c14d029e0aaa82fc58720bd45c6294841aa2df022c08245d1874e0ea42e8907ea2db04dc8b5c51701e545a62d28552a2cf1934829516588ce01c246dc14711b5243e49d890e8997122426584a52142245a8b1c3690efa0ba200bc017035d457e83c889903ad456601f82aaa29f022c845c4b72115452e2688496a28b10f402d5143838208a24c0c45f130114ee2c2853a909f2144427513f887a0834030513b886a44ce2ee83a8a26302d439e80b68ca70b1483946518ca619443895127816a02dc39e90729ed319340bd8f68a24b147438986530835448e1c984350835446600d81ac9d5b05ec75643a5886a17542f383a50a3a156433a841aa20710e43418f618f5e1e7428e8f610e2543f61b288e8a1c3193476e50bd884a42f286ec467223943462308072a19b0f9402450cb8f461c4a863c4390f521a0a85ec49d073d42ee4528087109542ce2ed90ca91f3172449d88f8a15720643dd50a98f4e1012841c6530ca241fe25684b90e25417e288853c9f8b12ec7e250418e6a1eea81ec1e1008d40e62e2817b0cde451c8294f6f804a3dba811c48f012540761e88035009140663ec915ca02f1f642bc5011810e044c079500f819e034c010500d80d2408c829500b8e721302803c4290f121b043385005802a0122801c17b20a5400630383bc9ffb118c8204ffb874e3fce39c85f09f9712647e2c3e5074d3f0e01a80209f6b10a43c486c10cd93eb6325817b10a7214c4804f85880e016a25fc5150a2239dc25f8f729f072404455885320a600a4109806e9f033dac8294f7f923e14f27bec8a9008d3dbe33590591dd13dae45589008b7b10dc02d4183830616f27b4c21f20a5) (ReplayFast.packedGroup 6 0x472621391c8a3fb0ad48fe51fb86aa47ea8a5c521229521f621d887c89bb109c26e83a0a58b10ec9625093865a424a197c32f25c119c61638670a3d31cdc8f441838caa060a6d4c72d1b51096612b8259229f19340f841218242453a991c0c902b14c8622a83d509014c7e1af822ea453078402745678a22159a2c2c585245125761ca895ca15b42b43544c858b621874642531d87a20ea265cc079197148ae21685a32455462e101918aa31314648c450f3a1e611da8d7c119235d4c6e107805ca633049c02d521f885a487a98bc02f1ff14c56610840126270dac11453118bbe06b2845d18100993dee072908a9e1b00bc02d8f85080e4a2a1dfc455077d33567868cd51ef53c3603f8f0c9f0f25d44694cd599aa3e1a987c45d08354c361e4904aa6172244452530987d24a52800c4d507ae4002983c5110a8144f61cb913ca2db042c8b651eb841a1a227dcc11f1f7117961ef85e523d54c161c885110892231a981c571063d4c061ee892ea26710d41ef9132970b10ec5c25047a08e0e826dbc4570905335e288917899ab3c3466a8cd707da01e46db92ff805e30849168400a5fb021c67550fd864e43f243cd2e310f2492a97dc5f5086a17c297cc76b0f254bde393826ca2eb158493d40b18e7a02c48ba52f5837a1a4486d52f38e324bc615f8752a4a30b0492852ef8d161f2a976c4b704f94b261aa92c8a5d725d43a952e9932225d43a851a986fa1c748d452e78e2e1d4a972c72304d94b8e38e826aa5c30b0c96fc73720e54b7634987fd0ede481296dc76b21cd4b661b687e6a5af1fcc96ac7670f9946a684d91a8a5a7238c968c98d0f9539de0118e76a59f414481381ef03d6100c00680f6a59b1dbc3e652cb858a1cec0d3827ea5931dbc2b187cc870b0d841c2529f859209f2918c2c90e6241ca849c73d0166424a81cc1fd0c9a087c81c50a7859e208c853522d86d648c2812c04b246a3f3a675c14112ce40949264ce98a2a0b6c94f8fbf240511e623c92c108623c6403c922d1b8511e69608f1919d233ac23d847900f2370c0178071080246fc8ad8049246a070416882aaa58f0cc41c3508b9ec6422a960d2c11f314b1609592b2a587049403052c180fe3c6295fc0490c72011a4acc17b12b11ece3d98712a57b146422b85990af94aee38991550732478a95cc20900b94ade28a82db253e003478052b5882e1aba959c20900c148e61ca923887ff0ddc1ff52038c9a480a958c43123e14abe1638278a55b135493a52ab806a012a91bc421246d235e043886b10fe235c04e92a981e2058418952a781ca013a952c73121f5257e455895ea54711541ea80350781407e28a813301e91006017901e87ff1e3418a400f87fe003c200929f05b64a86442885103e14a7e16d811501ed4a761628278a53709d40d54981807626022f4c08901be02e22ebc5e90bae1c4a94cc2b504dd1636222841f1f9643cc2c648cd84ae0d4c46652978b5a18028a8c52905ca454294ac6dd085e1202949c0530c9607fc16d840511921e9c42880f7001a485a931c43d041e017a8f8c59d24c5332e1f5845523e2332a948c515021e03ca0f6c11b0b0e144421481ec9e03409c82880f503d604bc780528f805e4a3667f928ba37e48c2944c3e707514a1e21685a308f9487e22a85a3243d4a162cc847ea50723cc8808666a50316a4242527fa05e47ca93ec42b079a0e9a665c431243d1bb628c84a98872332a251c4a90dda128a93dc0c3127949e63b387c8a2b300f48ac526d886e0e9a826c37924d92e16092904c97072e0c1ce8b84a4ef25f43aa52758a3211742bc527383a249c684a8754a4df1224252526d86f63c22935c5ad07f1400622f9000a4d30b341c2523f889a48fa933c75524cb24ac4b95151a2a20412931c45708fd498600d81aea4bf021c4b352518e361d4a6bac54b0e6a1eda5c3c57106de1f9a5bfcd751b8217146f94b7d88762dee095806096f3315c1338c6c96ef2ddc5c38b7b05e62dfa5bbcb7716fa0bfc5bc4b7785f20c245bb51d180aa4742338c0b124a1031e06580c7004119a633483f50ce1497636a8644a4b71e9c484525984ce34f292bc75b108d495644888808a3b173c28e52538e9a1d1c28352518e7a09fa927c55f12794936015844d00d1492e38e91a8a49325d44b0450b8ebe0fbc2855247888e365a922c74b0e921aa2921ce6b0d863a1a920c8a9009948fe2248deca47b116436c847ca477192422288c6a47300ec4ae52378a22110c4654f7380aa3dca91ac0d301920122175c77705d531ee024804b038240ea63ccc7b18f23a8c03f80791d7635d4919c45b005e33fc8df83eb2463012402581c1230148be8278544a45b116c85b522b88b611fa914c7c70ad1489e442885103dd48961e88976a0231454808522387d640aa910c9250a85487e1ea847ea43b237c4944fd1910a409c46e891f1fa20c5290dc887125148661cf89250a79485e32581f08f83005428f8125020a1f04030855706ce0c9c47452158b4611fa909c51723053e167c28cfea423119c67f485590aa09ba907c1b903a948360d581ad0c524202905c7190ea1482631881e4a40f008488481c70555410e38587010396410a3b9c7730eea106a902c3590f95480e10c81eea4030f6c01a8980a3ff1dc440e87b6a3fb1c743aa51fb8ede439a8fcc7210a72)) (q (ReplayFast.packedGroup 6 0x4eac7519393274a241448188ed20960e847508e9b1d3e0004982864b1d213a8e2e28ea2a75b33fc9cc81c1052a07929d5c41f273a4e94482912f1e863cec0f691af1e0e4ea670e938d84124e329d3c64b0c923b529d2c47726864e862c78f38a73b0e3c21d92c500b604947358f431e0e3b4428b935887f711940a78cff2742039c9cd83fb03824e740f2539ba70232c49cd43fba74a4e4c1fd53a5a742456c27b84eb09fa03942328cff223a04bc0a7919f005e0e6c06f829b0446071c9d18e6b1c3a4d0479d53a38876146402d85530af247a41168771035e1e942f7913d0b66106a9d0c02f008e073c20f8cb1271e3b449cfcea302f617140fe904687f73a8c79d858f07f54e76658938e84f3068c162833704f14e6e1129180a73346fc0aa911ca72f11949ca538b8c164e2c9cb807f1e8a4e640f08ea5004e32d401783ef1ff201249478f0d1c3e035c2038109235e017479e9363025639b4784916d010e099c440886d01394e661f7915a9f9300bc7e4811f2216016a9cbd38b08ca01fc65a939587de4a3a9c9c43b00b601749c8c12b0421131e3ec84c6a71f11940a7803703b54e360938058a71701fc7a5419f833e068c010884d88120172263c59f1089037e023918104b6097c37f870f0bde06ba044c0df011202da0edc1df03b60aaa042c085005a0364263884ca0df0fbc837538983c241aa9b3cc5f1f924d9a9c3c0c90555422e1f7908aa70b00bc1ca910923654e0e32581fd20050fee82588ef120e1714013841f08ee0fec26e81fd1da14e0635a8f4ca6ff46c46ff5367a64e05529a1c4430b1211da8bdc3650451317e017814d18bd3f260178fc911b53a262bb884098bf3f24155470388c24d0a305c60b0e8e1c0c37b82a305521d2c3a683c7073600bc7448d13194e456c21380491a1e03940f08c5f18ee17dc01285c50c7a40c44798ee92392341c24c843b0a06016c2d28597024a1b9c0aa90dca0631714213823b19153a263a6874b078e00bc1e183c900fe327a11dc2032202192c11d8c5c9c8308145f9454988ca05242a4810698bb07e4818460b8c160f1c017936722b601240e7917b03c231746888e4098bb0f1c8ad860b26ce45ec0f081cf18ba23cc44a8e89194631d401385c5040633246444e41a51e3904786517b9a1a0f1c8ad81cf251e3c34203846508ce45ea11dc851112a332411d9002a6cf00bc1e3839508c24424947518b8a2a4d9a305d37f0c153176744937f1a221c3c37f825b078e0e6c017915b00924424885805b1a1a03940f08c5d18ea17dc8e485c514ae1274133918b1a094dfe1e4937d00fe32729bec02f072a44229bdc9272202401a8cec6490d6e467289bc2050d821e2c89b866c91bf237c4ab5379801a028a9bac20900b14d9e087853c80d7050c0359358a69f022c204840b00423ddc0c088daa58710ec9614e898c164d3c1e3802f22b63c349478049039e0784720c43f080e1194233819780ba07cc06b8109005e3fe49b181971fbe3af47208e89004e021c8b6888110da027c04e849d04ce3f5c8c5c12b0285065e1c7842726e6065c7978f351c2e4d9c7324197832e05ec9ba41978b8a009c8c581971fc23a2c721888f26ef409c8b65375884e3bbc72d8ef500a6145c8ed53739d7e3ae472a93671c114dc63ec859f0af94d86101864b26c14dbe3af8640a3b70e3c8ed536da60a4dae48f81eca6d3077430486429eff4c142888587023212747bf534ba476240a94dc209253525a63ec89688c17182c232934aa6c34d844c0460b8c164d3c1e3928f080e0174233843f1e1a456c0f0802f0792107c1c78ff926c601fc7938f291e46385473193678c924d6a8c5c0270b8a462c44b8196a6cb4cf44815363824608429a9c21903f24d4a9b0d14720054d7e0fb810d05b6480c7df9338a6bb4404337535b80a6145c854916c801722440058196a21f07b43c7910ea6b30434949535582324d529abc08b023e02da0d9c20903654d5624e905ea67b014c99e5353a2ce451c8c5460b8c164d3a4c0c5c5040619aa305c461078e00ec1e0860b130225fe4bf931321a14d3e1e3934b080e11842328467269e456c78681cf22f54d460aa80f9004145ee02e81f307360e3c8678ef11fca3f747f3864b0432109c35b917b129a22c48c582531d760dd495c8142a2f73bc402a8fe719ae45ec0928fd4a69f0e6c03f90cea69b0d841c0534b878e4a3a9a4c12302a94d1e7778e0f235e3bb28ebc25b04be06c201bc03723ad4d1675b91af1d714d0e3a5874d00760f129a0cfcb22c240428b3c17b22cd449621c9124a67f10e434184190aa545ee7788fe71d0e19348bd533d8a2e231a8bcc5110c9a45e299dc5150a223a1299cc517026e03d299bc26104ba041299ac0cf019202d2999c465029201c2138c01f035506ce13881b2a6631cec839532f8df21c1c2fa532d8e9a0354155532b921611da462c44f1189496e92d8476a653116c984532781be44e2823c027208d215615988548ba30f8c2e84f6f88523dba4c2c053130940e6213903899d307dc67447c188761f0291dc423247545fe087917e90f30ad443c501f821e407a973c80125cd003e008800ea64b1c643aa51f7858647da8c5c42723153ba60128ee89173095445c531b887a4c6a971c2b525c54b5e1a792d6a59b0d5496652998e3a4a62970c43100bd) (q (ReplayFast.packedGroup 6 0x19ba13ac12704ea4a6c00d80b49d77192422588c69d47192422588ca99af20ec1c34c9f8b4a155a640c20518cb1e3c8ce4c6386c61f9a046c4af0119317e90e83168bd31b042c885e8928b1e643d292ba920f045495b48179f96127408c922f11e11dfe26887128e071dfc17646f78aa6137c41e460b821a0b6c99c408d811a452a2f4c37b0f12205a1fdc64b03f219b20efc05522f1060e2cf818320321e6c290819f89a23dc20cbc053247505361bb9136829319243364147823e45ba036c94912f101ae352894512c90006305800100d6344c653806d18ee412c013903111e501b69d78d0e80d7000438187490e9a182c20f807f196e327c220806b197e1ad4324806d18de412c01385c511de137448381f3268611dc02e8caf0b02101c205857880db32fc32482a7054608a415182a9005e33fc037840708ca017495c8caf02aa07cc649910f236232aa035ccb7083e0e3c90890dd042604bc640806d00d63dac637406d88ce32dc3a487470e021bdc151829719260e0403686b10d7e4914661840d108a20fc02d854f0f7d01b664081ff0c96484410990dd08ce1c0c64f844100da05248d88caf221e32aa036c1ff0e920a8c154874d18c6055408682db26b24b3c28789030af2160423b406ba58a08246558059024e048c62c934118c50006305838f000201ac799842700da3cd432481471d3a412c475814d1e5e113c99e8e6523623cb466b80551d95053682588f310a2119467f821327063b2a0a3d3af1e6101b690882131d9601b47b58e9c80db4374017806d028e032481e8f30828f3cbc23391bf21ba05549d591b11c2e46bc796406d88ce46fc1128ca3005e4e3c8c0804680d70004305819700da01ac0a39393033e084c0a686b70c923a8c01781df268a3fe470441df829a1adc3248ea31d2a07e4232919f223a0fec09783db03bd05362138ebf029a3bd20efc427071e077c3248ea31d2a3adc75a8e550896460a0efc4271d7e4d8477a419fa726109c1c78f8519fe10fc203846500ba4e94108934702464dcc0a6d04b004e4e2a0a3d3af00d9037e1278a8480db01ac03680df042617a477a8c5f1d29037e9c9802f1f0a33fc0378407025e01749d2821102463ec2036c19f00d6037c1098147029a101c208806d25723ddc6328142829b45dc8df939d269d051e71f8147080e053488e4147a572050c7ee8c65235e46c47ea40df805e3e1467f806f081e037c152829f03024d4206fccff080e4ae40a1802f081e442403780df03be236c63240df99fe101c95c8143005e01bc1cd80df028e31967f38ef11fba4d7c7434c5f8c921adc751419f88ca33fc88e812f029e467c035802f1a1a08a494781c1038e011c8ee819e8bd34ed4173c6b71fcd067e686839b1c7e13f427584f7033e4e8c9c9419f9fca3a1a035d1b32422084c686806b044a437423382e7033e17a408f808b11b6016487b82108bd34e649d69326833f415c6868467237e089486e8427005e3f249d59367019e067c2f49335093204247ee8fd523863a1a173c4271c7e00940a69393268a4d1c9c5904a83b708ec479414d9c7e04bc7788427071e07e47ee91af1faa10ec96291b100b6050c743810905ce484a035d19f08ce46fc11290dd084e0e3c0ed90571d7601ac0a68c752096009c2e288f3047632220a6d0dd029a119c8df8225005e0aac9cd8fc680d7480482b919f08ce46fc11290dd03c2317c12f8c8918ca341494d851500d53aee0a6812f084e00bc6868c5f0556038c02381cf1d763a5472d8eed0406411c28a810f001a03cc8b0904a9d77109c0fc8ebb02f6411a9dac42726c23aea0edd1b303b53dae7b59382a71723cc2e2823aa367119c9d783ef07f700bc1cd928f0dfe1c3c88483fb18e9076e86e814d233e04bc23391bf044a00bc1cd8d0d03b64e4c7d84fe5a6823f527d8cfd51c7e4d0474341db83b6037a786c337035d065e0008d1123663ec4688802f27164ed47f4844b1fca0fbc8ad8049251e3c340e7939b080e065a9dacd1108ce4a3c1f78fe4a7174ebc7f240018c164e14000938aa477145491d534ba69611da9a7c02f237e4e64114811f05364d3c02d5177854245da9d9c8f3220219a2823c5c5208d4ec61b0833107014ebe1f781e122b54eae23390dd044a3f249cc51838a2a043c8c153a9861221e29d2c05d273f4c641085227a44e03c29cec29304514e6e232814f006e3f3a9b2d0950ea53a8e01385c504061372605c25b04be06ba000c02f00020fbc7fc915b00920784070807f18163f3c9478f0d029e10fc203846700ba07cc9b18ea30d6a3d1c7538e211cde412c8b0916c9d47107c1c78ea32096009c2e288ef09ba241c32493431e8d3a8e7508ea71ca24d0c324936498170e6c37f870f221231b41fdc5f70b8a2a52000c07f07f6490c0008c0b27024e6c23391be98170394921841f07364e741c58ea318164e9448288ed20960e840128e0498170394070843b00b6017409281f327324e7c20884670f0a1b949d48c0aa73b0394921841f273a4e9448288ed1c3a3f2c79d539d883e4e729d4c4fd09ee154a9cfc41f0cd2254488088ef12160e849a180251c35490e22084431e4500060178047039e01fc1fd841f071e00049c08f4321ba0894768939f0c96015465881df11b6490c28b890126b2221c783916d2751000603f83fb083e) (ReplayFast.packedGroup 6 0x327e3d48c9e9ee3021c8bf4e419c7243fc34085588b670ea41d387390b6617c24a2c525072a4c3a47cc20f16f91bde32484290d6e39022cdc457250913462cd85191ee21f6426889450ded1da636984828b5f16bc32d876911f14ea609192b2a4ef0b6c96788d5062542f60e485b90c2540c60fa9030a04702fc46692768bd720149d4426f84d642f40ea40f985660264137406b8e8616b403540cf8bd64c02065c0c9019601c2055c0cf01f202ac811540f80e60dac03853718ede0b7a6dbc4311b6d124e231937081a3124c068809281ef221c45580f6a81b152466e5409881e01ca9e4d02727924b3a8a6c4632299097e12f825b041a06aaa02c21f18fd447e327843923c50f8e1f1911e991f323c10c821d186d50063f4883c808301040104c8f98a6085c64753ef84ba096c1288a5b05e629c29f5c6810bed4f760918edc8a9301fc2a45337912206528c6c4bb24d9442e0bd8fc380464f7276ec299053a097413080ff1dba4cda62bc25f04b646325bcc00f27d51526a008bed193a2de462b8549195a0a6414e802f27de500c64b90dd079246bc0aa91b119512fb612f8261072a3f0a5efc12517bd2de62a48299053a500401794032216437402d811f02a915262a4846b280200bc9f78c97228a00022a4cbed18ae464464e8549280a325a2a4c3c9281232a42108b790b02097482c8c61280214942a44bed96f2167c5f6540b805e4fba5f6d40919522de438586ff05320a3c1c48cc1232245e464e84ef0976325c1e4812719221eec1bc878d17d950262cb8b78a80f1e345ec517981ca45e25f0c03521b12f3639192f896f31c2c37f8299051e0974a03838119222de482b8ca90b1e108408d8bcd0f0a1efc21e914500ba047c0f98c6118fe145416d8be11fa205947794b79a80e324414c828f070211ac12d9401005e4fbc8848c97000241745bc8a5502ea2932a03c46b280a325c98d80012801501612f826107260084017940097bf147c99b4bcd84ba096ca028bcd17d20bcc5ef4bcd84ba096c17c83091799501612e825b17aa2f8417f8bf8a8070a6c14c825f04c200bc010840f045233faa00c07b187544962ed9124875710a44a6891f0cd614f42df849907554fd608d93f48c230b6c76f45b7813e00348db44d38b6e1842048c4d3012114762ed851ca3bf10dc8ef533983f6400a91bc2db2153145c85493389fcb108491b89051fc9496e92d916ca67f1264936486f89660f8c9364497893a0e7e437839e8123024424b507b8826165c268907aa02f16943d48439267e405c34153d1826e45b428b93d091bf045c13382070f16237a9fec1fb27f94aa6133808705b6453c45288a710da1e9c89a92a927bd473609791cca7ff480c66a53fd85b6453a9c5c94d0cd54d3e214934e8ccf1e2433348dfa716237c33453fba152404273bc42900aa39da9fcc2bf03a14fde08e93f58f1e15129f9c45b206d4fc61f283a89213242423b53ef872644229f6c411020d4fae28a842926b14fa62de8049015e49b29f3c3e521b126164c2891ea7c70f949f153e587c24bfa9f1d18100914f8650f818f144d4f7e011811704ce02728a7c17b229d4a8628b811105b605ec32681fb2542260a9eec26703314f6e1c8935aa7b307f466453d7878e43629eac1ff273100de2328036a6e7009c0fe9372a7a719349ad53d190fe24b42b453cf9f7e400a9e6d2af009d4c9e1f5922aa15f1bf48575171a64e45c23d9c00d03311e863d087b2a79703c407a800d080607c29e4c0671de54f1e76e8104a78b0cdc05c44978956125a889c51924750f5624c9112877f00d41ea83bea56f04cc95b53c38e561eea07bc0f7001a07c29e0c3e908ae16748f253bf8f1a45229dec78d0a894eee0999290a7730d8c35652a787de4a9a8bcc26122f12dd61f58480961f2dd40338b0ea45f0fbc91753b784b6097c0d553b587d64a9a9d9c3eb23e10b8e1718104a4070fa490153af885a21ea9d6c3e92757167424253a5885a4e8e1f4903e88c3096c230539d8b3e3dc29cdc98d0f994e6616d9217001a03c29c7c7ed10f14e2e3c58379062d4dce2e2938326cf4c2c66453618a56106a0a4c78b029149ce15f9272874317141d04ec38b8a3b0a9a8c451118d4d3e3c48148a68f09941fc5345a10206ba437c8f110de02929a1d04f0a850f0e01a83c28ccf19243598666a683171463c533d8822102c24053358b8a4ecc82553078d7e11da0a4c6b302914aee3a3874910894ade16d8ef2a557192435a866ca537192435a866a908723a48b18842a4bb0f6c955523b89aa11742bd46438c861ccc322522f8ebe1912321c6450c8616c42fb5213881e102424150b5896a42d27ddc7891f75480e3709280a3c30dfc3ee8844a38f161c98351c385b64b3a8d9c0e52079460e224933ca2f3096c05c450b8b3e135c28550d189b2140a4bfc0e5096e1432263c6d50ebe131a230c2c3055509ce3af925c807700ec23083c121a2072c4bf40bd84e602f28bbc1f300b145be16d9202a2c300bc037514b8226486c8085137a21a19a282ccfcb124a044e28a849d022614f27dbcfb708ed3196029851518c9411e102878f0cd140c610c864d02f63e02465c8cb12b5406602a91c69fcb110c8f04fc98822101c05891e90aa53f1e0e081e49f630d7c1c14f7786be08a27b5c64b1d950e8621383a120b2))))) (q (q (q (ReplayFast.packedGroup 6 0x66c7a480f31c46415c8e085bd20aa4c647a08e71021207cc66a85150b1e10cc7a9878f0a82249c48f9101204e489403d8f551b4a118c209443387a63c7421b80f31c46415c7a0858f263233548e08e71074a066c7a48cc1198641747548ed702f60b6c7df851520aa07cc2de810908ca3c0448f853d093238e48e9867722450f4e235819b1e9203cc711807b1b4a3ee40008e71097a3d041e98f2b1de63082209c9071dad0f4e03d93851b490e9620e80f31c46330466183a48337066c6d283d320b1066e0cd93851e550f4e0cd8f2b07a603cc5f08e22833710cc0798e23033610c42098f5508920e4402d91c1263204247388cd500a63b5c326923692cf1444a12936a886703cc7118967033703cc7118cc119863cdc0cd841d0749066e0cd8f1d086e10cc2098f5508920e440798e231b5641542de93191ce207cc0848cd500a63b5c32682db01ee24020cdcf37097a3d047df8f3701e6388c0cd8001023e41747388ef31d5112f607990571c4510ce07984331c45104e0798e23082610ce28890571e81104e0798e231982330c209841d1e9e3cdc1d2c41f0846108478e8f531e82319c25e84330252390420883a49e9f104c0798e2312cf415c7a0842507623c722eac3e12055104e0798e23082610c422483912282470498c81091ce2335476b929324463d4a209c0f31c4633046618f3700f6369423390dd242200bc8df82250336415c9169171023e3d040228e71219a3bcc78e8ea91e6e3c147df419ba28a00042de8f1c83330f748f840f381e63c7404a84370b7a3d3c1f883dd23e23d049368f4909320664738812d010e4c6c8bf84291ea506667a780f31e3a0fc47a0843707ba47c47a485110b0e24bc2df926d095a12e424c85bd0212415496381f3012a3304661812319aa259c75482810046099c0cc80d727ca332c0278da51e56073c226813f0336223c44988fb209e15a40f6853f02de1f0c7a98785163a175484180fb0825259e82e8f531dae10a49fa878f0c963fc20ccc1f30046099c0528871112a259c0cc4f4fa2563d3a9c0d0dd242200bc112836b27c544ae79b80f31e3a3304661912b00f636941f391cb88ce4a3a6d7cdaf086e118c8e5512b9e6e3d540798f1d0b7a042482a81f3086e01ec6d283e71eb20f8c944802f22b649b47a98ea90b7e01240e7849900461b0c06b8e8192a221b44488e81013d3f2e0fe8f6892cf05ec76b4113810e044404f40f382263d046608cc301e610ec4b38e7102163f2c0958cd5225636947828ea900ba07cc76b8f4f07de4a3c23392a91ea944ae079905980f63cda7e5c1131f9a3d02079c0f31e92044c9be8f4092cf044c8d88f4081e744ac0898f4101e646c473840f3810e145c7e5896701e53f2e3d3886102263d042168ccb026e3cac1f593270b46369423f924d08b23d5410f8ed698434174754496792ce04bc6108da48227044c7a493811f963cdc2188511084a330466192ff19964a142c38da51e56247c028813f08a23dfc42e88fb0ad249347a78695207e3d527e5c1131e9210941c79285235e247c1e48f2b1e9e480476b81df1ea9044e82c8fcb11e2413ca148f3700f6163c6d28113233e39c2a14c3eb256141661e3905925623cda9c0c3c71f9623ac24e8425004a0e3c9c08511078e109490c858307d63cda9c0c5110212016c8a0843d1e6e3d4c22190191dad1da62178768a0b30f2482c537d87d6149a9b8c4b5231139de0158e76a6ab013c02580332301472e1c991cb0ba136be2068daea0b346447954ef39de63efe03d8da49de71454029842108820e442c7802f20b23c7482a81f31de63d4c9f38e230046021c76b864b02f624047c08887025e4042779c58f20b23c742de802f01d214b498d93e7025907ae7798fbf03d541661e490591c464c5c7a7496189622582924d2490d954cb60db823903ad3ea616292de9d873ffc7618fa8a5db070499652e785924bb2955c1a32461207e40f941497970c3c1808bca882710442098782a18b1c74862924a979f0bd41858305179d0f0e01a83d1203a012c2708c8507854a6e1e880350099452e212914a90f710c443d523d8ff24d525e6c2ff17991da622c87688ccf10a433351838722460a089c42502251b0e211929a85cf1b0c173522588464aaa82cc42520b104ee3619380810b04ec0424977a6fa25da4acc1f512b1174e04585d281f31ca407c459b86aa4dc2293c42d0b3502462938090a34b502c9f24fd1a81648927c1c2bf25cd3ba62128ee89a2315246884f8180aa3e0a6d9c11b1fa10e961c983a499a701547c048d7822e235a668c419234925b66688cd312da050c9198db28ef31de420d4f098b5248f26d9cdb300f23c22806c21f0c9a05ec09f900ca5fb087c97e496d80fe3c223efc96d0fbe509e273857ea84b0e4475d542383c24972914c0352059473e1f792289e0b41740004ccd9e0a333403f814295f304cc57c51258b9e44926d7c6570ba1333e32491cf206533366678ccd284648cc6d7542380f23c1287cc45921f15086242867b125d507e1bd8cd4a83b104c34145d98bb241faa0dc3dd24d90fc61ee83f0a833136c1de54179f4a3c5c3608fa89e1b3c340d64497804a125aa0ac6a306da1f8aa09c015009550461b5822ea65b0dac99653558fda1fdc5fc530f85963ec21d8c3dd09760ec2942c42526a9) (ReplayFast.packedGroup 6 0x840d0805c960f0afc0db81d4846708cc8254043806a010c86846e59f9a11861c380e508c115860008b0a88c3015c23080a920e64abc02d84090ac2010c01081a100b1158695782c722823e1413e873b0e621bec02c81a3009600d4585827320191186056812c80af420c1b0834720e6118472f8057081a10640818107015a0e1c9578b07282613f42b04057a1060d848398e5f0dca102c081810721f602b439d92af080e005403b843100ae44640f08b0b96162c3603c807f1bb12c260a1807f00611b968418361068e41cc2308e5f0dca016a583c1a300b91b9605692af030e43ec39d80b11c721cc437d83870ac2139c41d84fd0b5201740d186452826012c8ad8107006a104430986ad16161b945838239049e2f1c5d78bb71ea62f22583cb0716b22d7c5ad8b5516ae2d7406182e7076a404a583c24100ce2dc45b48b6d073a3702372c6e5161209045834b0b9b3e01ec79846e58472093c58c4561815a4abc0c387eb21f61cec39886fb0e2a1bf48f480b1107a417402e81a321aa0fac1ec83ef09d61b94309868b0ac22c2c0b38b3d169e2c3459d8b4d16922c9424482570ed601aa585cc31177e30cc5b78c27037a08e474b45618ac2264448c897509622fac3a88b0b02ce30747ad8c1696172c2c4b28b4a8ac347d43e587cf0ede2c8c5f4856117cd2fae60c899123ea1f2c3b78bea983325d448c8751183e306461191751689435628194130096041c01a852512dd425621e8682a1070b1c1c05073858e0d7c1c05063844e45941144f0386c20552054c2c701523c0a82cc4b10bfd06060c081ac8aab102420a85548b7316e430a504b836e49ca815c1b727f20afc80fc71b24e1403630a86409eb7159493d4f558e8e1d2441e4f53857e030c86a4f0b9e163d6c4b64f0b8f1a1e2c7d04f07872619e42f744618e920d8c23040ff81fe0542781c27d0dfa024a07fd3c701fd3bfe29c853715453b1608d82070f1e0e8274bd3f90e2e42543a84e5f858e38461ae83809b2700e403741c389d60f0426c41bf838606fa649c3c7267d3246211934a980b065c4a686c28d1b0b4c90444c387de4032018c4c302861a3474b8efd180a3bfc26180311e0646c472f90571c22050c20f84411e0e0e446498c91251e472c2328f0b1d8a4f4c66644c39e0e00c4781842d0b4611fc22c8f0b180a3bfc9158d93098625b43248e971dfa109c2938ccd08920e4482b91b11c224d6c72f4f0787de3c1a74bc031116a3c0a602c3d900623c0c90f814312ee1a3603d8d9280631a340a183eb00611a5621491aa806300c4666868d028647c43468431028500c63468143086230146c9868d0286332c77f84c312da10a401844c39ea63d52018c68d0286450429680311dfa0ec4096926d09320e4c0848c051b26332c77f813f0b0e144422880510a7a247c42e88fb260a49342b486470d2a3c2c22c8f09205611fc20d8cd5070e25b43de84f301fa1e2457540318d1a050c6028ccb1dfe0e446c9813f0b0e14442288051084a130c4308405249a00c47089285123e3c1c47d903f0ad21a5478540318d1a050c6028ccb1dfe364c09f84c310c249341c8845100a2144421284052282042481085870aba47049da90d901ca397c00a80311d2e126429e891f204e407c0f48ec49d2f02e416281a3246241cc28486fd09b1130e212868d028645040849021180a364c09f858708a2413c441928520be159c708849909864ed486c80e50a12005495580b8980b1a340a18c93192248ca548c6a30451242632b841a8b431684371468d9d2e3bf41f2852d00f6364c74b8efd20963f4477f84410b7a0424017858f0842324c648915b239649b449793e900923c2c24c8c85025a467c66684f320be2a44602891f209e4c143468908a09741541e3915b1e0e0784824cf5904213a5e03d8d931d2e0f1c1e489771dfd3a5e03d8d931e0e3a5c24e93171c213a5e03d8d9308d6000421e805b02123c1474b8027005e163c21091ad2432333428a93331cbd40367e793549f7f3f3c9204fb98f1245227aad02b1e153d4e226802b1e0e0fb494a8457199a41748108e9703e640347624f4fa15a479a7a4c1a31f5106fe0df80209e831c643a948d982f60b6c93b831304724cdc46c4f3783c24a9a795c6db245d077e1c7842503bd3c7678e91911b2e112c6d18d9f0dae4eb278ecd9d089e11246d18d972402367a3d9c7b301453c068d8935b1aa13bce23390489daf0f7c215903e807b165c28c84d512ba48ec93a803d02ad3aa63ee836b0af91e4638e924b0f2225ca747c5c51f3d39c643f88a32731394e1f592809c8319348cd4e238b3a120a6d5ceab1ca60b6c7494da58df2418a386ce7d05b63b822dac51519a506162da81848e0f1c34383852a9987192c0bd866f228e07c2478d34312a50e86213904b074223c420191288743009c1d04cc182f6334a579c6f90e0e17da575caeb15e516ee00f81850e1a1c1c2dd936098cf04fc09b8d4e95d705940b78aea98bb03242b8815498432e8c0338b2c92cf10a44b34b17843e2c5a58dc13f02663a3a58bcb1b162e1a3c58c4be1a4921d4a4c9c6251c6d12f625e88978d1633e233bc693097b1f2c3658963132510ce0c78c78882716846db43d3824e498a1d2d3d9112e31720cdc0f7125103ce0798f370862066c9d98f4881e70f4c78e8437074a)) (q (ReplayFast.packedGroup 6 0x30cc4028bfa979b0a5414881588cff200c29a8bcc8ceb19d433f841a983f4f1405b4c1d8a3610448924c17882e1024107879f0d0d302e3cf820f0df92fce00c804a84171e7c10586fc8f471e5c3d1913c8f6313ec53c448b841a48c48b1848b150d1e7e3cf87b1227914ee28887890a752f1e39b827c978b10ec0304bc3837a1a5c86d4bc18e32425a5ddc0ad255d070e06681c2976b06dc11b81d0807b165c01e87c123452e3e2888b8e9767109c9ad4bb188521e2489b8fb8975f080c0184bad81ca078413a460da81e08a22d7c71f0b5d176649785d924d90f06a078154807f00fc30683c0975311949474ba587de4dba5ccc3ef23952e561f68431207d2e4e32581ff17e5135e26b8150971f01449a844a58a6e0c4404d84a497171c6c7ad88c10ea52dd63b590e720224be2352c71b09121a925b1c36b270d2d6e0d6923096a7122404c84a696a3148c2bc49958aca0d6c7ad92d5131324744ca49818e624a7a4adc0fb21e123f639882c904fd21de0c8872501f2172c3c9c93b1179037606080dc8de303042448099099a21dc06e432986523832252c72104da22fc42c89111312129437887928ec30154326844b12011c46324845312011c3e02f870587d64eaa34cc4f509de211a2f8c7c727a116664478194853b2ebc02f870f0e160a6c14c829d17da098422b845b08b232b40ac8c3b19761fa41178615027e2c5c63f42618862017c5ba425f88622dd202fc05f04c232d4658825f03e616646368c7f03fe00c45c5862d276d166602f8261196a097c0fe8c7e84c3166402fc25f00be152413081f5191a1b74644426180be15241308c790dba31d202fc26104be017c10181f918d5017e130825f03e61c2c37f8299051e097412d8d111a5231f43708431040225b402f812b0f6e0e241a0426184be07cc9db81e104be07cc2a490211a19097e3828bc70532097c14d82608acf161c2b3448b8fda2a2a130c2290801097e3828b950e0a097c65d85f1196a192461d845309160a645e386b10e1632c437087e304c2327495185fb0c2e1a64605895b0e2231b2130c0f3196a19243b08c97084e09844a6866b0b7e17146058c6c84c30e44324805104ba098442e88fd1d764934462850f025e32b408392bd18c21454654476181e632d4324842b18ae31b4388895b118a4ecc65647119146459c63f45f184be16665e386dd1961097e12f870505361c3c5f6861484bf2d4c5b1825f0e0a1c443828b95178e1b7437092a305360a6411786b100f2314462a8c35188630dc324844b26a62564620905111464c044a6895b0b7e18a49a78761118a19a46248c4d0b32260212fc48b05360a64382822f178e1c2c12d8d2b189e31e410e85f10dbe1f8c6978c8d16a2092c12f8ba3031e2e222f8c21d18f21c3c37f85f11a524c0467285c516b6092c5d14b63978e0a641478c1d0dc20e225a9cbc709161c1460593b70cf62e645c782990e161bfc14786e10c521f8c1c187b916a52d8644f897d25e12d4e0c3829b053208bc647825d04b62d8c5a98ba917122e4c5d282ff271d2d4e1258b530bd62d825b1cb6304962e9a5ccc48b04124eda5cacc8f1976501461d448b89162e3e60e8cb089171c145e386b10c5a18dc37086dd03c2122a5c5c20923ad26063f687f11775122e245895799761c4603c8c528917122c63680791869122e980848b1876325c65a84270b8a1924335894d20a23da463f448b85364c0414c870b0fc6073c1178711191e2e2c60b825d04b6109c32489810b8a255c5e28b9917822e3c24582b504a60bcc3fc90c48e2340848a093910e212e2e03c8c508e234c0414c870b0fc60a6c11786ff0f6e1c446938d2319c631242e2821d178a2f043f68bc28e231bfc98080950e22130438587b705321f8c14d822f051e097412d8c17071212745c58267191e2eb45ca8bb317622ed42e2876b0fda1e425c5cb8b047a2f4a5e3c54919462f1c5f5c07918892f1e3829402977f19f43f68a8896cb061c1084b518e0a1ac414d8299043225641148b5116ca414433e88b116c61fcc1294705977e1c1436985491a191c165df8d29178e2efc5f58705183b01e46274c1987d6485260bc07918811c1636c90dd264e1bfc8a09021051e4ec4382829d053209840178401240e1c2c3db8d2f1a3e1e241bd8a8897d7343403e8c4f0002502c6724be98002502c66e4be787ca24ba5e4c391089a39da5e3cbbf1961097e38786ff04be19ec82a85f4977f1b5c3678bbf0002502ca064bbf975e01e45dbc54918892ebe2a48ca296e315dc1b780d5063e1c2426c4b6f86ae02fc83c4b6d9f0e1d525b4cb5721d61b8c37584590d5d2d7e3c1913c96bb1ba42ef86e696b30e4c20486870bed2d5e1af838896ab0afc3aa4b4f92e21d4216fc1e706a20b7a5a6c71b0ea12d2e2fa92fb074d2d261b1882307112be60878af8967b0d841af9160967725cc3aa46f392f225cc49d90a10b961bcc250404380860cac1968058964b000478c4b23882a008258cc4251efd123e03c8e6a81a30344049848f0a0527560398b0a8dfb102420b8688807300e403846e590760e22021c2c700860a7c1c0435381d247ea170c35305c111862b1835b25a902c64ea80208153103c95a40578d264812021c057015202c4230843b0dca47a487d80ad070e1bf439892af0b4a46248b484150086) (ReplayFast.packedGroup 6 0x37dc1f58bb8996332c407984090032103c03c83eb090240b402f8d31251e37da65aca4d05fe298a658d14120424b1c0798ca9081200642078375195a0fb443d8049009611fc53c862d15020e742798a7a995b0e4c1c58ec3150132a60798393195201e46e34ca999460e4c7ce8cf319e248ca651c07f01e50bd665182f505f228ba651ca2306022a2264ec40900ba0cc402d4c9187de29e2635c00d0329236616d817b11b2092c11e8195259e223a629ca8914be0bcc53a4303939a298c1818a88921311942918908989308140ff8eca983f030416090990ea5305614a90de8b6710342d94c13803a040419281069823087c9264817884a205a607cc351aae1aa2606cf1b181330dc6e24c03853e184c8564bef8172307c9184bab867a2eaa5f2c42924da24bc24c85bf226e150a5eec38f083e24025dac67d10561ef25b1c2d116c50a1614290da8cef1dc439588190f710a262af898d20ca4b54144924e86b30d641208676975715448204b75856a3d025b5c09918a52ce616590ea960f1fb43b391f8960b0aec7a0909b18d92bd65238805148924369b281d88f271c6c3aa44a78912037448684a68b9319942e447918cbe25b20d0c83721d905ae135879320110586404824d06f9031e6048c1317de0aec063816102d62f743c88c15067a153c17581a11822492c4be88e704a224dc6368c6a8f2305ac5ee8161018e304c5f7879117ca0c944ad8b388f232014925897d11ce25cc4988971119e17ac15d90c50e3a07cc1a4876b20da24dc3c8864b02ca08f49e78b7485d7153c583416b82c20cdc0638bef02d62dac63f80ad02de2bd20b5c337049600c20b0cb0502da2fba063cc0917de304c17880c7182a058458282f7060e2f945ee87770e6e0bac2a58c030e3605ac608882f212105ae1838bdd06722dac407816b25e10bae0638c1505ee2f941838bdd0eee0bc415d81a1111630347a0816b92f205ac44d8bb515e905866098bef018e3054178816123d22f741798be505d62ce60b28b38960f20bc84e488b8d02222a0b0cc1317de031c60a8af502c22f941798bdd0672013a0d0c7eb101e1ef433e8c10818f0bc415d8805061a0c2417c8b0517ba2f940638af502c30bc40b0895b1671031e12d8a9f058e02b45dd8f7918fe061c0d08c0d16d6031c97989791136483c5838c0f17560d946244bb5858e0bc415d91e906724b7c5828b6b030e0bdc5da4c0997de05d46044c8f8aa217ca646c44519210ca607d836706510ce619c8f4899130c944ad4c7f83464a7263ec2cb070131b61a5837c976b2ed4635cbe521fa2eaa4b0c69125ea25843654c6185e20e021e2d1590789315e3a2828d123a133a629c2b325c909be393818f04dd2dbe3a181bd16dd01b603685fe98a302fc4664c498e96072c1554c3ba1ca4d3261ac6a903961ab2619d0bd0c260e640104c21869606dc15b915e8eff193c36786a88a0b1434282875d0efd2d1e2c893bc95d3032478146d9886e4c62311cfa11d1e3ac22dac6b10b6a0e2c3118b0f0db23fd40e783eb204210c48a0942904224c640918bb918f201e45bf8d8b168a30d44478ded1ac24ddc6a346d98db211645748f4b18f2109c7fa81cf0d62009c619840104264dcc7684ae995d23d2a5a2c02719912ba69a080f300c6434c1f5902108624504a14821108fe4b1c19e8c49184205bc0b28ae9168e13fc4028b44961f188c22c8479161e01e48108ccb086245041088c190246049c61d4c319e2e085c7704b0f8b6a0fac5878bb916fd2c3e23c86230db211642da8ff50d620fac5878bb9805e31ec2004b0f87d6371c6c08d9500aa192c5878bb90b4616746658dbd1b7e36e42149304977310c423f4b0f929a401c3358dbd083a3062311c5b507163fd40e786b10dc616a4621822b0c462c3c6b58d811b8a36545bf8959043241445dc817518612c3e3118479188608ac2da86e307163144a1485a907d63fd46248b0e98a3408466584312282084498c8123025631447478ee11f1a38cc5e48e7c98a301e474c4623988616d47fa81cf0c46313c5bf8d771b1a37e46d0802726ce2562627c0791e952cfe03c8ea48c4716d41c58623167e310c1f592b118932f340f29235053e056259fd341188608ac37185a91fea2c3e587821122820cc4610816502ea2cfa311c623188710040e09314986b109c01383a48c4731e46c58d9f26a637d22dacff5039e1ac41f581dd0c461b5c37092a3262a40842189141042247c40938123025630d462485b51886358c6a88d4f26a63532621c427071e014c62780f31e3a365c6cd93a71885313e6278de71b0e4d4c6b84c4f80a6109c1c78515189e35b46bc8d7b08961e248ce4c4f884e009c2e283a51b06363c22591da8b6b0e3c6bb8d8d1b9e37e46d08d611bca0864326817b247e10942da4c4980f203cc1c78c491da63cf47a88e6d1e8a387c3268425189d31261c78427274e31247948f231c2a398c627c45326b53126028844d18863ce4733935b1c31310e3c4866d129a4c1446385151cd130d623c8c3500f230ee7638e991e1e384c7308bc91e2530de10b821d1dc530d66dc8dc71b8a36fc69e8d551b7a112c2c385f0986736846be864b0b8a38a2618c8b104a530ae60e8ef296c707045b14c29985230ac4028bf4984f10b460c4c2387da1b7424243bd8e9a1d2c1de4bfb9862))) (q (q (ReplayFast.packedGroup 6 0xe4c00c840f072a0e0c12e916311d21ddc1518367227a01dc984872b1a3e2c241bc8a85146a2a2c3678e27181a1a5c5414383870602a4204805d1f5216d433e87e306f20e4c5428a4d146a298c17e82411d8e3a6416d82671cc2047c70947e387263bf44a08a85048228d23caca3504a2290a362cefd1db207d4755438383c2072a19ac37906f63bf2156c399081e0e5430a8627230a406c8f240a9870e072c05482ad041e0c3a197c4170812103c36786ab0c3a1a0a187c41708121a1c31686fc855b02a416582ad07060cd493142d5882e102431b86310d090ab614c82a305a102a60e583990726007c1ca82ad05aa0c3c02f86cf0cfa19e44ff8a11035a0cbc50181911d3231cc3cf8383053e1854054430f861e286c16a83930032103c50a838906be0d848c28a0100ee1a4c606430f85aa0ab41c9874906c60e0c3cf8333192e320c9db8c7103ea27fa16ac2ad052e0a3c168c79f070d0ab60e585b507320e5450c82d10d9e0b5450b87ed1006286c50783630fc62e1c3be89e1140a095c8758293055a0b3416186151342280c50991fd12e22dbc1148a0085ab072c2da82d10d9e286432c841708120e4c30f8629059e284c3448a110b5a1c7c2e3893b130e0b541c18fb1214e02a45008a1b0d2e3c6a16ac2f106620c6c4e18a050ed61e5429b8539141e13c450542d19432285440087ef142e286c1678b48839716d436282d503960b441b882cf05960c3c6188a1885a316d46958f7f142a281c4048a1883970b5436281cb07263c5c6728ce70b6a105c2048399081e00747b0879f1eba0ddc18786bb1f4e1aa43b8908d208228a45038a4d14f60b4450e89aa94530e4c00e82cb059a280c50589a1143b02e4864430f942a0b2c54242d587263c5c6728ce70b6a287416a879f0cfa3d7473e837714450b5650e82d50dfa0c3c6d48eba861f16d41c98f170d8a28a437e82ad07320e5c76182c505a239dc68e8a87149a288c38b87ed10060c3c5458a7f1eba0d043f290750ade1ce453e8f0314f534764028247145928a65448247145d0b5650e86c5039619642da867b05aa0b4c1628e4f14522b845678a5f0e3a16b468e4ee1900a202c5614e77937620144d54a298b6a28740e586c50cf60b541698e4f058a19645148a810b5a293454387231a3b171c495897323f928a61c98f1712830dec2da42d58d8a0ab40e583931e2e19642da8a131d86281c50c8a1121020b541bb880b0b5a1c7c50189a1141e171c27889411416216486b4a1d8d8a006487446c583960e4c78b8ce519ce16d473b879f1eba0ddc362867d1cfa27fc5118a291e3a4c3c68e8fa7143a1a5c5184e7d87263394673879f1eba3c5c386c1f71dc11b162da83931e2e3394673879f1eba0ddc85c870d150a2a1c36286bb1a3e20347cb8fa70ee229fc6018f5a8e1b0e4c7ae8f170b6a105c20a840f003a3ec41c186ab06c20d747d381070d761c345384e7783960e4c78b85b5082e102473e8e770d0e1a0c6958389053e3e140544ff78032502273ec3931cfa3fdc36990079f2e3ffe03f8f169fef1ba41c98fa71fee0e4c78b8ce519ce16d420b8415072e0dec7ff838707120a7c1ae81e50baf1e0c2eb820a9fff16d41c98a8b15121fc43e38a7f0b3a3e8a7fbc3931f4e3c5c2da8c0916720dec51a82191dc130261b691428153284c1c98019081e0d7c1b183611402286c05480770d2e302273ec1cb07263c5c2da8019081e0dec503838921d62d5c1b080a9140201dc73e4c319002285a0e5c399072a38dc30981cb14020e4c00c840f186201cc6e04ff58d3e183a7f1c399072a2b6471b8a1a9f730e641ca8a831c6e281a7d0c399072a2b2471b8a109f0f28643f98a1a9807105c1cc840f072a300a7c2c1a503c93dfe1698e769eb7167418f4f538e923d263b8913c9e3b4c3c68e80a88d5f105c2078b3905962d5c3574e078132381a781c099094d3bee54d8a9d0fda2a7a771caf514693b0e72f8a189d770e641c9801f241a3a5e39685f49d1f14040234e7d9f4e3b8410f8dc09cef105c20490b90ec61cb43414e75851e1bfc3b14e4f9c9e2b5a72fca07100a285a727cad5100a2a0a722c3b51f1938a653c8a9b100a2a7230dc61b009538362da908d24621dc468f4d7b8b22164c7c94d2f882a102427c8d2e9a6300648354d2f89fe154a695cd1b15ba2b6c4028a849a53347c56f87f915b5349e52a87ff14c1347e68f87fd101e2b8a691cd230ffa20245724d2395be1fcc56e4d1f95161fd45434d1b9a362a244008a869a37203c4048ae09a33203c5614cf390fe228c9ea4cf185962d5a671c0190091304e20a8c129993105420794270af932ee4eb83b513a132c600c90889953071430a4ca38e6e06ba2dac5b5194632c465480f3000201e46ef4cb1994616d468c8d1b1952102400c840f00ba016c98d8cad01e633541ba80791bbe01c4039928b19120f1c5318e75238246c49998e451fb646bc7f14cad88120174963805a97733ea41628f7921290bf653189cd06060bf47a48a4c90f71cf414045b5995210248a0902103e62ee466a931b0256082498c80f310f616d41c98efb1ffe3b0c7fb8e4f0c9609447b745b597723354810820926360e4c00c840f0b6921ee5dc8cd5193a4084104931b072600642078cad0b6b0fb443d85b500952ee6810840f01e632c4984820d00f2) (ReplayFast.packedGroup 6 0x73c65842e587263c5c2ef8e990bb6004c05485b507320e5c0e58345153a0b94314867b1df6289483a818b14ca293c18082c304fe0f4c77e42e58b6a004c1c98f170396105c20482e4868b0e4c78b8417081218ac172c687041e0e1a0e5ca79039618bc695423f839634ac3178a98839718ac3148e28818b0b6c7304013872608fc64d8c970b6a0de477e8c0b0b6a0e4c11f837306f23bf464c8c9b192a0e547878c971e2e072c05482b706e2073c1c683970032177c8598e990c7e18ac31486171c52393c0dc83b5076e075c1a2804d20de226417280d71c2641e47638e61010e008c098805502f60314009463f872608fc78b81cb06e202a40e785b5003234ac317804d0b6a072c1b88d2b072608fc78b840f09fe34bc8f28d7b1582202456243458bb6177c00c862b0cf601341a08345058e02b413f45c78b8e2b943ff8ac48b8f202c3f98ac685df0da417743779016204457043679dc22b844088ac4847f092c05441cb8b6a0e4c0e5823f0f3e0dec64b423f86f6326a0e5c0a90726072c1bc85b4845b46cc4c041cb84963bf2054c5b50726103c0e5822d047e24ac05487470e56171c1bb84f109be13d48f2940d0f3e44f41b387711a4e2d4443b863f141d21de1c9840f0c6e18943bf88771ebe3bf466686bb0f8e2b7a1bbc5c70e8e24e41bb8a0b0c6e18ec3128aa9151a2a9c40983b51546139455045c78e561d1c00f825b0f3e44f491887710bbe171c5ad8a1b0cfa1ff450a45c7a5560b521bbc74712721cac1c9840f0b8e18dc31d862512820ddc89e87710efe0de47af8efd0d762b7c54c8ad30ffe0ed456084e515690dde64b8377198925060e083930f3e0a64a069329044d24e61c9839519b21e7c4f0487785e20bcc4f08a6514de0ed453445c78e8e0e4c00e8a030c7e283c27f89a1017202642e383771c2518fe40987ff142a47bc50d45c78726389462d879e861f0bcc156c0991c4902a6495823f045a072c32c85b5082e10241cc8395061e02a48f786a706da1a1431f863d23ce0ce42ae82ad057620444078ac1203615bc4fb8ab5018624542778aa8855b15745668adb15aa297440985ad0e4e2b0c2e3901b0ade24e44fc8ab720ca13bc93d8aaa81530c3c495823f045a02a40e586590b6a0e641ca8d1f055a017c367867d19f2250450b8acd145a2b5457186390b5a1ffc54d8ac314261e7c4f083b5156e139c26d89bb155621dc52e81e11f51284e1c983950e9a336c1da8ab692830aec3fc8ad115b21c642d692670b8d0ab620b84090d0a0ab456d430f925608fc05485b50cf234a411f81cb045a0e4c1cb874906da1dc48f3830f216524ae11f822d0152072c2da841708120e4c1cb8a0712820b54511892b0e9247bc3b886850bbe42cc6388c9703ea320a495ca870cb20e641ca8d1f15162a143fb86790c72389c53f8a8114f22a0c38c85ad0b8e24e4495894312e6284a518c2c12649284e38c875505060b0494b89ab076a139c53e49418152281c11f81cb0b6a0e4c20783950cfa2a144a08d1f151618ec31287fb14f21dfc5418a7f0d1e13947c883b514f92506054823f140e0ce4526868115021c9c11681cb0cb20e641c983950e921a9c1b687711506479c2d685c7125625cc8fe8a870e5644f4187d3c1281908fe11680a9039619642da8399072a08fc18789411a561b3c31686391c4e38a47278a13150e0cbc5408a89130e4b6438f85ad100627ac2ae85c714fe24e42b7906514fa0ed406184ce942716d405481cb047e250468d830f14260ab4514cae30fe62b82509c22d047e072c2da80a9128234ac3678c0893c30e4c1ca8f0f06ee3d5a11fc22d0152072c32c85b507320e545038a191d863e1c404880b0d4e28545078a130d9e18d43148b8725b2282450889e10aba15bc38f85ad141a171c1da80c312724194267422d8152072c2da83930032103c1168a07140208fc50c8f871012202c50a8a0f0d9e2e1c514423f8b6a072c054822d140e28c43a38a0107261cac5a48a150ffa08fc50d8c971e912d262da81cb015208b45038a310e8e0e4c00f805f0cfa19e4906879f13fe2d6c3628305140528c65008a07072600642078ec3142e20443fc880f141e286c50a901b0d9e28a603b87e286cf1d1c20b84090732103c3bb8f6127850cbe5438d1f15162efc54242ad900a1fe4572867d15bd08b605481cb0b6a0d9c1568a35045a2504771422d8b6a0cbc5248749082e103c3cf829900be08b452186ab101e1894522432f8ffa1fe4521863714890ab61b380a9039616d420b8393081e0cbc1568a290e8e18dc3cf86ad192e320c10c8cec855b0e4c00c840f0e920ab43cf8077192e320c10b8c4094530e641c983951a3e28a45428a8b00be1b3c713879f15061a5c67742ad882e0e4c2078749143a1e7c36786ab05360ab4a064a298726347c51887f915b6017c33e879f145228b2518c39315be017c33e879f146228a611a8c9a943b0dbc116432f8152072c2da83930032103c19789410fc601dc4c389c315c220443fc8ac5170e2b924e1c5b51dc220143f98b8715c5261e2da8a89150e1fb44018a8b170e29fa1b3c0a9039616d41c98367065e25047718ff70fc5250620b84090c6e18c434148e9872600642078a3500e61f8e60687e3186e087c76347e39b0208646ca4383882a0074092810086cf16d40e580a90732)) (q (ReplayFast.packedGroup 6 0x2a0c53181b9076a29f45b884e706ef27ac81189aa867f16d400983930f0a32b4695838308f1079e2da80130726079c23c87891e163e7c11ac01f0c5218dc78641e78b6a004c16f8785195a0064542880714fe139453e81e7046a42020f3ccad150a004c1c994170b6a007c0f381cb14f218ec0d741e7803e176c1da81af0c4a2a0a0e8c1e703a10bbe75987891d610b7e1c983951f1e1e247c5423589fe40f20f3c3930b6a004c1bd907083a30cfc25380770b6a1bf40e8839304120cd20e8c5b515c21fe45728013072632b46958479145e07441218af5046a3b1c0ff81e71dfa29d409182ee84870db4351914283a328bc0c385b515c21fe4572874905761cfc6568d2b00be0ddc562801307320e4c00f8397143206b40d582430e7617bc89e90750c2e1d9453a8e4f04ae0d2417a81b903a22264467907921ce0b7c77181310d4621de5c389fa90ab1cec2fb481f9d8e07f474c46fd8b6a2b843fc8ae506ee2b146568d2b0032103c37e881f06da1a8c0e08b8700e208ba40fc5b5195a34ac37e8ae10ff22b941bb8ac515ea004c1c98729047a365403d8b0f1e211bf62da8ae10ff22b941bb8ac5195a34ac37e89bd0e5205944fd836f0f3f03242b881588e530064207807100e61a8c5c346fd81ae1a8226fc16f1379129e03b833f109a129c26f862f866e48c226fc4a70b6a0e4c00e839514be137c31790e321da189431d8add15ae2a744098ac509fe13c427289bd17de2ab455c8099076a38b2317c393003a1cbc556862f137a2fbc04c875d1c6518be1cc8393072a1d7428084ed1c6e2a7455c8e4515ad137e52f80130b362b3c39383931432063c75884df0b6a13fc2c88ac489bf0e4c1cb89bd0c5e137c39784c11572025406088548c5f26f41c9801d155a2fbc703459b87320e4c2cd44a7802616d41cc83930032129c6d4872d0bde18a43178add1026419c56244a7830e007c56784a714be06bc39386fd158a13c455684ff137a03e445f891109ca2d4c55c46fd8b6a0e641c9839510261ffc56e8ae50c6e43b471386f90e5e2b5c40f8a470dfa14042768a9d1c8a2ae237ecaad14be0e4c00e89bd0172026411e8e12894f0cdc0d18981254a286404a80b3137a0adc5568725094e05cc56244a7937a13942538ab88b371cb42fb433f80ee0c3e00987bd067a213203bccad002616d44e68077061e276c19f880b0ffe27744ef872b0ee21eda19fc33f13920c3c4ed89d30a8313fc00e84f1016e260447e840925650cfe4e9830f13b601dc65689cd002616d420b840907260e5c207801d04c60abc37e899d016a1e7c4ee87bd0e560bc426087b723fe273c8a8877713be1ca404c90d7067e272c3fe8e351c62380445b81f30852145446785410b36249c32589548f3f098c18789db00ee32b44e680130b6a0e641c983970f0a20243f98f0b13b2277c1a1847920ea1e243978e310132273a37ec30f09fe276a187ccad139a16d440288110ff227744e989df203605944e04077995a27342da841507320e4c1cb8019081e00743cf830f13b620443fc880f13a6277c4ec874923de406c3b8805f00ee271c08089c10f4244f47f787371396272417986fc861f32b44e6879f002616d41cc83970e8e0c3c4e988130ffe27644ef805f0f4219da187ccad139a1e7c395874707320e4c1cb801d0a9613fc05b89cf133a168ca0687a1227a26043bb89c9061e272a3cfc5b5082a10242ab89dd0ab2201427889da8e1b2b6c56f87ed15b91bf60338da68d8b007c3998ca28d430064023463f86be4ee2308c65d144d122e204805a87071e247cf432f8ae21f9205dc01d016a13cc05d42e589fe13ec02442d187320e547fa4283a4d2011a13bcfa50d7e3e5a122ca19159e10cc52f422d9596199456e40c587320e4c00f838b0bde09dc0d54013995a004a054c0a9018a2b1c3f68ac4818b1fdc4018ae481532b8457187f1158500e639a84c0802700e410780c5002602a41228a228073031400980a9039e0e4c01c8a23045a0a0c362820103ee3a4a141c01f262108b600980c50072288c1c9870d1eb903ae1cc83950d4233e206fc62f009900e606280130152037c00980a9007203ac52641d98286184473c40398cf62a0433e8a89041a0e4c207818f18f23aac36788e905fe0c441158a63139a45ec4ad803881d7004c33e8a890cf62a0438f820d0152073c2da8393072a48c42458a87065e298c40182570ed629fc075836f0ae2261c5b891ed0d161b3c53e8a8300d63e342628fa281d7298c20a8393003a27ac08381d9060627340758e7283b300645dd8046818b004c05485b5082e10241c98f1705ca08b437e86830d9e07640c3828315122a040c78a4d05a23bf4918878d130e3c4c24583831d8e031453142d18726326c64b8c0a85070e4c1728c9b192e302c1c341d98726105c1728409045a47ac74c41d383b20a0c0e9422d85ca0e4c64d8c971e2e004c05481cf0b6a105c2048399003e00642078f610f3e0b44540863f0cfa2a1443b8e99035e42343b8822d065d21de0c3818f1c1a293231fca81039e0e4c00f81ad1446063474c4301a7c2062c0c68a5685a30e4c64b8c9b05a10b961c98c9b192e3c5c00985df1d320b943cf86811dfa3b1c0fd838714450b9618082e48bb72a242da83951a562a1430c880715060dce53f8345876a139453e43018152) (q (ReplayFast.packedGroup 6 0x2dc41a58ab10e8a128c6d490b10c6e438c7138abd14aa1cbc55f8255055e2a8c0de839d152614044d980c124fd128e2da81e7141e153c15b81b7046e187c3148635157e2af454983b520d24a5a05fc3450b6a202c25181e7147a27c42cd8a0f017e153e2e68abd01db03b42a740bf846e16d40f385c707320e5c30f8635157e2a4c3a1833509f21cbc4d99075017e29ac311c257184117362df8a0f003e42040d7843314a9166e1a585b51016004c1cc83951b5242c431b90e31c4e2af452a872f157e09541578aa30e8606f41ce8a930a0226cc8f980bf205d153e6d486291d75129e27d8a9889470d1427d84a281db19ec07644a380320edc02580131b5213c4250c16508f327cc1ce89ee876f05944f643b387320e5454b8e2714110e0e1929162868b0d142da880506ef05944fc43458b6a064c1b383711a5620141ca836f13860cbc2b88b7123da1a8c5398ab71c9e253c7718b9b04ae0be40de834513760ae4060887311a64b6c07483738e52054a1a2c5b506e234ac1b381930ae20dbc064872902b10cfe1b78c5c866f0dbc9814335802616d40f38aa30c520e7455e430f802636a431b82ef95960e7455442df8e7a1302156c5c715162a243f88a7e84ef01dc54587fb1509079e0f38add10262b120f3c80910162b020e8c7371ea506260c48e4c8363105400e8105065e04020c9ca29100a1fe457240ef8d820a72009c0130212122a076c39907261cb431485ee80ef03bc40987fd158d004e03b80ed0b6a004c0958393066906360c68d1915810636409881115b506260c48ac70ff22b0a0c4c8110ffe2b8a077cadf0ffe2b0206fc4ff19c5004e65680130b6a0e641c980df01de17dc579838b0b361ccc39d8a87151234ac52687ed0c5a0ad48fe8a8b140e25e4a0a889b265a28d2077c0df01da01dc65680130b6a0e641cb8395150203bc02f81891512153c53f8193140e389c5b38a83150e1fdc545874923de1e8451a818d037a29348fe89711286436c34590a328521b9a0c9ccad150206245448013072603bc23c805f01be03b403b8399072e064c19e81e70f420c046394193995a01dc07681891512154453d87250a9e29fc06f852d031a29340c7819303a22a1a0c9c0df195a0624544807701da153c53f818d149a063c009872b0f721ddc5318393236236aa0c6ccad002616d439b92310f722a1c3b887f715150626009839301de11e465685b50f16062454387ed10062a2c53f80ed00ee04ac1c98efd0e5201e46d34189995a004c1c980ef08f216d43c580df01da01dc204840f0312281c31b8c190dd5062609583931d5648c40c78a4c81df037c0768077195a004c2da8393072a2a140c48a891a5619747c78eb301de281c0c7818d149a18bc51140ef995a16d4542880714fe004c1c9840f01de13ec94382768313153c53f87fb101a2a2c543812b0ced037e03b801f01be0624156819306760cf40d842ad80ee007c06f81891e1a0bc46568a8101da004c20a8409072611e40f38a4d03621c9c19e82ad150e08d487686eb0e5e421a0f3c33b066e2a243328a22831332b406f8a81030e03b42968077002616d41c9818915121c7c0c984790f16199451181e7150e200c53f854d14f60ab40d18a070de62d52156ca81030e0e6400f8395149a06bc9718e27117a2a0c49d85ad0b95079e0c4819301be03b420a8409003e079c2a9872f25ce43b40d741e787260e542da8cad03122a24009819308f21e2c7ab80ed00ee00742a68a7b03ce420427f8a4d135602e415641e78c3e18d4541834514f1064e65680df15022a2438f818701da14b403b85b5150a34ac403865d14fe13942a68a7d14f612242e6893f122212820c4c0df01da14b403b8cad002616d42a7855114fe29ec0c48a850ff620345458677150d06266568a81030e007c0c48193150e41dc9a241938e4a32b400981930b69074637991fc831332b45408725030e004c2da8189150e064e3fb8a8b0de61dc48fe87b90e6e29320c4ca810e4a061c00f8b670c3e06bc54189810b5a02542e5890f0945037e0768077195a004c2da83990726062406f854f0e661ee453f85ef0ee22a2c3fd87f7150a18a454340df995a004c2da8399072600640c98d2b1b521cb469780df0bdd064e6568a89002616d41cc8393072e0e5423c878b0f0e3d5c66381930bc6072c31686290c2e281c5438a830fda200c15f81b9076a2a2c53f8a7d20ea2dc4273837714c5064e544839308f21e2c7ae418980ee04ac076c07703a232b4076830f151103b665680130b6a0e4c0f380ed07162a0431187891f4903b61c985b50026079c17782df1e1632b4076859b150203bc503818f031a0e0a077c6370c4a18ec5428a8314f2201c1b940ed872616d400981e705de0b7c7858785195a266c1cc838d072a2a1c69587ed08f22a2c3c4833f1c4e18e43168a8314f22a041da83b3076e199432d866314fa288c5b88337064a304c4f58a4d14c639ec0c9818901da03bc429433f995a16d4543880314fe1fb4545801307261e1469584791cbe129c54081cb0c2e0cfc54144a78cca063c1c1ca23066e293219fc3c7195a004c1c98397072a17ec1da864114fa2bcc86041e78b6a004c16f83931e161e146568399003e0e5c1ca81e7150e34ac39f87ed0e2e200c5458a7f067e07847868e5f0396178c30b82bf20ea) (ReplayFast.packedGroup 6 0x684386805f0152004c77d839d159e1cec12286e484871f0c2da80df048602a2122c417082a0a8c1ae8b5e8417037c2da87c30152082c556824389de08d600c84f30091082e52f824315ae082c1228235143109162da80df0f86068438680130c5a18e4567839d1df5082e121806b151216d406f87c303421c34054820b04da0a4a105ca5f01be2b842da87c303421c341c98a19048a082c0c3818b071619ec517420b94be0ad438e875512e641f463c9299041609c2149c06b151216d406f87c303421c3402f8417082a0e5c16581e516d20e241c382a306ba175a136c29f05261b92121c0df15c2297c38e85b50f8606843868399072a389c0758a19148e06dc11c9096846b037c570871d16aa25cc83e897911360ad40358a89241e062c517820b055a09b2105c06b1512026c96389dc83431fd43f78ae081bf1f0c2da824301be082c278823505de0b3c52f8013072a139427d84ff15722a744de839d05662b3c30c81a115ad0bbe278825b065d0b3e2da87ef01be082c278823500260e5452d84e509f613fc55a8a9913720bbc159861903422b4a11acaad0fde2aa2105c20b0fde1fc4560420b95ba1fec56240df8f8616d420a8409081e007406f820b0a0213ec31a84f5137a13a45629081155a154c55c857914be02e42af80990b22391a105c0ed01be2b3c0098019153a0e7411a8aad0c6e421206fc0ed00be090c3e185b50fe2037c55e84f1065e13fc0768a5709f6006410586370099082e2788aa5136a0acc54a84e515660c3c7d081a1876a1bc206fc5b50fe203b412182cf0f86105c20a84090726103c00e80df0a0213ec31a84f5136613a48408aa30aa62ac42bc8a55017202647258e490aca3bfc3c488a113e2274c9d8868881bf16d43f882430032082c06f8aa309f21cbc0d0804c861f00640e7804c84171d9c2da87f100be090c16787c30e82004c24c839d1526082c30f8637152e28241978a4f061e1394547430f831e0ac42da87f100260e74549871f0ece1224187885904d60bc466b432f8e8e105c20a801d09fe1cc489e878306ba0c648fb80b713010c3e2d6874112961bd45e1825504ae28dc5278a6506323ec2105c013073a126438f80ed00be1d1c2da8393003a13fc84084e5135a293c05c8a8f04aa0264244830f12261bd493785c30b821e344508c79041638aa187c85916d60ab6178838684871f0c03580130b6a2a2415687ef09e22a1453d819381da13ec5408173873a29e2035c0130b6a0dc403587c30fe60ab40c98d2309f613c40768a9d155a0e74567406b80d62b942da817306e22b8415d8243159e1c64187824d128625c43aa430f80d62b942da817306ce0dc457082bb04862b3c1878e2909c62ae4695847b0e321cfc5c391a113f629d41a682570186230c2da8d2b04fa3b0c31c86e8861f2b8400985b5073a2ab4992897112fa250c832824d170e27ec8d08a75061e136c55c430f8e7e030c46682f58b6a0e641ca81b50c2a393c0de83b51dc6133c2ae92d8849b34ac34586a30d3e3b8c72781bd21b5090e2da837102e601ac572836715c20aec126824317e50b2630b82d084fb34ac0dc81b71c9e03ac77142438b6a34ac1cc83951c4e393c13e81bd04863b8a13ecae10b6a38a46958399072a389c72782c905ea09f455642f58e361d544b8894320ca139c55c83b50c0625ac345887685932b842da8d2b0e7e26f413e8aad0f2625f428483950ade2dc43f289fb18a229d213ec62d07320e4c1cb873920c241d42fa867b14ea061c0d382f51172297a126c06b02e616d41b381e789fa137a0b9c06b15ca16d41cc8397072a05cc6d4872d0c3203b450c907515ae079c56e82b7049a06e453a874309ca13fc12b8349157226f4060915e82e701ac00985b5159e05cc13e81e682e701ac567801302e62b1413ec4fb153a0e742788aac82e701ac567801304fa18d454e839d155a13e40b9427d80d608d454e850102e705cc4de424594be2b3c00f8a19035e10ca11ad081159e004c00f839d155a1cbc87681af048902fe3978235210101ae2da8399072a202c0b6834500d602fc4e985c703ce1a9ca0a80ed157e1be43be8abd21da29ac507854f05f20adc0dc863515260cd41378a55046b0b24059827d046a09fa05fc06b068a004c27880bf061e13ec07584a309ca0db43519415170e1f9c37c87650efa157427f90ed065e11e41a684a714162a9c4d78aa10696299a253c39d14222b244da8ab314da0d2e15b81b901820ed412b8c56865f28245468a95135a2a3c5328a97056e06e439080c10e8a122412b834924d50c3e05f85b51012004c11fc2ef094d02fe2da880906e20e641cb83951b521cb430c84ff01da348c5548a1513722b4c27290750e420adc3a181b9156a29c424480c104ae0d2417c9079051a22dc48e90d7099a296c1da823f210101ae1a285b51012004c05f834b09e20c3c0358d2309f603b4251406b8b6a20240098417081e0e54272832f170e0cdc3b284ff09f601ac30c80ed0d5501ae345859b153228245468a95151e299434f87210912095c0358a968b370bbc34f85cd073a28fc5088ac9136a2acc2cd8a6c8b9b28e45058aa7135e2a84533859b846e1d0c0608622861f004c6d484fb09460cdc37c90ed21c60c3c54c44a3953e2b441ce8aae869716d4405801307320e542e381e7147a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x503c639902486cf0dcc0f0806b0daa1b6c37087eb0c6e18e41b38a9b070a08f41cfc22b14890e161c983951d3a3a6c1e48e9886cf18dc19a82bb0ea625e449d85eb0c5a18e41cc83951c4e00641b3822b1466290451f8a370b5a172c1ce8a390ce201221b9c1e100d61b5436d86e10fd618b431b8399072a389c56b8ae1159e16b415d87190ea625e449d85cb00020d9c1158a4686cf08f474e807b1acd0d5e306807286a32b3c5408acd0bd6295a035c06b009a2a221a5c04d01522b92181c41708120e641c983030e5a069434385ee868b25f417c88e706f90cfe2398be0845b08b45178611145508b611686610cbe2b3a19bc0191d1e012a19ac39907261c5438f87170bee2b32197c9e905fe279a196c04d0fd62ad456d8adf13ee1c5c978876706b615949cd897086330c2417c8a4a82c30adc1a482f902c10c3e32e8fe8861716a4909430387320e4c74b430182ea2a2217ac1b7178108ce28d823285df0db4548424586c6091213bc58104ed0a263f8828885d707dc8b742e18e3649ba16fc4290a750b3e2148b9285930b043aa42bd87221d82159c30b17950ab602f93ee85271fc4230428d867a0baa141c71b16a909f62cb9112833310ac0cc403f88be00fa026c785009909c608592a884db014c854424da04e241a121c055206108ce384907a841700941cf41d5884a48620e5c429221d06c62068cd08353508482a41a188524fd20c9c4291f7505761c88ea282b7013400c806b151202a45728363193a0a0a07fc399072a264a026ccad009903b627d84a2815b0c045088a03032227fa026c06b015a16d40268a7f100e2a1406f817113550136056806b009a29343d8806b017e139453e84f114f6004c1ce8a811b52176c50384ff05621bc44d540bf89e229ec0c98012815b01ac0268a4d0e4609540548a8b0b6a0e5c1ca8d2b150e200c15a8a7f015a1f9453182ff017e29f45b884d909ce27ac26d82a1135629ec3f391ed21ae1a8c72788b716de3b8a05fc5b500d602a4545804d149a1c8c6958a87056a200c53f80ad0fca298c17f876b01da02fc4c3833f0d4603a4771835116da439a05fc0ed00d62a1c2da80a91516013452687231a560ad44018a7f015a1f9453182ff017e38a400989eb09e629ec1ce8a810592393c1da896b11821d52076c5b500d602a4545804d149a1c8c6958a87056a200c53f80ad0fca298c17f8ce3017f11ec27185ab14fa14b427e84ef135629ec04c90d724de244445f40ad80d616d4543880314fe013452682b50e4609540548a8b0aba15bc2b88a7d13d6030c05f8a6305fe02b44d580ed1c52056c49e80fe82b701ac54382b5122e41f486b80ff89de29ea076c06b150e095415a80bf14c603b448e897b23f903b60358a8701861cfc2da8d2b01522a2c26783b51506408c34f82f4817f030c0358a870e7e16d469580a915160e641cb877d20ea4684a0a868b0d3e3b8c7278357037a21d41468949123a436c49e8a810e7229ea056c06b01522a2c2da8a87100629fc2b78a7d0ae227ac061855d009a293415a84f3122a29ea026c0a900d62a2c3a485b507320e5c12d804d150e1c5c4018a7f015a273405f913d20ea1d94531830301da29f407f855d0ae227ac17080c302b6234c4d5891909e624f453d40ff80d602a4545804d150e1c5c2da880314fe02b40d88d2b01fe0dcc4f540ff80d6013454387170b6a200c53f80ad02ba2732076c0a900d62a2c0268a870e2e16d44018a7f015a27341ca8b7109ce27ac0ad89aa817f01ac0268a870e2e16d44018a7f015a273469580a91516004c20a84090df21cf439d833714f6156454089eb0a720e74714847b09c616ac53e855d09fa030c2658097135502b60358a870b6a02a454580b314f602b471484e314fa02fc37c873b066e2a044f580c309fa26ac1608793122a25c42ae8943049a1f8205fca871c52138c53e873f1a56096c3a48399072e44f483a876514c6095c05f81cb0c7218845408ec31c9e16b415f86a5167502fe1cb839920ea298c12b874904b644f43b284e314fa34ac543873f05a2393c27e89ab058202fc54085ad0f261a944b940bf85820e4c9978187034e3b0c13e901f03a902b603580b314f62a1c2da8d2b01522a2c0098399078e0e740568a810e762d2c0c381a9034e288c7618233146a0db435187e70b3a2d72059c393072e02cc2a682de815b01ac54385b51a56096c0548a8b0e92004c1cc8397073a2a04164873b0c5a393c89e90751d86298c15f8b5512f2226c05f89ab015a0b1c13f8187241d02fe2da8d2b0c5a3b0c13e806b150e0afc39f8393204607544f58187130e1b3c579404d80d6004c2da8395009a02fc542880714fe13c427284ff09f629ec53e89ab14f20e7424480c1150236a430c85db140e2a0c26682bd0372246c4a4889b0c061aec0eb40bfa102004c0768635017e03fc5404173873a29ea026c06b210216d42a08a7f100e2a1431a8a79078e01ac00c80df2162013207fc17314f5037e0768a81002613e453d839d0a0229e2054c0df00d616d405487ed195a2a1a054c06b1512082c054832d070d02a613885b501be1f0c0d0870d00d62a2410582c316ae02a4136847b048610542048019081e00742ac85ab09c615fc1b08385063201cc07f427180d63054544426d84862ab40358a8904160b0c2da80df0f86) (ReplayFast.packedGroup 6 0x2ab44de87130abe03043b2893d13121f320f3ca8915ca02a43a781e710810d960668ae5015201f441d8ac502e20d6e02289bc866b01f406684eb09c626f40b4c171158901f60668a9d07320e547138ad700fa017c2048019081e05a423f8ac508e20d6c1da8ab90e9a0cd21adc3951f5d05a60668a9d07320e547138ad700fa017c00c840f02d201242738ab9076a2c2c67e928c82d30e641ca8e270b521674054806b0d5e318c57240cd809a03342d48168868b05944f842c18132307a06ac397072a035426c427985820ae4543422f8e461c5c52e4169819a102420790b6819b01f41a28045045e0334026835b106a138c277827902d229f213cc767009a1fac1cc83951c4e0d3c0b78165136e26ec4cf82bb0e2e1d4c4b8898d046247d44d2868b03824c4a0b4c767009a1fac0e78fb9150e26ac53d871724a2307c0b4897112f2025404c89cd131a24ec5268231058a09e49658a351f8e288c54081870b5a17221adc345008a08bc145434580fa0d14659807f1a1d0d1602f807d0032103c19ad28d16150a4e03c8dba845f08bc00c804905260cbe1af82868527006403e840f13a90a1e64e8ee6845f0b2c0268837107601f40228019081e08bca07805f00e601c49768fc7030e141c143832f0596013441b883b00fa011400c840f045e503c02f807300e24bb47e381870a0e0a1c06681c10fd61c5c0b889b10abe2d3c02687eb131a4b3493c89a90d1645ea143c04d0fd62b0c4d9871705821d4c4b9907d02d20e044e982f1212609ac52a422f872601f41ca8045009a20ec41b82cb019a1d9c3f583991c4e017c1498abf158626cc38b82c10ea625c44a1898d046228f40e0835f045e1a2c36891f5050e0d6c86d89f1157a4bb4830850685270e5402283991c4e0a4c0b889b685270114066805f052601140268837065f05c44dd4293859605c438b804d0fd64ba43b3804d0fd60a4c4cf8231134a0d9c976868b1362157c3e442318d2e4812066c0cd00fa2c2a066c04d00fa0334118840f003201cc02f81cf07260e541978fe3153e31ec945874d15763c14722432f881e0064038807300be1d2441282ef96c60a2a118c07d019a103c00c807303820bbc118428b851605bc0b88a7e851726ac0ba89b28463011454581b582de26fa066c40f003201cc038804d00be073c1ca82cb1076209c9768ac71fc62aec0668a9f008a05c44df40cd88e20ed47d7407d80fa0334165884d06363842066c84d00fa0b2c316863707320e54713805f019a1fac41d8827046206d456b8ae1159e29d4562920b12e2250c4c68bc3259a4b24523855f13f64bb455c41b5819a01f441d86db109a0b2c0da828b07020d84584821103460cbc19a82ff02ce295219ac16714d50a2e64e807c84631fac5728ae314ee2b445638717241625cc498823118fa0bc419892f90a6e277a118c36102ce27f2066c07d059603320dac6e1019b013405490eb15c901f6204807d00b9031e306822a80fb01ac36a8019081e01f4039940f228501f6063807d036a078403586d50fd618dc1cb8395047a033415782bb057229745708a45137619c40e08231045e0d9c6648aab15c60a844fc84d9132a2ada066c0c700fa06d411e806b0daa18dc1cf80c700fa06d411e806b0daa1fac316828b159e291c38c81c1046208bc1b283670ea62b941a38a7513f625c4066876f131a2ae42b287cc8517078403e81b5018e08f4145806b0daa1b6c3f5863707320e5471383350ea625e447b834503860d9c5208a3b076a01fc1e54367838250421a2c06b0fd6078431b86db066a1d4c4b8898d00fa06d4063823d0daa0d141b3823106d705944f24367845629221a2c0c700fa06d411e806b0daa4b5c11589e50aca033451d428b80d61b5431c822b146d031e03e81b503c201ac36d86e10fd618b431b8639039e0e4c14583b3153a2a6c54a8743066a0aec2d6875312e205d40b2816f152627b44d6882509e60c340e180c7151a01ec5478767091230e442d430d9e221714799428b80d61b841ca828b1b2e01ec78f428b80fa06d40f0806b0daa1b6c37087eb0c6e0e641ca8e270726086c1458ad715aa0cd415d875312fa239c186822b14810c3656a82bb15ae01ac3f5806718da27d4178830d061205bc0e18cbb14b22eec4db428b876a01ac316863705160d140e1817502ca05bc4f884e7133d0d163f58ab715722acc38b82bb0ea625c44a18bc3157605d44128ab0851701ac36a87eb0c6e033455b8ab914761c5c15d81c1045e0d943a98347068a29a20dac06b0db618b431c8399072a389c5408a8314f206d414583b5019a29f2145c393072a3c3c2e28f26843736541e48d98838701ac1cb8395043506d631c8a7907320e547138a8300d61b6c370863700be0e5c00c840f036a0004038940f03860ed453e821b81aa13642cf8e8883870e4c00c839519b640920dac62d15020e641ca8e27150616b431c8a790c6e2a1c03586d50fd6033453e83b5241625c44a190650bfa180410d81b5051628d42678231045e0dac545856513d503363a6806b0c6e0e641ca8e2700be0e5c00c840f257e077421981c280fb078403586db0dc218dc31c8399072a389c02f839700320dcc1b38a8314f20e1495f81dd00fa0ed453e874d019a1364219d18109ce1f74420407d9ada01f475a437387260064207800100e2)) (q (ReplayFast.packedGroup 6 0x5ac14a829105a60b1441f884720c615c402e834386324d241a1416b819a07040b581e5061634440548045009a1d7c19ac07d008a01341a880cd038220fc1b682271732450a18cc409064a016a187c16b04222132118c319196902a606682cb06be02a20b5c40902d6069402e416b80fa011419a8231082e10243418187061603340e0840f069621340d1816b01fe42b4187822682d701341cc8395107e1a9c0b543518e8e1d2441f434b861e08aa19ac41700fa1024341830b019a42fc187c39300024b02186c07f1f3108c6066832f046109160e084170032103c8319143248a2d8a118c045009a08c43af840f00320c2c20b807d08121a0c68880cd04621d1c5b180710382089c601822a84630c2c20b807d08121a0c6888045009a03340e08019107e1d241b68b6320c505ae1a8871f009a1fac0b58a83150e2934804926516e905ae38f8af104622b5452e830902d508c638f804d0fd61d4c2f5897914b224ec8044141830e08b40d181410cba0d420b4cadb156a26e452d82c1155105065428adb0bd6296a022c07d15ba03340a0823104a22a241868045137a09144148168861b033403e8add04620944544835f06190506066807d15ba08c41288a8906be103c20b814103821aa4187830d80320a1c0244231828201f456e80cd0382105c2048399072600642078395061608c43548613061e187454e8683159e11cc186902d1d3908c61858393053a01f42078417028249140668019072a0db41188a9d237a433a118c0cd06160e4c14e807d081e105c0a092450d162b7420483350c6618ec3418acf15c21c6412287eb06962a244148ac508ea3ccc1868be1045a3a7415a8230869705bc0b289bd16c627ea19ac0cd061601f420784170282491456e824507260a743458399072e1fac3e987130e2a1d6c57087511e2e25e44b186c90cb21582185c07d019a0c2c122430f87320e541b2424599e201aa0a0c0cd07320e5467c8ad700fa2b740a0868f18122b920a0c07d15ba10242078141048a3d343198481153a11cc79a4245828201f456e80cd038210542048019081e00741248251145e2a248bd81a505964c7c0f280710c664ec42408a9d009204142398ae91a2e34548b9414180fa2b7406681c1028209447bb8a888463068c52f414180fa2b3c20b84090d060e4c78d8f511e9a17140f08ea6819b01f420b840f02821ab41ad834b0fd60334181823115ba291c56b8acf15ca090434989611e9a11cc31d8a9c8463105c03e8409019a0c0c341840f02821ab41ad8245047a08c456f8ad914921184568423180fa050420784170d5a0d6c0668303048a08f4204868306961fac3b3830f066a2b4c56581bd0d2e08c42d6905913210cd603e840f082e0504356835b019a0c0c2048683048a08f4187834b0d263d4432e833506163cd219ac473027618ec54a430f9486290451f868f06e5091620b84090d060d2c20786ad003201cc41c9213048a0cd45218a3d148228fc3478475061d0cd6909840f003201cc1cf8ad30d2e0f2a122c40f082e1ab456f8ac706ce2922066c141069601f420784170d5a0d6c00c8073081220fc0668683048a0cd456f8ad914922b4412084618d220dca19ac7eb081e006403983351486290451f868f0cba10ce6fc80791ea10cd63b3833515a62b24120869306e719747a84335837a1a5c118899109620cd486d8aca866b1a5c1208da300f60d62122c34b0fd6103c20b86ad15ba291c56b8acf15ca0904347837312c1033603e840f082e0504356835b003201cc0668add148e0cd456b40cd828201f43f5840f082e1ab41ad801900e6033414c8347048a0d8439d843308c22b7c19a8ad888c30d6c2308ad313ea090434980671b4511863b38231132225d419a8adb2496296a219ca43149229145208a330d1e47d41b5c98b24950cd61208409081e1a447a68da30c66120403d8f34860718c41814141866a0d8c035843310421f743ed8369003a10541b78107081e0064039807d047a0504230836b1469118600e8415020e11840338d9d026e3542230c35b00d61fac4fd89eb13ee27a44fa89f908e60be434889ed160a3d3431989f2828308f4207801900e60c2c7328f351b323cbc0a0838513c910ce3a4833505320e641cb836300d61f5c389807d24ad0cd60668334870b0e146cc82191b090e1610e838487970f2c79a80791bb90f2e03d83b380fe368a1cfc40f003201cc1208367157e1a4479a837380f6368a1b3c24108ea3cd41c28d9886b70e641ca8ca8866b0cd4207801900e601f411e835b00fa01343a4830b06e629e41f78b0a86b70d6c03e823d066a01340b2830b0e92103c00c807306ce0dce1e3829d003201248dd8b0a86cf05bc14e8749081e0064039841706e636641b386ab1e6a0e1610f8eca86e70a74207801900e6105c03d83670d56368c1b9804515321a4454b437393721a444db4367873200641ca81c50c26189c81289ec86cb189c309435b946a0d6c0b2817513ca15c451e435b881e0064039816f02ca269499189e4847b1e5411e824115090cd6207801900e60334544816513f605bc0ba89bd0f3e2b12066c2cb015332741c0407d819a01f41ad80cd015205bc54441e7a57204b2054cb39019a0cd455c807d00be0e641cb8ae501521fac1b28a89069e079c570874709f613d4280875b158a) (ReplayFast.packedGroup 6 0x28b20ebc71b14a1074e1a7834914ed070e1cc83930cf217da0c6c18d14fe2a1c4068a8483730cf484e40df8032037c023407784ee01dc53f41a3848e0944515418b8d161a3c67c8a8281ab157406a816082d71d3c021801d0312062c7a9880d102205aa0c5c04314fe00740c48ac31ea6203c02f8ac082d7017c54241698e8e1d240c4416194fa157c545415b82ea274a0a0c2a7045103fe3958f5281d302bc39a8393072e154426040ad839e007c0d58399072602b439985f70cf2296c0c58a2a81cf03e445e889b03a502c61cc83950162183a066c399072a1d943bb835914e629141aa84bc8087010c3f58cac8087010c698801d0b6a0784426833318fa0a8c14c806b8f460842021c0430b69011609d8f4a80870074418883324260e4c00c840f1616503c80380010f560e0477382cb0d41007600c8045003a012c02380cd0fd601ac27e84f70a0203842758043141a283c50b8a0b02d205845074043808a34c400c804b008e140427b84fd00d603343f5801d0086210416880e7155629ec55387170281039e00e80451a620064023804b09fa1404066804310820b4427b8415081245a41f5806b0fd61c84073815b0a6a05d454180ff00fe3f52073c043008a0064023804b0a0213f45618175150d010e0228019008e012c27580e101ce140427e806b019a1fac00e8827008608bc0b580e9156e2b8c4ca8c9d269a27e2074c415081e15e415f875312e225cc467893101d2068c529828914c103a620a840f0af22ac4563899513e20d84574838101d20bc48fd8b0714d603ec4e941a3894a19fc0d18a6913a20d7418e8ee6834741948ba828913fa29dc4ef80fb15d105ae0228019008e012c27e84eb019a007441380e10086140427b806b0fd62a8c5508aab155e29442af924b12e2263496a8347050d05a641380431436280c1448971249505860ba8a0682b700740228d310032011c02584fd0a02033442082d10fd62afc53f8141849603fe15f81b916c2075a035c0450032011c02584fd158a0c045628045143203343f58019008e00744138837059a2b94570806b01fe0e0417881410192010c52f924b12e225cc4c6907d259a4b8c53a818b063628ba0a0cac502ce27ea07fcac5019a00744138ae500d6011450c84150032103c1af940f06c2291c2be89fb0472019c6ce40cd808a056a035c55d0ac6157c4fd80d51571007600e806b008a00640258047066e03fa062ca7b02da273a03ec9af02de29ea00ecc9d003a0b0c1c082a1008605aa00ec01d008a34c2026c0011b450076204805b003a01141c9807d018a3c5c00f81af18f2105c20486831e9617145088acd159e2b2c7c1897d11ce02b402680cd150200c40b0832514d90136022801d003e06bc63c841708121a0c02680ac818b011400e801f035e31e4056841708121a0c054848b009b0cc4108401d803a0504062804c8283011450c824f15b9031600e807d091601140548019008e0b340628381269a0d7c1b1883d09ce050450a832d15b9050612782411401031619880c4803b102402d8045003a031414e833100d60d4460b801d08120e4c95c838a818b105c2048687018903fe27e8846803b00c403e8417082a10241cc8019081e00741ca805b00ba03fc0a08169181e183c0b582cd050e0cbc9a6940f06ba33240838ed11b3e3d3458d8b1682d701143504169808a00641b18ee7008d050641f83830462314a07fc38700d503365678a5706122a02058c4170032103c00e8395186a30cc35440a9815228541258a848153093c1288a0680fb0cdc022c417081e01f406681c1008a0134054816902d6061c0a0835f0346069405881c301fe208c354822881630064058865d14b60c4417f89d9045a29c2058c01914ae0c4417f80b114da08b66449062838701343f581c30cba2b3443c8a56834703340a0835f059605ac0c381690152011402687eb00fa08b41818c61034619840e1ca5b10f22b6a0d1ca1f10f228b20a0c07d008a01341a8816b02d202a432c830b019a070420b840907320e4c1cb840f00ba4ae40d2814101fe031c85686a9044e458c3e980010462331488340c78032103c063416b88120174054865904223274022804d019a07040b582d30ebe07920b5c0a90cb2011402680cd038201f41cc8393072a20fc353816b051e1bfc0f285f7048905ae0b58295034605a41a080cd00fa0114026883f06da211c0e08019081e089c03885710685068e14a80cd00fa0114026883f06da0d44054865907260c641168fcf071505ae06681c1066a07920b4c0a9019a070403e8019058a05ac0d181e502d23fe413f416980fa0114054816b02d219640d181c3009a0cac06681c1058a07941cc83950eb220fc353824587de18f2058c01f00320074058865d13b1070e1cc839310a905ae20b8399045a069c39d8b5882d30b1406681c10032068c63f8ff903c902a603e8417081205ac3418687061e02a41628f788153102403e841702d6011402680a90d060c0c41f830f22c608c4185830f0062011403e8417081205ac3418303045e02a41a580cd009a20fc1b683510fd607041cc83970032418c8a1824503861f4c389873902d20944160434b84b609742a4823102850c3e03e8417081205ac1078686858326ac5268a8714fa0b0453d416b8152011402680cd038201f42048019061e))) (q (q (ReplayFast.packedGroup 6 0x1c4c3bb81d30eca0e540b6816f02ca03148f489bf00ae1f2c44b89a4818b1d944ef899d1382015c16380c92086271a059c0b309e6267203ec043003a03148f4807c810301b415d808080ef01b4016801d103a1fac03b40c780da00b400e881d105e1fac058807795b209441a7807714b205b40b789d723d226da040c7eb0ead01de15d91a9060e0bcc4eb8a6f065205944fa406d80861fac00e802d105e2a1440e8a8b00da20b4543808107320e5c06387130eee298c03b899112ea10249258a4d169a29ec059805a818f010c016801d103a2a2c4168a87105e2a143f587350e661cdc53d8a81149a2dd44b889791286263449d807714c6031c54192f5146a43f451181912029031e3f58043005a00744168a87105e2a1439b8a4d0e662a045ba897320fa1cd453d806d103a2a2c04087a3072602c406386c5140e190c0c780f909fa26aa063c01d005a20bc40e80430fd62a14545882d150e1cdc526873315022dd44b8898d00ee298c20b8409081e0d6c35690fd00b9020612d825d149a298c15a871d00ee4bac4c840778ede0d541cc839500ae1f2c0c58a3480db010c016801d103a2a2c4178a85082e103c1ca874d0e96491453e8a830d1e340c69683b5192100b6021801d018e01b42da802d105601dc543402d803a00b403685b50f321e940748043018e29fc1cc8393072e484c54292bb08ea1c4c66e829d00022faa03bc043018e01b42da8077149a1c7415a801d005a1e643d28a7f082a0e641cb840f072a017c40d871315161d343a5911514fa05845418cfb01021d4c1da897114f2263427b80d50aaa0ab4531406d81d2010c063802d003a0e641cb87eb02d2004c077805f0f42037c0c48a870ee23d4c8f7908f0e6a1cdc51a8a8114f629341ce8a7900da03fc503818f205503fe06380430fd60074077805f01be06247a98399005a05a41cb87a10ee2423c5408737149a2a1c8f78a3514fe0e547138a83037a47f44b8894321b61a2c50e82a080db2a045438399072a08e45038e270c722a0c37185ad037a1a2c03691fc81bf03bc3f580de81df03a4063804324262a1407f80ef1a21037e02180c7003a2d9c06f40e9818e00b4021801d082e10241cc840f0f6a1ea43d7879d0b6a004c0b58169150e3d8473a825d00be0a742a492130152050c6d4863b05aa2a0453c82fd175605ca063c0c706f2031c0218169005a00741cc839706f60a743d08030818f00b400e8399072e16d43d2879901d21c4c063855102da056a074c02d003a1eb402f8288818f00b42aa85b500ee007420a840f0e9a0aa415187470e9244540ba8a5515462b1c5588ac3055e492c5c5897113e2233c1948a6b02aa0bcc1a9408180860a2a03bc01d005a1e643d287ad07320e5c12d8713052e2f1c03b84b724a501de20a840923d24292016c01d005a102402d91e900ba0ce4350402d803a102402e805b067a010c13b807715161d240748247005a19f40c685b50f461f6414d829d018e08f2016c2470aba010c13b801d0812017402d833d00ee2a2c0748a870ee2222c3a48a4d14fe1ef464787bf0fd6206c3ec8a7b0dfe492c9098a8512e225e44bd8475128641944338963126a165414581670a6614bc4f5857714fa122449e84c9005a0b042818a8515021b344cd83c70496112c0ae885f11ea0ee497a924d01010b0602180a916c608f2125c3ef1fcd091e0218277003a102402e805b067a01dc54580e90ee20e5c1ca8247191e092c4b784eb0515092e02182770812017400e805b067a01dc5458771048e1ef440d8a8514fe11d43df86ff191e29ec3f58749149a29f4168897112f241944b1824b22ea1a2c4f586cb01520bbc11e4247808609dc526801d0812017402d833d00ee2a2c0748a87056a1dc44458a8114fe196433e8a8508ea06342da8f41048e25e414c89630fd21a2c36340e98ee21cac8554077808609dc1608a6314fe102402e801d082a103c3e182cd0cfa01dc2da80d5108a26444ba82ff0af2058407442cd8f86010c13b82c114c6293453f801d0812017402d833d082a103c3de87eb01aa26444ba82ff0af2058407482cc85ff1fac0218277149a00649258a8709d213b402440e9808629fc00e840900ba016c19e8bb524262a1423a8fd305fe03a414542ff87263e540218a7b093a38f4072828a85a300743de87eb00861efc39582cda4962a1a06ac76f06aa1f0c96487cd01aa27aa160c04314fe0074204805b055b0ca4150c16713d509de00e840900ba016c19e817514aa0abc16085b5054209dc5da8ac30e3a1d4c4b9907d04d629ac194834484d70abc1798b6504d509de16085b505420abc00e840900ba016c19e9213158209441568a6b06920bcc8d48ac30e5620643df8277158d0ab616085b505420074204805d00b60cf40218777055a3eca160c01d0812017402d87eb037203fc560825105390ab600e881b0812017402d833d00860da44214287850e296a153c1c1018d0a8600e840900ba016c19e867d048e0a26909829d0a920ab40a142778eca09da143ca6104ff0e641ca80570f9628cc345868f19f2296213bc2f3126e050c4b688e30d6a4b42125c397072a1fa48dc82a113d613648ba8a7c81ff010c00e807701fe0632123c043003a4aec3d142458086007411e825121fa29c2118ce6505b63b2a117ca210652278a116ca5d060a) (ReplayFast.packedGroup 6 0x15c01680bf150e00741c98397039e0afc32081c3030e483c44e889f10ae25f41418a7b0a96130426d84f3012a29f406e89aa80fb010c0358057005a02fc5438399072a03ac7138617146a281c540823905e901de021806b00be00747a98a8b00da2a0403b804300d6015c01680bf150e1c6439f85b5003213bc53d84e309fa29f44d580470912030413c82c9039e24544b88fb90f8e1f144a185ad050a216a03bc04300da2a0402b8013005a00741c98397003229e41ce8a7b0a964364260406d80d600741cc8f0680d7015c009802d008601f40408a8100d613c453d839d0f6101ae021806b0102293412a807d150201b402b80130b6a00b400e8417081e347c543877120361cfc15a807713d629ec1ce8a7909c629f406189150aba47f4851831f12e20d1c1b68c03215a41e451a8627036e281a040c07d00da015c2da802d003a203c128829d0102406c7a9872b06ed020602b85b50ffa004c01680431a3e13c4076407d80da015c2da802d0086007400c873300fa0a747a98d1f09fe36a4023407d803a1ccc0218399072602a41288249144606949f5406d80862a1400e802d00ae16d40368adb0ff22b7c80d816513ed01de02b802d003a105c2048393072e1cd42a584c11aea1eec86180ba80db015c009802d09e208fc00e802d09fe26e402b84f115521cac3a3806b14b6010c1cc8393072e36a40548a15053a039c3898187015a1a04579406b80ae16d40168043003a096c39b8f5300d62a1456f87f915b613fc0b789b880d7007439b825b1ea6015c2da802d008600641728d1e80af0074016882f00ae02c439b80c504b601b403582bb081e105c40e85fb0d521fac1cc838d072e031c1a7808106fa0bc40b6816f016601f438d875312e225e44c6896300ee1a3c3e587cf17c21b243b2876f0eda11b4237871304da19643df91b118d101de03b80d4810323944ba8080818b02c4036801d005a20bc02180c4818f02c4036802d003a20740b6816f13be47a44df4081810201aa058c06b00da00b400e881d105e1fac0588adf14c20944925897d11ce24dc53b80c7069a27f4194816d13bd031e925897d11ce24dc53b82bb23520c1c0b289df065227f2058c01d005a20bc05880430152103c20b881d00ae17ec35482a7047902c603587eb0162031c1b5806d005a007441780cd01ab29c40b6816513b20ca44fb40cd80d601b41a782bb00ae1fac204868f0f96492c8d486ef12e2250c2ff81bd02de059402d806d060a01ac3f5802d003a08bc06680df09fa26a2066c32921fa2792063c06d003a292c0b6816513920ca44f340b180da0d3c035802d003a20bc3f5876f018e296c058827e818f0aec17991a881630aec4c8899712ea239c49b816f134e1d4c27981d680d7015c036802d003a2074416882f0fd62b6c57182510d1e0d3c0358a5d016229cc3b792d3126d02c6036802d003a20b4035881d15c60d3c02b882f15b61a3c128840f082e17ec35487eb07320e5c12e8777018e0c9c87e8a45037a02c43898733159a258497a894b115e01ec11040c78eee097452e82af069e1fac1cc8397045a28b41be88e5117633d45668733197e1c4a035c02d003a20744168ae300ae20bc56d868f00da09443f58399072e096c39b806b14e61ddc191871301630a8c174406b869e1dbc3e5899711ce03a415c89bb23d205b44ed405780da00b400e881d105a20bc3f58399072a015c56d8ae315aa09441a780b101aa1d943bb80cd14e611cc0638a9b14ba189c50b82b700d603a61be82f702de276c8f489ba81ab00b400e882d00ae2b543a58399072e035452e825b0e6e1c4a06ac02d003a20b402b8ad50e9601b44178adb04a2207457187eb07320e5c13180c714e609743cd87a30e261ccc56680d521fa08b43c88a2c81ab015c016801d105a1ccc566806d105e2b6c1288ad5103a2b8c20b840f0d5a29141ad86930d8a285c0c78ea6818f0d3c1cc8395126e1dbc035c8e3131a4b743e588971489015e036802d003a207441787eb07320e5402b8ad315be0d3c0638a5b0e3a492c4b8897312fa263483e88e701aa01ac12e829b14e218543b792ee80d70074016882f14b620743a5806d082e0e641cb840f0f361e8c3898733159633d4515826b14e2091487e86ad06b601aa06ac06d005a007440e882f15be0d3c3f580430eca1ddc3e58a710d1624dc1ad80a8818f0074016882f103a01b456f834f0e960aec3f5804307320e5c1ca825b0e6e1c4c3b2877714e21d5c4b8897d131a239c3e580770d1633e411e407786fa0bdc0b789d923d226e202bc06d005a007440e882f0fd6031c03b805701d203545308a03069e03bc52b92f312e205b40b2898d1392279c14383290ede292a077c0190c3503563a580e901aa01b415d801d0fd60e641c983970e3a492c4be88e7126e03bc399829d0f461c4c2fb8777030e243450240ef81d2015c204805d01aa01ae00f81af0e9600741cc8397053a1e6c03540e980ae03543a5806d005a007440e882f0fd6105c1cc8397081e0d6c313861d0d161ab414e879b01de0aec074871d24962f844b9847320fa2a5467a8a2481df01b415d87eb003a43f401880df01d3295c5278719067d037e15d871d05e62f842398a6481ab094403640c581520ce40d14057805a007440e806d0fd602044b8898d0e961cdc1cc839704b6)) (q (ReplayFast.packedGroup 6 0x410437d85048547039c13c40b1836e249c4918785112a21b484a85bf01610a860738d3e84d714ac2dd826a853f1cd482083d309810a6e383816a852f465c0b5428f83ee080474a428d853e355c856428b87de1d7c2d2897e85133c5c0008d9e850f12b41d3422d8c9e1b4435441f1821e14540c94097812e30ca0ddc43527e1062e6ce818b1b45030e13391868033118c06186cf0c9e118c2cf914d1d52006209acbdb045a3672098d21121ba084c097922682170b6c0ff864b0216241448188a31ce24b3c0f88135026206ec00288ad04ca235a142cb251b410a0e095805a84ff0dd40fb81a684f74c6c0964279887a4c6c8da41118222021c029817b05b6212c440898284ef49540ca426b892a2c8a071c463022a038c3dd86051d590456231826a819b0454066405788ca015a137c3ef26a909ae291865702d509766a4811f1ac5096e15482a302a2445a117c6db04b5015e2cb8519222a10e40b58439046a015c11742558d9e1ea42d28f5504a9096e80b851d0951095680b915d0b9e14743e990b50951094636a84d0849707cc5be806c849304a47bd4247843249da0e1c1c301e60de4018424582a62caa11fcdc51eb237d211ec43b0a3211940b54239967a31f211ac7af26e108be119865080af165c3d486ed0db61d7c7aa883d0956015c80b422d8b3e03ca110c65520fd07ae32581ff0389075e21b85bd26c601720e9c64312d107467e79170839b046482f41c982460162058c023040202c20e2c78f086e49b41d484990b7e3fc40d041bd8f1e4482058c1170161038e2318175037902f608d8b468113022415580e30179070e1ba941e837f00bc63d9210837b118c922904502d506de08d8c5f238d069e0868eda83470f940d340198d9e0fbc3af9369230225a4061850b034600620d3c4bb01ca38e40279005034e02e20dac3e501ca40148884013802624220d1c0130ce90646009900e8083004c020418f802606fa0c6c0131de5062e009911e8313004c884417580261dca0b9c01323c505b60098ffc82d7004c20d40a78026029a010c013004105a6454908a82c307ec7b4415ba53a4f320acc78f040e0e8423a933481ef03dc5ee4101850248c45dd84b50a1903fe08f808b01ca441489340f9893a14f2077c0e526ad03b60bc819481d71454007800d19a503a616d817b03d5031e00991b108ce46fc01790dd044a417488f8155052a0aa406580c721e9039e00990dd087a3bcc07e805a81bf1e0417640dd878e0eaa06ac267092d034e4368002818f004c327843d1de61b3c233911f018e30743029095218e3d3c3bf40cd8c9a145416d80f7057903260fd910a818f004c3278467087230ac88140c58f1e108c336911b1f6d030e29087d9018618143bf40c392d21e5c86540c1838a18746ab40bf9ff60ea205dcb27165a0e7459440b38a5212fa056c3bf25464c04a0d8c8509c24a6a054c0b300621e3c08d8437195e0a748d2805d1fa23cbc0f980ad2486163c05d8f470152472a05dc4290d6a1b0c4a99101209e242c2a28c9308ed02ce21b8caf25724c6482a85bd26363a8470d81f30256048c7a280231d9e3ce4734842900aa05ec3258515010e46947e88f2f1e46490c1c88f81080a04bc3d392908163099c9bc8fc2815b16fc49780a987ce3d0a052c07b1b39028678a80011b39026e009808b028e04042e98159179a0324069913104f602d2001c0a50006028204cc2c5034e4cc204bc013039207340104081802634043bc831e80fb10ac1ee8f0880ef01b474c82051d5501b61038bae80d736c40938d4480af1f5485940438246498a016c28f05320e2200fc2b104dd0076288824280333f3c32240138086015c2da802d003a004c00c84fb09de01aa00cc02d0032427c009804300ae16d4016801d003e01ae55587f9155e406c0b289ee803f08d401640138932010c02b80130b6a00b400f807709fe01ac03684a30ff22a6c1ce8acc80db007c00e802d0086406c1db802d003a406c24c80570026007c03584a1008501ae035801d0e6601b400c902d038501de671801f808600b427d84fd003e0ae415d89ba803f010c00e801f00ee1ccc0b789b480ef010c03580570b6a00741cc839300ee1fe456686790c5617ba03bc06b00be00747a980770c562b4203bc06b00be00747a9806d15a1007e392804300d600b400e8077003e026c04c899d13760a343aa89a312e641f467a401f80ee02542df806b005a007400f807d14ba26ec39b809713b60a3419d8bc705020b140d6407d8086015c2da87f900fa05bc021407d80d6017c00e89a703a226fa03bc04300d6017c00e807700fa02047a9873702de269a040c0570b6a010c3fc81b480fb01f40214077808601dc03ec16f137501de392804300ae16d43aa897320fa0de497b404380d6015c009802d0086007405f8a8700ee1c5439a87330e6e29ec5408a4d073a0ad453c847b09c613f43aa8a7d135625cc060809921422454170855d0a5a16aa03bc04300d6015c01680bf150e01dc03e862b15021c6431c8a07057e1884541805f003a3d4c54585b509de138c27e875514f629f44d589710182250c48a87c712c901f603b804300d6015c01680bf150e004c00e8393072e29e403e8a070c5a2a041ce8a7b0a96130426d84f3012a29f44d580c104f24264518407d808601dc03e8a8300d6) (q (ReplayFast.packedGroup 6 0xe3c0f280791ade080c01385c51616480492e8ddd039e113c00541e5814a144400080791b9235bc6c2844903c909d60728274858f361402a864b163234fc5d68dd883cb17140138427071e0792160c84706c620f215fc1bd221a411a15dc64b1fc9073603f81cd1fd6344468982bb05620ae215dc18f057301e46ed42af9d6e099c71d41cd839a0abc1738d0f1a1a0f948e58b0c855f0abc00cc437231e4c7482a899900320f0a157c1cd055e029215bcb3d1dcd0abe1f288b5031e01e415d8dd4831f0f944978fbd20aa16f4017915b219a069481d8c7b031e02ac6c94019834a006211dc64b1981079602a864b04762322005d033199e002c4a841cd886e0abc05282b90d6e0f9c9368499125e16fc1f1918d056e079403c84291ade34fc0e68023124e08ec6c241e587c62fa401790cd01c20afc23381d703c90afe7f68d1705610ae605283e7056e144415c8079057710a4288892f0b7e37241c8844923a236120e6c1cd1a7d0ae61f3918d24da24bc1f18437005e16f402e915b219a04240f981dd0c6203842798be50f1e050c09180d181a2061402042b790de3f6c6828d0705620ad603c8dd4856310dc2e8875f07ce49b4017915b219a07748c084f3167a1f5c42240a5814a0ac47a142918b623fca054c1cf0095029614882b1014a01ec43780a0814b029479c8f4500c602a405042b387b625da158c07f05210abe94492010786463a148c2911fba21bc7ee8fdf1fa63cbc21b84291a1634241f183e725123ae493685bf0406126403c85bd1bae042401791cb22b601249f48fe1039e035c71e903300463a02065c46721ba01748df91b101960552155c43725710a467978f95000201e46eb42238fd630b463190a30522088a14fc219053d0a8e02a86bb089e193410c88cb11890a867b6831280770f1c1e4803b1e510a7e326895912be1a6a148c7e70fc20a4437c8762852b101ca0e419f8b3e067a07cc42501f106f621481bc807b0f5c01e427181c2142a135c439193d08d621c8234846f08dc610403da47200f212ac6b51919094e0fd8270849b07f4661419d80a21c420c8c4531c81032e0178071281e0a5415480cb032206747be40e98c7e03a2113c5892741004e82e8012844730a41118c2f101e2fe2111c809100e20045fb40e9986a089c35640e781ce2ddc1598bd905f62f8a073c371179e2dda063c119007d01ce03f811b006100de01882671a71001e00380688027004c0398037087a039c063805b00ba07cc107814301d24e1475a40e9a422084c86e812f02124e1473f8fab01d23b92071c07f1d3500de2a48073002600dc03f93851e4900de9088223018e0a8c23391bf01ce10f4017864f0d9e49148b880e3006e09aa116cf0f1eb23c920f2c3c100e106fe1338b1c8033480400c403f884a00fa039c073012f48045854073802601cc6e480791e3d01ce009807b00fe365a01fcee9124a03e200cc3d1203a266401f903a802741740098255044a119c00c83af0c9e00bc0398071281e084c21e80e7018e016c02e931b031a09e408481f3028603948ee81cf03ca0b4c14a81550ae615d42b68507093202ac010809702f208b435481c30d623cc412988b3116244bc451824d037e3bc2126ceed23863a0a0dfc24d20a63a341fa8b4680270ebc03f8255044a119c00c802f00e2503c21e80e7018e016c0df931b031a09e41f280e523ba079416982cb052a055400985210ae615d42b685070156025c11680f3053e070c2c98bfb247a2fda140c0791d95095600c8b0a83ab127401281d481eb10d4140873d0bce0eb2033c067279502c60c781e4803341747ac80f50d9e193c00c843d01ce46c48e0816d00ba010c0f98b09016201fc6ca821b1b3636748d78d388163193c21e816d01ce35bc6dd8d991bae0a846ea8375250a127413384250161062e1e491ae81c700bc0714111893a099c63580a280334c6c367864f087a006423380c7223a0a8c112802f237e49140c4917103c645cc1354019887a01740f9805b02121b3c7ac80f50c9e2c2400c854900fe36546a88d67043635f401382db022204b46cd858f0a2a075424c92a71ff203945dc91d482232c2407a868b20ae062c69c916d04ce221412a88dd03860c4a00ccb09087a01740f9805b02123d6407a8c451ade35646dd8d991b0a009c46c826304ce34fc82b8dd5084a0fbc07290050172126425780191bae417c90d860a81eb417403d931b055a3d6407a80791e2103d621e805d03e6016c08481430056113402886cf0722193c013811101ea047c0b682a704ce01e46508ca51d963cb4797817b027e14449428b190556249c491885f112a23740428069032a07a4610831281eb193c1c8802b028610f4088805d03e6016c08486cf025a01e47658f2d1cca1094099851505b603d49e48db3111e1e1484a85bf254e073c5a24111a0ae46c40b98111054d0ab603c8e9c8223009c03c8110854f01e470b41119e5e3b2c7328517022107469df921d07fd038e0c481d08033193c21e846302d61b3c922811507de006485982a7212a15ac07190410eba1422135c6cf0c9e05ac13587750ef61a0c30e86a8854f1b3c327811521660a9c34140c7805e062406341578a32165c8c480e109c215ec0ab857885571274212843d225e23b477485bf212a1a143c2820f0a8604740a142a78f76) (ReplayFast.packedGroup 6 0x2cc02282e105ca037403f8cab1e7a1ad40c7807f28160f9c0608ba9044d037602282e100fe3c82022c2e501660114172940b00fe3d4465f80e30276037414340e3808a0b9417080e300fe163c0608f4c81c70114170807f1e510116172804501673d640c7404585ca01fca0580b30d6a01141658cb701bb0f9c5d440b385ca02cc170858f031e030621b802f07ce4a240258049018249b2059c0b31eb2063c17240b387360b8417380dd0b1e108482a85bd03e6042403f80311e4e192405940dda6360372060c4f3018218b42708c1b180e0ed461240dd81c601fc1c8858f05de0aac7528e9120aa16f40eb805503e6042406e8e5085cf1af435a82e71e4d038e17082f5086e4ae407142f5a6360bbe172818f030e034601783e703ae456c36c892f24da012427c84f301c2077406842eda6160322172c2e500f601fc6cd42e585ca3d64174c46b16150b9e35e822c85cb0b84235807f00f636846d18d9707222c2c324846b20aa07cc21b85bd00f601fc2c7842107ce4a240e285bf161230140918d50859711ac16542e187a224bc1e1926c815f02bc1d3419f8a42067a158c6d500150a8e292816a81d707dc075421d8a220a8a10bc2b1043a085c77c42d58b264c1a136c2db04d90b4e1e391ae85a3077c48f9284854b047c8e080590816026a13ecda31aa2359c0078d7c846b11ac2238443014108ce28c823d08ca165c11a8233222a19420cdc64b033506c602a8fe482a307cc0a440919e9a087c768403d812200f2062c05102f607f47b48023109d01d621d8173022a165c32a90b5170901be21b845f079e01bc49783bd00e90246092851f012210ec22e84d50b2e25143e09115234e06c201ec43b08ba135428c825b04fa031401e816b21ca0dbc1e28151054a134a166c5a5108d03162cb92ac816702cc06242cb8d621ae400542c99cd20334767419b821e14540ff819a858f10dc9cf9054850f11ac35886bf0015065e358800a81bb192435a8515032e037412a40b3878e071203aceeb0bda02ca037c3cf050d00563269003229e084c16b806f00ea00549f640d381a622920cdc19b0379003e28a864d00aa4ff40fd8851001e23220cdc2db03350ade0ff8b78845300bc11c82b7008d071e3c784250b8a47240a788f308064d72039c7eb0daa01ca0a7c42524424722053c465005e10f48cf814f19fe016c13c8229228644e40e380a68583110492342b98f161e3479e42b19b1608646fa429f928e36b2149c7c7053d0a261e4858c850b1e243c58dac8477108c22083c921e64c320edc42725063ba20eac85f2499073601381da82b310640cf915481d7193410c80eb19d1050e2c1851107920752052c4250199006616094008017006400580f3014a22d4039c00b003201ca052c0731e660a7403d81431b4101ce799807b0509006603988b502b20294039800b01e6006414e81cd028741542de802f02863ef486687010e8e1d24279883d067a17ca0e6c07b0846110c2de81091b36365c28883911f7a126482f891f203235f20acc073116a002c03980f3014a0564653829d028505667968d9900323c7c1c88451085214442de81091f7a12640e6905e82870ac40c74073814a002c079807302b2050c9c2807b0b12366c1ec91b10b4a054c6a88137168211cc59b40ffa36603fa0a1cf111e5a0e3c00084271b3211440a1415982b2110c211823b00023c3c789839120ae384c8d88e6126b6192c763423b82b2162403d8d9b1b2e086c8d885a502a6354409b8b3707de0a220accf111e3e3cb41c784270892050e8d890571cca385c7b5935a80e701cc9c280a5001601cc0a185830a2201ec6ca8035238a34e408c803f161617149c48d66828714447888587238a0f6470b8119007e171479892291d3901ce21480a50a22002c14e81430886160c03980011e1e0e440ac823b1e3619241498e6100a64d6c12a8e13262e433a149cf0f0722326c14e812300b63b1c2038055272a433c12a423b9936119c0aed3951e2d05667878391088610a4288803103da247c80c8ec680e7050c052844308521444005807b1b2a365c10d838f235e34e4039938d1ace4c3411d8d7c80e701ec6ca91af1a7200c403981591ace3cdc1444143801602947888f1f0002366409f80510892161c214851105723cd4324896702ba2c640a1885f125a385c163924d0ad2049c73281530d260a4a15ccd99027e161c07982b902860b1c7328153021e452c70b80e5024e016c5738af9080e10340b78af7105203a2163cd9900a2048c02c805b1d96102c325809b1632385a15cc05108523dac9b642b59b3e3d347688f6918f107360e6891e8477406447541cda0323b2a005c07f0476002c0e680a519ba01e46dd82b508764b148d880cb028639e47cd935f1dbd0ad69c9800a847701fc00082b9001602942138001071e01e421d91b100b635640958517028636149ac935f0892377458592011b91076e2e281db2391002e0e6800b061a01fc11d4293821e2bea11dc0010572002e03f81cd014a002c11d80791b7600bc9c48f9684773abc7cb823b1f120acc149423b9f2610a42888391089201e46dd8cdd19c20fbc8e58f9b04863b7a0f2c2130475002e00082b50002002c0f294231619079600584270002029403c8dc903ca0b1c0a141e59b0a0154325936c8017029428884270002))))) (q (q (q (ReplayFast.packedGroup 6 0x547764227802a3b92111c0151dbd086e00a8eee8417005477841e5802a3bda0f1c0151b09075e00a8ef48363005475a41ab802a3eaa0c5c0151e3d05ce00a8eae828b005475c4143802a3a7209dc0151d8104d600a8e948263005475b410b802a382207fc0151d7d03de00a8c7481c7005463b40d5802a34fa065c0151bb9030600a8dd6812f00546ec407f802a35ba03dc0151ba9011600a8dc8807700546ed4037802a377a01ac0151b31005e3e38222802b01fc0228037002a025c235801700263cfc01a9317014e00ec71091af1e8d011600a80e2806f01fc04b83ef006a005c21c80150a9211ac009803700ae3d1c47c905723623c148ad805d006238847378ed51d4e073c0f9860b004a099c0bd8276806f005403d846b002e004c6d14035802a11ac00b8013008a3c6a00ac07f006e00548c88097056600d400b83ef088a01ec23580131b3604c46ce84211afa077c48f92851a720f4c8d980ff04fa00c201bc015012e0acc060401580fe032c2358017087a025c1f785490026011402e905d00b64c6c0f98109006200dc017931722b6029c024827903c6077406b80d501ee384c70c8e151c0a382c62c841f0a22236c15e88ab002903de00b80cb20ba10f402d8109263600c404b8037262e11ac00980a707de00bc02480d701aa456c0ee81e3039e056c13c805d045207cc07b864d021604d41688f20826b15241e4814319563a7c46d8267163e05945e8410b80aa005c0228f13045a3a64210930504ce008c0bd859881ef01147638ec903163b3206ac0451e2a3ce47918e1b1d42107c1e480d4806f005c03d931b006210f402d810920ba032c235809707de11140098d9b0262365c6b384210b1e0f2413e91c11a72056c01b8289028604d2065c07f002e030404b83ef22b623e411c80cb0d621ae4079875f0f520b32065c0170182042c04b9317236211ac009854900ae23e401880f70276107c1c783ef22b6073c21e805b021201740f98445028a1934065817304da37fa0b9c02702f6162420f84452542099c73181950792225499541458b12107c7648e591c160f2492d40f79c363b3c75082531cd1025e23580170026025c03f8f4c81c701ec235801700260eca04bc07f01c6025c20f844508d6005c009843d01ee3c14053805b270a4c6c08480311e763b4463c8f431e4a003c0a18e6b2382387207bc07b1b3d038e03f846b0182025c00b8f0511f2415c8d880311da2387463c82531cd5032e02a846b002e10e402d810911f2017411481f3006246c482b8f05083e0e3c2a4801318de381472882db26b603dc750850f046608f45d487a90ce6038a060c07f002e10e4065801711f200c482b80c08277005c02288f90216415c8d880311d323b1c70982531cc104c603d80451b29042e82e80168197083402e40a18386091200bc07f002d01360938fad011614942e9814521ee3efa00bc46b009a000400b807b1b4101de1e3815a809b01fc0228f19002f01fc03b8131284601ec2358017008a0284065813100ee0784143810b0002456c787804d1d8e0f1c1c880550575042e6be864b008a36546cb8d9b1afa0e3c1e481b0819701fc09d813100f611ac00b8045014208d403b85490846032c325810a819710ec76a80cb1af904ee098807b08d6005c02280a1046a108c324810b83560e3c0008f010215031e21d813a80ef01fc9c9807b002e0a1c2358131008a08d411380a102e601dc000823b0b8a366c6cb8511006a031c7fc8d3880ef108c0228d951e260acc2888f0f072201dc78d9211103e07947634077808a0acc78783910a22108c324807703ae095402a8ec683af01141598f0f0722326c2a483c7251e4c5c2038e1300b64d6c0918e6080ef00c403b81ca835701146ca82b320ae46c47878e1327b639820b9c04508d63a640008d6682bb10ec141415780620ae4079413b8a3e04ea085c07f20ae34e206ec207093a04740e34017802e04c40ab807f08d6000408591910b1e0fbc211807b187e365c1e480dd1ace078479b91cf206a34e406b849d0232205c105878f04c600c410481aa81bb0f242c7854904763b1435886bf006203cc3af82710b3e03720abc07f0a92011464d807b272e3652026c045009904c6235809700020ba2085c07b1b35025e0228ffe809b01fc7894017802e10ec23591b120ae016c095813100022c2404b851908c6096c3458549008a11ac03f807b1a720b046a88d97187230f46be810b04360134585825101e504c621d805b0256042402e81f320ae46c40b98647008a01fc03d8e13006239847638d9505b6021c098404d88460b5200bc01702ae01fc235807b0099055e022807f1e35005e235939302ba0004962843b2362415c02e805b03e601fc8c886b50c920114235807b1b2e34e410d8025161613740f09389239e16fc2cb80171f9247a40ab415d8a92011403f807b19363654232815c827704942ab40e38d3245a2068cd6b24b2369a022c0d100f611ac2a48045002601fc65b93811b41034603f80e3031e011482a846b00260f8c068821081c716f4084905503e601ec2358549008a004c61f83e5116a24bc6cd85bf1b3e36bc6ce828717620ac407940dda3c2130a033d02720a2019c9674045916a0112060c07f00f6359c69c91b11afa094c6a840b385da0582022c045016601fc79f40b385ca) (ReplayFast.packedGroup 6 0x13445a815882db0f940b683a7022a0882087c5bd009902fe9bd869481030204026810f07620f741f8842b08b245040c68b95025a4ae42d9829b017d0206026810f00fa4c04040941b00c60fc41ee842b08b201e476b848108fe13cc802804f228240840a792c7037206940ab8aeb179a02c2040c08117da0a5a0a7c1232281043e02691d906ee043c009804d086e053c153805b025a4ae4156828104a301e40ac831906ce062a0a7c04d086e004c02d812300f20c64186818b057a10a41c883790469043e45a804c80cf004c960404d851a043ca14810f009a09441b4806700f23c54228833704dd043e026833c816f0aac584878f0446076444482b6809b096c231804d00260d342178e22809b096ca14804c80cf0e14033404d86e60dbc033804d1e6e0fbc0728427200221f41c7806300f20ab4802824503160c3428a810f089a02dc5849359050102de0938333016e03cc24c814e80db2c24036820502850cce4b484c706660dfc030840b07110136033838b0116047c0318edd01ca0fbc89880b5009a194c953404d809a01e4185438b9e6e019a1c4d39d09ae124a1c2c43126310e0e3c58b32870324b489793be86fb0e3c2128f6684b70a3419b825b0862019c22c806307d603948a09021206e3c24152931903724b1c0a98aeb00f2055a1bcc51108a201e480c936b0061096e19b836f04b601e415e425b86d2114412d8b0902b201e41acc245056e08d212dc42706d2096c03380e5071e049c0ac82810a22161c22880510c9601e44808245110e043c1ac83d522d50da6033806305490cde82b806780ce0a36911801284df3b1c7308031056e3c4a0a7c789029d092e2d490f880cf019c125825180f23c62125c37900ce0cf403a83eb086250a4784824b00f23c3a125d1410212092c03c8ec684970e44125825100f23c52128c4290c9601e42888b8f01e6247c0c9424b80f23c4a0e6c3870f7a2c0a073c25100e5019e03380e7172a01e470e41bf80f23862073c06701ce2e5462741ab80f23cf2073c06700ea039c24e902103e645040848b9508620fac78490290d6201e421380f30f121a5449391010cda192c76840e7972a01e479d407588b2309a033c06706de0a9c1bc80e7084e01d40c581ab036212740e6822680eb039c03a8b0902b20374156415980f20c3203ac07500f200ac012838f00a2050c11a830d0b8a2f240fe817b1dd2091447988eb0a4a048c42888492326485a073c0e7037e0cda074c4c70bc6056407441bf80f211342318427071e0a741858235061a192c0d382450a4a08ec0f0826f239e052c3ef41a780a2145409993fa81cf0cdc03ac05100f20af411a830d0c962c62033c36f054e0dcc033815d1612092c58483ef0876018c0d384630a32165c08a9115042201d45e2836901be040426380e703860fdc2a88b831701069e15883870386069c10892c2834f2c24031825b02a6056c0df82ac80cf46c421d805d03e64b145848117084e14b41c78063051a0da426381c300f20a0411880f3048a1e2c03388d5034d0a36146864b0501092e102824b02850de66658377a4020dce03c823a86df01e418c428d80f20c3415e91b108a24d6c122408180261164217834d0c9e1774607828d0101037e38180df02d50db635886c100150ac63f582b083f70f7c22c842b0dae11f430381fa869f193c009842f08b205ac2a3834e86d701e418742978c9e004c22c834d248a0a5c9804369870e30ec4704367979209121b2d10d0d290d8e24382a284f709ec8a04361a39223cc428835f9f9608d212dc13304b50a8e22b82a286bb10a4819434388ae0d0c240435b82462c221acc10f026626148c542c985923c8a1aac95904450d4e0a2895904350d468bb81ee866310a437b878f11e108a6198822882230474088409b823e026a103c42927ed071e10381c680e7004c039407597be01d20fdc3cd03f506362ea8012821b04340c6434f8ed2004a1a6c6d3002504460128110869710a46404297886a0a5a0bac1750f6d0d2685187e10ef6154a1a3c42903390d16167811d03fe25344a8905110da16da1a1c5a108fd0d068868666852310ac22a83cd24fa11fc1d4829128310cfe2a283f30a7d04362178012800f09141188133021a001a19ec0790621096e09f825a867307cc5bd806c866f01e40c541fb88aa506493e419183f60642069c11704ce034c0b04007800e03c20c8c17b03210abe0a18f690469005600a82ae84630054118428f802a0a3a156c01505590cd600a933a8503005414042a7802a0a9a197c01507090cb600a8f648657005462441d9802a0762194c0151fcd0c9e00a8d06864b005467b4323802a38fa18fc015188d0c7600a8ebc863300547994311802a3c42187c0151e690c3600a8f2c861700546534309802a3f5a183c0151a090c1600a8fd4860700547e94301802a337a17fc0151f110bf600a8f9285f700547ca42f7802a3e7217ac0151b750bbe00a8e2e85db005467042e9802a383a173c0151c790b9600a8e4285c3005471d42d5802a385a166c0151f350b2e00a8fe0858300547ec42bd802a3cba15dc0151d0d0ae600a8c8a8557005473c4289802a380a143c0151cb509f600a8d5884ef0054745426d802a395212dc0151d09095600a8e82848b0054732423b802a3cc211cc0151fb908d600a8eca845b)) (q (ReplayFast.packedGroup 6 0x4084880815080874504002403f8012007c78a8425071e006c079801108a6001402880630b7e00fc7a286490d661e24006866703b639a44a68e1b118e047c287809b25c100fe00d80f300120044026800500c640848a0931b0d024b1c01881c304563b3c3c6821f174d00ce0048f42803f002400d80f3002200141d883dd125e49b470d85bf0932046400f8f4522663d0a00fc3410d29006e004801b000a480c7a1401ba8520012004c079027e0044229804d000a10c48a081090012007c0198e0b07624c647638031084a006c0464033800a002401980f324063b42019c0052282042481081f3027e14440088453009a018c14d892d225e228c0c992851da63b1c06791330569007e0028ccb00123b24031804d045604fc2c3855d0022114c00f924d0b522184079888305350026002902103e6018c026822b027e161c2ae801108a6193410f801f0b5203cc14d892d1266228c4328008803f45048108b1502a62f3407d93b1029e2e5c5d0803102de0be41798aed177a47a45c6401ba40603cc1c0829a8023013403c8ed5009a01e40028431003638848e08e6f263200c402894291e8e004478d84252282042481081f30a224adc16d8db30f1a03cc9018f4c803701e40268051000a006ca148f4700223c6c8a0810919963ca481081f30b0e14442288091197a32e48a59285007e2c647378927123e248c0a7889511ba217447d886d1e9a00c492685672406044426281c30b5e0c540f48ed4802345040848ccb1e5240841d88fbd2602388424c801f1ea24c6c067801101ea1a040188ea70b520e1c13380f30386501a00fc42920be247c9d3930480370014a14801b039e01e4026800508623c6c7a383dd1f7a0ea40569021009e114428884f30b7e3ca400881f3090a0e447a886b1085205b476a401b839e01e40268cb9000a32f4665942907d6450402793b51e5202447a3810901ae38842c39285123e248c494885d010a2234926823702ed00461ee81a8801b10a428a919503e1001e36f8e52800b01e4002801108a6018c11a832f0c9a001c1e99319271a0c64163841d028607f4188817b003e0e3c81c853119a5001e008823508a62c2400682bd000e0adc0198244801b15745848063009a08ac008832f046a0014229813f054a09141188153238a0adc5888469063210f406f40058022114c028800d1612001432c807905aa001c15e801b028608d43268161016622ac2df837d03760c4200dd05d000b0034584801108a601e418c8359000a00345848079063210a4008823506560b3c0198149032d0016006807906320b545848953209e07b415e80110c9210a4229919103160e440d382450036001411a400d80f2004416a800d028608240218123048a145404393bb110e4c6c18c8347071e41541884043a6ea050a019c011000a006e1f7823a801b0b540088453009a018c08c801b0246010c11a832f04560c64325817b03fa27142148fcb19a6229428888ef057a003400283e50621006e16a8011048a021c9dd888510a24c6c1af8318802301341b5400d8b8a3ba2002c525000e003442f88f50066464410f804d00f20014926818a800b01e408c821f0c92114c2148063025e059c09e813900ca05940af825b00d2023c584878f03fe028c16b825705ba041c00d8083018a46dc002801102fa05fc04f887110d2237480c83170a26099413483f8813f027c04e849f09364d1a062c1ff0f1e04643248429114a229c828886d226a413c4a693df062e081c3378263093a16fc06281728147321c0f7408f8246040c02c822b06362bfa034c4290b7a07ac1ad403388a6087c006885f054e3eb409780690052436200fd1c909223f2a006c21f000e1924451800d0a4a051c08f82d706a10036153800721de087c4519383006621ac32484530852007c584878f00f207fc33791b703de09642df8005001a00440bc817d02fe0b7416c8f730a26023c05182630189028e08c80a3013a127424f80d901b60c041fc40c5835e078411d408f91460aba00fc01f03e6072200fc06327ba048c1788119000e43bc10f88a3270600cc476886b0c9214948db934f03de0014006817d05ae0414081808f02964dd4071813b02e6127477493410146007c3af88b91f9e2bf2019c649085210dc49785bf00660d74337878f16124ea40a1403383e607fc1ad90fe800f0dbc140804d00660dac326821f08a6417421e91912636016c1568b092672229c42887a710c601e4188818b000e493408f815f054e12740694033809a4c6c82e803303762c2415682a70b7e02cc1b54099818a08d2036c429161201b43c7811d04ce19bc4a8886d11221eca048c13f1e8d02360318217012100ce1f280e5034612ec0da8fc527ce0234027900522f238e405c840b081a00cc34682c501320c8419d850d0a1202c43a6856f0f06178214dc5110b090a5e90180f2851b3c5424e8f3884df162c2f8425b8e861d141dd8324837b1bdc88681bc84ab07e40f141a18342443437b425185820f4c21e80a716124704116830326be0952110c2fb04464d7c155419980a614541a5418d857e33520b6c64b20324e2a040c64b2032455a026c081009a06640b6804d07ca02048c88013031a14b421b918d022a0a9c03c829d061617641568251046905b6040804d086e01e414e830b02d90636040804d0332) (ReplayFast.packedGroup 6 0x4c6c584803503ee03540148025003e2294453886d112223bc82783a3017a16fc01b80971e56073c0f0811100fd007e00280350026032c10c864d12b2414c03f8179003e025a026cf59012d00fe8d8827c807b00142df85c5125e0bd201cd191008900ae00882c08053001406a849d05e9005e0028deb1eb236fa00ac011264e149c002801501e6480c6cf4015800a3674227842d0d161fac3e385a30b1646c40a98d51026e09bc5a18d39096e0d22008c009000a366c1868cab053a48ca004c68b0022002401780170612416c98d905d04a207cc584822d02620b8400a864d043205ec99c8023114a0c1444883ef0152065200bc009005e116ca0784010d16050400b801b80be00aa00bd23300130014008868b00f63794217905d20424c6c6c3822b1ae207cc6d6821922ce05ec45288a70036378c44887a71b7a0fb436e9309004e4cf422b8de10c16356c0048d4102b6099c5c8824f03290046002868b007200440148de307d6005a014c0050d6e0fb437090211996450421881b9007a4c042f285bf0c5a012c027915b005202bc6f48dcb1ae235041c888df004636b40a78d871ab6015410c938302f642ea01ec00520424504963868b007a37a46de837b007e35c41048d8704560a7c10c8ba6807f00149a98d86807b0fb400bcc4322b500460028011007200ac7298de880231a2c01c86b7002200f400b87c70056001401c87eb002e0dec8109141258e2ffc5c390a3165e2ff409b8285029e356a01ec7050071005e002802b1bc1004635b848507da005c6db80050022378200bc68b0aba162c00b4039800a1964183832700f6000417e802f07ca4334947804b08ca3ef40c785bd20aa24bc18184f30c5a08a4005837b007d00ce1f1818e8057116c12f401b800a006c03d8de52266378a00dd40b00363d641f38d2525fe0c2200dc3051a424692008c45b1f81001603c801b00560af4810801b00560af48a08033007200ac00d82bd000a00440318125025615440a98e69199a480c09980f3258e070c1c1403383e600ac00d82bd00720fa400283f11e2a168c21d804d00c62e1473480330256054c9018485026603cc1a492c703862cd405d8b2b0fee18a4598403380720044015801b000a00cc15e83f11e2a109c1c785a30876192422980511242156c35893ae807300ac00d8f42805700e4002802b116a0c42015c061028600142cb8011006600ac1228b8509320d82015c01100c2050c002887d05aa00f401583910066021c04c4061800a21f416a803d258a2c2408b8061048a04cc019801100c608d41978cf303a901868d88004807b00140268063053a00e401e818a80734df400240338036013418794291e8d0016002830d00360014a148f38803701e40198005061a415c00d40338036415c00d83b1086201e42ae8011009a00140318f3f1e2640848e282a52632192421381f31e42399c0189183129a3cec0a48296803700e48d880610066006c8a081092406123c28b925f110e020c0328079009a3d32041c0332282042400d803907e2018c0309203091e021c665804d00f23c3c3f18cea80d30e3c5d9406580220e3c213819c80c300e4019855d00c604fc03c80f30b46162c810914123624b1c09580a0807f162c3608bf4807304fc008804d0cb2001401f807900723cec03080f302ae1ef41c381c30b161f1c5998c01170e2fe2030d203006500fe026800500f23cfa01cc0330036004400290211996053c104803910be21fc451916d1cae3f2c72e4039827e001403c8f2118223b32019c033000a0562019c04d06d6006c0088033084e0e3c228864926b601e421d912d048900ce45a833c8037006c0198079054e00e49628061038500e61538079003601347028e2107e200fc7094033800a06fc1538039258a00cc1c3807900c3480c70e403987e200e403c8e04807300e4026806100f23882030c079007f168c008843b243e385470e83e9090a1ac419c86490b8a109c335894d23064dfa01cc0791c2500ce03c801b0aba0b5402680631c4246c41158e0b0b46054c10f8042803700140df40118022006c2d180328033308c1f884310f521b7c20992810906104414a84a9265e13d400c4033803600e40088c23007e049401988f900c650a41f5822b02a6121436f81c3070e0234021cb1302ce2e8201fd141003500ce0088039069e043a008c079009a00e400d8011000a50a4665931b1e7e3ce47668f21006204fc0194039800a06ac00d85a30022061c0318079228250a41f591b120ae042409581011e8a39b40a9813f1c3e497c4b680871102099c4368b2102e24f7a019c02b0321006e008836f000a05648a2804d025604a40928b09054e01e4187824504a60a02008c01b002241741b7401f841a177c1fe401b8022417400d8ccb00f23c9a00dc01b20ae46c48a08109009a50a403c8f511da639b470f92fd1e89006e00281aa80230ab459f8005002201e474f40118b46308c63c400580f20012004c11f01360182002c005285200148a08011001200fc021800500663b3c10f8063009a08ac00f801b20421b741f48f15084a10c429681f3041e4b1c94a93210062070c5ce8ba3052a0b241ce90af023e00e45cf40438012007c78a8425071e006c07985910022114c002852d00a23d14324800d1cd2010c091811f0062386c1468207124e))) (q (q (ReplayFast.packedGroup 6 0xaf400782d1048a03bc16a403b8016008c000905b087a016c114931b161200d4014803b06ea01140158329262e0fbc172815b04ce12745e940458016008c000931b161200d401d837503ae10f402d810920b607cc82b91b1007a0b9413b82cb04ce0b6c150860a8077002c011800126362c2401a803b02f62564452886d1122011482b91b1007a011c144935f05cd011e013800b000210f402d810920b607cc98d8b09005e099c0ca81cf008e456c06b809d010e0fbc15d40458016008c000905b03e600ec4ac88a5112221b4455864d00aa4c6c584838f006a00ac0539385084a17e4121837d066a08e407783ef05ce00fe8ad81cf022100ee00580230002416c21e805b04524c6c584803500520dd401f82e904ce00ec8d8919f0056086c24e91af00ee2f4a01fc00b262e082a01dc00b00460004143843d00b64c6c01a8095025a00f410d803b041500f601781890dda08ca01dc00b00460004159822708960ae4017818904de08bc0f24023806a00a47de831102e60b3401d80231f9a415c8d8810902560bbc1558b0904ce0dd4123822280770c440f9820320b64b02011cfbd001600d4166802902e60c4401c92c1014e4c6c1118b0902f625641109007114a03bc1f7889105de456c01180c280730b3417e81730852088c005938505fe112c1c8831105da00bc0c48243200e14441f78ba905f500d6014800b1f7a004c86e92110002088c097821325820c440b981f5270641444a68035161208441ba805d00b210ec08482fd059e02dc8cf836c806b00a47de800b002600040b992c104464844109938320a2253445387a7062207d41768467237e08940178189006a0bbc8038037806e057417e40378026002c00092c10446192c18890dd025e3ed417b90110556467c0394035824e0222014cfbd004b002c782801f805e4e24803400b800a025c002801f007600d418f8bb707de002c01c8037004a00a403d803d07c609d410482f501aa00fc06586490d6e01342df85a7008a078c4ae82d10181013600282551edd01165d281810b7206b201fc183056100f60028039006e1d7c00583ef003e0c7c5db807f007a032c15886d51b5e074a01ec00507de007c01d803d006a080c014807b085240cc4a6905112b2078a014c005004a00e401b801f007600d418f8bb7087622d496280e705ea078c03f9353019500960028039006e007c01d8035063e2edc584802900f610ec45a828b0b4a039c06a80cb022e078c01f80250f0a0304063935f04f90096002801f007600d4014807b116a0c7c5db8039006e10ec07380cb16120a2c06a811705ea00942d2820500160fbc0f1832f007e1e148c480c7093209f48e18869009e035c089403f800a0cbc0f180350c920dd410280a305b600fa014c0051612007c01d8039006e1d7c00583ef063e2edc08d80450b02161c060804d01aa00a40288fbd0a1a0bd406b80dd00fe018403180ca80c30fbc13986d50fb2118c0744051800a013401480d5161201142c380c1023614b401c803700160fbc00f803b063e2edc03080d700c6032c0cf805080c7001401a86b70dee2544436800304ce01fc1f182f503c60cbc012834480c3002c870405184e636bc805404d80164a9a022c005003e00ec3c78429006a0dd41028039006e1d7c00583ef008a03947b1804d0932143405c859f04c606dc060404d800a0fbc022918d05ea046c00f803b038e3cdc03f4045800a007c01d878f023600e401b800b07de00d418f8bb701aa00a419f81a11246032c4778273056216fc6d78ee905e900e6002800b07de007c01d80350fd60dec01c807b0f12164402287bd070e2fe4953804f005213cc5f84045800a00e403d8591003e00ec3c48429006a0dec36087eb05e2078c02a864b07f625344a99051209e23fc0f885e9102a09f43a7804d00a201fc9c18959049a085406591fb0ede48044688045131e4c143e84051800a1fac01c807b003e00ec01a86c10f1210a400581e307f6254c82781f104fa23fc2f4874f009a192c1f1827505ea076c06a404d800a048c00583ef003e00ec18f8bb70b7e00f4322864100fe1b9c30493a9041206cc88c816908160b8a014c4991f7a00a201cc005003e00ec00583ef087622d412482f501aa00e41418b088073001401a86c1007201fc01e88de8073001408b878b006a0814213837b0d8200e42df866912a644d40f1827f007d00e6002878b040a1b040f1864b07f605344a982d705b644d413e8317024a098c9308f748017001400582f507de007c01d81e100fe00f401a81cf03c6009c21383a504824dca005c00507de007c01d81e100fe00f401a8203063e2edc8ef88b51f7a24bc21b80d500f6126425686310c5a17840118119017e002c08a80370b3e09c40658fcf0c924784036401f800a078c002801f009a0bd200fc005002608ac01a80cb04324c6c5848375003e01ec01c80d5004a045c028827d024a147c135838715fd014600281170026032c10c864d03ee10f41ba82eb05b649dc9af91c3010e229c0518267018221a43d3878500fe165c8c480f1041a12640b18b728073001498d8b090026032c01a812110fa09f49af80c0803f0014009822b006a032c10c931b161207dc1ba811b084a007c072805104fa4d7c06680390181014608f808b227e2bfc05a82c3224d007e00284250736) (ReplayFast.packedGroup 6 0x161c00681bd00fe04140298966801b00941c7801d0056002c8a086490226014c035800d27fd009600e802b0016450466580cb024e047c013401d805610a400594292282042400781f319961924019844f0a22007403d80a107224d6c2c381bd00490076005800f03e645040849429005600cc21886490cb2007472992030d623dbc0ac92b905a2072c077401d80561274005800f03e64504084942900660b4400e80768067022c24e801d011a480c041402b801650a41f59141002200540928c27025610fc01b802b24060404046864900d200ca01bc00b22820044095812502520fac00a9429024204e4099935f013100ce057935f01d100ae0059141002204ac1c38c27087e50a409281530b460fac00a868b045619240e1804304321f8c0478069021d00a60e18bd502ce2c72013c07b015e0444050839108960662012c111024602ba010c00b07c224bc2df926d0932002c00781f30c9222d4a1483b1002210a40108025006207142c38090804b002c0a78105025e3dc404840218852002c8a08109001e07cc1ae894d12a64144827905f007a2564047401f925e16fc93684990cb21a2c218801f228210a41ae81090686254c8cc808c803f0fc4008400fa042002a001c425071e0872000c0031612002c007802f263600a400081270246007c1f284ad0066063c5f390cd22b607740c280e10126010200ec365269d000e001801d0042002c0078f050966007a010c00b005e0bc40a18135051e415c8d8843b021609b4196805d05b6021c108801301fe0864326935f244e47340a2401d80060074010800b02860a3c09a81310052047c1368025003e00042129385002606c406680fe804b12ec0074021803a003c25d8024803b000c00e800b1e0a00cc00f401d8262042c08c800b028603dc071800f09320bc400e8029003e04b41f2818f233e472c89d814501fe0c742888330800700ac00184b7001d000e005802f0312002c01588b5003e0004009802705e2061c007887b096a12ac8d88fcd20b60cb42a6822903e600dc133800306ea0c3c1858245046a1944950823d0579000e24c802f17aa05c40b38aef00062c7427b88710156456c44a8021039e03b201bc00b116a007c000801305aa0b9414482e906464d7c02b82e68057002c01c830700560c9c0098001270200da01cc0390016003c25d801f0002004c01f9317014e08e201fc00b001e12ec00f80270236126401793d7235900e6178800b030e007401b818f2092415200ec00b0736000421e801c8053002c2de805b003e10f4000401d8016012401c801f0d1610941c793851e0a017402d919f0bf207cc084802905aa042c173801d05d100a6000931b1612003c24c8f050d1600bc01f82bd028a00a413388a5047221b41f7917d000500fe000931b16123c141689285235e00fc09a4049803e012402c80c2809300e400f80670092002a033c3cb093a0464212802f00024ccc1658f0500ba4c6c82f91af01fe07cc584803f924e248c1e3889510da00fa02cc2e50093004c00040398a5a007c00582790001007e01b8173003e050201bc05905de0c4411180490072019c0fa81412422084c9c188a720a2401c3d3894d006d00e60c3931b2582057401c405982824c5c803404986220124177805920ae0bf202ccb09040201642968b0906ea050405b806725820b340538220816f088c1558b09023602dc0b3819a80b301241778187023e01648a282108093003c24c80d101ae0504017804907de401a068cb0904ce045c1008375000621c442888dd06260c5c068878f05fa46c40ec40d180ce0d541664005800a03420b0c005047d057e002825c80d700140354159800a2dfa0abc005189905460028de4829b00146e7414b800a370a0a4c0051b41051e0028d9a8283001417a413f800a352a09ec0051a8d04ee0028d40827300146a14133800a34ca097c0051a7104860028d3a823b00146e84115800a36d2089c0051aa504460028d54821f00146a74107800a358a082c0051aa1040e0028d4c820300146af40fb800a357207ac0051b3d03c60028dac81df00146bf40e9800a3602073c0051b95037e0028d6a81bb00146b240db800a35a206cc0051a6903560028d6081a700146f140cf800a37a2065c0051a79031e0028d44818b00146a440c3800a0352060c0051bdd02f60028da2817700146fe40b9800a363a05ac0051bcd02ce0028db0815f00146d340a9800a371a051c0051b8902860028d94813f00146be409d800a362a04dc0051b0502660028d36812f00146e64091800a3672047c0051b1102360028dea811700146df4089800a3782042c0051bd9020e0028df080ff00146cb407b800a36e203cc0051ba501de0028d9080e700146fa406d800a37da032c0051b81018e0028d7880c300146bb4051800a35c2026c0051bf5011e0028d8c808b00146f9403d800a35ca01dc005189500d60028c5480530d4c1654023889e1aec149400f801600a401a802300024c6c584800f028604d407f803b0056029c9c28425028a17e407582d104da03bc085403b805200d400780ff0016008c000813502864c6c58491b1007a09b49af8144801f002c011800126362c2401a803b046a0c3c0079057236200f416a824525420af2007c00b006a00ec1878023000208d498d8b090056029c9c284250bf2)) (q (ReplayFast.packedGroup 6 0x66004804a80230014008800386ae000a00bc025000500569f98002802748cc0014011821a000a007d40f000500362008002801708940014009805e000a003c0710005001622d80038016001c1f4800308620014004804d001a40fc05d40098016480c0034005800a002c1c28007001e002400880050fd60e1c001852d0f7a02144b68021209a1e340e6811f002a0352008c00b00121e2400287eb070e000c29687bd000e003c21891c101ca0042003c0090a5a0014005800700da000c218804501ea1e242c8837b00261ef41c38bf90b3a02348e08101002b054c09b8b328023054c57540078022002c0038044802700141c2800a8023002c00684310b5243e403940098012002c06983e9086240fc0084005801650a4002400f803a002a002c015000a022c014807b08920e4400c8013001610c412580a90006052c3c484290a22002c22c825f001e1ac40f9808101d1001601480190026001400b808c800b001400584312746031a002c00505a6000c0a6849d001610c42128f0900fe01e43c486c105be249c88083fb01350016288800b0862000c212838f08920fac8a08b95000a042407c891f008a406404e40198012004c0698017972a002a009c0090022004c00a8003002e0314006813c802f005c051800d0295005e00583eb0a2210c46659141000a042407c891f002e00340134017884a0e3c2888433023a11240114015802a004c005801507ba04e4004808900fa020c08c800324da4c040428499012216fc05f81f9011d005600580190012005400b80e7003e002c05680e6802f00540058017015a0474001800d029900a6665800a803f000c0fd842b0b7a0a4403781e6802b00640048029002a007c09d84ad097200ec8aa800b260216fc03e80cf07ba1164215800304be003c5808b9502d6054435884f3009e06947f980510e0e237c0a780f0803f005400bc0290012002c22c93010b7e10ac03e84b9000605d428883dd04be45040078b01172a1ac4002810903e64b1c279804f200a06942d98da5016205ac2468bcd029e005c5d8896d0f1a2baa00bc01f0099005600a8028800b1604002847e802b1264005842b00120f7400193010b7e0044288800f002e06942f292b9009e13cc5808485000a1ac400a8433017a0afc08a40178016002400891410212144400184490722005c219842920be247c011d0190171005e001800d00c20524023800b0046005c0224029a836002a00cc0190015002645a8008802b003402240098006002c0168029002a00ac8d891410256309c21f8031001a002406a896d26be011a018c38f086603040838115084e145c9ac80b8802b002c1f5852d00ea002c00a80bc805b00b4001814a805b019400593a5001a028a015c075001500a69be800a804f077c023402588b605aa008c01101690086001896d0236054200fc18d01e5006e387801980321164130401980be454c14c870b0fd216a400d815712ae00d43e3805f053a00b41bd8020802f480c02640058002116422d80050b0e004e060800980060034042400588ca115c00540038026000c0029021041a083c00480bd0456018c08a82670032005c004800302c20dc400180052042083c00481150026083403182670172450408481f3003e16fc0648893112a44d447983131dd20b6c05a91b1020d007e00180052042083c00480732612308c36e838710660a5200cc09507d6056a00bc073000a1b741ba8026802700240098003000a50a4060401380060014009800901460ec406240138026002400180b520ae0312009c003000a109400480c507a6045405e811b204245040f9815f01720b6c0e88073240602ea004c0032446001600983ca8007003c00583eb003e0064004800b0d16083c00186dd0dbe19f41c381c3016601b43c6822b042e2e9a001c00b0862000c8e0801f003200241079037087e115c0028ccd011e03ec0758425002d0016005845702a6007c00c8009041e00140778c6706ea394c1c380770d762cba002c20f041a002c22b8005087e0154326895911560df4012935f016644cc0574025801604448998100800b036c06e810326be00f2001c01f00320024005820d04f6001400180dd01b200f416880df226631e2002c43108ae0a8c33990368007002c106820f02b6001c00f801900121a2c115820d041e0e1c0e180030166027410c8b8904ce031a001c00b22661b740138005004a03bc66a80031999009e5eb8241171100960028267013204fc00181388033002c82b91b1003e1a2c106820f07d650a42d1815b02a600641c3868b045600a40e180430432037407782670131007e005801f07d6005200fc09f041e00c40f980f50016332c03f91332612028422b801f01220b4409740218d762ffa00fc00b0862415c8e08147014a041200ec3e92561003600e800b001a0f8449785bf24da12648a08109001e07cc2188649003e005401884290f1e19bc4a9904f0a860cfc28a85110b0204141b18090803f002c00683e1001e07cc01083e3003d0086010800c803b00340078209004100360058431001e0074012800d04124c6406c809926a604ba006c01d0056002ca14800f03e64504324800d023e04e409781210d6e072a006c025071e00ac0059429001e07cc665800d0852024404b8ccd01f6112c632400d8056002c665844f0a22) (q (ReplayFast.packedGroup 1 0x10c4002801b22820024006800307d6004c003800f0016092c00a91f10552055407e801080070014004800d07d6000c0e080188023005c008869d0dc5) (ReplayFast.packedGroup 0 0x40018431000a002400683ed001e40fc8a180188007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33532 : (runProg 6 (evenMask 217) (s33532,get4 s33532 0) p33532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h68 h70 h80 h85 h88 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s33532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3275,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1106,Z4260,Z1106,Z1106⟩,⟨(R u37 Z1883 37),Z5752,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2618 u52 52),Z7178,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u8 (R (R Z376 u4 4) u6 6) 8),Z3445,(R u8 (R (R Z376 u4 4) u6 6) 8),(R u8 (R (R Z376 u4 4) u6 6) 8)⟩,⟨Z1358,Z4532,Z1358,Z1358⟩,⟨(R Z2060 u72 72),(R (R Z6404 u85 85) u88 88),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2797,Z7367,Z2797,Z2797⟩⟩,⟨⟨(R Z666 u69 69),Z3670,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨(R u108 Z2269 108),Z6592,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2935 121),(R Z7635 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z859 65),Z3868,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5454,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2435,(R Z7097 u85 85),Z2435,Z2435⟩,⟨(R u121 Z3150 121),Z7724,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3296,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1173,Z4324,Z1173,Z1173⟩,⟨(R u37 Z1907 37),Z5829,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2679,(R Z7236 u88 88),Z2679,Z2679⟩⟩,⟨⟨Z482,Z3517,Z482,Z482⟩,⟨(R u91 Z1388 91),Z4592,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2138 u44 44),(R Z6461 u88 88),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2839,(R Z7507 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z704,Z3743,Z704,Z704⟩,⟨Z1532,Z5240,Z1532,Z1532⟩,⟨(R u101 Z2313 101),(R Z6660 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),(R Z7654 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z914,Z4060,Z914,Z914⟩,⟨Z1735,Z5535,Z1735,Z1735⟩,⟨Z2469,(R Z7115 u88 88),Z2469,Z2469⟩,⟨Z3194,Z7756,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3313,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u8 Z1211 8),Z4404,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z1959 37),Z6130,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2697,Z7269,Z2697,Z2697⟩⟩,⟨⟨(R u27 Z522 27),Z3570,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z4660,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2168,(R Z6490 u88 88),Z2168,Z2168⟩,⟨Z2874,Z7545,Z2874,Z2874⟩⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,⟨Z1548,Z5294,Z1548,Z1548⟩,⟨Z2353,Z7047,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7677 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4124,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5574,Z1814,Z1814⟩,⟨Z2547,(R Z7133 u52 52),Z2547,Z2547⟩,⟨Z3210,(R Z7787 u52 52),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3386,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1997 101),(R Z6246 u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2768,(R Z7333 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3613,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1470,Z4724,Z1470,Z1470⟩,⟨(R u108 Z2253 108),Z6540,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2902,(R (R Z7593 u52 52) u85 85),Z2902,Z2902⟩⟩,⟨⟨(R u16 Z783 16),Z3828,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1585 91),Z5337,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2389,Z7065,Z2389,Z2389⟩,⟨Z3096,Z7696,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z1031 68),Z4192,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u68 Z1857 68),Z5656,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2581,Z7158,Z2581,Z2581⟩,⟨Z3258,Z7810,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3279,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1138 70),Z4276,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1890 101),Z5773,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2627,Z7207,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3469,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),Z4548,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u57 Z2067 57),(R Z6418 u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2804,Z7374,Z2804,Z2804⟩⟩,⟨⟨Z671,Z3692,Z671,Z671⟩,⟨Z1513,Z5204,Z1513,Z1513⟩,⟨(R u108 Z2273 108),Z6610,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2940 121),(R Z7640 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z892,Z3879,Z892,Z892⟩,⟨(R (R Z1657 u80 80) u88 88),Z5510,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u16 Z2444 16),(R Z7102 u85 85),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3172,Z7733,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),Z4352,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z1913 37),Z5847,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2684,Z7240,Z2684,Z2684⟩⟩,⟨⟨Z488,Z3524,Z488,Z488⟩,⟨(R u91 Z1392 91),Z4608,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2143 u44 44),(R Z6470 u88 88),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2853,(R Z7511 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u70 Z715 70),Z3749,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1536,Z5259,Z1536,Z1536⟩,⟨(R u101 Z2322 101),(R Z6690 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),(R Z7658 u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z927,Z4076,Z927,Z927⟩,⟨(R Z1761 u66 66),Z5541,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u108 Z2478 108),Z7119,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3198,(R Z7765 u52 52),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3317,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u8 Z1217 8),Z4420,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z1969 37),Z6146,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2703 37),(R Z7279 u52 52),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3577,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z4676,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2191 u44 44),Z6502,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R Z2881 u52 52),(R (R Z7569 u85 85) u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z765,Z3789,Z765,Z765⟩,⟨(R u27 Z1554 27),Z5302,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2361,Z7051,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7681 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z977 91),Z4140,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨(R Z2563 u52 52),Z7137,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3232,(R Z7792 u52 52),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z326,Z3412,Z326,Z326⟩,⟨Z1326,Z4484,Z1326,Z1326⟩,⟨Z2009,Z6288,Z2009,Z2009⟩,⟨Z2775,(R Z7338 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨(R Z1495 u85 85),Z4931,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2257 108),Z6558,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z2910 u88 88),(R Z7602 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3835,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u91 Z1592 91),Z5378,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z7084,Z2406,Z2406⟩,⟨(R u57 Z3110 57),(R Z7701 u52 52),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z1057,Z4208,Z1057,Z1057⟩,⟨(R u108 Z1861 108),Z5691,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2585,Z7162,Z2585,Z2585⟩,⟨Z3263,Z7815,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3283,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4292,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1895 101),Z5785,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2642,(R Z7227 u88 88),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z450 65),Z3491,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z4561,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2102 121),(R Z6450 u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2813,(R (R Z7489 u85 85) u88 88),Z2813,Z2813⟩⟩,⟨⟨Z677,Z3713,Z677,Z677⟩,⟨Z1519,Z5223,Z1519,Z1519⟩,⟨(R u37 Z2278 37),Z6618,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),(R Z7644 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z901,Z3883,Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5517,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u16 Z2451 16),(R Z7106 u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3180,Z7739,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3305,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1200 u85 85),Z4368,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z5851,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨Z2688,Z7251,Z2688,Z2688⟩⟩,⟨⟨Z501,Z3545,Z501,Z501⟩,⟨(R u27 Z1396 27),Z4624,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2150,(R (R Z6478 u52 52) u88 88),Z2150,Z2150⟩,⟨Z2859,Z7525,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z725 16),Z3756,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1540,Z5265,Z1540,Z1540⟩,⟨Z2335,(R Z6700 u52 52),Z2335,Z2335⟩,⟨(R u121 Z2976 121),(R (R Z7663 u52 52) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z934 u66 66),Z4092,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1770,Z5556,Z1770,Z1770⟩,⟨(R u121 Z2516 121),(R Z7124 u52 52),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3202,Z7773,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3326,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u8 Z1221 8),Z4436,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1973 37),Z6158,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2732 101),(R Z7308 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3591,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z4692,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2197 108),Z6522,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2887,(R (R (R Z7574 u52 52) u85 85) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R Z771 u80 80),Z3813,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1564 27),Z5313,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2374,(R Z7056 u88 88),Z2374,Z2374⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7685 u88 88),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z1011 u52 52),Z4160,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u68 Z1848 68),Z5598,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2570,Z7143,Z2570,Z2570⟩,⟨Z3237,Z7796,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3418,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1344,Z4500,Z1344,Z1344⟩,⟨(R u8 Z2029 8),Z6362,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2779,(R Z7342 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z639,Z3637,Z639,Z639⟩,⟨Z1500,Z4988,Z1500,Z1500⟩,⟨(R u108 Z2261 108),Z6566,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2924 57),(R (R Z7608 u52 52) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3858,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1606,Z5404,Z1606,Z1606⟩,⟨Z2418,Z7089,Z2418,Z2418⟩,⟨(R u121 Z3132 121),Z7706,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z1067,Z4228,Z1067,Z1067⟩,⟨(R u37 Z1873 37),Z5723,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2589,Z7166,Z2589,Z2589⟩,⟨Z3267,Z7834,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,Z4308,Z1152,Z1152⟩,⟨(R u101 Z1901 101),Z5804,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2675,(R Z7232 u88 88),Z2675,Z2675⟩⟩,⟨⟨Z475,Z3508,Z475,Z475⟩,⟨(R u91 Z1383 91),Z4576,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2117,(R Z6455 u88 88),Z2117,Z2117⟩,⟨Z2829,(R Z7502 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u16 Z684 16),Z3719,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1527,Z5231,Z1527,Z1527⟩,⟨(R u101 Z2304 101),Z6626,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),(R Z7649 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z908,Z3890,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5526,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2463,(R Z7110 u88 88),Z2463,Z2463⟩,⟨Z3187,Z7745,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3309,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1207 8),Z4388,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1939 101),(R Z6121 u88 88),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2692,Z7262,Z2692,Z2692⟩⟩,⟨⟨(R Z509 u66 66),Z3564,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1400 27),Z4644,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2157 108),(R Z6485 u88 88),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2867,Z7541,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z729 16),Z3775,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1544,Z5276,Z1544,Z1544⟩,⟨Z2348,(R Z7041 u88 88),Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R Z7673 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z945 27),Z4108,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R u121 Z2529 121),Z7128,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3206,(R Z7783 u52 52),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z3339,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4452,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1987 101),(R Z6188 u88 88),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2753,(R (R Z7320 u85 85) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u16 Z566 16),Z3601,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1449,Z4708,Z1449,Z1449⟩,⟨Z2222,Z6534,Z2222,Z2222⟩,⟨Z2893,(R Z7578 u85 85),Z2893,Z2893⟩⟩,⟨⟨(R Z775 u80 80),Z3818,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1571 27),Z5332,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2380,Z7060,Z2380,Z2380⟩,⟨Z3089,Z7689,Z3089,Z3089⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4176,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5606,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2577,(R Z7148 u52 52),Z2577,Z2577⟩,⟨Z3245,Z7806,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),Z3433,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1354,Z4516,Z1354,Z1354⟩,⟨Z2045,(R Z6386 u52 52),Z2045,Z2045⟩,⟨Z2790,Z7354,Z2790,Z2790⟩⟩,⟨⟨Z645,Z3661,Z645,Z645⟩,⟨Z1504,Z5066,Z1504,Z1504⟩,⟨(R u108 Z2265 108),Z6572,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2931 121),(R (R Z7628 u52 52) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z830,Z3862,Z830,Z830⟩,⟨(R u16 Z1622 16),Z5432,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2429,Z7093,Z2429,Z2429⟩,⟨(R u121 Z3142 121),Z7710,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z1099,Z4244,Z1099,Z1099⟩,⟨(R u37 Z1879 37),Z5736,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2593,Z7170,Z2593,Z2593⟩,⟨Z3271,(R Z7843 u52 52),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z4264,Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z5760,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2619 u52 52),Z7180,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z406,Z3446,Z406,Z406⟩,⟨(R u27 Z1364 27),Z4536,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2061 u72 72),(R Z6410 u85 85),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2800,Z7371,Z2800,Z2800⟩⟩,⟨⟨(R Z668 u69 69),Z3689,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1510,Z5146,Z1510,Z1510⟩,⟨(R u108 Z2270 108),Z6596,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2936 121),(R Z7637 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z866 65),Z3874,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u88 88),Z5455,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2437,(R Z7098 u85 85),Z2437,Z2437⟩,⟨Z3155,Z7725,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3297,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,Z4328,Z1193,Z1193⟩,⟨(R u37 Z1908 37),Z5840,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2680,(R Z7237 u88 88),Z2680,Z2680⟩⟩,⟨⟨Z484,Z3519,Z484,Z484⟩,⟨(R u91 Z1389 91),Z4596,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2139 u44 44),(R Z6462 u88 88),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2841,(R (R Z7508 u52 52) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z705 70),Z3745,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1533,Z5256,Z1533,Z1533⟩,⟨(R u101 Z2316 101),Z6662,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),(R Z7655 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z920,Z4064,Z920,Z920⟩,⟨Z1737,Z5536,Z1737,Z1737⟩,⟨(R u108 Z2472 108),(R Z7116 u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3195,(R Z7759 u52 52),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3314,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1212,Z4408,Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z6134,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2698,Z7270,Z2698,Z2698⟩⟩,⟨⟨(R u27 Z531 27),Z3572,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),Z4664,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2170,(R Z6492 u88 88),Z2170,Z2170⟩,⟨Z2875,(R Z7563 u52 52),Z2875,Z2875⟩⟩,⟨⟨Z761,Z3784,Z761,Z761⟩,⟨Z1549,Z5297,Z1549,Z1549⟩,⟨Z2354,Z7048,Z2354,Z2354⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7678 u52 52) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4128,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨Z2551,Z7134,Z2551,Z2551⟩,⟨Z3211,Z7788,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z300,Z3388,Z300,Z300⟩,⟨Z1307,Z4472,Z1307,Z1307⟩,⟨(R u101 Z1998 101),(R Z6248 u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2770,(R Z7334 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u68 Z605 68),Z3614,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1476,Z4728,Z1476,Z1476⟩,⟨(R u108 Z2254 108),Z6546,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z2907 u88 88),(R Z7595 u85 85),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u16 Z784 16),Z3829,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1586 91),Z5338,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,Z7066,Z2392,Z2392⟩,⟨Z3100,Z7697,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z1035 68),Z4196,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u108 Z1858 108),Z5661,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2582,(R Z7159 u52 52),Z2582,Z2582⟩,⟨Z3259,Z7811,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3280,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1139,Z4280,Z1139,Z1139⟩,⟨(R u101 Z1891 101),Z5775,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2630,(R (R Z7215 u85 85) u88 88),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z437 65),Z3470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z4552,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u121 Z2093 121),(R Z6420 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2806,Z7375,Z2806,Z2806⟩⟩,⟨⟨(R u16 Z672 16),Z3694,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1515,Z5205,Z1515,Z1515⟩,⟨(R u108 Z2274 108),Z6612,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2941 121),(R Z7641 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z894,Z3880,Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),Z5512,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u16 Z2445 16),(R (R Z7103 u52 52) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3173,Z7735,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3301,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4356,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1932 101),Z5848,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2685,(R Z7244 u52 52),Z2685,Z2685⟩⟩,⟨⟨Z492,Z3525,Z492,Z492⟩,⟨(R u91 Z1393 91),Z4612,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2144 108),(R Z6472 u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2855,Z7512,Z2855,Z2855⟩⟩,⟨⟨(R u70 Z717 70),Z3750,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1537,Z5261,Z1537,Z1537⟩,⟨Z2325,(R Z6694 u52 52),Z2325,Z2325⟩,⟨(R u121 Z2973 121),(R Z7659 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z930 u66 66),Z4080,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1762 u66 66),Z5550,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2485 u80 80),Z7120,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3199,Z7770,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3321,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u8 Z1218 8),Z4424,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1970 37),Z6148,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2710 37),(R Z7283 u52 52),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3578,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z4680,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2193 u44 44),Z6504,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z2884 u52 52),(R (R Z7570 u85 85) u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z766,Z3792,Z766,Z766⟩,⟨(R u27 Z1558 27),Z5304,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2367,Z7052,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7682 u52 52) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4144,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),Z5587,(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R Z2565 u52 52),Z7139,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3233,(R Z7793 u52 52),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z343,Z3413,Z343,Z343⟩,⟨Z1329,Z4488,Z1329,Z1329⟩,⟨Z2011,(R Z6350 u85 85),Z2011,Z2011⟩,⟨Z2776,(R (R Z7339 u52 52) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z621,Z3632,Z621,Z621⟩,⟨Z1496,Z4935,Z1496,Z1496⟩,⟨(R u108 Z2258 108),Z6560,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z2911 u88 88),(R Z7603 u85 85),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u16 Z789 16),Z3839,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1596 91),Z5381,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2409,Z7085,Z2409,Z2409⟩,⟨(R u57 Z3112 57),Z7702,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z1063,Z4212,Z1063,Z1063⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5696,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2586,(R Z7163 u52 52),Z2586,Z2586⟩,⟨Z3264,Z7816,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3284,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z4296,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z5787,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2644,(R Z7228 u88 88),Z2644,Z2644⟩⟩,⟨⟨Z455,Z3493,Z455,Z455⟩,⟨(R u91 Z1380 91),Z4564,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2106 121),(R Z6452 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2815,(R Z7491 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z678,Z3715,Z678,Z678⟩,⟨Z1521,Z5224,Z1521,Z1521⟩,⟨(R u37 Z2281 37),Z6620,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2945 121),(R Z7646 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z903,Z3884,Z903,Z903⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5521,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u16 Z2455 16),(R Z7107 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3181,Z7742,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3306,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1202,Z4372,Z1202,Z1202⟩,⟨(R u101 Z1936 101),Z5852,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2689,(R Z7253 u52 52),Z2689,Z2689⟩⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u27 Z1397 27),Z4628,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2154 108),(R (R Z6480 u52 52) u88 88),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2861,Z7528,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z726 16),Z3757,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1541,Z5266,Z1541,Z1541⟩,⟨Z2340,Z7037,Z2340,Z2340⟩,⟨(R u121 Z2977 121),(R Z7664 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z935 u66 66),Z4096,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1771,Z5557,Z1771,Z1771⟩,⟨(R u121 Z2519 121),Z7125,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3203,Z7774,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3327,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1223,Z4440,Z1223,Z1223⟩,⟨(R u37 Z1974 37),Z6162,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2734 101),Z7310,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3593,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z4696,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2198 108),Z6524,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2888,(R (R Z7575 u85 85) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z772 u80 80),Z3814,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1565 27),Z5327,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2376,Z7057,Z2376,Z2376⟩,⟨(R Z3074 u52 52),(R Z7686 u88 88),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4164,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u108 Z1849 108),Z5599,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2571,Z7144,Z2571,Z2571⟩,⟨Z3239,Z7803,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3425,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1345,Z4504,Z1345,Z1345⟩,⟨(R u8 Z2030 8),Z6364,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2783,Z7343,Z2783,Z2783⟩⟩,⟨⟨Z640,Z3639,Z640,Z640⟩,⟨Z1501,Z5010,Z1501,Z1501⟩,⟨(R u108 Z2262 108),Z6568,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2926 57),(R Z7609 u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z796 16),Z3859,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1616 16),Z5424,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2421,Z7090,Z2421,Z2421⟩,⟨(R u121 Z3136 121),Z7707,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z1095,Z4232,Z1095,Z1095⟩,⟨(R u37 Z1875 37),Z5730,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2590,(R Z7167 u52 52),Z2590,Z2590⟩,⟨Z3268,Z7835,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z4312,Z1155,Z1155⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5819,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2676,(R Z7233 u88 88),Z2676,Z2676⟩⟩,⟨⟨Z478,Z3512,Z478,Z478⟩,⟨(R u91 Z1384 91),Z4580,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2124,(R Z6456 u88 88),Z2124,Z2124⟩,⟨Z2830,(R Z7503 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u16 Z687 16),Z3721,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1528,Z5234,Z1528,Z1528⟩,⟨(R u101 Z2307 101),Z6628,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),(R Z7650 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z909,Z3930,Z909,Z909⟩,⟨Z1712,Z5529,Z1712,Z1712⟩,⟨Z2464,(R Z7112 u88 88),Z2464,Z2464⟩,⟨Z3188,Z7746,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3310,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z4392,Z1208,Z1208⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z6122 u88 88),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2693,Z7266,Z2693,Z2693⟩⟩,⟨⟨(R Z510 u66 66),Z3566,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1401 27),Z4648,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2158 108),(R Z6486 u88 88),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2868,(R Z7542 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z731 16),Z3776,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1545,Z5284,Z1545,Z1545⟩,⟨Z2350,Z7042,Z2350,Z2350⟩,⟨(R u121 Z2981 121),(R (R Z7674 u52 52) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z947 27),Z4112,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1791,Z5569,Z1791,Z1791⟩,⟨(R u121 Z2532 121),Z7129,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3207,Z7784,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z3341,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4456,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1988 101),Z6194,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2758,(R Z7324 u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u16 Z577 16),Z3602,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1455,Z4712,Z1455,Z1455⟩,⟨(R u108 Z2250 108),Z6536,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2896,(R Z7579 u85 85),Z2896,Z2896⟩⟩,⟨⟨(R u16 Z778 16),Z3820,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1572 27),Z5334,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2381,Z7062,Z2381,Z2381⟩,⟨(R u108 Z3090 108),Z7691,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u68 Z1018 68),Z4180,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1854 68),Z5610,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2578,Z7149,Z2578,Z2578⟩,⟨Z3246,Z7807,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z3437,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1355,Z4520,Z1355,Z1355⟩,⟨Z2054,(R Z6388 u52 52),Z2054,Z2054⟩,⟨Z2792,Z7356,Z2792,Z2792⟩⟩,⟨⟨Z647,Z3663,Z647,Z647⟩,⟨Z1505,Z5069,Z1505,Z1505⟩,⟨(R u108 Z2266 108),Z6584,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2932 121),(R (R Z7629 u52 52) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z836 1),Z3863,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u16 Z1626 16),Z5441,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2430,Z7094,Z2430,Z2430⟩,⟨(R u121 Z3143 121),Z7711,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1100,Z4248,Z1100,Z1100⟩,⟨(R u37 Z1880 37),Z5737,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2594,Z7171,Z2594,Z2594⟩,⟨Z3272,Z7846,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3277,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1110,Z4268,Z1110,Z1110⟩,⟨(R u37 Z1888 37),Z5769,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2621,(R Z7203 u88 88),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z408 1),Z3447,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1368 27),Z4540,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2062 u72 72),(R Z6414 u85 85),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2802,Z7372,Z2802,Z2802⟩⟩,⟨⟨(R Z669 u69 69),Z3690,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1511,Z5156,Z1511,Z1511⟩,⟨(R u108 Z2271 108),Z6606,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2938 121),(R Z7638 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z878 u85 85),Z3875,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u80 80),Z5458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2438,(R Z7099 u85 85),Z2438,Z2438⟩,⟨Z3158,Z7726,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3298,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1194,Z4332,Z1194,Z1194⟩,⟨(R u37 Z1910 37),Z5843,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2682,Z7238,Z2682,Z2682⟩⟩,⟨⟨Z485,Z3521,Z485,Z485⟩,⟨(R u91 Z1390 91),Z4600,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2140 u44 44),(R Z6463 u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2847,(R Z7509 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u70 Z706 70),Z3746,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1534,Z5257,Z1534,Z1534⟩,⟨(R u101 Z2317 101),Z6664,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),(R (R Z7656 u52 52) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z922,Z4068,Z922,Z922⟩,⟨Z1752,Z5539,Z1752,Z1752⟩,⟨(R u108 Z2473 108),(R Z7117 u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3196,(R Z7763 u52 52),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3315,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u8 Z1213 8),Z4412,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1961 37),Z6138,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2699,Z7271,Z2699,Z2699⟩⟩,⟨⟨Z534,Z3574,Z534,Z534⟩,⟨(R u91 Z1422 91),Z4668,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2181,Z6494,Z2181,Z2181⟩,⟨Z2879,(R (R Z7567 u85 85) u88 88),Z2879,Z2879⟩⟩,⟨⟨Z763,Z3786,Z763,Z763⟩,⟨Z1550,Z5300,Z1550,Z1550⟩,⟨Z2355,(R Z7049 u52 52),Z2355,Z2355⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7679 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4135,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z5576,Z1817,Z1817⟩,⟨Z2560,Z7135,Z2560,Z2560⟩,⟨Z3214,Z7789,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3390,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1319,Z4476,Z1319,Z1319⟩,⟨(R u101 Z1999 101),Z6262,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2771,(R Z7335 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3616,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1483,Z4732,Z1483,Z1483⟩,⟨(R u108 Z2255 108),(R Z6554 u52 52),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z2908 u88 88),(R Z7597 u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3830,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u91 Z1590 91),Z5339,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,(R Z7082 u85 85),Z2401,Z2401⟩,⟨Z3105,Z7699,Z3105,Z3105⟩⟩,⟨⟨(R Z1037 u88 88),Z4200,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5671,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2583,Z7160,Z2583,Z2583⟩,⟨Z3260,(R Z7812 u52 52),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3281,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1140 70),Z4284,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z1892 101),Z5778,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2639,(R Z7218 u85 85),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3475,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z4556,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2096 121),(R (R Z6434 u52 52) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2807,Z7376,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z674 16),Z3708,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1516,Z5207,Z1516,Z1516⟩,⟨(R u108 Z2275 108),(R Z6614 u52 52),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2942 121),(R Z7642 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z896,Z3881,Z896,Z896⟩,⟨Z1659,Z5514,Z1659,Z1659⟩,⟨Z2449,(R Z7104 u85 85),Z2449,Z2449⟩,⟨Z3174,(R Z7737 u52 52),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3302,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4360,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1933 101),Z5849,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2686,Z7248,Z2686,Z2686⟩⟩,⟨⟨Z497,Z3539,Z497,Z497⟩,⟨Z1394,Z4616,Z1394,Z1394⟩,⟨(R u108 Z2145 108),(R Z6474 u88 88),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2856,Z7514,Z2856,Z2856⟩⟩,⟨⟨(R Z720 u80 80),Z3752,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1538,Z5262,Z1538,Z1538⟩,⟨Z2329,(R Z6696 u52 52),Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R Z7661 u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z932 u66 66),Z4084,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R Z1763 u66 66),Z5553,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u57 Z2490 57),Z7122,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3200,Z7771,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3323,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1219,Z4428,Z1219,Z1219⟩,⟨(R u37 Z1971 37),Z6150,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2716 37),(R Z7287 u52 52),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3579,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z4684,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2194 u44 44),Z6514,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z2885 u52 52),(R (R Z7572 u85 85) u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z768,Z3810,Z768,Z768⟩,⟨(R u27 Z1559 27),Z5306,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2368,Z7054,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7683 u52 52) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z982 91),Z4148,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1845,Z5591,Z1845,Z1845⟩,⟨(R Z2567 u52 52),Z7140,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3234,Z7794,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z346,Z3415,Z346,Z346⟩,⟨Z1330,Z4492,Z1330,Z1330⟩,⟨(R u8 Z2021 8),(R Z6354 u88 88),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2777,(R Z7340 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z630,Z3633,Z630,Z630⟩,⟨(R Z1498 u85 85),Z4972,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2259 108),Z6562,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2917 57),(R Z7606 u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z3841,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u91 Z1597 91),Z5386,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2412,Z7086,Z2412,Z2412⟩,⟨(R u57 Z3116 57),Z7703,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z1065,Z4216,Z1065,Z1065⟩,⟨(R u68 Z1863 68),Z5715,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2587,Z7164,Z2587,Z2587⟩,⟨Z3265,Z7817,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3288,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1150,Z4300,Z1150,Z1150⟩,⟨(R u101 Z1898 101),Z5788,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2646,(R Z7229 u88 88),Z2646,Z2646⟩⟩,⟨⟨Z459,Z3495,Z459,Z459⟩,⟨(R u91 Z1381 91),Z4568,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2109 121),(R Z6453 u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2821,(R Z7493 u85 85),Z2821,Z2821⟩⟩,⟨⟨Z681,Z3716,Z681,Z681⟩,⟨Z1524,Z5228,Z1524,Z1524⟩,⟨(R u37 Z2285 37),Z6622,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R Z7647 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z904,Z3885,Z904,Z904⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5523,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2456 u44 44),(R Z7108 u88 88),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3183,Z7743,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3307,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1203,Z4380,Z1203,Z1203⟩,⟨(R u101 Z1937 101),Z6114,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2690,Z7254,Z2690,Z2690⟩⟩,⟨⟨(R Z506 u66 66),Z3551,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1398 27),Z4636,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2155 108),(R Z6482 u88 88),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2862,Z7531,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z727 16),Z3762,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1542,Z5267,Z1542,Z1542⟩,⟨Z2341,Z7039,Z2341,Z2341⟩,⟨(R u121 Z2978 121),(R Z7665 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z936,Z4100,Z936,Z936⟩,⟨Z1773,Z5558,Z1773,Z1773⟩,⟨(R u121 Z2523 121),Z7126,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3204,Z7775,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3331,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4444,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1985 101),Z6166,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2738 101),Z7312,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3598,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z4700,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2201 108),Z6530,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2890,(R (R Z7576 u85 85) u88 88),Z2890,Z2890⟩⟩,⟨⟨(R Z773 u80 80),Z3816,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),Z5330,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2377,Z7058,Z2377,Z2377⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7687 u88 88),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4168,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u68 Z1851 68),Z5601,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2573,Z7146,Z2573,Z2573⟩,⟨Z3240,(R Z7804 u52 52),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3427,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1350,Z4508,Z1350,Z1350⟩,⟨(R u8 Z2031 8),Z6370,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2784,Z7344,Z2784,Z2784⟩⟩,⟨⟨Z642,Z3644,Z642,Z642⟩,⟨Z1502,Z5020,Z1502,Z1502⟩,⟨(R u108 Z2263 108),Z6570,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2929 57),(R Z7610 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3860,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u16 Z1620 16),Z5425,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2424,(R Z7091 u52 52),Z2424,Z2424⟩,⟨(R u121 Z3137 121),(R Z7708 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z1096,Z4236,Z1096,Z1096⟩,⟨(R u37 Z1876 37),Z5734,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2591,(R Z7168 u52 52),Z2591,Z2591⟩,⟨Z3269,Z7836,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3293,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,Z4316,Z1158,Z1158⟩,⟨Z1905,Z5820,Z1905,Z1905⟩,⟨Z2677,(R (R Z7234 u52 52) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z480,Z3514,Z480,Z480⟩,⟨(R u91 Z1385 91),Z4584,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2135,(R Z6458 u88 88),Z2135,Z2135⟩,⟨Z2836,(R Z7504 u88 88),Z2836,Z2836⟩⟩,⟨⟨Z690,Z3722,Z690,Z690⟩,⟨Z1529,Z5236,Z1529,Z1529⟩,⟨(R u101 Z2310 101),Z6656,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),(R Z7651 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z910,Z4052,Z910,Z910⟩,⟨Z1726,Z5532,Z1726,Z1726⟩,⟨(R u108 Z2466 108),(R Z7113 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3192,Z7747,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3311,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1209 8),Z4396,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z6123 u88 88),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2694,Z7267,Z2694,Z2694⟩⟩,⟨⟨(R Z511 u66 66),Z3568,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1402 27),Z4652,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2161,(R Z6487 u88 88),Z2161,Z2161⟩,⟨Z2869,Z7543,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z732 16),Z3780,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1546,Z5291,Z1546,Z1546⟩,⟨Z2351,Z7043,Z2351,Z2351⟩,⟨(R u121 Z2982 121),(R Z7675 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z954 27),Z4116,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,Z5570,Z1812,Z1812⟩,⟨Z2537,Z7131,Z2537,Z2537⟩,⟨Z3208,Z7785,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z3382,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4460,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1995 101),Z6202,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2764,(R Z7326 u85 85),Z2764,Z2764⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3603,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1456,Z4716,Z1456,Z1456⟩,⟨(R u108 Z2251 108),Z6538,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2897,(R Z7580 u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3823,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1580 91),Z5335,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2382,Z7063,Z2382,Z2382⟩,⟨(R u108 Z3092 108),(R Z7693 u52 52),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u68 Z1025 68),Z4184,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u108 Z1855 108),Z5616,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2579,Z7150,Z2579,Z2579⟩,⟨Z3247,(R Z7808 u52 52),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3441,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1356,Z4524,Z1356,Z1356⟩,⟨Z2058,Z6390,Z2058,Z2058⟩,⟨Z2794,(R Z7358 u52 52),Z2794,Z2794⟩⟩,⟨⟨Z648,Z3666,Z648,Z648⟩,⟨Z1506,Z5085,Z1506,Z1506⟩,⟨(R u108 Z2267 108),(R Z6588 u52 52),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2933 121),(R Z7633 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z842 1),Z3864,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1628,Z5443,Z1628,Z1628⟩,⟨Z2432,(R (R Z7095 u85 85) u88 88),Z2432,Z2432⟩,⟨(R u121 Z3144 121),Z7718,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1102,Z4252,Z1102,Z1102⟩,⟨(R u37 Z1881 37),Z5748,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2615 u52 52),Z7172,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3273,Z7847,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3278,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1113,Z4272,Z1113,Z1113⟩,⟨(R u101 Z1889 101),Z5770,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2626,Z7205,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3449,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1371 27),Z4544,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2063 u72 72),(R Z6416 u85 85),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2803,(R Z7373 u52 52),Z2803,Z2803⟩⟩,⟨⟨(R Z670 u69 69),Z3691,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1512,Z5194,Z1512,Z1512⟩,⟨(R u108 Z2272 108),Z6608,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2939 121),(R (R Z7639 u52 52) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z883,Z3877,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5462,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u16 Z2439 16),(R Z7101 u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3169,(R Z7729 u52 52),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3299,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4348,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z1911 37),Z5846,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2683,Z7239,Z2683,Z2683⟩⟩,⟨⟨Z486,Z3522,Z486,Z486⟩,⟨(R u91 Z1391 91),Z4604,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2141 u44 44),(R Z6464 u88 88),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2850,(R Z7510 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u70 Z714 70),Z3747,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1535,Z5258,Z1535,Z1535⟩,⟨(R u101 Z2320 101),Z6670,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),(R Z7657 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z924,Z4072,Z924,Z924⟩,⟨(R Z1760 u66 66),Z5540,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2475,Z7118,Z2475,Z2475⟩,⟨Z3197,(R Z7764 u52 52),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3316,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u8 Z1215 8),Z4416,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z1962 37),Z6140,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2700,Z7278,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3575,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z4672,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2188,Z6495,Z2188,Z2188⟩,⟨(R Z2880 u52 52),(R (R Z7568 u85 85) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z764,Z3787,Z764,Z764⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨Z2359,Z7050,Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7680 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z973 91),Z4136,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨(R Z2562 u52 52),Z7136,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3219,Z7790,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3395,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1324,Z4480,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z6264,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2774,(R Z7337 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3619,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1494 u85 85),Z4904,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2256 108),(R Z6556 u52 52),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2909 u88 88),(R (R Z7601 u52 52) u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3833,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u91 Z1591 91),Z5371,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,(R Z7083 u88 88),Z2404,Z2404⟩,⟨(R u57 Z3106 57),Z7700,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z1044,Z4204,Z1044,Z1044⟩,⟨(R u68 Z1860 68),Z5685,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2584,Z7161,Z2584,Z2584⟩,⟨Z3262,(R Z7813 u52 52),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3282,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1141 70),Z4288,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1894 101),Z5782,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2641,(R Z7219 u85 85),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3488,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z4560,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2100 121),(R Z6442 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2811,(R Z7388 u52 52),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z675 16),Z3712,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1518,Z5216,Z1518,Z1518⟩,⟨Z2276,(R Z6616 u52 52),Z2276,Z2276⟩,⟨(R u121 Z2943 121),(R Z7643 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z898,Z3882,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5515,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u16 Z2450 16),(R Z7105 u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3178,Z7738,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3304,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1199 u88 88),Z4364,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1934 101),Z5850,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2687,Z7249,Z2687,Z2687⟩⟩,⟨⟨Z498,Z3543,Z498,Z498⟩,⟨(R u27 Z1395 27),Z4620,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2147 108),(R Z6476 u88 88),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2858,Z7523,Z2858,Z2858⟩⟩,⟨⟨Z724,Z3754,Z724,Z724⟩,⟨Z1539,Z5264,Z1539,Z1539⟩,⟨Z2330,(R Z6698 u52 52),Z2330,Z2330⟩,⟨(R u121 Z2975 121),(R Z7662 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z933 u66 66),Z4088,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R u57 Z2493 57),Z7123,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3201,(R Z7772 u52 52),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3325,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u8 Z1220 8),Z4432,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1972 37),(R Z6154 u52 52),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2729 101),(R Z7289 u52 52),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3589,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z4688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2195 u44 44),Z6516,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2886,(R (R Z7573 u85 85) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z770,Z3811,Z770,Z770⟩,⟨(R u27 Z1560 27),Z5312,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2371,(R Z7055 u85 85),Z2371,Z2371⟩,⟨Z3052,(R (R Z7684 u52 52) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z989,Z4156,Z989,Z989⟩,⟨(R u108 Z1846 108),Z5596,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2568,Z7142,Z2568,Z2568⟩,⟨Z3236,Z7795,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3417,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1331,Z4496,Z1331,Z1331⟩,⟨(R u8 Z2027 8),(R Z6356 u88 88),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2778,(R Z7341 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z634,Z3635,Z634,Z634⟩,⟨(R Z1499 u85 85),Z4980,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u108 Z2260 108),Z6564,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2923 57),(R Z7607 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3854,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u91 Z1598 91),Z5402,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,Z7087,Z2414,Z2414⟩,⟨(R u57 Z3118 57),Z7704,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z1066,Z4220,Z1066,Z1066⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5716,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2588,Z7165,Z2588,Z2588⟩,⟨Z3266,(R Z7833 u52 52),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3290,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,Z4304,Z1151,Z1151⟩,⟨(R u101 Z1899 101),Z5799,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2674,(R Z7230 u88 88),Z2674,Z2674⟩⟩,⟨⟨Z472,Z3496,Z472,Z472⟩,⟨(R u91 Z1382 91),Z4572,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2112,(R Z6454 u88 88),Z2112,Z2112⟩,⟨Z2824,(R Z7501 u88 88),Z2824,Z2824⟩⟩,⟨⟨(R u16 Z683 16),Z3718,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1526,Z5230,Z1526,Z1526⟩,⟨(R u37 Z2291 37),Z6624,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),(R (R Z7648 u52 52) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z906,Z3886,Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5525,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2462 108),(R Z7109 u88 88),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3186,(R Z7744 u52 52),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3308,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z4384,Z1206,Z1206⟩,⟨(R u101 (R u70 Z1938 70) 101),(R Z6118 u85 85),(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2691,Z7257,Z2691,Z2691⟩⟩,⟨⟨(R Z507 u66 66),Z3563,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1399 27),Z4640,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2156 108),(R Z6484 u88 88),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2863,Z7540,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z728 16),Z3763,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1543,Z5270,Z1543,Z1543⟩,⟨Z2345,(R Z7040 u85 85),Z2345,Z2345⟩,⟨(R u121 Z2979 121),(R Z7666 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z941 27),Z4104,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1775,Z5562,Z1775,Z1775⟩,⟨(R u121 Z2525 121),Z7127,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3205,Z7782,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3337,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4448,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1986 101),(R Z6186 u88 88),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2740 101),Z7314,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z565,Z3599,Z565,Z565⟩,⟨Z1447,Z4704,Z1447,Z1447⟩,⟨(R u108 Z2203 108),Z6532,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2891,(R (R Z7577 u85 85) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z774 u80 80),Z3817,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1570 27),Z5331,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2379,Z7059,Z2379,Z2379⟩,⟨(R (R Z3077 u44 44) u52 52),Z7688,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4172,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u108 Z1852 108),Z5604,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2574,Z7147,Z2574,Z2574⟩,⟨Z3241,Z7805,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3432,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1351,Z4512,Z1351,Z1351⟩,⟨Z2032,Z6372,Z2032,Z2032⟩,⟨Z2786,Z7345,Z2786,Z2786⟩⟩,⟨⟨Z643,Z3656,Z643,Z643⟩,⟨Z1503,Z5062,Z1503,Z1503⟩,⟨(R u108 Z2264 108),Z6571,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2930 121),(R Z7611 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z800 16),Z3861,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨Z1621,Z5431,Z1621,Z1621⟩,⟨Z2427,Z7092,Z2427,Z2427⟩,⟨(R u121 Z3138 121),Z7709,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z1097,Z4240,Z1097,Z1097⟩,⟨(R u37 Z1878 37),Z5735,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2592,(R Z7169 u52 52),Z2592,Z2592⟩,⟨Z3270,(R Z7839 u52 52),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1164,Z4320,Z1164,Z1164⟩,⟨(R u37 Z1906 37),Z5825,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2678,(R Z7235 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z481,Z3515,Z481,Z481⟩,⟨(R u91 Z1387 91),Z4588,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2136,(R Z6460 u88 88),Z2136,Z2136⟩,⟨Z2837,(R Z7506 u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u70 Z702 70),Z3742,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1531,Z5237,Z1531,Z1531⟩,⟨(R u101 Z2311 101),(R Z6658 u52 52),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R Z7652 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z911,Z4056,Z911,Z911⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u108 Z2467 108),(R (R Z7114 u52 52) u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3193,(R Z7755 u52 52),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,Z4400,Z1210,Z1210⟩,⟨Z1958,(R Z6124 u88 88),Z1958,Z1958⟩,⟨Z2695,(R Z7268 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u27 Z518 27),Z3569,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z4656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2162,(R Z6488 u88 88),Z2162,Z2162⟩,⟨Z2873,Z7544,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z733 16),Z3782,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1547,Z5292,Z1547,Z1547⟩,⟨Z2352,Z7045,Z2352,Z2352⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7676 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4120,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,Z5571,Z1813,Z1813⟩,⟨Z2541,Z7132,Z2541,Z2541⟩,⟨Z3209,Z7786,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3384,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4464,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1996 101),Z6204,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2766,(R Z7332 u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u68 Z593 68),Z3604,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1469,Z4720,Z1469,Z1469⟩,⟨(R u108 Z2252 108),Z6539,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2899,(R Z7589 u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3825,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1584 91),Z5336,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2388,(R Z7064 u52 52),Z2388,Z2388⟩,⟨(R u108 Z3095 108),Z7695,(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u68 Z1029 68),Z4188,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1856,Z5636,Z1856,Z1856⟩,⟨Z2580,Z7151,Z2580,Z2580⟩,⟨Z3257,Z7809,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u16 (R u8 Z373 8) 16),Z3443,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1357,Z4528,Z1357,Z1357⟩,⟨(R Z2059 u72 72),(R (R Z6402 u85 85) u88 88),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2796,Z7362,Z2796,Z2796⟩⟩,⟨⟨(R Z665 u69 69),Z3668,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,Z5104,Z1507,Z1507⟩,⟨(R u108 Z2268 108),Z6590,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2934 121),(R Z7634 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z849 1),Z3866,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1636,Z5452,Z1636,Z1636⟩,⟨Z2434,(R Z7096 u85 85),Z2434,Z2434⟩,⟨(R u121 Z3149 121),(R Z7723 u52 52),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z1104,Z4256,Z1104,Z1104⟩,⟨(R u37 Z1882 37),Z5749,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2616 u52 52),(R Z7176 u88 88),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3274,(R Z7850 u52 52),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33532 ok33532)
