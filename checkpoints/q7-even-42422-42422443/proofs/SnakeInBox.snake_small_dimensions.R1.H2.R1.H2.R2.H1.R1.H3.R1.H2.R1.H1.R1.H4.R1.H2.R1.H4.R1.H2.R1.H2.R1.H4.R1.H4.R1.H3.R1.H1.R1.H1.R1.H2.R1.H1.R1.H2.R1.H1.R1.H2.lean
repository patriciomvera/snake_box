import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 1144006673658003496) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 8855274923874838855732) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255299691) (lf 120956211920916) (lf 8255299691) (lf 8255299691))) (node (node (lf 900803497552822404) (lf 3260753) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458745999) (lf 963877535526600768) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 7674566185375712411656) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202577) (lf 1441840) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 94568200896536) (lf 3825541145) (lf 3825541145)) (node (lf 1540282755446358038) (lf 8117234002149041668108) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8523849851) (lf 120957017227296) (lf 8523849851) (lf 8523849851))) (node (node (lf 52231030448159) (lf 1026927927625547800) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228341807) (lf 109964048269376) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612375) (lf 9445795892225754628108) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590849) (lf 8781641078763290329156) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 1116987274916986924) (lf 3288702989) (lf 3288702989)) (node (lf 1477224663142154248) (lf 9298240002412830916708) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13429788193594314408036) (lf 96766955749396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918828892453707914) (lf 3195229) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11215908654132681343016) (lf 1117002668079775816) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184723389923400) (lf 8781496930589865377800) (lf 184723389923400) (lf 184723389923400)) (node (lf 141303419347121) (lf 140750642741316) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428896601853558792) (lf 13087604776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705696443) (lf 125354795368476) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711852233) (lf 140746884644876) (lf 16711852233) (lf 16711852233)) (node (lf 2072701) (lf 8707746005082144538672) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 878297595318222876) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 138553901154406) (lf 1581121) (lf 1581121)) (node (lf 14832771233) (lf 129751902421006) (lf 14832771233) (lf 14832771233)) (node (lf 141304224686273) (lf 8707854103567829532742) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 7315234829) (lf 878307492533633076) (lf 7315234829) (lf 7315234829)) (node (lf 1695949) (lf 78074452492296) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 7674737328758622568468) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 3506535) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880044) (lf 1144030862913814612) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698586323) (lf 8707800026287440527368) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 1818718) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 14362894422) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 102265856147496) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070931) (lf 7231970430594467725324) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527069) (lf 8707863098672456384560) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12953329817) (lf 756691608145297438) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171361) (lf 8855211860285916020764) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162520133) (lf 103363622961166) (lf 59930162520133) (lf 59930162520133)) (node (lf 3383707) (lf 130855843250256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 864793392365174842) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832771277) (lf 9445399573259522048008) (lf 14832771277) (lf 14832771277)) (node (lf 132507192058031) (lf 130851816718356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (node (lf 1396149973103722518) (lf 1144039659006836836) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14832804051) (lf 78074720927756) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 103364830920736) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682637) (lf 711652313336627224) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472885) (lf 136350985551916) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353229) (lf 8781541968785162420236) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824415) (lf 130854501072956) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11342766243) (lf 1144001176099864606) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 9372026945722454507560) (lf 1630403) (lf 1630403)) (node (lf 61029808365639) (lf 8191345238716696985614) (lf 61029808365639) (lf 61029808365639)) (lf 3326223)))) (node (node (node (node (lf 1161964988953313284) (lf 3178789) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 101166412513416) (lf 878300894926897196) (lf 101166412513416) (lf 101166412513416)) (node (lf 127007083520135) (lf 8855301948771138011194) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 130851816718356) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502148) (lf 3391829) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410574) (lf 1116998270033264704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448519) (lf 8707583853505326350344) (lf 14027448519) (lf 14027448519)) (node (lf 70926084186161) (lf 107764756545596) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 125354526933016) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 9445399575458545303564) (lf 14967038151) (lf 14967038151)) (node (lf 8523833403) (lf 129753110380576) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 1116976279800709144) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 139650862661696) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 8191020979543525720078) (lf 1827037) (lf 1827037)) (node (lf 141304359002361) (lf 8781650085962545086532) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 892973) (lf 954858787842981934) (lf 892973) (lf 892973)) (node (lf 14027399367) (lf 9372081032898448162936) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314358828) (lf 7231970434992514236436) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1216014783430647814) (lf 3342685) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524526761) (lf 1144024269602144328) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 8191237149027105013768) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731837104) (lf 129755660517446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10268893333) (lf 13087653934) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349)) (node (lf 16711753881) (lf 7674566187574735667212) (lf 16711753881) (lf 16711753881)) (node (lf 70926889492541) (lf 108863462883376) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342732825) (lf 864776899690758172) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567473) (lf 138555109113976) (lf 70922862567473) (lf 70922862567473)) (node (lf 17248690337) (lf 87970459942926) (lf 17248690337) (lf 17248690337)) (node (lf 17249018049) (lf 8781650087062056714310) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3195197) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 954870335466537012) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679499) (lf 8781289765007005958152) (lf 1679499) (lf 1679499)) (node (lf 62129856929895) (lf 8707754996888236507156) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46730922074131) (lf 3244397) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094074901) (lf 1080981567642140758) (lf 4094074901) (lf 4094074901)) (node (lf 14698569875) (lf 8707854069482969071624) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 1933420) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477269) (lf 15436636262) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 117659019165736) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605909) (lf 8781496932788888633356) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 140749300564016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6778363945) (lf 864777999202385950) (lf 6778363945) (lf 6778363945)) (node (lf 141300197695665) (lf 7822284264148849655836) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 8191237152325639897102) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 129757136912476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 963872584167505978) (lf 7449468967) (lf 7449468967)) (node (lf 15906480325) (lf 107761266884616) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 9445804903823055896596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 1135033559263707238) (lf 1564839) (lf 1564839)) (node (lf 14832804037) (lf 7231763265011608305676) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 8117450185926272122912) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730829) (lf 783709907374686232) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 131953073193006) (lf 103915996946589) (lf 103915996946589)) (node (lf 52232909938719) (lf 8707800028486463782924) (lf 52232909938719) (lf 52232909938719)) (node (lf 1153061709118554302) (lf 8191246189211708604484) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 11745419427) (lf 864783496760524840) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 8855247897879028072492) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 8707863079980758712334) (lf 131407143526599) (lf 131407143526599)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 163831125229612) (lf 954870334929666092) (lf 163831125229612) (lf 163831125229612)) (node (lf 8486466154191170060422) (lf 9372026958916594040896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 7674566191972782178324) (lf 16846282987) (lf 16846282987))) (node (node (lf 147336437276676) (lf 3408215) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189365801) (lf 954873081494143048) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 7674638242969750470664) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132323012656) (lf 130854501072956) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429642887) (lf 13087473688) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 86871887822876) (lf 12953526425) (lf 12953526425)) (node (lf 14430150809) (lf 107761535320076) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 7231970450385677025328) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 1143997877564981272) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 138551887888456) (lf 12953575583) (lf 12953575583)) (node (lf 1827025) (lf 96766553096206) (lf 1827025) (lf 1827025)) (node (lf 17249067257) (lf 140750642741316) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 4094042157) (lf 1035935128356700206) (lf 4094042157) (lf 4094042157)) (node (lf 114912455598217) (lf 7231754255613330292744) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639781) (lf 8781496937186935144468) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 927828394254614662) (lf 3318163) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030849705) (lf 1026937276360065108) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 9445615746041636225032) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1704016) (lf 958563) (lf 958563))) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311931) (lf 105563719991326) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869907) (lf 8707583855704349605900) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672658419772) (lf 114361021104176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297071879269629976) (lf 963856091493089308) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 96716463925156082222497824) (lf 8855193843688383250456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13060772241828668530754) (lf 7305703364793423233038) (lf 13060772241828668530754) (lf 13060772241828668530754)) (node (lf 3195139) (lf 140750776959046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 129754184654988) (lf 1035926879670681652) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695883) (lf 7231790284410349322248) (lf 1695883) (lf 1695883)) (node (lf 62129856897071) (lf 114359142055956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 1135024766928781398) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995624981) (lf 8707863076682223829000) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131061) (lf 7231916398394055458848) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384602653) (lf 16644137080) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 138549740404776) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567303803656110108) (lf 107761535320076) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2089087) (lf 8117459208518689669180) (lf 2089087) (lf 2089087))) (node (node (lf 1315106070263595048) (lf 963857191004717086) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 9445602264933595480224) (lf 8412580075608140677150) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081079493) (lf 7674737325460087685134) (lf 134706081079493) (lf 134706081079493)) (node (lf 3260685) (lf 129757271130206) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740061028098481635332) (lf 3195211) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 1116994971498381370) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480269) (lf 122054918258696) (lf 15906480269) (lf 15906480269)) (node (lf 8855513644349823500462) (lf 114359947362336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 1144046259834699888) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 8707502790911056789516) (lf 14295802005) (lf 14295802005)) (node (lf 16443416757) (lf 8781532972581023940640) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282853224588) (lf 837753102903230488) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808194401697964) (lf 109963242962996) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12913288357382577569822) (lf 8781641047976964751372) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2105473) (lf 9445624786226239815748) (lf 2105473) (lf 2105473))) (node (node (lf 8486285992611741450374) (lf 963862688562855976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565910645915652) (lf 9297996777246626889772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127008761233574) (lf 140747018862606) (lf 127008761233574) (lf 127008761233574)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 163834346553390) (lf 1026927928967725100) (lf 163834346553390) (lf 163834346553390)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 7231916391796985692180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049477) (lf 3539287) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688745) (lf 1026930675532202056) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972559) (lf 8707655911099364409352) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363537) (lf 122058944790596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143619751945) (lf 10604339230) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 98966515908636) (lf 16711622809) (lf 16711622809)) (node (lf 14430052505) (lf 122055186694156) (lf 14430052505) (lf 14430052505)) (node (lf 17114816699) (lf 7674728336952530599984) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581619609750) (lf 756690508633669660) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325179) (lf 125358687682646) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 114358739402766) (lf 1810641) (lf 1810641)) (node (lf 141304224751857) (lf 8707800060372300988486) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 172037) (lf 3473719) (lf 172037) (lf 172037)) (node (lf 59927477755949) (lf 1116988374428614702) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 8190984947447971807240) (lf 745551) (lf 745551)) (node (lf 139104127590573) (lf 107762072190996) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1080980471888609364) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 108860778528776) (lf 6107619411) (lf 6107619411)) (node (lf 1666398940121808978) (lf 1802332) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 12416393365) (lf 13423370312) (lf 12416393365) (lf 12416393365)) (node (lf 33539064438813) (lf 138549069316126) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696389844770185298) (lf 8191147079233580695564) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067180221) (lf 120958090969136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10805829785) (lf 1116978478823964700) (lf 10805829785) (lf 10805829785)) (node (lf 106115691421857) (lf 9371756720948718764056) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 96766553096206) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 8781641085360360095824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 1116999922052169780) (lf 1433647) (lf 1433647)) (node (lf 1794187) (lf 8191020976244990836744) (lf 1794187) (lf 1794187)) (node (lf 110620845065368920025317422) (lf 122055723565076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980840616371656237074) (lf 3375473) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134152768102548) (lf 1080989267981631588) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327672045589) (lf 130851011411976) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852564565) (lf 8781442900588476366880) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 17046790270) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 105564659515436) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853205) (lf 7674737324360576057356) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893577273406) (lf 120958896275516) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1368103) (lf 1080950781316562974) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7084387486198430908456) (lf 581699) (lf 581699)) (node (lf 134155788370116) (lf 8781541969884674048014) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205152083657170948) (lf 3342667) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 900827140743299136) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747535) (lf 6493974564656153624584) (lf 7449747535) (lf 7449747535)) (node (lf 1974385) (lf 107763951239216) (lf 1974385) (lf 1974385))) (node (node (lf 1677910035) (lf 3539321) (lf 1677910035) (lf 1677910035)) (node (lf 8120639541) (lf 1144050657881211000) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206549) (lf 6936642381429482881036) (lf 134705007206549) (lf 134705007206549)) (node (lf 206716307144760) (lf 108862389141536) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 18144022421519) (lf 954846693215076376) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592315) (lf 105565599039546) (lf 4362592315) (lf 4362592315)) (node (lf 17114587351) (lf 129751768203276) (lf 17114587351) (lf 17114587351)) (node (lf 70927023808625) (lf 9445669822222513602628) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 3825606697) (lf 1080956278874701864) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 9298239971626505338924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 103364025614356) (lf 7449976939) (lf 7449976939)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 783720902490964012) (lf 101716705222793) (lf 101716705222793)) (node (lf 47833655336967) (lf 8855301945472603127860) (lf 47833655336967) (lf 47833655336967)) (node (lf 909419) (lf 122055723565076) (lf 909419) (lf 909419))) (node (node (lf 900812293645844612) (lf 3293521) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 1026926277485690944) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449862223) (lf 8117288043145546956808) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202545) (lf 129754184122416) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 98966247473176) (lf 8120639529) (lf 8120639529)) (node (lf 1540278906820018198) (lf 8191020978444014092300) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389615723) (lf 8707854082677108604960) (lf 8389615723) (lf 8389615723))) (node (node (lf 52228882882575) (lf 1035911486507892760) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 131954281152576) (lf 4228341791) (lf 4228341791)) (node (lf 122610245099679) (lf 81373390077966) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889525313) (lf 9445723865418042146884) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 878300895061114926) (lf 7315267629) (lf 7315267629)) (node (lf 114912455614661) (lf 9298276037806919712880) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429734148749317144620) (lf 8707655917696434176020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7527046286980775231620) (lf 3244381) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126824) (lf 1117002671837872200) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271052884099144) (lf 7305793433487435923464) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507057660081) (lf 120959567364166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330428900450345598984) (lf 11543863340) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 137451705696443) (lf 126454307012636) (lf 137451705696443) (lf 137451705696443)) (node (lf 2040009) (lf 6493974566855176880140) (lf 2040009) (lf 2040009)) (node (lf 68727732019293) (lf 8781532981377116962864) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18144022470681) (lf 810733704162213916) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356260897) (lf 136355548954736) (lf 35738356260897) (lf 35738356260897)) (node (lf 2105553) (lf 130851414065166) (lf 2105553) (lf 2105553)) (node (lf 17249050817) (lf 8781641079862801956934) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 900818890849321012) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 6936615357632695353352) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 8117459186528457113620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 115458788458643) (lf 3539303) (lf 115458788458643) (lf 115458788458643)) (node (lf 1080969475564880040) (lf 1144030866671910996) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916691) (lf 8781587002582412951560) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 129757271130206) (lf 2056403) (lf 2056403))) (node (node (lf 6789122479188201341064) (lf 15301959780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311925) (lf 105564391079976) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846151899) (lf 7305757406889440149516) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 8781650074967428808752) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 864779649745649816) (lf 783713205909569566) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557105825) (lf 8855247889082935050268) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693667) (lf 8781496933888400261134) (lf 7315693667) (lf 7315693667)) (node (lf 3178761) (lf 140751448047696) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 878307492936286266) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906513101) (lf 87970057289736) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735727) (lf 140747421515796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 3391859) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 1144039662764933220) (lf 1564857) (lf 1564857)) (node (lf 14295916741) (lf 5903597691702104670220) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 8781496943784004911136) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386137229) (lf 756688309610414104) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557073053) (lf 138550008840236) (lf 106115557073053) (lf 106115557073053)) (node (lf 16980353181) (lf 8117504218126684389388) (lf 16980353181) (lf 16980353181)) (node (lf 140204578824383) (lf 140750105870396) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11745435815) (lf 783718703467708456) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 1612349146651181094) (lf 120955809267726) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3358995)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 864785695783780396) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489772093634) (lf 9372026955618059157562) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 140747421515796) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155211) (lf 3490133) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 1116999922857476160) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966989007) (lf 8781370829800298774536) (lf 14966989007) (lf 14966989007)) (node (lf 62129722499121) (lf 108864268189756) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 136349643374616) (lf 12416622745) (lf 12416622745)) (node (lf 14430036119) (lf 87970325725196) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 130852622024736) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357582479) (lf 1116999920173121560) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 125357748158536) (lf 8523341855) (lf 8523341855)) (node (lf 14967087313) (lf 81373390077966) (lf 14967087313) (lf 14967087313)) (node (lf 141304359002353) (lf 9445732872617296904260) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 954870335063883822) (lf 4094009357) (lf 4094009357)) (node (lf 114912455614601) (lf 5239505895649074839560) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873125) (lf 7305757411287486660628) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1216014783430770703) (lf 3162463) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783085) (lf 963886877818667092) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948557) (lf 107761266884616) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367919390896) (lf 130855172161606) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954929289) (lf 12080734260) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026805) (lf 139648446742556) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117010369560772760) (lf 8117288045344570212364) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889361469) (lf 8707755012281399296048) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1297054836638056472) (lf 900805696709787676) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 70922862567457) (lf 139654620758136) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153043565163184288) (lf 8707583856803861233678) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 17248952513) (lf 9445732873716808532038) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 963869285632622644) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695939) (lf 81372987424776) (lf 1695939) (lf 1695939)) (node (lf 69826572574827) (lf 8781541973183208931348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801122323) (lf 3260781) (lf 46732801122323) (lf 46732801122323)) (node (lf 7852171285) (lf 1080981571400237142) (lf 7852171285) (lf 7852171285)) (node (lf 8043744303020015894674) (lf 8781641045777941495816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 1949806) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521685) (lf 16107266160) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570810909) (lf 125355600674856) (lf 68723570810909) (lf 68723570810909)) (node (lf 51133398294557) (lf 7305793435686459179020) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 7305793462074738245692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6778429481) (lf 900806796221415454) (lf 6778429481) (lf 6778429481)) (node (lf 141300197630113) (lf 8412580074508629049372) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315693637) (lf 107761669537806) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 130856648556636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 4228243471) (lf 1035930178205564986) (lf 4228243471) (lf 4228243471)) (node (lf 13758931085) (lf 108860778528776) (lf 13758931085) (lf 13758931085)) (node (lf 140203773255855) (lf 103364830920736) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564823) (lf 1135033563021803622) (lf 1564823) (lf 1564823)) (node (lf 16443482325) (lf 8117206980551277395980) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 8191237162221244547104) (lf 16980549813) (lf 16980549813))) (node (node (lf 846764701413179532) (lf 878297595049787416) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139100905971885) (lf 138550143057966) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 8191345237617185357836) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061709118423230) (lf 108864805060676) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15503515811) (lf 900827139132686376) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910847266882) (lf 9297969755648862617644) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143297191) (lf 8781650056275731136526) (lf 131407143297191) (lf 131407143297191)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 1138823) (lf 1138823)) (node (lf 163834346455084) (lf 963864887586111532) (lf 163834346455084) (lf 163834346455084)) (node (lf 8486466157489704943750) (lf 9298276011418640646208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 8117288049742616723476) (lf 1941613) (lf 1941613))) (node (node (lf 147337511018500) (lf 3424599) (lf 147337511018500) (lf 147337511018500)) (node (lf 35737416622125) (lf 954873085252239432) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714439) (lf 8117360100739585015816) (lf 16040714439) (lf 16040714439)) (node (lf 141303419363565) (lf 108864805060676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 10470121500) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 92369446043676) (lf 16711688377) (lf 16711688377)) (node (lf 1761481) (lf 108861046964236) (lf 1761481) (lf 1761481)) (node (lf 16980598971) (lf 103365904662576) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 1144021517937393688) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 139651399532616) (lf 17114341567) (lf 17114341567)) (node (lf 2105567) (lf 103363622961166) (lf 2105567) (lf 2105567)) (node (lf 17249067249) (lf 8117504250012521594950) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 3288702989) (lf 1080959577409585198) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 7305541231908302716936) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 7305793440084505690132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927837190347636870) (lf 3342687) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132504104607919) (lf 1035944471856726100) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 7674737322161552801800) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 129756331606096) (lf 958547) (lf 958547))) (node (node (lf 10805780629) (lf 12886040640) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 125354929586206) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255152219) (lf 7305703363693911605260) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658288700) (lf 8707800048277673082928) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297071879269613592) (lf 963877533110681628) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 96718788228421268288241712) (lf 9371702677753190219800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504023779) (lf 7674638246268285353998) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 8781713137456840015942) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 1080962875944468532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794243) (lf 7305577260705321746440) (lf 1794243) (lf 1794243)) (node (lf 69826572574767) (lf 8707800032884510294036) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524820) (lf 1144031962425442390) (lf 103366442524820) (lf 103366442524820)) (node (lf 46734814781461) (lf 8781650052977196253192) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 7305703374689027883040) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 16644595832) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 139649252048936) (lf 106115557187757) (lf 106115557187757)) (node (lf 1567320846287716380) (lf 8707745985290935238668) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70927023726687) (lf 108864268189756) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1315106069726691332) (lf 1026907585788018718) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 9445602264933327044768) (lf 8855301933377975222302) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260036) (lf 8191246159524894654478) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293453) (lf 130856782774366) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143286557491204) (lf 3244363) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 1135009370007896122) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1114120) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 120957017227296) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 1135043454868357240) (lf 4362543157) (lf 4362543157)) (node (lf 16443416725) (lf 8781289767206029213708) (lf 16443416725) (lf 16443416725)) (node (lf 2039929) (lf 9445615759235775758368) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651824268) (lf 864774700667502616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697948) (lf 125356405981236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913288357382309134366) (lf 122055186694156) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 70927023841401) (lf 8191291225207982391364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1384489) (lf 1026913083346157608) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 8855301941074556616748) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857387475110) (lf 8781713106670514438158) (lf 130857387475110) (lf 130857387475110)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 1035922481624170540) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8855464092651374805076) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662957) (lf 7305703368091958116372) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 774704907278172292) (lf 3490139) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 1026930679290298440) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714383) (lf 8781442887394336833544) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 1605700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 13087522846) (lf 31338296188937) (lf 31338296188937)) (node (lf 8254890043) (lf 102265050841116) (lf 8254890043) (lf 8254890043)) (node (lf 1745097) (lf 1146892) (lf 1745097) (lf 1745097)) (node (lf 16846250171) (lf 8117450194722365145136) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581619609742) (lf 774704907143184412) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 131955757547606) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 120955809267726) (lf 2105565) (lf 2105565)) (node (lf 17249050873) (lf 8781587036667273412678) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 1135002772938129454) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 76974940848136) (lf 876623) (lf 876623)) (node (lf 9298240007368016167116) (lf 8707745989688981749780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607913) (lf 1117009265149542484) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839151123) (lf 9445624753240890982408) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 129757136912476) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 14228217940) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570860077) (lf 94569274638376) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967087323) (lf 96766418878476) (lf 14967087323) (lf 14967087323)) (node (lf 141304224719085) (lf 8707854091473201627184) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12953329823) (lf 1116999920441557020) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 9150620972045170425880) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 8781442890692871716878) (lf 15772442787) (lf 15772442787)) (node (lf 3482023) (lf 122059750096976) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 4228259887) (lf 1135006071473012788) (lf 4228259887) (lf 4228259887)) (node (lf 1925259) (lf 81372987424776) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567638062) (lf 8707863083279293595668) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134153036538004) (lf 1117018061242564708) (lf 134153036538004) (lf 134153036538004)) (node (lf 64327135043605) (lf 140746616209416) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 7231970441589584003104) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521223348365) (lf 17047249022) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100906021021) (lf 109962706092076) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353243) (lf 8117459182130410602508) (lf 16980353243) (lf 16980353243)) (node (lf 141304358985967) (lf 8781641074365243818044) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3154452519) (lf 1080971123556745246) (lf 3154452519) (lf 3154452519)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 1099008066820260036) (lf 8191291195521168441358) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244303) (lf 140753327095916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3178833) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458762415) (lf 954868683447631936) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465167) (lf 6936696422425988169736) (lf 5436465167) (lf 5436465167)) (node (lf 70926084202605) (lf 114361021104176) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 1144052856904466556) (lf 4362543145) (lf 4362543145)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 8117504229121800667168) (lf 17249018041) (lf 17249018041))) (node (node (lf 52229017165847) (lf 954870333587488792) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592303) (lf 131953878499386) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 130851279847436) (lf 14967038111) (lf 14967038111)) (node (lf 70927023808577) (lf 8191345268403510935620) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3288670217) (lf 1080971124227833896) (lf 3288670217) (lf 3288670217)) (node (lf 8412670170696942895236) (lf 9372026947921477763116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 107762072190996) (lf 7315742819) (lf 7315742819)) (lf 3359007))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 155655) (lf 155655)) (node (lf 101166882300070) (lf 878297596391964716) (lf 101166882300070) (lf 101166882300070)) (node (lf 98530627489893313900199942) (lf 8855464075059188760628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876643) (lf 1212436) (lf 876643) (lf 876643))) (node (node (lf 7379454317793297612932) (lf 3342673) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1071961176731410598) (lf 1026927930309902400) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989263) (lf 8191075019440519381000) (lf 6375989263) (lf 6375989263)) (node (lf 62129856716849) (lf 130853695766576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 105563317338136) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755446259734) (lf 81373255860236) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8389615707) (lf 122056528871456) (lf 8389615707) (lf 8389615707))) (node (node (lf 52231030431759) (lf 1080947482781679640) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 136352327729216) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 6936642382528994508814) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926621089857) (lf 122058944790596) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1597603) (lf 3440943) (lf 1597603) (lf 1597603)) (node (lf 499757) (lf 837765197531136046) (lf 499757) (lf 499757)) (node (lf 13490512069) (lf 9372063014101892137072) (lf 13490512069) (lf 13490512069)) (node (lf 13429788193594314407980) (lf 8781442893991406600212) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678124) (lf 1135017070347386952) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 184725470322766) (lf 7674728314962298044424) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419117745) (lf 122059079008326) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10330428900450345582600) (lf 13087637548) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16778756283) (lf 131951865233436) (lf 16778756283) (lf 16778756283)) (node (lf 1646745) (lf 6936696424625011425292) (lf 1646745) (lf 1646745)) (node (lf 68727731888189) (lf 8117459201921619902512) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 35736342749213) (lf 878300893853155356) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222010401) (lf 138554572243056) (lf 35738222010401) (lf 35738222010401)) (node (lf 1712289) (lf 6936696425724523053070) (lf 1712289) (lf 1712289)) (node (lf 17249018097) (lf 122059079008326) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511117) (lf 900827139937992756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 7231763262812585050120) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 8191246162823429537812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863656) (lf 1026938372113596502) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698602707) (lf 8191345235418162102280) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 130856782774366) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 109962437656616) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021967399051474) (lf 8117414146134136815628) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104127525053) (lf 129754184122416) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15167963299) (lf 810734803673841694) (lf 15167963299) (lf 15167963299)) (node (lf 141300197728433) (lf 8855274910680699322396) (lf 141300197728433) (lf 141300197728433)) (node (lf 6778806341) (lf 7305793436785970806798) (lf 6778806341) (lf 6778806341)) (node (lf 3211529) (lf 122060555403356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 900827140340645946) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027432077) (lf 96766150443016) (lf 14027432077) (lf 14027432077)) (node (lf 131407411994799) (lf 8781713109969049321492) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1080990367493259366) (lf 1515687) (lf 1515687)) (node (lf 121510330785989) (lf 6493893502061884063756) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 7305793446681575456800) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572181645) (lf 774702708119928856) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472877) (lf 139649520484396) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298154428528259072156) (lf 8191291194421656813580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140203773386943) (lf 7674737355146901635140) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11342766215) (lf 810740301231980584) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 7084360466799689891884) (lf 1859779) (lf 1859779)) (node (lf 1612345298024710182) (lf 8781641049076476379150) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3391763)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 101166882300040) (lf 900827139401121836) (lf 101166882300040) (lf 101166882300040)) (node (lf 7896134315035445444742) (lf 9150666030031676768320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 6936696429023057936404) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 3539285) (lf 1171595) (lf 1171595)) (node (lf 1071961176664227982) (lf 1135012668542779456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730831) (lf 9445453616455050592264) (lf 16040730831) (lf 16040730831)) (node (lf 70926083956785) (lf 120958896275516) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671546503) (lf 3309953) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 138548666662936) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 96766418878476) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114833147) (lf 140748226822176) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014166282383) (lf 1134990678310223896) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575611) (lf 131954818023496) (lf 12953575611) (lf 12953575611)) (node (lf 17248805085) (lf 8707529813608332689422) (lf 17248805085) (lf 17248805085)) (node (lf 17249067261) (lf 129755526299716) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (node (lf 7315365933) (lf 1026927929101942830) (lf 7315365933) (lf 7315365933)) (node (lf 13490512009) (lf 76974940848136) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 8117414150532183326740) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105864873598982) (lf 3211615) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849709) (lf 963886881576763476) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 8707745983091911983112) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 120960238452816) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10805780631) (lf 13087703092) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026797) (lf 92369580261406) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 8191075021639542636556) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8781541988576371720240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625612834976808796184) (lf 954848892238331932) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862534689) (lf 139654889193596) (lf 70922862534689) (lf 70922862534689)) (node (lf 6913040483) (lf 8781370833098833657870) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700928) (lf 129755660517446) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1006706695) (lf 3326269) (lf 1006706695) (lf 1006706695)) (node (lf 103365905588364) (lf 1026919680415924276) (lf 103365905588364) (lf 103365905588364)) (node (lf 1794255) (lf 5903624711100845686792) (lf 1794255) (lf 1794255)) (node (lf 62129856929839) (lf 9445624759837960749076) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716799950966136852) (lf 1117010364661170262) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1744981) (lf 9445723832432693313544) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 2097280) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 16107044931) (lf 33537319477261) (lf 33537319477261)) (node (lf 95507501207548606221221916) (lf 131952670539816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725718556701) (lf 8117450174931155845132) (lf 68725718556701) (lf 68725718556701)) (node (lf 9335178535360133824700) (lf 107764756545596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6778429485) (lf 954849991749959710) (lf 6778429485) (lf 6778429485)) (node (lf 9445602264933595545776) (lf 7379562407478526738462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 8781532962685419290638) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 140752253354076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1080966174479351866) (lf 7449600047) (lf 7449600047)) (node (lf 15906611405) (lf 114358336749576) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 107762877497376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 1117024662070427760) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 8190993956846249820172) (lf 14832803989) (lf 14832803989)) (node (lf 16443547861) (lf 107762877497376) (lf 16443547861) (lf 16443547861))) (node (node (lf 990879889489035404) (lf 810731505138958360) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 139100905971869) (lf 102266661453876) (lf 139100905971869) (lf 139100905971869)) (node (lf 12913288357382577635406) (lf 120955675049996) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 1153061708313116862) (lf 8707755023276515573828) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15503581351) (lf 954855489308098600) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 7084387488397454164012) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130857387704518) (lf 129751902421006) (lf 130857387704518) (lf 130857387704518)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370924) (lf 963877534184423468) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646665) (lf 9372062987713613070400) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 87970862596116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 147337511141389) (lf 3473751) (lf 147337511141389) (lf 147337511141389)) (node (lf 62125695688749) (lf 963880280748900424) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893165199) (lf 8191147077034557440008) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107217) (lf 114362363281476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 10469531676) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 94568469331996) (lf 12416524441) (lf 12416524441)) (node (lf 2040023) (lf 114358605185036) (lf 2040023) (lf 2040023)) (node (lf 17114816747) (lf 8707709976285125509168) (lf 17114816747) (lf 17114816747))) (node (node (lf 855771900802154638) (lf 711654512359882780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325103) (lf 131955623329876) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 107761669537806) (lf 1826977) (lf 1826977)) (node (lf 141304358904001) (lf 8191291226307494019142) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 106501) (lf 3408183) (lf 106501) (lf 106501)) (node (lf 7315267629) (lf 1080959575597277230) (lf 7315267629) (lf 7315267629)) (node (lf 14027399305) (lf 7674476113383164837896) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823917) (lf 8117450179329202356244) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354310794) (lf 3514795) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 106114751766697) (lf 1035944475614822484) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107603027) (lf 8117459179931387346952) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 130855843250256) (lf 1007715) (lf 1007715))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504349) (lf 131951999451166) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087635) (lf 7674638245168773726220) (lf 6376087635) (lf 6376087635)) (node (lf 141304224768237) (lf 8781587024572645507120) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357631641) (lf 1035913685531148316) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241696) (lf 8855211858086892765208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772459235) (lf 8117360104038119899150) (lf 15772459235) (lf 15772459235)) (node (lf 3318163) (lf 9445795924111591833670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 129754989961356) (lf 1080971125033140276) (lf 129754989961356) (lf 129754989961356)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 69826438291503) (lf 8781587009179482718228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134153036562613) (lf 1035953271707844708) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045637) (lf 9445732839631948070920) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 96767761055776) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 16912572540) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 98967589650476) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788973043740) (lf 8781532961585907662860) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726655) (lf 8781541995173441486908) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1315106070263595012) (lf 1026927928028200990) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 9445602263833815416992) (lf 9372026940224896368670) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134156258156770) (lf 108861181181966) (lf 134156258156770) (lf 134156258156770)) (node (lf 3326221) (lf 140752387571806) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152082650513412) (lf 3260747) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524477583) (lf 1144016569262653498) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465223) (lf 129751499767816) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 1310752) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309060) (lf 3473785) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 1135043458626453624) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 81373255860236) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716776947828) (lf 8117459193125526880288) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 8117414157133615890572) (lf 878307490654584856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9298023808193998979228) (lf 131953475846196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587355) (lf 8707863078881247084556) (lf 17114587355) (lf 17114587355)) (node (lf 70927023841393) (lf 114362363281476) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3288670247) (lf 1026927928699289640) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172896167502018) (lf 9298023798844391161900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 87970862596116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 401453) (lf 1035935128222482476) (lf 401453) (lf 401453)) (node (lf 44535120437257) (lf 9372026969911710318676) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 8117360107336654782484) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095354028164) (lf 3539291) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 1035937878545055816) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 7231970428395444469768) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 129755526299716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330320810210796666888) (lf 11275427880) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1414197357364871227) (lf 105563585773596) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 2040021) (lf 129751768203276) (lf 2040021) (lf 2040021)) (node (lf 16846119099) (lf 8191237171017337569328) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843072142) (lf 878296495806578716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 131956697071716) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 122055320911886) (lf 1810593) (lf 1810593)) (node (lf 141304224751809) (lf 8191345269503022563398) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 565253) (lf 3522871) (lf 565253) (lf 565253)) (node (lf 4094009357) (lf 878304193998700596) (lf 4094009357) (lf 4094009357)) (node (lf 876635) (lf 8781280757807751200776) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 8781532965983954173972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1234031379352813587) (lf 3424615) (lf 1234031379352813587) (lf 1234031379352813587)) (node (lf 8855301943827497320616) (lf 1135023663659057236) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586579) (lf 8191291192222633558024) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 130856648556636) (lf 2007267) (lf 2007267))) (node (node (lf 10805780617) (lf 14228676692) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860061) (lf 95668786282536) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853203) (lf 8707655913298387664908) (lf 14832853203) (lf 14832853203)) (node (lf 141304224653533) (lf 8781641067768174051376) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805813401) (lf 1134992877333479452) (lf 10805813401) (lf 10805813401)) (node (lf 141300197744817) (lf 9372026936926361485336) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 7231970431693979353102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 8781650092559614853200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 3288719375) (lf 1135014320561684532) (lf 3288719375) (lf 3288719375)) (node (lf 8634058124478226382986) (lf 8707529810309797806088) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110621361578709332299202606) (lf 9445732846229017837588) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86321931657363) (lf 3457393) (lf 86321931657363) (lf 86321931657363)) (node (lf 466967) (lf 1117018065000661092) (lf 466967) (lf 466967)) (node (lf 12544308438262509879316) (lf 9445804897225986129928) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852433461) (lf 7305757417884556427296) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638229) (lf 702645114081869848) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557138605) (lf 125355869110316) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053766813) (lf 108861046964236) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887647) (lf 122058407919676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6912548903) (lf 1116979578335592478) (lf 6912548903) (lf 6912548903)) (node (lf 811075) (lf 9298023796645367906344) (lf 811075) (lf 811075)) (node (lf 134156258156740) (lf 114358739402766) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260687) (lf 140753461313646) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 954870336271843392) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 7231844327605877866504) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 120958090969136) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 85772107743256) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 7305577262904345001996) (lf 1761367) (lf 1761367)) (node (lf 140754200461496) (lf 8191291205416773091360) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 34636831121423) (lf 963853892469833752) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592287) (lf 136351925076026) (lf 4362592287) (lf 4362592287)) (node (lf 17114587343) (lf 140746884644876) (lf 17114587343) (lf 17114587343)) (node (lf 70927023743041) (lf 120959433146436) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3825541129) (lf 1134999474403246120) (lf 3825541129) (lf 3825541129)) (node (lf 8412670172895966150788) (lf 8855301942174068244526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8255283307) (lf 108861583835156) (lf 8255283307) (lf 8255283307)) (lf 3440927))))) (node (node (node (node (node (lf 548871) (lf 3326241) (lf 548871) (lf 548871)) (node (lf 96768366002312) (lf 810742500255236140) (lf 96768366002312) (lf 96768366002312)) (node (lf 98531217785703672605851654) (lf 9372026952319524274228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007723) (lf 129752305074196) (lf 1007723) (lf 1007723))) (node (node (lf 900812294652502150) (lf 3375445) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953480082833550) (lf 1035933476740448320) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731087) (lf 87970057289736) (lf 7449731087) (lf 7449731087)) (node (lf 70926084186193) (lf 140749300564016) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 109961363914776) (lf 12953526453) (lf 12953526453)) (node (lf 14430134471) (lf 8781316788803793485836) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 8707863089876363362336) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613844549654) (lf 1080971123154092056) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4228243487) (lf 138551351017536) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 7231790287708884205582) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238152966208) (lf 8707863109667572662340) (lf 14167680482238152966208) (lf 14167680482238152966208)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 368653) (lf 864786795295408174) (lf 368653) (lf 368653)) (node (lf 110514274869385) (lf 9372081028500401651824) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590572) (lf 9445525680646158417940) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1216014782356905990) (lf 3293533) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333661736) (lf 1144024265844047944) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 184725470322760) (lf 8117450172732132589576) (lf 184725470322760) (lf 184725470322760)) (node (lf 1153054011731837136) (lf 1622086) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84122774184073) (lf 11678081070) (lf 84122774184073) (lf 84122774184073)) (node (lf 16778772667) (lf 136349911810076) (lf 16778772667) (lf 16778772667)) (node (lf 2039961) (lf 7231844329804901122060) (lf 2039961) (lf 2039961)) (node (lf 70926889492573) (lf 8191246178216592326704) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342749209) (lf 837755301926486044) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 139654083887216) (lf 35738221944865) (lf 35738221944865)) (node (lf 2105505) (lf 8117288046444081840142) (lf 2105505) (lf 2105505)) (node (lf 141303956250817) (lf 8707863110767084290118) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 954862086377865268) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 78074452492296) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 108861583835156) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 3195245) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 1026938375871692886) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 120955406614536) (lf 14430134419) (lf 14430134419)) (node (lf 137455329886418) (lf 140752387571806) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 18143888187405) (lf 15436177510) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 116559507521576) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 130853695766576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3557138473) (lf 837756401438113822) (lf 3557138473) (lf 3557138473)) (node (lf 106115288670369) (lf 7379562406379015110684) (lf 106115288670369) (lf 106115288670369)) (node (lf 64328745918533) (lf 8117450176030667472910) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227913) (lf 8781650099156684619868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 954865384912748602) (lf 3154436111) (lf 3154436111)) (node (lf 14832738501) (lf 103363220307976) (lf 14832738501) (lf 14832738501)) (node (lf 140203773485231) (lf 9445795896623801139220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 1117019160754192486) (lf 1515671) (lf 1515671)) (node (lf 121510330785941) (lf 6936615359831718608908) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 7674728328156437577760) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730837) (lf 878296495538143256) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472861) (lf 105564793733166) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911)) (node (lf 1153061709118554334) (lf 8117459212916736180292) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 15503532199) (lf 837761898996252712) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 1612349146650951718) (lf 122055320911886) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3522835)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 3959808045) (lf 954857688331354156) (lf 3959808045) (lf 3959808045)) (node (lf 8486430125394151096454) (lf 9298239982621621616704) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 7231844334202947633172) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1144019867797536832) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 7305703361494888349704) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510795824) (lf 1540156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429708439) (lf 10201686040) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 139648178307096) (lf 12953526441) (lf 12953526441)) (node (lf 1761493) (lf 103363488743436) (lf 1761493) (lf 1761493)) (node (lf 16980599019) (lf 8781713116566119088160) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326799) (lf 1135014318682636312) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575599) (lf 136352864600136) (lf 12953575599) (lf 12953575599)) (node (lf 14967087265) (lf 8781316789903305113614) (lf 14967087265) (lf 14967087265)) (node (lf 141304359002305) (lf 130855037943876) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (node (lf 7315234829) (lf 1035923581135798318) (lf 7315234829) (lf 7315234829)) (node (lf 14027399365) (lf 5903588682303826657288) (lf 14027399365) (lf 14027399365)) (node (lf 132507057873069) (lf 103364025614356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 3277151) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783081) (lf 1026937272601968724) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080978823360118984) (lf 8781532959386884407304) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011597390000) (lf 122059750096976) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10268893321) (lf 12483387450) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 95668115193886) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376104027) (lf 87970325725196) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 8191291214212866113584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297071879269629980) (lf 954870333855924252) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 70922862469153) (lf 8486258962213521129496) (lf 70922862469153) (lf 70922862469153)) (node (lf 7181475939) (lf 7231916388498450808846) (lf 7181475939) (lf 7181475939)) (node (lf 3162371) (lf 130855172161606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 129754989985965) (lf 1026927929504596020) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925327) (lf 6493920521460625080328) (lf 1925327) (lf 1925327)) (node (lf 69826572574823) (lf 8117504222524730900500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 1135024763170685014) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 122054918258696) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 130857722298476) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129505521677) (lf 16107724912) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714830349899516968988) (lf 136350717116456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1567320846287716436) (lf 8191237151226128269324) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445872510601273245884) (lf 8781532987974186729532) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1315079681447624708) (lf 954870333990141982) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 9445602264933595545760) (lf 7822284265248361283614) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307497681093) (lf 9445615749340171108366) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244301) (lf 8781713149551467921500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468943) (lf 1080971125435793466) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 120955406614536) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017710) (lf 108862389141536) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465954029718) (lf 1135039060579942512) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443416773) (lf 78074720927756) (lf 16443416773) (lf 16443416773)) (node (lf 16443547829) (lf 8707745996286051516448) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853224596) (lf 878300893584719896) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100905906333) (lf 105565196386356) (lf 139100905906333) (lf 139100905906333)) (node (lf 12913148743045081579550) (lf 8707854071681992327180) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1148555359906676926) (lf 8781541999571487998020) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15503515783) (lf 954870334661230632) (lf 15503515783) (lf 15503515783)) (node (lf 11953940559313576148996) (lf 8855274919476792344620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130857387704486) (lf 130851414065166) (lf 130857387704486) (lf 130857387704486)) (lf 3326229)))) (node (node (node (node (lf 1335431) (lf 3457321) (lf 1335431) (lf 1335431)) (node (lf 163834346553388) (lf 1026915282369413164) (lf 163834346553388) (lf 163834346553388)) (node (lf 44535120453701) (lf 9372081002112122585152) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 8707583860102396117012) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1206988891270258692) (lf 3490135) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416622121) (lf 963880284506996808) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040845519) (lf 96766150443016) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107185) (lf 120959433146436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143619768329) (lf 13087506460) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622825) (lf 95667980976156) (lf 16711622825) (lf 16711622825)) (node (lf 1761433) (lf 120955675049996) (lf 1761433) (lf 1761433)) (node (lf 17114816731) (lf 7305793455477668479024) (lf 17114816731) (lf 17114816731))) (node (node (lf 999887088878010510) (lf 878288799225069596) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819325087) (lf 138552693194836) (lf 12819325087) (lf 12819325087)) (node (lf 17248805073) (lf 108861181181966) (lf 17248805073) (lf 17248805073)) (node (lf 17249067201) (lf 114362497499206) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 1080971124630487086) (lf 33538393350157) (lf 33538393350157)) (node (lf 936859236700815496) (lf 8117197971152999383048) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104396091565) (lf 8191237155624174780436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842271574514024582) (lf 3309923) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 132503030833321) (lf 1080980468130512980) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933395) (lf 8191246156226359771144) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 122060555403356) (lf 811091) (lf 811091))) (node (node (lf 10268876937) (lf 13422911560) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860085) (lf 136350046027806) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255168603) (lf 8117360102938608271372) (lf 8255168603) (lf 8255168603)) (node (lf 139105067180253) (lf 8191345257408394657840) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805829789) (lf 1080949681804935196) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421873) (lf 9371720692151699734552) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772475619) (lf 8191147080333092323342) (lf 15772475619) (lf 15772475619)) (node (lf 3416479) (lf 120960238452816) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 1116991672963498036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 8117233999950018412552) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332567834702) (lf 120956211920916) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675520925844) (lf 1080989264223535204) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995510293) (lf 129751499767816) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 8707655924293503942688) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 16913031292) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399599773) (lf 102266124582956) (lf 103916399599773) (lf 103916399599773)) (node (lf 1567320846287667228) (lf 9445615748240659480588) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 14093889002893577404478) (lf 114361826410556) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 10773348927599370633220) (lf 1035914785042776094) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 565315) (lf 7084360464600666636328) (lf 565315) (lf 565315)) (node (lf 129757741859012) (lf 8707754993589701623822) (lf 129757741859012) (lf 129757741859012)) (node (lf 3162383) (lf 8781713150650979549278) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152083657170950) (lf 3293515) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403519221927) (lf 900825487919087680) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376005711) (lf 130851011411976) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 129753110380576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1144050654123114616) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 5903624713299868942348) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693423836756607032) (lf 8191246169420499304480) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1302559) (lf 900827138058944536) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 8781650055176219508748) (lf 14967070879) (lf 14967070879)) (node (lf 70927023841345) (lf 8707800059272789360708) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 2751782921) (lf 1035920282600914984) (lf 2751782921) (lf 2751782921)) (node (lf 7822338331541218279556) (lf 9150666019036560490540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 96766955749396) (lf 1925227) (lf 1925227)) (lf 3490073)))) (node (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 4094042157) (lf 1080958477897957420) (lf 4094042157) (lf 4094042157)) (node (lf 1477224663142154308) (lf 9372026971011221946454) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 68726792429613) (lf 8191147083631627206676) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3178845) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446953) (lf 1080973874818842696) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884099144) (lf 103363220307976) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 141303419347153) (lf 130855037943876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428900450345598996) (lf 11274838056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12752224443) (lf 109961632350236) (lf 12752224443) (lf 12752224443)) (node (lf 1745049) (lf 130851279847436) (lf 1745049) (lf 1745049)) (node (lf 9372081034554964132026) (lf 107763951239216) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552427150) (lf 783712106397941788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325151) (lf 138553766936676) (lf 17114325151) (lf 17114325151)) (node (lf 17248788689) (lf 1163278) (lf 17248788689) (lf 17248788689)) (node (lf 17249050865) (lf 120959567364166) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 864790093830291508) (lf 7315365933) (lf 7315365933)) (node (lf 1486246157188972610) (lf 9445363544462503018504) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 9445615752638705991700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1135023667417153620) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 114358336749576) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 140752253354076) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 14362435670) (lf 12416458905) (lf 12416458905)) (node (lf 35738221977645) (lf 98967321215016) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846135515) (lf 8781442889593360089100) (lf 16846135515) (lf 16846135515)) (node (lf 141304224653501) (lf 122057602613296) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12953329821) (lf 1144000076588236828) (lf 12953329821) (lf 12953329821)) (node (lf 106115557171377) (lf 7084261378811794538524) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8117414147233648443406) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 129756331606096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 7449485359) (lf 1144013270727770164) (lf 7449485359) (lf 7449485359)) (node (lf 14027432133) (lf 8781316786604770230280) (lf 14027432133) (lf 14027432133)) (node (lf 140203907735783) (lf 129752305074196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 516119) (lf 1135032463510175844) (lf 516119) (lf 516119)) (node (lf 12544308434414017740820) (lf 5460875833932270125068) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980582645) (lf 8117414157129253093408) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638221) (lf 878287699444989976) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138589) (lf 131952938975276) (lf 106115557138589) (lf 106115557138589)) (node (lf 16980353237) (lf 8707754992490189996044) (lf 16980353237) (lf 16980353237)) (node (lf 141304358887615) (lf 129754989428796) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6912598055) (lf 1134993976845107230) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 9150666016837537234984) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 8781587005880947834894) (lf 1892455) (lf 1892455)) (lf 3293455))) (node (node (node (lf 756688309476966532) (lf 3244369) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384938639) (lf 963875882702389312) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 122057602613296) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838659603) (lf 3375485) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 92369177608216) (lf 8120705081) (lf 8120705081)) (node (lf 1540282755446358086) (lf 7674512144379207122956) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 2056315) (lf 114359947362336) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 1026904287253135384) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 138550948364346) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 8781713105571002810380) (lf 17114587295) (lf 17114587295)) (node (lf 70926889590897) (lf 8707854102468317904964) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10920724719606218145800) (lf 1135014319756378152) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 114359142055956) (lf 893035) (lf 893035)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p31739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c170883310721f043dd88ed117e432286ad0d5063128ee04681d903ba076c5748a3b0cbe0e7414648178606205a873c31921af25543c0893286bb0d74491831921ae435255ecabd0efe2ada86bd0d7217a249a872c0cf20f1435e1c983c121a7083c4974a53811a15fc0cb43c18e320c9a1aec90f21a60d741b1832906320c141e08a530da2296c06682cd105e1edc477894b21ae247252dc9bd0efe26da529ca5b0efe294a1e0c00d00360d741b180eb06a60e4c04590bd057224741e083d3033e437c4e289a321c7068c870d0b120f1437e18286d120d2267c4d3899503b60e0407d90dd85c220cc86dc7c1219723b437c5069819a41e21e0c00d003603ac1c98013078216540dd876d00fe432c17789131256044c0668c4b0a2641a2869d0d30631436607e80fb13a1434e86990d4a1af0c0c3bf8a5b0da21be286ac9550efe252a869c08b05720932868c6370e9d161607e80fb159e16144ef50cf90aa433647988f0a17b023415990bca1970074009865f0cc607c2864c6f90d62178a863c01b001a1c343a486e90dd603c2862c6e70e91430e83988f6a183071c49550bf85f21b4485c50bd8cc60a1a40bc1ff0df2205c46f88f4a1770c1c16b50b9859a20bc85bc7b711de1be285ad09911dd42ce19a8e2e83370e440ca4197832e0bac0cd50b19ce605546855079811641e470050af83561f34401c8fd10052bce37386330ba61b043a34585873e16121a5c9b914ae42bc1a5833515e542be4dc8a57003600344c480eb019a37e2856c6eb0e91215e44c83b10f7e215a855c00d0026020a3fac3b10fea048a854c38d063d429e37883610abe1d222c2c08d021e1612852c3070de22aaa18cc31912a12aae1b082d494a301fc21b43198a3a0c645558a511239428e7ef8895912a237c45f4a51a126291c27e84510892007c009800d0a4e148c042840d07ee25b4521806f15662944850909714994286370909b05ca1bf284bc3e91955424e372830d0df90c6648e801b0026003416383190dfa1b8437185270a4603c40429093039625fc84b8a98a107420c41847f392021fca18cc523063123863e088e10d71427e83187f08633147418c509b8b6617c2559c40119710c665558013001a0c640428313123a0b1c00d80f11566243a429c85321332404417419f85ce0b8c04681950b2a067a559c01f09fa1144009840d05ca0b8c17a80fd21322a4453d806f1566426c09187f10f8220cc170837f06f20df45608a67139a15fc84ec7190ed5426e17382e3011a06840d3819513992ace0ee81db156628a42f9908d0cd22adc3be8ac0a13303448478936a1231f0441982e09557247400d8013001a424437e8319061a147428a852301e22aac525897d152a021484b481591e6205284bc0d1211d425648388b8a1231b9484885151495424628a9090a127072c55750918dc224740e58ac4a11f01bc62d5015823e0b8480a87f0a11b07b433085f2a1170ec43fac7f511e62152844c6df0df9237646f88dca10f053c6fa508586ce05c2841cfdf0f7e230a840c6ef05b141fe045801b001a0d7c078816c90a321441d8507d8a4e254283dc70d0e8e091c3a450799bea41de0a78cf4a0eb10042f350738f7a1fda579caf3184a29c22c2c585033d41c638c86c6940f281c0e481c71499281e50b81cb140d41be037890ea0db04dc042506b844e08a469e4fed8e323fb2834c06f126d419e45c89070fe141962ff8624a0c7241c44742898e1a1da2143c28705d20a223f6c8d30fd91d3e3a786bb0e95309638983248e9b1b9c3a685dd8d8217522ebc1eb0b7217ba1eac5d70d7a17721e8c3d505c60f42611c2e305d20822606cc0d18461ddc612506182c2011c04e505f8f2e41761c9876aa0b7056c82b505981ce415e045804501390ef61e483bd05dd4156284840c9193232442fc8eb10bd414e17483cc9fd711bc0228165013920960238fea84e709cc170882511e620da207c3e1081d4146045804708d6027a106c1e70be5081e10382e50419413e04680b2a09b07b4825c5b30bdd412601a823301260a8c3e688fd1051411e04680b10166020c040810f07360c547f7457b88ca022c24483e100ce1034013809d1fe602c4084839b0af641160db81989ff3022c7fc504391f620623d9c0930f9e1ecc42f83eea083154c81fc7d1207b234c452503b87ae172c1f7503987ae172c01e83ee904318240e281eb03d219c23dac7b5104140de304845ca06b00f41eb83ef03aa40ce431880f9162203a818c5410d8d40be34a86090c7d206e47e881aa05b0994054502ba00220227fecffd103540a624784aea04f00d47fb8092a04b00f40fd84192047014c03a50218c06097c109501f862a081280ec50120371ae444890199202238a433c8fb10cd405e2ff8622905b0b844169015920e20ca809c2590cf20afa808c1190355403e40c88fb0f95403602c80a8a017118c34a9009891a12ba071c39f0e1a038a803c0a9200b10ec10950038f96400647d87d69fff04ac1774ffd91fa1f627fdc8cd11621f4a7fcc465013d3fde0e98ff58f9e2036475880c9fe7123c0594ff189661402071c57f0f1a1daa06ec0dd01c6009a7f7c1e705dd3fb61cc832686470e6438c83229fd711ac1fc4fe98cd23f9e0f685f49fcb079c2f74fe380d2104a7f0c2f306560eca7efc5ad0bc5) (ReplayFast.packedGroup 6 0x1acc075474b8ac606fc4b246b392ba006c006874b037e1aca3a5c95d003600344be86b3a14a03b20cdc319060a257400d800d0d6625fc4be819b018a03ac076812106c20c1c28783cf072243620cdc95d06320c14359897f12fa02344b8874b024203dc07d88bf0336265245fc08d0026003483c8c4b0b1202140cb851321b11d2e4ae8319060a1acc4bf897d011a022c4c1819f032e0e442c48195079e03dc1b288bf02461d2c4c6c147130b052c68b474b8e96268a4c1c305122603344e280fb0346048a4bfc1a1037e06ec0928123018a03ec4b88995019a2712359c319060a1fdc3de88f70d6625e636786f892d3068c6fa46b392ba1acc4b4897912fb158c4b249798036004c00680ed135a25c452380cd00fe312a4b8c361060e1bac16b49698026003428d808518e5259604590848f732574045801b001a27b42af88bf214a05c43dc46b392ba0624359831892c71de44ac46b38fee1ef447b87f10f82223c18289630df206ec0df801b001a1acc36486d112ca03b452383612175259628790a521b22714525856b0a01258e5608961214a1b4452f49618fee1ef447b86f892bb24cc0c4831911e31dec4ac46698116006c00680ed01e20db40b8435d811605b43bd8991137e06a4870432f80360034076808d032e26a453d89730ff627220c4c319003600341ae870d03120cbc2ce85890ac6157c529905f01da0b6433489a914f625cc3fdc1a30b0919a600d800d01da1e144c289b70ff62ada197c31906ba0624045832f0b2a0ec4334896313d20e4c45f90c7079e05c4183899920d2279245fc963003600341b383610f7326644f280eb20d119a618c835d03120cbc2ca857f0ace15e41d8866905b225cc42a87b9218d2156045816d21c626a23dcc97301161ee451f836d06d626a450581a31067089c68547b98036003416381c701d60dbc50546698e1a006c00687b921b219a23dcc70d0726022c3dc90c7079e05c43a4830712ba1ba44b6907901a625e23dcc36106ca25b40e389648cd319a437490a70e920d9c1b280eb125641a43a5c1c7133519a638683930ed2191c1e08303003600343dc836706c203b42f3874b0da241a433488bf13691ee61c9870d0116431c1e781710e920c1c36486f911da1f0444785e720d226b47f889b08e97022c0b6836121be179e52390e513450ec63c2894a865f1c3482f876b06ee0e641cf839d05b20ec419789730f0a26121d8c9e90f0a27e2197c0fb060a0cbc37387470c720ec43c28a6d1466083c50f43b194c2289c1078a0a865f0ec43c28a27065e2a0a1d8ca3315ae0cbe0ed86cd21b90b664e4878513b106263868189034216742ca905f0ed61d9c1bb839f073a191c32f82d907620cbc2f386eb0dce27044e281cb13a50ec64b1897312d225e44c1830303b60a5c36786f911da23c43e087b9117221547ef83b112fe0ca4319874e8bcf167416c864703420c1407d832f0dd61b9c2f389e313da27dc4f989e501a2077c2d6811f20ce178a2f3c6eb0bce1d2c0e1836f2182248a2f3c6e70dd618dc503432f85b2116c22c8449003e007400d8013001a1d1c31983fd0b7a1b1c2658513010a24dc48e893b128601bc84b42d988a2007c009800d0a36143c042840d126e24fc48e890f128e01bc55941898e1a004c0068a530bce062436486cd0d9e1b4416c87470c662a0c4f989d312fe2abc0d3851b010a2a640378c6285b31c3400d800d0b12158c2af876b01da291c17182d88313179c529870d003600340c485890ac6157c3b580ed06ee0e641ce8833065e25cc4b0895d1073069473a432f865e27244e6899503521612197c32f034e068c4d4432f81f637d44b8832f1072033c53d4971934e033c533432f81f620e419780cf019a39ac5148a4706d6083c50748398606267c0ed90dc9067006c00680ed12c627a44e0899913da1fee0d38585819e37d20c4c5e714a61c34379858506ee0e743b287670ace15e441c896313d2278c4e0830521b2069c86d87fb1066062413382e090731c3437985850eca1d9c2bc839d06ee294c18186f911da1f04419883912c225a44be81db02020b8241cc70d0ece15e452990d910711d96175870d08a2004c3b2865f0b5612b434a840f0e8e1afc374850d0a5520e6181839d06ee1be447687c110660b840ed89268b0b179c529870d07821da43b586470cbe198c2b385790b0a0c1486c883913d2279c4f189c113ee0de40d381df05c220dc3dc87fd030d179e529870d20be16242f3891d20be15e485e83930782159c3b4865f0b0a43641828647107322fc517883914d522fe0ee86f911da1f04419888f11720b842f186b70a0229a41c189d09073076c1c090dc8f77241c47645e78d921b3436887490e8e0d843198a4c8b0b258c4b0896912e225f418181db07020404170883310761f043de88ed112e1be4359850086bb0c64873839306ba0f042ce858914a6417c3b686c30c8e435485e865f0b0a1b2c3dd896312c225a44c189710606076c1c086f911da1f0441988b905c2179c07b810107fe14344be47bb917e27044e189d7138e1eec0ed83810f8220e445c80f721b2179c1ff850c917f03ec45f89e7144a0e1c41c48bf81f60c141c1883913c627dc0ef90dc90730c143dd87c110660b840ee81db145d1eee18290ca8b0b27f44c68585147629cc4ef8ae90606)) (q (ReplayFast.packedGroup 6 0x346c0a78eb8865f146c2928973065e16242ca866910a90cbe28d801f0036116428984cb0a4a1c3422d84490ed626dc17486c70b6628942ce8563065d1fee07b8459003e006c3c28a0f0e1a3fb44de8a7106f220e428d85250a262aec4c48acd09960bf407e84b314261dac4db82e9073e0e744ee8a39034e1fec14d86bd0dd617c452b83ff0656215c2814a13811616242ca866914251fee4de898915761c3422d8449003600343b589b705c60ba436385b3144a16742b189b901da1fea512c70d14761d1a41cc9bd0e1a116c2248a2503ce20e42ce85950ed60b8c5178747146628ee31f907b040928ce228801f002616cc84d86c70a0e1032517caa10892007c00686e90dce2aec1fb8adb14530fa474d4839944a1c34228801f0036004c0068a5313ba20e482a840d1402143c28b85070bd22aec4c486c7034e1bac52b80f101a237d241cc5f121361af45148839137128a622d84490116158c0b8874706de18fa512c9b70af2004c228840f15422b9c56684011d4d284e0c48a12936f1c3422d8451136d287e2bc876b05d61432509c16d1371283e3be878501ee26f457b4a0783c60abc14149fd802600344fcc13d010127c615d830f12d20f4a4f6c6c70c6616f24f2c39107a5278e1ce866303c60a32361c6c30e91271e18489c18dd60b524dec317211126de3b58a01136b0e74338499985d20b8c1054983861e0e4c15d83cc92d30ba41024965862e1bf24b0c6cf1fe21be43dd888e92bb1a5c3a348bf82023fc2418ca5f01a62b0218cc1591c5d0b660ab8d168337112400f800d0a2214641fb41898f7241e207bc1890632022c07b81bd05b205b42b188310336435a418c92b011605ac48e90d706c6071c49142d9837a145c28f80c501ca0b6436786d1148d0b6616c883113da27c44f284b3216e221e045882f11120b3426e83290a8e05c2418c2d9125620c444383292171221e04581710a8e158c0e381cb1306022c5678a13158a1dfc12a8635159120c604586f911de1edc41782cd0652071c0e58171141e2abc2b182550c6a2af23dfc7bf10610b6618182f913c903de0c485170a3e0c6416c8999135a26c418186cf0df223b43e0888f01ee159c2ca8ff112ca04044ca40f792d225740c4851f05b226b428b89b109660c643678999060614944d586f911de1edc44484df11da1f04447888701ee04cc4be8961137a296c45f84010ee626d44df865f07630e4c3b640f78a2e26c428f89ad01ee0ec24b4c31905b2266418181890a3e26b4367852513561be447687c1111e145c4d8813f062225f445f40f781ee04b40818ff1132a271c6fa43b18a4a26ac28b84510026007c20683b11895221e0c4852521550ec60368419083a050c2d28e4085b3062428b85250a3e0c6416c85950372070486b83b1123a246449f8933127624dc181810109661dec36789590df22804476865f0f82251c44784010a050ec61d8893285b325740c485170a4a147c18c801b001a25a44db89e3026e03cc37582d91382221c2cc89fd13f12806386876693fb1bac4f989f712b215ac78249f994fe1dec56989f78e1a1d9c8058746910f16ac2a389f3127e0034224801f07ee24ec49b81010d9e12cc26e88870f82223c2818e6d082e39c24e0c5670b2224fc4e0891c93e7069449949c1926e27cc49d42d983120c6428f85250a2e278c09b82d90b22270448c857f13d227dc53f877b15a527a6560877b14f527064e089e90afe1dec50049f78ace24642bf89f3154e1dec53b49f3860612cc36786f911da23bc3e087b7111e222427f84df0832105c63642d9811a065c4e089cd139627444e482d906061b3c3bd86f913c223b438687c10ed61d9c45c839d0c8e197c4e189d703b641d24f1c08d13c5279e48088ee936f25740c485170a3e0c6404689b713c741e42a38589032e247418189d9139a1b3c37c88ef12022744259888909b927666fa8e03138f02340bf8d82936f25a400d800d0312147c0798311131b1bac555496992ba062428f84590892159449d896920f1260e25986f909ba23bc4bfc901111125a60c4851f026e0034224801f0a4a0fdc28b8451002610344aa854d12d231ba4aec18912ba244a4bec4b312c210044da8965132a04047f885670ad626fc386876720be197c4d48785136d25960468197020615fc0ca89bf07221dec4d44961811a140c27f81010ace065c4ca495d92ba02343dc8589032e166428f800d0892007c29283f70a2e1144009840d011625846858d1919c2344c68a8d1102fe105c4e549618a4a145c2288013003e103428f800d08920fdc4ae87b90b1225840a3808318c525864b081471cda25947374961811a065c0458d0b1a3233840bf891892bb147c0068449003e14941fb851708a2004c206859d0b4a04f44ae896112d33a5c7518965883224da4b0c08b02aa344c68a841b126d25760458c2d02aa31ba45fc9bd0f0226a23dcc08b2162022c4c6419b811606fc1af816a831306240cd89588d67430c090419b8632066c3b989548337243c4ae874b06320c143598971033606840dd892b0da2244c48c85e7819a03ec4b0811e8337257435989710e960234489819b0b12065c49580cd12d224620cdc95d0e96244c3598971033641a42f3419b92ba1acc4b8819b0e96133428d87b900de290c83489aa8d6725743a5801b001a) (ReplayFast.packedGroup 6 0x624334817702da082a0cfc45908a21d2c18782bb07a6083c1c983910b56067c2c38513135506e607b801d024626f40dc856703120a4c53b8aa115221dec17f8aa70af22a5408089608527162404585250cd205b43fd41898b12022c14985250cd205b40c4429394ee2a844e5877b01c62a9a0c4c5890cd2284c0c489a9132a038c1ae41b98b56158c00e812300360034489893b126e14940768585121d0076091834b01ee1124046801f001a10541fb801d0b3a16642c48563032e083c1058e6d0696048c0dc420b8416244a107c2bb07a21d14357420b93e624620dcc1b907d224ea0dcc00d0892007c20a83f7128618cc1ea401d81ee26f400e8950833f006c00683d103120d84079401d81ee0d2c091800d0036007418282ff05f2067c499874b05760f441b080f30312268a0cfc9330382243a00ec123069603dc00d800d003a145c0cf81b90e960c3c15d80ed12e2082c0d081bb127624ac48c89130d9e179a105c3d307a206241c7838d06ca0a4a0dcc01d0a2e048c07b834b137a022c0dc8669031205b44d4835d0e1a15e43b58765140106e600e834b01ee06e40dec9bd11e106e62ca841508a2004c386876b14020b8c17482eb0cbe103c28686bf0d4e27f4105419f803a145c487401d882a048c07b834b137a006c006852b037206840de801d11e20aec41783d0803b10542288013003e103400d8459099600343a8870d033e1b24476801d0f8203cc4478189135a25f44d8401d88b6007c00e86eb13da1d1a0dec0f70696048c4de84150a5606e40d0808d01161d2c0b8816d06de0d6c09481bd0bca038c0ca89e90736083c56984b309fd083e3bd899114c2083c51344ff8d9e022c0b680c502e20db436485bd14bd06f60d0808b02da03140b8836d127e06f43bd86c9127624ac47786cf09661edc44341bd8202022c0b680c502e20db453d8a3f0d9e12cc44387b7112223bc7f8856b0d9106e620a812301ee26f4295808b037206f40b6813709fd17964e8808b02da03140b8836d139227344e2877b0d9e12cc36485bd93ce221a27fc41508a2004c00f840d001a11241fb8c631cda106473741b981ee048c1a589bd082a14ac18a801b001a06e415d81c107a60f441c7838d06c20d9407981890527267c4d3820f133506e620a84510026007c206812301ee26f4295800d08920fdc1498a7f14f61b3c2de8a870df2100447b87bd112e12cc046898909fe27242b381b9032d16f60f3909b14522a0a149c415024603dc1a589bd0a5602343bd86c911da23bc3e087b7111e22e444485bd05262b0456989bf13c21b3c25981b9032e1ee40c4856709be04dc27f841918c50a4e20a84510026007c206801b08b2132c046870d13c6038c0cf89c3132a274414989d70e8e10040ef86e70bca16b44e946c9924e1c3437c86c90d9a1b3c3a38633155d249e4bc8ac08b7b0034224801f082a0fdc2de8ac115e628a457045bd911e10542288013003e10340cf893b127e251c200898885271c340068449003e10541fb845b003a006c31986370b7a0a4c500859503121b1c37580f28527191c34b86950fee0a4c50d8a17140616b40ef85e285270a4c49347f79e623ca420b8f1e833f197c106412381ee0d2c4de845b08a2007c00986e90a3e157c28d850f081a067c0d085a512c61124006801f07f2254449b893f121e250c18280fd0d9a1be447688f70f821ef444787f70246047c06284fb0962140c20d84191ee91a9e386895d1401067e28d855f0a3e1ba407b834b137a067c2d589f7137216ac4fb89bd003600344a889590ef624cc3a583d106c225cc489419f8a1e146c2af86e901ee0d2c04685910d4e18dc0cf89e31fda248c8698926833f03dc1a5850f08a226f422c8587033e26dc4dcc2bb11e324cc4788950936f25444ac877b13ca24ca353c01f08a2116c009840d0e8e1b0438686a69323282c3bd8a208d4f1abc35382b10cee25b60f385f092c718cc3a386af0d4e1c3415888310ced0d2e4a580f708b61144224808d003e004c197834b0a3a1ba42af851b0a1e10344b68962931b0e3c503497381d606224b6c70d07261d243a38a0705120d9431f86711063079c84d434b81ee0cbc187874b003600341a5870d0726417c2c48595079e20be1b080f30ff70624489434b81ee0cbc18789bd131a1d2c4b6808d00360034079834b0b3a16240cb87fb0ef220c44ec89e08ff702340cb8abb14ae277406989d88697006c006874b01e625b422d8451011a06242ca81c1037620bc55d834b13ba0ee43fd8a070ce520be0e0874b0ef220ba4b1c96312a125b64dc8779137d21561758142905f2b0436789bf00360034076899112e20c140678a5f0df223bc3db882f059a0ca419a8c2514e91fee3fd89d90b4a37fc3408e088ff7033c069896c865f1fec07b8449003e006c00689bd15121de4547870d01c6272419786bd0d921ba437586e714f628fc1fe8a8305f21be447687c1111e21543b589b705d217c41ff898914fe144c28b8a7712e603c41f480d11c71262608084b30a0521562b38579117e29fa197c0e313921c344de8a89065e0b8c42a876a865f1c344de8a8908b6112400f800d065e29dc42a876b136e0ba451983f9144a2a0c2af8a2914f5215604585890b2a1d241948855135205b41b680c5217e28fa42bd0b50599215604588399cea))) (q (q (ReplayFast.packedGroup 6 0x21bc21f42e190760b823f3c83705c11f8e41a82e0817b1f8c05e47e58fce02f23d8c7e5017900263d880088f5f1ebc0044a1b890240324c1c04307f11d2e1ef874a8ecb022c3b246a787121a9a3cac7951305104e1f0841288170f8420540af811a02ba05bc08d016d285e1f08fe289970f8c26540a181160282051c08b0145026e045809a87ef0f7c1fb441187c21042206c3e108190fd61ef83f487fb0f7c1fe43fb87be0fea1fcc3df07f102c604680b0942702347f9409f8116027a04ec08b013902ce24d80b28f830f7c3e04a0f891e248a3ccc799137903de3b880f691a7022c7f5482587be2092457c8d3115d282e03081310082281e2168080940713fc3e249fd892611724e5c53f139527de1f084250f81279e09889a7040608043dc89e7038527ce13a82ee91ab22c446a49ed87be13a41fe49e98ea6196a4f3c7b9011a0eec15782ef00c602ba4f2c04308ce0f7c274843307ed278609889e08f6700dc12085cb0f65278e02e805f05dd27864f080ec920b022c237890493c3005403f49df9192188a4a3c08b08de05844a349dd805627723e4c84f0f9127764eb808893b3119c045906093af21f43e680908113106c2514087810e002c04449d38e5e154a4e8c05310f109fe17086b9203220d2059c08d00ca09fc05949cd861203aa4e5c53d0d8d25464a8847d08fe3ef24bec801035d22864be8e70907b0b8442c883c9007200c45049c987be117c1fb49c59a1e39ac0a78e8c93871f143e6c8fd0f9926fe1d78727170d26e61f1845c936f0ebc7b148a5914a234c43049b19a32056475b49ad8e2e1daa4d5c72f0c4925c672f84d71f1920664b888189353096410949a780b6010403f49a38ebe0a04339499f829a34624cdc1191cb126564ca814d02a2345a4cace7302b2342a4c8c3a7054922f647988bc91c7238c35c47ff916a1ffa4bec14d1a29231e495887c8fd3231c47e887c80f323f43f4407780f2000403b49738fa220140d947eb91d61faa4b8c8fb10b5224e479889292d3078c142496380b600fc0414807909e201a307c45d0c22183c363495d8e563e8205ac08d016925661d381ae92ab0f7c021843307f125464448f9b09063e52444c47908ee3ea23f9c7f311111c4e3ae867286431c4c190494b87ca1b1a4a3c03f0139212647e8848927f410c462493b8262020249bc05b209d1f5642787d4900b234c402493390520a92497c81911f6209a495c8fd1141249e81e85529227022c4894923811a244e02d80b0921f11bc046890582c20272478c02b0125233620e81fb1173129c153888f8fae220a443c1fb00e921e6015807490bb1a6c339483f80860212417c1ed050920ae27880ec8ff73fec31247f58e4218923ebc8b110551f1e44288a9094210e42a84449806e11223e0c04908ce13dc1fb47bd80661eee0a380908f73062c0c682ee8f6f07747ef47a9916223323b2c46b01451d661cc909c8e97010c21983fa8d4f1c043ba86530ead19a603985878fae23ec3e1445b90f210fa22cc4ff10f9114601b838b81260d6e25083538faa213c442434b872e0c7a091c8eb0f8d039e1a989550246039c0d087a308b62462091c1230cd10cbe3dd8904841723f4463401d8ee20072073c1a1011a039c0cb812386a625542c9801d1e91039e19783530342039c7a4820b02462a32105cf4906a61164228820b0cd2161c28b834a8417068409189de81cf24cc1a5877106a60684045838b1232082c4aa858d06fa05b40b8835b0f36031407380e5065224bc4a8893b12560bfc3678fe110a60b32197c6a706a6252c4aa878d065e3d22353c7931e920d4c00e89548bcf05b44ca45e587261e541e9438b834202340cb86a686a71794499838b0cd20d4c3a581a108b211442f383d30726161c3ac87650b120f44489850f20fd1d960d1890e8eb31d2c22c838b0cd211441a981a10bce0f4c1c987318a2e161a2f3c3531e920c3c07b438b8e9624621a9c5e512661ea43d587970ee21d2c0d0808b123225644a589510bce19a41c587010d9616343ac89051212241c48088ff10820d4c0b890a9122624bc19e831c86a70ca4398861d12460d4c18e892e8e97068404681970b2606842f2893308b7023422d45e583421d2c7a487770bca294c4ac45e58bca24623a5c5e50342023448c8593032d1b2648389048bcb17941d081a1011605dc1be86c90ee20d2c105817102da0ca406280e501ce24ac49d82f30dba0b3442983b28d933d243c0817720fa0d2a2f2c5890bca1a9e48c86699cfe179e046817f1b2117960d0808d14a6065c2c68f490eee25622dec2eb07a516161e6809289ff23f442e445b87220f4c1738194889302441f683cd8faa213c432437790d223ac3ed435d915623ec43d434b9232069c4874293826e0202107c0d11cc506f606882cc8313241c41f401d803a24dc07b834b024606242ca859d034226f42928513037a23c4147870d01c628043b5869706ee1d3c1948c2300da243c49982fd21b21fd20dec0f7024616540de870d0ed60b8c4b441bd82460d2c07b8189037906e60f1828305c608120cfc39b050506262d2859508b6114418782bb0d5a1abc10282e903c6079c1e686770e72417a091c01d0696048c25689368247007409180f7069626f40cf81b9041e06242928936841f02340cb85ab0ac6082a0c4c08b0b12) (ReplayFast.packedGroup 6 0x10fc8a0d03d0a9d4186322863f0e1e4182579c22715e513d624c818f01611396306860b09ea1394363513f8f52188a89eca8f10f544ee3f08884919f21ec80089009023204446751398f92221289bc0090f631ec43f15135844e409a899c0531fd700ac7f5513190d221fa7f1c6090d2e09f424d80b31fc618fa897cffb012544b61a98092904f4004413503b890a05fc055460f87c2183a40cc03d103240ea895d001015544a6800901ca24f005404251258c1219ca891c7e108b5448637782d4a23f438c1548103134d28865108836a06740cc1f74ff39fe615ba88ec5bf1049446e09b89a6a06740cc0e94273870209ca7ffc47f1ffd44664f98191832202c288bc5b30d8d44562a1854121e523e641e88f8a22700f42e583f0913b22744848756a22317fc41a501d80b2120405345338a6614c40188419080a01cc07e83ed07de101420384d50b5a4072887c5ff1075439e27890e69227244c1cd8936a21b12640c98912a21715bc27e840c8c1f124c30751098bfe088c10951078bfe084a882c42d22071254030840f116a1032880c06107c210b4444502d890e40b287fc4d71896229455e50fd8e4e155a87dc2f90ded43e61378a1a902b20540ff50f785da0a123f6c86110ca1fb43e480d781ae00140394a03809a00ec8528a03189700ec62550f58492027a85ec17f217943ce2e785d10d8d43c64958abca1df2af485a90ed8fc222a2875ca3f1ffa286a874c4e921cf10941fb50e583d616e40e250e380b627cc4728135134d43860a0812f05dd437e241883493e702c44f9904ea1bb41d404b44e789ce419a4f9c39b13e5436e3e287cd12a1211e18e88470d713fae0a38feb214943663018212a1af126c05850d580c6019417750d3911621d2448c4b30a0213744bf8890a1970124864c46909e20fda863c83d113214047f885310aa14306848881303fd04a609c812905dd42fe7fe80aaa12f0f8484b50bda16a42ee0d590b9900a1f72836c04120d942de03582eea16b12140bf80a6a1630104276813701d942ae053900301211d062fc86510c4513e6236874109f215924e8c9d10d8d42a60268072a14f41d404850a5823201ca803c25d200d427601f809ca12f18244fe508588e20924050507f8466024a83ed069143541ee18782049247063c24c8922920f126c4835079812641d61e683eea0d31f643e68092a0cf1834830c60b0d8d415607580ed0de20b52823c40704b2177c33850438e42153a80cc227147f180c51f500d844223c2802c9cb0d8e183422e4fff8c0620ea7f9c83b11593fb61ef846908b93f8e84d86709057012441549d18182132a1bbc23303f63f8c4e840f5880e0ddc50d40ef81ea003c077463188d2173c2e883f313961594318845c937311b431d83958e821cdc4e589b90d8d0c861ca83209fd7270c0484fe3938623c27f0c15509ae1122559cab311e13e6e3e5900115b539be24d89129beb0fe41fb845d0b9e174426085430d8d2a860218aa09a2710cc0404d0f91ca01fa685c73d0c753386021813d1541312e26b83ec95ef2b6c3ec87cd01292bce3d78ae695d309248284ae78f96025a1ccc3990e321dba570c3ef0cf22b1256dc25d14352b5e80288ea95a7121c13788ea959f403c1094acd89e20ff2564c6090d2e18fa562c5bf0c7d2b0627184ef0d8d2af62978550827704ec7ff4abb90ca2ade3ea8090956700dc20c89d1155f07241f74aab808613c45394aa7882a103a49fc93f0425130e26180c29543109c030808095331ed41094a958b7e2a462128824821b04240868026951f40040534a8d8cf22a260f982c2815b02b4543cffd042527b6023846f13d92a0e39386890c51185e30b855494ff00540404a7b8e2e1b1a53bc3f714eb1bb42ea4a7388660fda538c7270d121892536c511081929ae284840a94d316fc0e94a6784ba299c3ec80a894cf206c2ff825d0425298650183ee94bf110404e4a5b827a021a52bc00b0161292e5258212949b227c2a84a4b9046116a523c46b008e0272521c89d117528fe1378212947714bc22d4a39892a019c12c80b687970f2c34d82c2946705540198096945f01241fe4a298c4a289e21e8552944b135c1f8412b82562392510c8d50cb127760218061084e020a4d1c7e7121525460158090921b119c02484f707f9241e13e904e9203013405348fd8926103247dc27d11e7126c05a48eb809a02a2474c49500ce02da473c2651435239610088e384060bba46fc49500ce02c245bc04d0f9640040544821889a208245ac05b208d22c623a89dc811311d404447b387ae1eca455c49b13452226248905487db0f5c1f643f187ae0fc21f5c3d707d50fbe1eb83ee880f0f64203440587b2101242cc3791fc1213e4a8847511111f9642c87e4908f216442347f990b21fe23f3c8f30fcd2136427884c9047213c4114811909e20423f7c84f0fdd1f8642787e0907723f441d400991fa0022405c8fd101521c645a8870912f22d444b488b916a222a436c8df10d9227648088e28f6324043d848419202210205ec907017916c645885b0913722c4486484b9162212a434c8eb10d120d647d88348f5f23ec3d7487791f622aa35cc8e90d7121d647386b890e7239435c45b1916e16c229cc89d0a7121c644d8538887f21d421f486f90e610fa41dc871087d20de43b843e906b)) (q (ReplayFast.packedGroup 6 0x159494fc5bf099a0fc286dc02b009a436c03a50818612420294ec5bf214d2b5e1c883ce861b1f2c80087d30f6a2b5a16bc30d05ad422e18686e505a9411e2409046823b422c08e529b8d421cfc32052998fd2189294bc2470c814a563a28640a52708bc04b4af784422bda8d4c39b23510a4e0208292a4d749ac2b752918fc222ca947c31505dd4a361b183d0a51702ac41382a4a513053c04a5257807e495a943c21b147d26461188990a50b00d483f4051809e0142941c50b0bd60bba8f8d253200247c2940c25d054549fe232905aa4fb115433b527b8296404293cd139094d1976029841b0cb9499624a806711be10340bb84fd0add1976932808886170c2c169465780ce220c32e88d5087a195a535c49114d549de27e8412918f231c2a9501591d6076c02680a7005601cc07d8387202949d613e917aa4e701540bc80a6a4e304dc0435143a28601ca937c7df11aa196a00bc0170bae103a46bc6591047208c46b526d80c2103a935c8b30fc2029a934c2c916ed499e23d804d0946499689c8074a4c7016c5095261807e3fe292fc067142549763da8216a4b7057c122809aa4b30c24169525782be026a92ac15112b1494e12e80a8a4a346548c6465d892a220c43d88d510ee15c42b6817709fa02dc20982590bbe1972927c1b711bd493623b84a48cd309bc334524b88f211dc7c4515388ea454a8a8c44522a1492602183fa8ff71cbc2fc87faa48f0e0c41e524582fa2402921c4790cfa1292920c4790945411e02c900110ce411c054523f88e2092c0505175886a00fc244917494e700fc2358a72a47b054429789d2a477053404b523984461a2c2ff84a5246f1fa43115235806210741f65233926e48c648991a8a45f00dc1f6510b8a5e21dc80090b502fe012c8854879809a072443c462d88da115c3168564a45b014c20346218e421882915c23b012548a61f688a50a9d489e43187a90c412ade2a98ab71151063e0c788de91130f842128888a44b217c1f5522380ce48861f08888a2db1cfc31e42dda37e0252139c273042d049617b916c823b049416e811ca16f119484e406980d242da90fc46b07ed48767df84171f5940561809014a437011c1fe5219809a11ec90bd14700e54856029841900e50146028909089bb12cc26e521391021282908c39103320b9c1e7520f8d1a129a4fec3e113f92f2e2d6827e9793019c24a840c978f2f1c5e483e9179548360e481cb069d482e21283f4a4131074250520788f21a142514855862221541e74b6f88ce0ff2196c32d16dd481602183fca33f12048cf520388f61282900c153012147fe23383f482c311bc0b080a0a3fb059c07751fb8d9e1bda78ac57f073e1db25facdcb0b9637b25f8c46f02d2028a5f6c30501f61f9a5f5cb7517060cac5bd4be59e2a34f25f1c22517c62fd45f5832b17e12f8e5f18bed066e2f925f1c33106862f8a8fcc03114c247de20e803100e547d601b8092a3e711ec054466988f6013433480a8a3e321ec25151ef8d2645928f6c1fb18b5429e01b90a6a3d7042c01351e98bd2104a78ac233047a3c528f3c109004d47962e58d78a3c711ec05551e188f6128a8efc457088a1a4c31d51dd8da243ea8edd0cd11b5476601b858507d9475e23a84a2a3ab01640268c8ea3a700bc8e8c04d00e9473e3e58092a39b17e423c8834a3971a2c25251c98c2a20d2547c04d151e1f2a8e3c4a70c4610542df83fa90bb1d7442e51c582ee13f42b951c3807e02028e0c155231a46fe81f8550a37b45f420b91bb90fa13fc62551b98a5e11dc41d51b5a36a21f28dbc059080d46d63e6915ca3670e6c14251b188ca02728c8c7cd2002464404851af88ca12ba8d6c037229146ae040808303c6407a8d4c0810106078c87051a7807e43d28d2c7530ae1468e0b4824501411fee3fd8096a3430f0c160519f80b210128cec043084e440a8cdc4830c0627a22aac8a50aa9213642688a8a3330fb48cbc8a50aa1343e098804107760f0c1e3905513c602fc687519586a612928c9c2cf01d5464600080a6a31f17fc10b518d80660554048518b80a610128c4c45907d9461e01b80908c2f0f5c01b84d702aa02443e587cf0fa220d442f903d0c2e0fc28c2c0810106040c4724a5f807e297c49b51838936413a87ac47121e9191624d89368c7b18f42238644a0bf07b42f7471180de205a2bcc70d0af2417a387c70f0e2211728c0c5d90baa43260248425219145fe1c4875685030a040c680b4906f14bc41b517d882e12821afc1bf06be0f3a8bdc067092a413a8bcc7010ead06f636a82fd068606f28bbcee90e4e3bba8bac061081a145c04051739e123c343938f008f171e2c1ce86630511430e367811f21861bda8b8c65f0ed945be22f8982a2db034408f516b86fa0ed63c082ff0dee433c1da5169887621fc251516788f6128c89d80a8a2cb182432051638e1a1daa8b0c52f0aa514ee29d849708b9457e01a915d8482024a481c0010121205640a8902a2b7053c4eb84a0a2b31a0424f5157899641828aac5f70e421902521ca430f6d14ce029852f0a65454e43e84a0a2a3115c31f43bd80c60ef28a7c6f7219e0eca8a6c04502ca028a852c1450aa513ae01690a489c31384275906686b70d6c8a5c02b2293053c0485147a27212828a2c161210904b609f812d05dd450e54787c2887f) (q (ReplayFast.packedGroup 6 0x230287bc87f11fd206640c936485d70bac87b537b90c61ea431453798b964c029bbc5cb13bd4dd62e59360a6e711d423b8f26a6e30c241b482d2a6df00ec26b8458a6db128c43e84ff20714dae0b1809a826b04d416791fca6d3040c1775367807e44129b2c5ff0452084a9b1c22913bd45a681c803d0b9608d442f916913bd4d862fc89dea6bf19f47a3535d8d0e3d229adc6851fb1297e3018a5e947305dc51c5359846a1ea42ff9359202f088c80b53598f6a203c0e9829904254d5e033841d082a4ca466b8c970d1649329aac4171ab94d4e4088626a6a306cc4018556a69f097c32d493f846a17fc49f534d875e06ba9a5d2c1113e48f2919d2c1149b14bc0a584d7149947368e6887a927f24fc9195349829206ca9a3c7a90c4d20a610588288fc70c7442087e2a46f052c26b8abc9fe714bc7f952338b9608d431151b391be46cc8bd4a5f84be196245ac8b5092a126424d8eb10d5610541f383d7083a105c99687f7197235747d68fa51f5e1a2c02d803f14be490c040814510f6221408a8517239a201c0d58569173522d645a8415246e359c91992399f2e106465f5237882a107420b8cb91aba48ce02d803f246522d620a8067081a103c91b8d67116a081c1f383d51f7e3cc465f85cb03f62d2a91bc067082a107491b8cd7192e4ca42e59238a46f019c207840d116a34ec6bc91e5220208a491b523988ee48e291bc68b0bfe35cc91b924ca68b05340d75343875606ba843c14d02a63842739d087028e05547395087a10e38022c1c58308254d060a681471bf13bee0a681591df54cfe81f80968323018c0c8533da1b23ee299dc3e1086e24e276fc44508ae19020c5c06711be062c4f94e139d22056475e462d88da18f431686429c1b384c0ac81551c19384e76f81531c25465e26b919718954ce62169337827a4cca99ac279031a02ba999c07b010d4cc62978c70a65f1a047e6530d882e3e7a96dc2470e8a18f28f3d2db189544b601b9103a25a128a871cc8b0d0232327f7cf0102aa3852093c07b22f609e424a812721c501ee8bd827911be125402d8203220601ec207840d021e3fba881c20322f609e413a88df092a0f8433a805b22064c3420985d723cd4cb620b8ef8a657091c94a500588da4012994d221199d488e662922319694c9e0a78abca5fb110497e532588fe462a991c6a1093209f43048712a64308ac64f50df8a5e180c86f51198932016c88c531f882e128a8ebc41723ad4c7643b856c88b30fb422c84a6a63700dc83f5319888a115c3215317882a488298ac35320fd4c4e8ca8090a62311042278642864f0c9c1b8530f8d761b042ec530d821e0bba985c6810cb94c2615f82c1061e08224f4c48313d1479e02d808d11ca01ec8f34127824e269a981c48f26054c1e3a98ba6a60b0fbc22c88fea60710d496f5301807a40ca3fdc2430ff52bce01a8af2916b00fc45a5007843a401a8bec47522f947e620e91f8a1870c14861516b8d9645aa41bc477106d456623c9158a40300ec900523b805648ea1afc30706bd3f861eb8fe08b630f742d84a2580762892971c47125c5108e22f8422a36f12048db51e9892647a28d1c46f23454a9e23280a08503126c14050e78092439a4efc9df07dd4536237914c86c30d84953521f808e487a90dc46b24354bfe3708964a5fb113c32052fb8c06085a97ccbab17121e045d652f7a5e2128a94ac46d25294bd61e182c4a5e71ebc3e18074a5e311641f750bf84de05fc85f52ef875e0a92145c38f05154bb6297856ea5d7194c2b851938272464a4dac9b50cd93f962d98fe4a0db10b483652e989ae444a3b2c0470ec94b9e2138982a2df10c48b751f780a647da972d1bb094143fe23a841b245904ee0a590fe825704ec040812b010504ee02f805d0276239404352e38496027a970c52f23814b7e23186a3095d24ee020893aa5bb283c8d99262a5b70f3451952d9a1c20212918c4a506a64a224fcc05b13f1278602089e094bf016c01f809d14be110491852d78912103296ac24f20a14b4e20b9038a5a321f4884c81b04ba4422406c80d1039497e4e180769297156c22e48ff88ee12823f7c04d21691cce47088ff0e651f1e1f1894a8af7119404f848f0852019c92f857b11be12bc20781e907360ab4330828481af107401884d70232052c3e387c90fde035a967d23701114b3601792cb83f61972211c489084612ba964c42f10494b1e0338888a58b11e433e84a2a5871a7480452c187b214bc23e8834a57f15fc3b54acd80922b32909c55108ee40f490952bd890a442a95dc043084e0fda874c46721d1233e23d88cf09414ae642d886510be40043e4887f015201d414c84a2a56f07ec10e804d005e401c03a52b5808e13a490f526b82fe1214297926aa567121405350078f8640043e2881b200d4ac629790dea3531a74218845f201119d602d890686b3016c50791a924c50c861ac83208cdf19d4227866e814711c4051466b8bb211a42ea46678cce19ac22e49c58e0e1cca36dc6db059926564ca89c49fbf077c3288fdea55f1b34956c3030ded47ee18291fa86ab0d5461248f981f623e2955d00f220d43ee1d986d121f54aa636b82cca54f0c1c4e0418983120c72952c39d0ed943ee86790fa951f2a3c4a850bf890e42fc51f4ff59fea07521dac6cb07694a8e1ce9162a543) (ReplayFast.packedGroup 6 0x1ecc6f640bd844e03143d9803707ae37b466b89c311e201343e587cf23b2400409191d106021ebc07c93bf1f7e02f408f90b5096f16447e840bd896e02f43f853bf806e4efa9efc72b0aad450e2429142a53b051494e53dd95a63c2a8abd15122ad4f5e01b93d70b7e0fbc42f93db90fe480a9ecc47b006e4eec904454b87da180c2a5883aa7af4b6c9e98679099a11629eac74508da190a809c04d23a211ec8f080a903e6404a9e9c7450c594f460bf901ca0db0184836538f8bbe4e3a9e4c3930ce5421e8438f5684ef09dc9e453cf886a12ba9e6c3b713c54e1e01b9386a7970f141625271886a49c29e4c27b05dd4f1e90193c586a646b2409c14f028e315a0c4c7070312204a9e1c0fd11214f0623f9396a77f024c3e6887d24054ef68f093bb88f621f443d887f0f9a400409189511202068c85453b9878a0b029dbc3ab069d4ed60818142a76705340d9480d8b964d9440681d2a7633eec5738fb6a25f151422e4ae7a1be05645734b9d883231ca5aec8d511064b12584c54b07d918a62e588c8879b28cc1e68a2483af16940eb420f890a20d20ebc1d70b9608bc2d38fc3225e083c2ff8626841f1c9c2ce8fb683af08bc3d984150b4e184c1f38417083a0f540eb85cb19723ec409e868716ba021c15b8b9c83af08bc01b80930f9e217c3e9880f0f52184c1f383d50f66107420a85a70b96444c314813d14162d740438b09056e07cc5ce81d70d0e083a314ccdb0d0e18a4393859d198d4ebe0308410a757316c8f38cc6a753054c7ac43198632395a8a1c04d22854e9e0ac8cc6a39b473496253a189fe21fc1f7812310f14dee2e5937b20714d8633d9360938723c44e190a8a0f316fc83c528388f6440a897c037225d01a6034840d2506103a312c5f90cfa18929c8c5f90cfa188a9c3c26f26ef2b3c04952aba556024a8c4d18909451fee0ac87faa6eb019c206536f829e4d763938552a6af19f49b052ef8cfa11e4881525f83f6497c94252cb84b24d92064c0c900e549de46a8a5ea36709445ae4e27875e06c2300c68925dd04b60968eb08a6f180429b8834825b3a04096868b1d91243e1978756913b4934667412d825a227401b890f24561f3443e8e2726ae46ca30dc4790c3546ce713889d1d0f105c20e8cb89c4f04b401b890f24561f3443e924d1c4e440476040bb817621c2713c89d12e3105c753490f913a105c20e812d006e335c11080930f9a21f47d69101116b49347e8489d825a20de3d98ec8905f11dc7eb44d580ce1254207917b03da46ca167c2cf01dd04b675888b51a3604b420a841d09aa20bc01f8c96905f27e464b44d589aa105c20e8415106e002c01f882f18d520de26a8417083a10544fc8c6b00ce20be24a88df22f6103c0c6882e8c3717e432c44d5883a105c26a868b093610549d389f9121e186c6639331199e11dc4fc83d718d64e74932461b93f24ea226ac41519ae10fe01f89f8825b22d468d812d26b9085633e9374825b04b421f861b09aa002c02284f51cfe11dc10a8e850cfa127c43e84ff189637da10ac5ff1d0a19f473e80310429135630d843f025a135423b83d726de4d7c9c8409b82b6026a26ac4d50c37230421fcf45025a4d6c30d812d001613d47e8859d087d186e096890f07d64d6c21fc477094621ec43b8ebb087e019c30d443f88ee128c43d83d721be10fc7d9461b892a237c8bd91b302ee07b493b92ec87d71654761412d893625c4096800b209e0a0612c8818842b058410d9376825b25c496584d50c3611dc10a801501660a0401888370a5e04b434383d70bfe0fac41a84cd09ae216c44f83ef0c32154c0a280ed0b4e389a41bd2cb26dd186e48793871e7113562ca8f3e870b169c74342158936191c01884f50162413c0bb82591e7e4dbc9c386870a5e11dc1eb85ff07d6443c41b883509aa133c45687b510b615c41f785c10c3608541c2870911394e1e23b83d727214dbe4878f38a59723044b84e8388ee14bc9c349719d06002c02284f507ce4b2c76188ff10fa13fc4b89234a59716747e44e839d064b2c34685a71fb54b2e24d8031087e4b2c2ca8fd1273611649b7888310fe13343eb81232742413c12c81fb043a0a8a9d0c0150096019c0398e49022a056c07652cb921e3f2221fc03125950fae1eb85ff221e20d421f887d10b6127c30c83eaa70f443c9d0535d916a346c9c3935ca6e70f545ce535d9d06325c491803f128e27e4216937327563ce429793ad10fa127c2d3935ca75b0f5c88753ab924639fa9d4c18f18d54e9e005904f04b224fa9c8c52f27224e6a9d2c25f2747180c52553a190fa23fa9cfc83b11a14e7688788ac9117048c81247b789ba222c3db539b88ee127a144c78f051122d645a8eb091930fbc4648626a7334084497937ca72f0f5c433853310694e562fc847f10694e362fc847f10751fb601881191896135c0a587ec916b22d49c653638cfa17e42e5936290eb127c8dc887c90e321c443a539390fa129a9c8d10f10f94e3e12c866ea71b4e1c740471b8e360c929c5c5eb08254e267808c4b1c294e1e4608ec8a6ff14bc88747f5a29a4dfc10d87f4a70b0b240e7436b86d603ba9c1c5ff044618929c0c0670a12104a869c4b31453434c26e423984721cbc0a88a28a6ff11bc0b28564a6fb097c8b4c21f0549032606487ae91831a2c8b4488b9116))))) (q (q (q (ReplayFast.packedGroup 6 0x359c093812f00f642c44f3932c825f1ccc20a8087028204bc09390b1092a27ca399c9e7024e1ccc24c89370e830964906473393ce049c9998d291aca33fc6b4813b059740e443187b50f52216c2fc85cb090600f41eb8819045214dc41a918f0e8240d49b088c90a6a0cdc2d882cb0e654cce4f38127265b4c0c6bc4215807a0852981c03d26c5483640c8d1c93e7016c4f951e790be0fc2858d3551acd28862968a209b7f049c68d4b0988f211dc6bb49e7824e20de8d38d1a8f730c2c0434127824e1ee441b49718c8218f430585d88323053c75d4127a60606444b889e7024e064433a89231eae4edc2ce8fc1006e0f5c9d8412792e2064409389e782ba279a093c971024e064433a8923109e16742d38227124619d45848fcb1ec23f4c8b68fdc96131ee43018eb9161221f48ac8ecc961300dc1eb87cd09fe20ec584809692e3089c4b88e048d871afc36149718f72479c0c888e38b3a3ae22aec55d0c8511ce0b390b08323064423982590f721ecc33a8227006e024c3e987b521b23f62316c0370f9a13fc04883ef07da05143164191844e11cc13c827512e212640c88dbf048e162490688e3223536fe23982750cea36fc21685f312e212640c88e7504f21ee4036932d11ca446a996c037011e0a3c9a0816b012e1f3c42f83ef07da2c5415486d916262c8c0ee8817164e072c8458b1892e336fc3dc8675085a213c4b8520d811e39cc0b68b14a01f091c8075201a78a45f2843c2470d424ee26dfc2271b7d403e35093ca9b7f11cc13c82750f724f9c1548b5a88e7089c02d904f08e61ee44b8c4511d611ee620a87b912e2498c13c827504b2123c96f805b0cea16641498415006e36fc113900f1cbe203487081f3010d403e0a38037012e1f4c3da90d926ca3f626dfcf091c2a3c0411385cb079925c63dc841500b619d4149897104b209d413c8dbf006e403c20b8227265a391c7d78ff70f79403e7288eff1f82089c0a380971fef403c86c4971a2f625c47584dbfa1c24cca6d3c14f1c9d27068ca80928f73023c4e084150b3a296c1008203027a016c49d87b9015e0abc631c1730385270611383c31382105402d81d7006e318c123813d14b607cc10182010f7202c405781c30882113c15881450c7e025c2df8ff698c7105499b921c938310540eb848f25be3b2243cd33f1b4e05346df487198c6053c637484b964a2c743be8b2a8b170134275436986d203c205ec0bd106e162c4258227006e023c04987cf10be21c49c4887923ce27040a38cc7277e3edc21a8b5b163e091c0ba4879806e024c3e7885f07de16fc9df8e5108c648349d5843506024b0c730487190f2479c9df887090f34efc2d28e5090e316947db484b8b1602f46c58fe11bc5162e43c8d9f106e11b405e80370b3a48049d093bd01261f4c3e7884b10be0fbc2df92db0b164f4c304863b0e421cf42cc8eff210e3d5c4388fc2a7a716649ee458b806e024c3e590011c2a39442c583011cb239840bf900b203a10ac72353bda402167401b821b27a616fc1f790a710b640049eb814727794f5e2368e151ca205342c58e2f1cb21d14242817f22ca02ac1378e60a7a7086c23692db159218f49f5822b0e7a3d5c7708f631ec2162c0a38f5d1402158c3a98b2aa743367c23d929d844e1142941d1011fa948062ce86790d464a7475880372506478410d887d0f9a02443de9201028a4f5c77053219ec21a047b1529d806e19e43518e512506478410d887d0f9a02440a293d727d521e605e8d9f274221e44e08c7290f302f441b8d9f2742167443c929d27a6321c0a390a70b7e4b6c99053d3809a3fac9dec5991dfd4a7605e8837253a367a9d0c59d18b638549ec85991ca121e601b86790d464e8443c8cbf1dfe051c9e94879806e4a0c8f0887d10fe1f3427f81230f7a0fbc43c8c86a743316c70a93bd1ca14a769d08679253a4fb49f793d326414fbe0a98e8ea53b091c94e53eda74219e49df821b253a4fae1158e2ea74300dc94191e1043621f49d087cd012248040a293d71d1d4e869d08c5aa5af018421592d6a7d30fbc1f6862d8b7e133431653e7a1c2021a9dbc22b1ead21c616493b686370c6c43849c1806e0f5c8ec89c101254f4e01b83d727a54f960a381531b494f8e15e828d85ca0a3294ed2db253a4f5a9d0c037274221f29e9c449012227063e781230f96013406440bd806e089c05e8d9f27a641e49f186a308c601048ec84cd026e49c421a820325be0a4c5ad844f002a091c31d89c101e14f761808fc0a7a7089c01b90791b3e02f4113803727ce4f943518463241a331c2d28c87029e024c9e987d10c1240f431d872122c21644667520d806e23c402687d30f961f3c42590010246217c8e883ef0b4a4f7412385a30b224fa485a8fc51faa3d740a7872b075648329f4cee11e023c348b68f04a7bb118c2d2804d159216449ee90b515a63f4a9f3c59927cb367c11393e3a77e3ac29e9c30119b1274612393d2851b0b8c146473788da13e42b2873713a14f866f391011ba94e1e40581cea0c3091c31e874320c14cfe0a781591b4945b601b8159267e2c1e39591609387091c8b647f188ae159207cc4791bd502f611387b3006e02f402080f9026e4efc7df843524e2020402580611f5a12042d28f0901262c1c5ad87cb056a40045c081a7014d0c06301938681f3) (ReplayFast.packedGroup 6 0x51c3de87d1100a13da29cc5b70bdd13de033849509d210948ff840f209a23a40bb81aa88ff21b443943dd8dde1b1a1edc1470f7a1f4481e87cb0bf24ac455e916107ba001c1ed84d90e463fac470886b083d1126097807b1d6219f4224847f1862314465187bd00ce1f3443e924d258a4c5c654447f80f6316c03d8cb90cfa01ec0338c3b0f661ef420a87cd265221f49264449889238e4224812f1ed61124758867d08f2354424a87bd0f9a21f4251924d082a3e14284937488933ac4134c41d0f66346a10cc14b1a9904be73a807380e639c205dc83d0a7101ce039812f008a43d405d846b20a22b3410d85bf1d623b242fc8218825f01cc23f8eb1083602ec68d835b1d7209a40468449029a04bc7474449883622c44a886810f9a21f447f85890b363f52134c41b08fe0d6c015826911223f22134c41b07b213dc48684670b7e09a40a28ec90bf24b1433e91cd10fa14b410586210ac909a6458867d0d02166c7ed42198cfa4b3a05dc0bb1d3504be23483df02ce1d143e084f7121a18c42268564817701cc13480bb01ff011409740bb84d2180c20c807308fe3ac405d82470892086407f8d6c889300c40b3874508924fa205dc0bb01fe106423f85c1094221f443d887f024613fc30193c08b834c0c6b740bb81fe11fc05d844990be21fc90440bb806210641f780bb04520724985859b1b0102ee2a380c501763472134c07304d23ac402290f511a6180c23f844904323a32224c60308fe086406285c71f9109a6224826901fe1702134c60308fe0f647ab8d15276e48ec3e587cf10ce20d4091885f0a6609a22e0c60308fe35b410cc41904321282224c4491a36089c2e045c7845a02ea224c44900e517060188419096b024c3e69152817700c420c83d926ae4b142e385c110fa21ec10584ff271a219c3129235264a1c1425a8a2880e739d4758883300e639c405d90e11cbe2ba471c40bb9c0a00bc20d805308fe04643f684eb23f21f143e181230b9a1714433887f21fe4c7c47f86510c9202ea3f2c24520a101ce03d8eb118e619f42fc83d900a6106c044911f10fa21ec43f881b1ffe219c091802f0452463c87f932500e60024967870b0bc212e408b87e50b921ae2870c41b00a611fc870421990fa21ec899887e8177206c1ec8fff04321ebc38580baa26713fc0919396a23f014c044913909d5446652390511feb09140b74f53a3ce1f3a559c7450c59224611792ee81ff480420b803d07b2014c89991530f9a13fc559923507de1f0c09185cd10ce21fc3d7932511fe03fc44848339ce23ac47fa88331fea34bc20d802f08fe024c88187d30f961ed44338f5321fd3fd620d802f00a611fc7fa822722313fd620d805308fe3fd488ccd0521c3451c2754ff5883611fc1ad913322061a0472b859b1cc53d4e32890d89ce301ec6394dbf8d02129213fc41b1ee909a60298419007a11fc1ec8647044e180c8ec80930fa61f2c3e787b510ce20d43d7812310be4cf497d922d264a12d407f807307de09b4134870b0bc2046c2e6827e889339c47ab8547018a359c0298419007a0f640a68449230e429c3e587cf10ce048c2e6932500e612cc26e8117111a1f943d7430b85922c641858afc98db2e9c78a8b34962b01ec63649f38e5e155a4d1c6eb05b50e961d289a291af010c21989f88ceb1054932407b80f619d47654397844e024a03dc07b00b627cc219829280f7016c03d933513e609e60218433025501ee03d89f320a2091452389e502dd01ee68d82271a3601ec4f9827900b602bc827844f089a1104021843313ca0fe48c283f7072e0e7c2718ec91ce605b48798b150c721c7a13cc05b04ea09e402184331b7d0d6630188d721b101ee4f98359045201ea1acc04308620d626dfd0e1010101ee33a89f31b7e01ec1019119109e3ac468d867d0bf2016c01a8f53209e110488184150126260c3e985bf227d3d4e33e82a905622d7a6dfc04300b610cc0414c05848235424f9c1271d35035601c8149059203524f3c2c903a91d060a982c91fea025a165c7e9272104be122936a824f00f4093812f13ce19d416581f31fb2172c81c8863101e050611481d2824f049c02d81408597446c093412f9b7e04bc98181270e82498c507848f059649823a0d03910b6049c46983d72236080c88c8fb721be3eea165c279223d050620a8292824f049c01f805b0cea05041658415010601ec40687411f81203620b8fae8e6740f491e42cb8e660b2c3998141024e00fc33a8441013e086c1228e610b9640d41648f608e6705044f386751fb10506093803f00b6050420a80830e661d0693082a924c51cce093803f00b6050420a808300f607cc4f3921d0e660964406473393ce0504093803f00b61054041807b243a0f9c1ea8081209e110404f8245056e0c2c75885cb0cfa105c6028e4705923d4a0a0c1270282498493182a9086a258a0a0c12f26060504165c281126d05062fc85cb024e00fc01e84410932027c10d8245119239447ab8fbb0e5e0b2a097c9e71d91049e33a81271af61ccc097926304b20502097c733025e049c99c90b08e67279c09387330e82498a399c127241a4c0c6b3412f825e498c12c8733028348340a08415010e07cc406c03d045220320a0ca0f0206123c0a089f2a41b279c0938d788e6704bc931825913ce049c906412f824e)) (q (ReplayFast.packedGroup 6 0x2f7a606cc13181a4d846084fe580c2109c0218aa1010614447f293aea78b016485a900110f6105447f53c191fe44ec85a52f387b2014c20d92f2a77f42d489d924ca04700bc0fd9022a6bf07ec64f4e2d829e051c7164c138ea2304a312c3370c4901ce0d08072a6b71a2c9ad52398d164d7a743ce8724713ffe1ec8ffea77b0874810520d88ca4b0a4e1c4712419181635089c28b6318142d846578906195a533c22314cd442e38a845ca057046485e500795b640ac8034903a21649ac3e58902a27b10b4149475d88f6013489e920881eb01643ae84970ce619b412c85df01e94eee2429001106a001c85a53b994fe415230dc67d0c354e561ec939490bb125c42e51c785ba1f4c3e684cd0f5221f48e34a6da5ce49242208a6c910f00bc443511d87de22942a95007a00e07ec10e8415223a074a8e9c1fb23a54ede43e92429fc7241c0338fe2955f00c4091885f155e47421dec90701660ef29d8c41d042919760fd865ca42f11d420d92168bab1b142ea53ab936a0a0a9d2c66d136a26b29d0c44f0c754e5e20c9046a71313341fa535580924d529bac42f2569344e0218d1294ff003c53f51bf89ae05548df8a32a08305548208a32a6df198c1ce8768a6d741dc1425363a6c23034614d3611851304e6098c0d26c24d8a609c7790efa1dd46094c298f0630a29b0c7850ef64d829b1c7790ee6303a9b0c781184d3d4e01b8f53012d2aee01b8abb07e1209e12e882724a54d562179354a17b052c85e416382c648fa9abc05921dd4d5627889c8a68316fc9ea46658cca07b429c533fa64e053c87788a900021f548a4473793961cda857c147215e1ef299ed1210c754ce60bf852f0aa2227c454903d2002201c44080ab035e0a6c926532d8f9a4cb299bd21b0eca18e42b240c9805a0322821d21b0c7613348215333a1e62092996c02b22b94c2e021898307ee1bb42dac5b50ba94aae2d98ac0a39b08ec12e92aa897f183422780612576473425f840c9beb0f7c00580131be94bbe1258bf0a5cb01842078fe501054b3e3eb82a4a56718d4257526982c6415a91dc889001643a288bc5410a86115c24b875d0d2647bc31f866d0e76445a911c25d0155488696884a2a25709748955153894a21f43e6915284731a2c252887d1256082c11c520d84961cfc8f74a7184764a243e987d10f5240f4538843d26dd20a6111825d14e220a43005201a5ce29d495d51ff885212ba8f3c68508f212922dcc02b012d07ae0f585b90be1289e04a87d30fa21ea481e8a270c4d290e10e93a48b5b16b452141058206041405844c38ee62e1a070c10901c2130a8e6d0f325cd41de827839b01613fbe83b8fef1a5d41de83b8d6d028e395a83bc14b20ed15f62be857508b946f6236873d23dd46d60ad909c831712540c55199883611d41ad410b898e042c0615191809a4aca8c2cb4d16860a6c59e515384424a228a3c067092a103a89fc46b20b5297e2ef8a5ea2673ff486c500783f6401a894d207223f21f440d902091d711ec4754127824e02f2389c4970e25401e026900723a14386238905aa14f44ec87c4ffb82be48fa7fac221060114ee304846d0a753fae102807e9d1b01ec096492f925e0a8a738c067262d394620b90a6904f209c1504d81809a494a68ac03b25ca135c21c91989a1310749df48c1882e2302681c475237931a601f809e987300fc971493f84ba24fa619c1fb043a2cea58acffd26c92b9e08c8afe9473106c88f465d8d161972514c337231d27ce278921e93cf21f48c8887a938b11ec015841b277612824c2c03913cd243623588e1a0a2291c5558ff49163443c3ec4891a2521f2a439c04721d121b639792689067107405e470588da425a318c27d0936182434b86708c4b1b5c4e246218496028a2e3c22b15cd0f6e09783db1d6218846ae807b18d618c433e84790b8e18947cf46499ff64e42318c07b0c6217047b5463199463a1c3d9462580561f0420a88908c43346c31080671d622224312806700f6488420a87b318d1189633e84790b8e17042c48f7c8c433ac468d807b0b6e188443e87cd22bd188633e889c8b8310743d944f78f9646b2224c15113e50f6e097807b07b611e433e844909ee314c61987bd24a21f3465a887d249a162465b44f7889204bc1ed8d5d08f219f42e384f70b82162472145c7a32a452a2e0c4f70cfa11e492885891f3d13de33e84f7005619f472291b5249913de3de87cd10fa49347d244498892019c44484f707b61124097867d00f610942e38c59249a188429785c118ad171e212807b0b8e30e42e08c370a5e490c310c067092a103c2ef937509fa19f423c888310f6235443b861b147215ba2e3c4250cfa11e403d87bd24a21f3443e924d0b82488a27bc0670892222427b83db0892019c24a867d08f210949ba840f09fa177c2db8d03249a195c3a9888310f6342446a88770c360964474817725da166c68045b7805646d492144f780ce1124444844907b613dc08c8067092a109420785df0b8226142db45c180ce1254212840f26ea142c32384e923fe412c82682e9033223a22dbc67d2486220c442880711aa06ac51c861a89ef0464033867d08f2191c3de814724a21f443e6880510fa493444484f71f890f6e7288b15025e3e5c6b385b700ce112444483e7025e3eec1ed8fb68b6f359c08c84490c8e) (ReplayFast.packedGroup 6 0x430aa07c3130df94da61c989aca3d70e6c9b450ad86da42b216bc6e505ad044608891ea824303f4090509f81fa12cc0688503213e0482a06c8d9140219026dfc4791b7d502e0b4923ea813106491653dd8da24f728ffd2bd0f95122624491fea80f40043f750359fde2c9245dc22d0b9617fc81c8381206a218c19b88baa76308a49d84301844e0c02a02c26f006a089c9bb4b1182da2c42a01c435241950062ef861aa79f14bc55b4b0382320b24581536388ca4f3a60bcc1326c6305a80cc1bb01612f76212914695a740647fe8ad2916f22dc4784bd9a77a1ed43ef88e697af2f5c5ec833717b94ffe4ad93fd8ef6254a9fdcffd23e54fe640d8212a7ef057c52353b984ba2c5456d49df8bfe172c20b89de8c5701348fc458587be0f942ec43f1806e16141f845b58c5616d24b8c97107a94e2e3b98b528fe31fc494a506b91da41aa975c38f05660f4a835c3030df119ae33585d899f710647ce42199c6a349c10c8cfa905317fc4144223844641aa73bc7ab0d5d38d673b8e35028e3ba273bc14f02aa383a0c8c1911ced4b461178fc8a55f10643d9528f844241aa708c5250105369e6d38e10a4fb110c22a8642a4bb11a41fe512d883a44b2858c2272161476e1c1831ca387112c93e514396522cac3b98b26a25f11c431d49b193623d7286bc28321ae0a12878c06b09264e2a86fc14d1cd90b6616c8e2f1a8e05547ac47f1888e1fc2450c8a11ead436e8f28d50a11702f468d50759a363a3c0a68e7492c33a3c83a8e7484ff3a1c4b0827f1ed541d60a88eb88ba718cc2e942d9a0ea0b6467a507582a60c62834c0bd1b9525867438caa815f01940574519860625820f2c519081e14320f0c1e503c14056018848521b63f8404887cf02461f2c8009014a0b304f42198086940f018409e8a068cd719ac1fb49cd810e29fc4e693b8a06f04f4030842d2385401e3318284a007184422e4f538a5e49926fad0f1184705fc297847b0fb221f445680ab25d612925d6c14b21dd2e8630a9160972f1c9c8b04b7f85964b12481c48512052dde3f087ee96d705fc8a14b39a00642d24d4c03720d242d24b9c69f1ebd249e018907511e123e630480b304fa18c484d80b50ce6038c31d48f5a296053c4b948dd88f64b448e548db8936016c0598081010641dc082928e83c3078401346cd8d9a1bda46cc7150ecd22ee2ff925c90b326a43394853892222242128df500d614e4535481f8b963d4a368c3d721bd1ac626b91c08d231cac7a4468f811a126c81b4653885e12ba314c56306ce1d3a2eecf3903f6331a06fc5dd01be18a4397872911a6168c75f46298bba011487a88d301be3f2439585a31fb5177607f8e8e8b771aec2ee45218d8a1b042a244238b963c221e7d0390702218421e8926870300f4314432f804a071436286c10b7644ba16acc23058508360bf8ec081bf083406f42b585e6216419588530db5083646980ff008a43d42d1874e832b0cbc8ee40df8a422ea40228465013a3fe4147808b041a06545d280df16a20aa415a8b6b170e0bfc3c28ba512ae127416a8ba103ce0e0447a88dd0d22191c32985f30bde14e45d6842b09121b0422e8c230aea1dba1c0c6f723ba1b3c5bb80e9172d0b560ef86510701037e1068195174a14845d4804508ca02747fc80ff21ea0a3c93f849d01160c0c06f8ba103ba0b541558b6b0ca20e043b88779175a0e4c1af93fa87031a4446d88bd219a178c35886f685ab03fc022819503e649fc87a8ff90a422ea45d2821b11a62e1c161878504b23b342cb8e751d723a3c7648ec1220e48f481e881e81bf1b4406f41958a4241645d440dfa1ca0c0c0f98957051e12745d2842305aa0bb417282e903de07b418f80dd004e2dac1618a1316fe2c3406f8381079e06545bb8771167223e48ee42d585aa17c2211c957084610241ea8027173e037c0e58b7685ab255c35e85b3173e072c5bb80df05aa009c1838409170e1e1434746d1882a0a3c24e81d903b62dac15682ab174a2e1c3c281f70d1e10ac2118cd7103232aa347d09b0be62e7c32391db255d08362908ba9008a11947fc920d200e2e942578489041a2d4434781d903ba17cc5d0468f808a3fe4232809d0a422ea45c8920d200e2e942578489041a2d4487a828f0da1083615482b5041a2dac5c38ba10f0a19442d18fdc8a4301142328ff901fe43d48458b770a4248349fc8b51056e0aa49fb8ba5095e2dac5cf8825091208345d086511fb2172c7c7452181fe422c5bb80451ff243d4147927f093a03149fe8b51056e0aa415a8521174a2dac5c382f327fe2e8432893f7173e486c7ef88bb212a426446c86db0d221a3c1d585cb1dd94ffe18b81e7086a08229fed08b27f72ddc9fcc1cb173e4fde9aa83d4a0b312b4803c0451ff20ab45b58465013a0adc5a881db21ea0a3c5c886d1a00e2ddc36881cb0e222e7c58683d520b22722803c0e901ca2e5c58686cf0e2120460179006828305044089016a7eb407489d917ca7e7182424b8feca7e319cc33681ed0be14fbe23492baa7db13f49f5c485029e240a9f3d2bd27bb1f2c8a5457b808a15ea9ecc43120154f5e33c9046a7ab002c4e453d38596490a90bc053242d185e29784850c2d3d4e1208f52a797135c97051dba3b61a429d7cfdb0b963e429b0c3910376067242bc6d110ae47725efc77b0efa))) (q (q (ReplayFast.packedGroup 6 0x25ec07e8aac85f70fa44fa8ad513022b1c07ec2fb03ba03f4200850485e727ac5498a9b12ee2a5c5328a9d05f6077436a80fd09660de45e54297a89a3b343c1944b28d651ba0d3d4592896069c28e82f3052e148ca2681bc852f3b343c1944b0a2a3c5495f86ff0a4e148ca268647052e2a7c4f58a9315362a5c32f86d5096616b454e4297868a0fa451689f513020a5c5634345945627bc4bd8aad052f0a5c03780fd21810bcea2592ff0a4606f495f86bb12c906f65548ae307d22b0a0d3d4590742512c1f283e1034e148ca34821b068a513493e851d0fe6424c4b68527037a187c7af837105e60fa43ac921c85e7073452241bd956228b44ea8ad5149e26041bd81df05e606f407d882c8fe7069ca34821b28b2513493e83450a460e84a25801100320f8429390930a3a02143f9861f1ebe0dc442883e91d0e1d6656185910eb121464f581c714891fce4fa81c7149d069ea2c8ecd0f060f941f18aef146e276c28e837b157251c456c92ff0dc227ec293907105f6076c14b898714de069c19887f310a151c6766878328960fa4a37c523153d51a6a2c852312721474a258925127a0fa44a2863528d151b64ea83e9139d4afe1cf92bea8d72b641f48ab8a8b351647665369a6d22924066897a95f71baca294af595ea1e043bd8afa8bb71bbc2ed546987ca0f7c37085daa8cf1b7c3868746a8cb115422593c9871e4f22a31c1a31ce9518615c83d081e7004401180eb0a3e03ca602cc051f19517e221844b0a4612baa2bc3e507c2515aa2ecf8d0d0e3dd2a2dc9ff15be072c52e50198032112c80c4fe787ca0f843308fe695f3077440b4af595f21ddc57a51eba3d609bc12f8dae9e23516c78883af1db5516e1d483ab1da151663c08952a8af197c2f6505385ca414aa2ac3e507c22b544b689f4a8a71c343e3545188aa112c716830f25d619daa27c4370a4a01faa26c3e507be1b842ec45298a5201faa25c3df1d35512611389c095e351244a74aef95de1df43c18afa95df2bc43bb8aeea893254c3bf8956a88f05fc8555445844200dc12e907ca88712047fe473188a6112c39845f580b226a20f3c1e70be951064a4864f12b550fe2218011013e027487a928c94c7290419b8a62a87b110c008809f06c6027298fc685263d271e4e380f0a6770f7c1f0827f2675400e3428fdc8def1264046854320051ace07e83050d661bda2dec2e70b7950ee43d9001287309bc8f1530b888e4c2a905c46709d2482a541c609091a2a0a706c47d00b205fc05390b912b133e67068cf9029a05440a48d00a86f07b484d866ca86b169478054338016003c28384cb089a10328f5cf2304ba3732834d0691b7117c617485f113690fe688a846907f107be03081ef0be1299e2428a6696732ce43de4315862a47aa867c0d1255138b618782bb0bc90ece17f86cd219e0eca42bc305019a215a706ce0d19f233dc0ab8d2a9a4b08bc7294cf99a4a38b467c8d449a4b38346925225a44a21ba1c8c391071e02d23f9c0fb06fa4242090c4b302421fcc26f479d8f3a503aa18c0fd024950be2b1879f21a1273602089cc87670dec1d9483f886620fa44bc6e3281d141617088970a094356700941b1a2d02de86a80b6a5530bdc954542d8a9a38029b4c0d3019e25ba6fdc57526d134466fd941b1a21491e07d924683db19b40f6867299f3052c0a88cf8a85700d411e80928c9b11a41fb41eb83d617c41f280268c9714bc23d8c232372193432580ab25234a442b850c186f6076c17d90c0a73311ac93451cd8752087c9cc4ffd847609748e685ff0002084c7fe9252a85300f40e952dd8b4a3bb2931d26303c64b72a13c043139149fe93f8d1aa51f4a3c1118d78a84b1f4c94251eb83c647aa3f8c0372455139e3a2929509ce1fc24e0c47b1381508e21685e924d946568ca9284a84311dca0fd22b06a6472a846c9e51d3517ce2f9908d03de284aa0dd41b02aa3ae2a0ec87d043618b2a0dc1472833167473a5417883a3a6aa0ac69722c9067617382e303390b3606982cca08b0b9c82253018e8a1fc21b4c36901d9445688a93f2853f0a7c98054138bfe08a431154118e6a1cec3e352218e721d0c3e3511d8d1611ec9105033883a00c48194ae1883a4504570926686b308741ac458783f600bc2c3507988ea106c25048458c8218fc39085bf2239079601b8745252a18ec10d9078820f041c0f247ff87060c740c387ff108945a61d491688e07117c1fa45af8da61c0c2d786b8a72711ec0539013a276480a562c85f10fe21943e4885b2002404a451c4d707ae154444f88a3106a217c2fb8ac514494556495883b22aa154a051c2490145083e297820ea42714bc90950eb84de08a487551078bf208bc137937700024fec88352b98f9a4e4a8e7c571226709643a8867286ef106c1bb502d84de47cc8169132a283013423d8031083a4ae2817c85f10fe45f227cc48b0a821172273c45709f2139a816c41d009a2abc3ed91f2929700dc4a55021a0ee0662530c463205d17ae0188a6123a1103e03585eb081d2a0e34a867293571a3c29f853d21e627b21acc25f06b1252e82391ce925f24bc9de4587809a47442c3902c919714bc54187272282232a116c5ff045a26aa47cc6090d2e4caa2b0c48d0d46118c13e917b11f10ed6110902085bf15844a541a98352033c3c083b505be) (ReplayFast.packedGroup 6 0xc243d690d70afe0dcc04f840106e90dce154835704a20dcc0af81988803051403e85370bca0c2420082a9126a0f7c1f0894f124a24b414e81cd1e563c8469e8e511e6517960f381e3055208121abc44300220d5c04e82508a530aa412785288a6714cc53145298886004404f8529124914de0f381e3055241ea294cf5f04622f9218ac1e300320c52200c9570b46009218ac31521ad0f265768acb130e29540d48ab886f7251430c894e856f243c8ee41e780fa112c22a82b70ce6079c4ab895b1252253c4a487750d4e242c45e90cd1fbe2514a26895323ba24b43778584856f255c0128797056d0ae612f826f1b65079e1f283e103cd0ade4ab802500fa24d415c87911252253c14d837b08aa0f9422583e112a60adc1e2c96d0ce10ade17f86cb004a1dc41cc82b712610ae62c9802480fb255c01285a300f906a606886b2820f1b5c3658a5880fb0ae41e2893506fe041c03e891107be0f8421b806d004a1dc4154845508861e94289851b12a6250449e86cb23f606a435988ed122e031406886c9125a45e49b890810c8e190c355410785720f941f0896d0ea211541ef80110032112c1f0894912724cec0408107062a19dc4948655019a3e3a083c9490ea20f8c00c844b07c2246c3988107128210042b58fa4878b1eac012407d87be0f8403e84368573256c3c9802481fb03f41f183e1021e164c28642b78662453a154c957004a0aa4155c5a326750aa64ab80250b4601ec15583e107ca25b44ab8025056e253c22a844307be004415c82a9124a027c320861d1f1a35e490e80bc857325244a7845507be004422583e1125219c43288f8f1f82203405e8d7b21ea0f547ec861912890ade22183df0022006422583e10d421a9415882b7209e249404f8c0507aa42c44a280bd21b50aae4ab80250556254c15c933b0d4a517a15cc01100320ae2155c95705560094490828f0de61b2c1e287ad0b4614dc99d806d102d0f16490828f07ca0f8434d86a50bda4cec4a4806d15f10aae01283c50556254a1e2c01100321e9ca2f933b057314a404142ab804a0f241e2877112421b2c95688ed0d92179415c82ab129e24a4353879712b517964908925038e07244969121128914de1f283e103b607744948fe9129114ce1a1833114790ace01c82b289f300c490a44bf80f6498a259c6cf09b90b3636e82cc88cf0f8c27c4347848e4a6a0d4c34703510a463be829088a700dc1f744458926508a207c36f285d0c16182897887b71e8c31443c18dbe1e721c6c431284d0e0e3cb8dfa86f3124c207428987260a22012c72100490d4621c8532868b11c482140f5890203d219ec447097d0c0e2229116856708f43a042918cf230a20f8c467266d06ee0a58d14834f06841ed4113890614da066c80d1f8102161ec938c804b0094292808512b603f40668113004a38b425683df002200641f08a50804b0094066cecd05f62bc2012c0fd022627c417d80fd022606ec490893928ae0e4ca25802500320334188851725d617940f8828f05de040c4a986cb0a3e069c148906320d50a4640b84191282246c4c4893c819b515c4a986cb06060acc0ed833d0bca0f4418389110e221be414888ef21320ca4496892525520d8c0668916867b0a3c388891085671b2c19e828f056625ac51881dd0e210cf618186cb0bca0f441838329067a288c4b586f9038e23bc502909906c64aa406689a0867b17941728393200d0beea25851d03b3513429181c1928a24e41f4893c834f076c0ee8a30822703f40d38453088614740df856505f6044c0ddc08512b5044e1dc8329037e008c28e81c103760c4c00c851502260bbc0ec83c11262424c011801101da0cf44b789a51492033ca16433d804600440768443013a0cf49b490d50a9a25ec4e782f701f64aa41c1882c867b26bc4cb895f07060bdc07d882d219d0bee0df8023002207040768443013a0b6414b40fd81fa24d20d3c0fd126a254c0428297034206ec0e0891b12b6244417d81a712610bee07d83931d9a1dfc4a78707067a0e0c8ed87ff1086159c5f683b122e2198c4a482f383be24a214bc1bf122d069e1c983c0810b02144ab8ecd0ee6254a042c7511d9a0a5c042851d034e0bec1a28a5d28960f8428a85230a4e2b44552898f07d20bdc56f92ff214227fc1798aea85f7147417d43459d9a1dd4042851d034e512c1f08a550a2a148c2938acb153e261ca3582f725fe42844fd8ae505e701bc200909e834f2afc3ba8ab8810b148ca268085034e2a92042c2970ea20bcc28e82fb0a4e513452785230a3a004401180f10a3a2ac44c080d115360f8428a8ac7010a51542008e46810b004400c81f3010a423a179c52305e60a5c3a8851d05f6149c28e8a49002200640e681cb142227bc15c8081040d0bce38082f3052d0bee22a84530022008c29386e50f8e1c7c1c6835106be03b416b42f3a8960fa43698527212614544bb8a45152e12cc17985c50d710bcea2583e90f7e1fe40e690cf2862283419481a128c10a5e07e944b0a3a29f4a268523150a0fa453c40fda8963b3407e87510eee2bd4291851d289a2a9455f83e915bd03f607e8956834f424c56f944b07d22afc371896528b503f60d3945928961474a2682970a463f9c0de8515073a198c9b78f150eda1aec37f87190ace149c4b282f328da0df417d89ef156a)) (q (ReplayFast.packedGroup 6 0xf9626b855081eb182407a43e38e56231c90140f58d2603d21f0d1550fb10f7e6df872b118d0f76473913b263d0f6e008846b13550f260ab9212878b004424d891300b600fc73780b3011614ec0cc82e7020a3faa192c71d06490ece43e881b27790dfe9a9898486f713bc16d43758d0e1ca494c808886e709145f840c9805e21f443d887f09fe048c06483ec86e3089417f4357844a261215ec01100a6106c43d887f208e0d5c091844d092e199c386807503e60af43c7905c86db209428d921a86af014c800886723e64e3c87f41878202061c3fe88930a010d06064811321a509ce11485ff04e64d92136c81b041608a486c92fb1ffe08b4136870b0fc50c860fd8b44816f11a4564808d04fa126c318911521360bb417282e9016d0c560ac89d2861317fc105880b1036189c51481d485ff09bc9fd8a3e85f71afc2a242cb8596128a17cc25f03f6087449742f38c06097c9cf89e8859b29dc4c142bb979a2f441f48bce856f133492442af825a36da06dcd2519fd03663bb877b1751000e06d800301b10aae0a393128553275c6df429f96f62c9419a8b748517414c145429d8f0a0eca14bc011135a442c3b542898836408a05bc199016d095e61d815518b507ae033917b092a0964a00841283b307ec79f41cd88522f220e0c1fb1e3d06f60a79446835305fc325419588ea45f4898840681e7089c6b740e391fe033e368887a804b05247014023806e41f200fc059047626a200cc52f1485004617d8011127a00943749453004600649ff8ecc80231334a258011019e149c00f81c0819f0044067851501c6007c26680230032512c7668945037a0fa43bd8aa281c7006401283e307c21c3450f401f8046006476693fd004a1b9c00f40cf802213340ec852a8023008c29185130a4a004417e82ff1315004601280cf00221b9c4a240118046004400c8ecd004a0f941ef80e30ef6174c56e40e3804a514c2c28ae2819f004401280e3019e034c068895f081e07344b340cf81c6031401280f314b2262c37580cf13760db416d40f380460064766877b032a006476680230ef603ca0cac02512de2bec4c940f380320094067895b122e24b438685632159038e01280f312a606540719452832b006476680230ef6256a079c9530db2008c00880191d9a009437c88ef11ee42644bf9073039a1b6c19483ab068203cc4d9840f142903ce0088019004a12cca18854721a2259a008c0191d9a00440128935129e03cc3c289530dbe514a079c0191d9a004449a894f0efa256a00cc02507ca0f8c3b8879f0f1a008c00c85df04ae0bfc07986eb129e256ca20837f28221b1c37f87571216433436681a881e700943c6895b04ae00642ef8023004a1e343cf877106fe065407981eb0e12253c4969441056d065612b8771051224b40ca802306fe095c17f80190bbe00943c6879f0ee2253ca2089310eae477487d86b511da0cfc84a89250bc60c84179428980460dfc12b8771125a0bfc19590fa84af00943cd8952803300943c6879f003225220d4c1a9128907ae0128931129e0c8414d892883cf0dbc86840f3924a0a744a740e38dd624b2011c0111269007ea29895a8023007c01283df07c600442af86e909f60d84079401f804a008c0f583db287e0d9c22a844307ca007c225839502e10046008893c8047051414b401987ca0f8401185ec8023009400880e3123615e44a08101072607ac8b185670e1a079c1f283e30d8e1b7c28c8952802307ac766802512b600444a7877904ad004601283e507be004437385d280231334a2581e703e60f7c008801907c20704256944e83b30764a2542578782254a0f5c7a30049079e26680251242079c144895b03d6253c3d180251d9a1de44de895283d7009415d87a103d6512c0e084ad0d59079e490802507ca0f8412b896d0f421e64a288953053e079ca29429fa38640644c642579242008ca328257061e009422a83e50032112c1f0878f22c60f4c27a898d0789095e22a83e508960f8415d82af078907ae31986a883cf009437586e705760f941f0896d05121e543c58647065250f41b3836524424a3c50e8a09140a267450c82f903be420c1664107a6b648e47a240fd825a36ea03ec03721b900964ab802500fa004400c82ab1c2201fa011c4550022007c00c844b00460f840f681eb0cd901f608380fd0c26255c03e82a903ce095c14f41e7820e03f430982a908860044127809e820f14dc07e895700fa041ca26837a820f17941738309020e0dc40f3807d12ae00943d6839d01fa184c0f182a90032112c14180b10afe0dca184c07d12ae03f430982a906ae0a7e4a7861d124906a61f283df0bb5041e18485e481fb01f422a844306ea18ec1ee80fd0612448207ec44300fa11541ba8957004a14dc31d944d0f5a0f74191853307ba0aa4789895700fa115422183750c765134083853703ce00943d6839d0c82086c2df877103c60f941ef801107c6006486b8969062a03f43ad86c7040e46ac376806d082a0f240d4829f1e990f760f3807d12ae009429b845508860dd431d944d0f5a0e743b881e30552006419490d712d21d6c20083dd062a254c496891110ae245a1eec3e507c60f72200c57f208a08120d4c97514822a2c54081a914f90dd629b8957004a079c0f1807d0552110c00880190a52179417382e3062e) (q (ReplayFast.packedGroup 6 0xe8c3d8431b88ea39d47e48cc708360c6c6f1834509410c6e6638fc9005e197479c8053083611d41ec849d025e3f2c13e82290bfe0f847be9051048a3d641ba8fcd0d360ef416181f300ea4bcc3e281231036443c184887f042e12f42e185c911fe0c6a1f0c3e70b960f5421b8b8a869b4f44876923c834711d41ec852f22464f420bed07910f6400450d886721fe077c20d8475231621fc091887d1256233c0bc817d00b24f0401791d1215207f40d190c684b7206c1058235202e4e0c9b2910f231e170c2e4872304b614c44234345883601649e0802f08ea21ec43f900110ce048c50d9273248a43fc8c591d103be07f441e88c31132140435b84b9272a178a05cc11916d502ce059883701710af60079126817339d475c80b3017230ec20d805320f221ec43390ff0bbe0af46bd86090d2e18c467793c1208e125c6b942bda0f221ec800849d025e43e467740b988e209240458e7508ea0f6405c8697068a2b242df84b1057a32ac6238765222a0514667852f07c24f4215ec47104922b242df84b10d2e45943738721068a1824045907907e600bc15e887d0eca173c4958145069a18a2258c41722fa00f497843f388e21a5c12491650e420d14304808b0836014c83c887d10fe24ac09184eb005e0af46c381630c3d02e673a80b907e631ca203c371193d0fce24e824907e611d420d805320f200bc90b887d10f621fc08d8117125640044338123231601d40fb8e9b0eca05146cf92452782431a1f9c12f039341447c740b9893a0f9c20b917d007a10dc43e887b10fe13fc09183ef07da133463985bf10ce11c4124847507b2014c90b8075231604540e481cb09fa2f9c3d7852b0dca02e484986a122ad0d3624b85190cbd0d1623882491fc50c8e0188053082e11d443e887b10fe13fc4338123246a0fbc8c591f709d617349e14139874e26da059c0b30c96346c73a847102720c8c1258c68864700fc238808b1d3610cc5398aab130613342df8323068a0fe41a683f31e7e4d5c6dc43f3869a11d47609339157a37046c588a7046200e4164880f03a90d360a581511c5d0d1601f805b23561912191c03f01163ce47ac8e570b5a0fe40a48de31c1a3f1209cce750272058c19186a483a344e490741399cea198c238808b0272199c0e8834d0646325c6dc841b00a64f0407a8f3e86470d4463941d18a5a14bc9f98f3f06a2333a09cce750cc6011c238808b0c1211d424d85790a5a199c1a687710d2622ac2778415094221f443d892b1016219c1a285bf0b9e4454a1b83f310421c5c19190f3096213244b080270aa61544025806300ca1c8436a840703320bbc8f782f10df6086c523816f018a04e426f80f1111a25fc16388ef03a21bd40ee8b0b16fa491c59b44ef8c12487c41284ef09c6173c53d9436869b1a441a686a5992e38842d7c02f0b5d0d3623a83d906a2327c66d8c5b0d1a0d34252469188ea27cc20a84a112c221f443f892b0246154c34782890d223c4a347cc9f0e56336a333ccc70bba3ce47ac802f051208c43e2880b03a6073c2df82c9159a395a331cf1f06a232aa32fc49720621172328c68d1c7d16be08c9216869b0b2411883a70072052c43e88851256202c424883b100e15442a981d5039e0d3492a81b309a216bc0fc81f5248d192e7408ecb0c330ecc8f34351a0f244e4144434f8d0a0be2130c23105921cac1a740b39cea18641a88d1b007a1824323841708e202cc75c917d10fa21ec49584ff07de0fb42df912f0c7e1c8412586510c9601649e08261208e125c79f465188e215e484e852d214902ce01e8647082e11d433c869323ae462497b887d1106221449587d7100e3ae468180b30ca20984740465188e2022c3048d8b1be2058c30f872b1b8102ce3498679007e11c4737864518d2427497180b302ee0964331821b0c6e0514946816f035e446c0f9820505460c5c7a480d925f1192e390808b0c3f187c2a9852d08ba125c314d1611b39187e0a88d928b5b00fc46d43518c32105c1f3849d06a234ec61d8321840e10dc190435187ce12741a884370c3e340c8be8c5b1c42222c43f4351807a058c323841707ce39d424e84370c523ce464b8f1322fa014c0a8887d10f621fc0ca892b09fe219c09183ef07da0d4403a85cd099e154c39285ac8c53058c2388647082e187c8be887d10fe24ac27f812307de0fb481285bf04c2327c62381510af214b42a987210e56477c66d461f840e105c2ee8b448c3b054463346199d963a042f6c3b322f909868be887b10ce400420b805927824e4c50d91b704c2467a2f2c68518ed176e34b82470e7245922e9d3cf2582185492644058d0e4c4a1dbcb2913462c6215fc27b057e0b0c1db8254830f17e433e805908ea0f64962916710ea21f443d8271010a40044338531203a061c2024585886604dc53f882a8afb14642a2401180221bda16fc01105bd0436008810c8223004408841e1802207822bcc0110d1d14ee008857c8a6f004429d453380224012294c0110ccd1466008870e88bb004422e40dd80220372013c011004d13ee8af87cd276d12ce43d924c845b1fa411644a3844a28fa22ad2590f710dfe2ff822506fd112e342844a86f70b242198a7306f62dc21eec47b07b9112e1329166888745a444784a4881f40bc9694261917e098485144018b7e405a1f4c1451145) (ReplayFast.packedGroup 6 0x61e1848323011e0ffc04291b5088e1104098815b030e04c49fa81771a1e070a0c3c3411e8a061c969831b1e8e4f5c42d434187ba23047ec815b08ea127425093f510f605dc8238e7703850c8e184808f07fe11c48da808486130c2424e83ff07c23b22184c3ff011e438404241b1892e06c2165c54308b9061e0d08186855f22ec6e1423984b223ca0efc07b1b3d077688e8f3883932b6c74041b18a86184422e419580624c120bcc07b18ed03f61148308810b021468d40b380f634ea042c0b301fa02120b2c34515b5041e3048d0a81fb39d408381650b1203f4044c0891d3503f6469841b01fa3a6c02384e916de05e45f8824506823cfc09190f682f316fc747823f005e106c76088ff061221f20b2c64702f2105c309849d007a172c46093050b120abc8d1811b91763d72083ce75020e234c08d8ec900b2022c1ec853702ca07749e887d90fbe1f7480087d7100a21ec2cd832306a206544f292b519b61054907419582fe06540d8803f039232c20d8c03925de04e40d781b1018e00220e4cc97269a502c0a48c9c832b314470c8e3f032a00fc9778e2904ba45a20cac6511c3105960458537083600bc7608b6b023238e49e292b48237191c0bc4107820e3b246cf83db1d35041e73a849d020e046c1918ded1d1a31d208dc49d017631cc1e28d9e820f191c0e440bb825a3682042c107016602ec04290eb1d95021673a811b010a05941f9849d025e0d420b2ce75023619f423a82351d36011c95a84e916de10542df82ca8113279463940858cfa127407e8089147221f40b2812f010a362a0b2ce210cfa022443e8085841617e427687f50a5a021208dc26d11a616bc73040fd805e197205dc107016639d407e841700b24f042a3847507b200f42e592d310c6216c42f880f0f6a400443382290bfe08e40e99273233e1ebc0ea918f070221bc135826709760bd438380ba822f046490c40fd882e4c0c309846f093a172c46092d30636218c343880f01fa234c08b811b007e01ec04f8d8f2346086c4c28dc28237166c66e4117a5a621943e488630f6a230401e841700a647dc03a811b022e07dc13941079d9202cc0838165032a077c191d1a718e5077e1368bd906a1065673a819502f2469c02c84b1080d065676583dd00b20dc42588f1282f3105c02c93c1007a4fd48be819502f221f443d84ff2002219c1f683ef1436467c2e281df1fe222542f14165820e39d40b283230b363b2c124914d005e016425c804725de0dc474744b9883612e471f90a722b112e608c86688647106c02c940b0646161c1b88f1286474adc7a34165883601642a393c1064645f2083c165093a12e46f68fd9025e041c66b89e51f1912e66d0849d025a04bc76741079fb2041c17c8f44827304e47a483ab1e2512c620b902f02f9129e6dc93bd1bdd103e3bb8ba68683014c20d828909d638820b2c59b02c9077666789e51f0907262a3840e82cb39d424e81650492469c0ee81c9094e414465741c98492453424e841b00a607240978d8b09d6048c43f91591be107768d38547093a07741a084a7825e311a1a0d1a719b107762078053007a105c23a83d922fa065443e887b10fe0c8c2f084ff10ce048c9829235231617341a041659cea05940ee826d0c320d4664b89e51e3d09b666c89e51f1d077620b8e7522fa21f440d84ff02fa0f442538351093a1a041368f1307560772253ce851fba1274346826d875e07763568b8282cb106c02984a702ca3d24443868524f1059620d805304da129c23a915903a221ec43f88670246462c27584fd02ca38640b181dc82cb27b42748e210b9e17440b2873683bb234c0ee44a79e8e3f740e8c1d1110d09b620d8547081e45f4136887d09fe05f2136c02f083611d490b917d023221f4441887b10fe0c8c27f889b10ce048c982923523160a242e684dd1e263d244bf83ab0ea61a04477826c881f00bc029841b08ea485c0ca917d023221f443d887f064613fc4338123260a48d48c580750b9a1eda1f9cc4713ca372a1d1c3b3240d0d469de8f48860b21f48be425b869e3e3a111c63920a107760ee8f491c323c8c275913922b10776443812310fe129c907802f1e923d8c34281fb110e08c473481a38f8a0b249c3417d8e8a092c977816900524fa2059ce7503ba0e8c059825b060a0fcc0be84750446103c61d8433045217fc11c930b03460d4412c8d7310ba35f2207c40f1aa1088e23a8223277217fc0d183511a72164c7a443f38166096c0ee830521d635ea1a8c6870e4e4a642524239962a286a0eec0b304b611d473a8305074633bc0ee8c3b00f608e469d41dd99de127420d805320f20d44017887d10f621fc69d92171036219c091812f0236045c87f807503ba09ca1d1c0b304b635b2182c0b304b635e2136c3050f0d096e1368ec904b60e8c23588dd11c23a021d1cec91cea3ae413683a31b3e0ef603d8e80874711d411c425b9d92103c74d42398472096a116c22d09490dd68778fd0868b087412e8a86863711d420b936c84db39d418d826d02fa31ca136c26d18e5096e23a83d90d16472c12d887c84db39d423a849d0836014c83c8351005e21f443d887f110a485c4338123100e046408d8117231601d40fb834506ea19f41364375903609ca1a2c3d91bda3d1472f812f1fb203fc47d8f5f02ee054400481af0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e625c8cbe897711c4022809e897307ec798441b85d2426c4da44039fb21a047ed43a782aa381a1bdcfc50b263f321a0cf1f025a36e218cc2b71ef90c561109128860b0c640aa93a885974dac82742b782b23a22150d4451e8908e647f8fd4842f053c57b41ffa4aa0e9c0bb8239054107be09c81df87a22e0a083c46d0d26041a0e1c83103de20fa0c4c60d05950596301934e82a711a44aa40b78b7e114a044c7630cdd01ce09e8d1280730d0401c8073044e47d2039c7cd060900e611380891d36059403989c5016e31cc0218153006a024c3e6887d08ea128420a814f0f96400480e8a1b070e00e44e287d1207a1f4c3da880f051e070c1338ec908d219344c184cd0b7e15442ab81d303aa10f417a8217031207fa0e1c043006a024c3e6887d08ea128420a814f0fa240f43e987b5101e070c234864d130613342df85510aae10f410b833703a9070e7648153806a024c3e5900127a227140a9837b199d054e23a803501261f3443e80cb09f6184c25084150f96400480e8a1b04b200e4985820d1d96217476640b781123ae2039c035012605940d0803908ea12741ff81c3233248c433c8153056e0c540ef8c4719ae327c0398247016e336218ac7cd10fa11d4250841523321f4c3da803909f6032c639861300f64c2c6f38def04ae37c215bc03902ca00d40e1815301261f3443e8475094210548cc849d06520adc0ef8c4719ae333c0398469219633642bc8c5b264614b43479040856f00d404987cd10fa11d4250841523321f4481e82b718e5054e01a80930f9a21f423a84a1082a48c433c9199029e1f4481e87d3101e1f2c993852f22c24b042e984cd0e4217dc0a9831519ae327c2349296862b01ec021864d1bd9054e18a815319ad0c5603d80430629070e23a841b0701059611380391d7239d40b28403038631ca1bdc0350896164c66d415388d2432c31d815318b5070e01a80930f96400480e817708ea010c21985950b4e0dec0e18ec10866296c09e84b91d99070e09e814502aa16140e183c31c5d12e63e6887d249a14bc21987d1207a1f2c43b93cf0aa21dd4266856d0e9613f497f852a86f7024c3e8903d02b20dec7ea844b27be12e47e8437b82b21f3443e87d1207a1f2c29784070ba6154425c8fda82cb00d40498e7508ea05941bd84bb0837106c1c5437b8f9a21f41bd88fe89771654667431582b20c542a88ded097313343264449848e468215bc14f0e5e112415b8a268807106c20144b58d023f4a259cdf10d0237ba0a9c5bf1309022604482270805022620d808880070b240a98002880700d425a40399d020d0423a8039082e08cc228405fa56212ca01cce8100724a143e987b5277a017c76543b590360ed2042c14f262500e601c8d5107fe021402f8039080635ec34288d7259a30ea201c05f007233bc5ec8d7a86ef1f348a4405f80be3a6a065c6870949017e1a0805f01963a044f2837718e5032e0658e8084af4b2c38940cb8196367c219804311b5032e25c92850fa240f41bb803908ea311c6638cd7011a126c30484691fda14b420184152196095c62d80cb199e154488a9388880708cc01a838a81970234304849b1fda14b423492850f9a21f43e588770fa6203c119803508ea0f641ff92e1249a23fc266867907ea16fca1b87510ada100c0ea80cb15e512e601a8475283d12c634684a481ef03dc7a4444b8d0e270202fc05f1d01101e0ac8b06872f00d41cb43fd8d1a49421f9c233006a0f8e34689c080bf017c1a0c0391a350ade2df82b680bf3e6c942403980720d0401c8415256a017a1f0c87d04164e0a0d1c7df04ba4b3a02fceb9011e0ffc01c8085082a017c0d1834115d2209490f8ec927ee1bb416d8ae91c0a1d344368e8e8793105c20a803f13f2372a0d1c1a300720d0620b8e9a839314bc463924c8347068c04783ff007202141e48415008e27e46cf41a3811e0ffc01c80850792414410d8415104a11ac84e815f0b7e0d0474781c903461f621e4c03906f7106c639432189ae0f2218dd1a3120a276400589071b2622ec6ca428991763a420eec7c309f1068e4058984830f184c1f0403987fe07742ce8eb9011e0ffc04281a30072011c92d8e8f0346011c0c38ec90682291c0a2846b0e5e0dfc2df83fd099a484c2ca8ec083470c6c74d418780720c6c5748e9a807300e474040f582be188201cc0f5011e0ffc042831b00723a6c0b2c8d71b3d00e604783ff010a0d0418d816500724fdc828821b18e60d1474781a3051105961ff849d064232aa07ac08f07fe021418d80f507ba447474e40f586820c6c02f8471030e00fc84e92e3028a03d41bd8e8e81eb01642258e891d3e2b6c0b29001087a21ec1f188ff1d4203d474c41878636061c4088c72801300e40044187814a061c65543dda7ee4b521edc03f08e24b8c1e2c16f01390e066f1807b198d0d46888885a86373ae418d8340868b07ec740434180be3812191cc71234e3b0a18dd02f18950c268dd88fe83bb023c0424187a56e372a02fc8d3011e0ffc0228187082a02140ad81dd026224ec4e6808714fe017c8c980ff0409077620a849d07fe27cc13f4187830e023c1ff8085227e3a6a0c3c49d0612061c1918e8d1bc6077407f8323030e3f2445d8f5883bb0c8c0c381dd1f91061e0c3849d06120c8c7468ded118236e407f88bb1b81) (ReplayFast.packedGroup 6 0x1ed4109843b07161054994424d87c6346c126917b04b239c40ff424d87c6346c93a807d0c1245ec12c8f3f03b20934824868d059f169c7ea424d840e3cfc0ec8233209216ac0ff8b3b0cf2409c20e824d0b7e3e1439f84690c7507fe01a822711e20e2c0ff87d2857713f42b6421182ba0b3a0ffc43b1531079644484250016004c1fc41b988f6400443b91cf23c5061623482470bb62b2487985cf0ba2138ca19866a830301340de40c9883a0f5c017804d11fe1d7443e887f0192060c0c284ff024648d48e884cf03fa07dc89b407d80fa3ac2093d2b9235901f603e84bd024e00fc8828ea6824f01f41f18d1b03ca06e401a807b2202016c21688fd09fa3a0494287cd10fa1f4440287cb10ee1f4c3da880f0fae1f54119850b06f2068430486471d8211dc92686790d1a3b3445582ef03320bc44798259042610f430381270ade15b470281810eae41b42cd890903e63ae484c81ff03a61b6c0e741e59a3601f41f181e5042239d214ad0210161084602d842d093604f42d3904f010e09640f9904903eb1a3476641e5877a01f20dcc3e300fa467474d417b8cea23fa093c233007a0f5c323845b230615bc2b6860704b205ec0c087570422242448588410fce0c740fa9384811321dc33a407d9d62367c09383e30c1201f4238808b13fa14b401f91a7011207949778537032e174c1068e811d8200f424980610c120aec20a926d11fa17a427e81b9115a22cc457880b0fc222048f1924d0cf20a5414c8a6913710aee47f930510fa16fc27f810707da04e41e884cd085a0aea2e9c08903ca01f48d38ed5011614dc78285790ba621ec23d84a50d1a166c78645d3a00218a20f2c12700fa0f8c04485d322020f9c01f849300c207943188eb883cb11c404581e48c6308344b08ec1234e3a3c7408959085a4af4400462984ba478a0f2c24b03c9187e21688fc8ba711ec09383e707c6182403e8471011627f4249806101123c04880842d1e0a23f427e84c50aa215e42a292ed0a3222bc31d88810cf249322e6c88f2499049e846807d07c6049c74d41e58c1227f424985510c8614641a941b988f605fc2b74127811600fc093842707f1049e3048471011627f401f849300c2109c47e837913e6142c061407d9b3e0f8c8808d1b0c3e11ec1f181b900c2022430485cd00fa049c20a88fd09fa08342498ec10ba618440a38e04824f00dc23681e50cf2440c97b821b268101f6106847b09260184304907513ce01f420a88fd09fa174c760407d824e01f447f91e11faa1a3479f461fa11a06e230cc233138117360448e7483730f8c88081b90b9a0f8c0448da90c32378c03091ad0fa240f46f3842d246e0a4c6c546198b9a33ba308c0612279178e88083e2837317340dc8dca8b9b0f8c88085cd1d71174e01b847b230e4c4c3e58679200221dc8f191330ae517362e985cd07c6124c68d91ad278e1f2c20a92bd1d81174e2e683e3037244047be849300c210b447e84fd1aa2053c4818f848b9b0f8c88080891e02173404483e31a5e00f423d8061085a23f427e8f05044e024c3e588770af24bb20dcc1b907c5173604483e303723bb22e2c19d15ad132601e930487cb09740bf928a877716fc1ab4089811240dc1f143978d2618244fe84930aa218ec39a83538992151426290f08113022475842a5944a22941f2427b9f6e3f0c8b68fba811316741f18089054a0eec2e2827b2202169c1a98a0b1bc6379c9e58d8a86a736bc6e48dcf072e11dc1a984b084f709ec1f145c587760a941f185cd04f6169c88080371416171479c81c31f9917162e284d725c23cfc1f98fd48b9b0a941dd83e30112172413dc0610d2e09ea1ddc2a507c602241dd85cd1bc6089c88085a71b82379c8b68df08b9b02241f182a51b960eee2e683bb0b4e3ae48808ecd044e0fcc789916d1e7d17361dd85c98b4e3c7c1f98f908b8b398c1f98e208a9f056498942a587c6018404485c5085a23f427e85a72202282c6a88cef08f634ec6b68d7d1ae63414346852f09ae12c443e888310f624ac3eb88770a9e15b410e825d0eee0a922e2c3e300c21a5c13d83e30777124c304869700c204f4505842d010e23f4101850b04ee239433983bb073e318a13dc24725ea09ec472842d0a1623f21f1c4bd1d4d02264f28088838708cc1f14089811206e623492bb084e018428788fc811312f47cb84bd1f3e022402186090b8a125c09e843302a619342e781c315820fe43b080130cee06e441f45c5897a02240218469083617142198aab0c9a13342e492850f9a21f425885cd0b4e3eaa2e6d2e11c8d172679392e11c35171625e8d5c8b87087494045af884e2a844ee8379203d02266708088883711dc23d8dd280071334001427b84f60eec160407d820e46f42df821b00f90c0e30484970606117213cd30f08361daca1b4089808611a434b843320b2054c13c83f71062173c0448ac08b5b11a416d86f10ba24812044c27b0111161e0f0820484c3055c1d4872b22c22134130458584964a522bcc17f1ce9155e7cd907e8aa7452473a41a38752068c9294551a61e1542264c545065e132401345518a42151435f85d8818303042a245318a421172280d3ab0ce113ee89782fb8a320bec3a444f9a6be3c4a277c3af1685137e06090f289bb2d4459f8337168112f601c8eb081870cbc01384c90185)) (q (ReplayFast.packedGroup 6 0x264001801101ee270c04584bd0202049c02380f51cea061420a83f8830b3ec4794868d03f60ebc10e88b8824f3e7c0b181271ff639d2093ce4701ae3daa080c0990006004412580f708e2182404584970d2e2b2429d9436813301f463980110132040400140999d72000c238860901ee00444e1824b02c601f4093809925c6002c98b81851e3e372c7c8804d03a106160c28c4b10be21fc7409141241e37c20c2c02f1b1638848f68ae08133000c00880f708e21824045849708ba15040d8824b270217a4363874301321902093c02f08e21824045849708ba150429681b104961a5ca0a87430d8e17a4336858123d2102c0058415014605144228e9a822b046402690bc8203011c97140f7800600447fd80030022270c2d5401180220f8a061c25d0885004e0338114802301f4639801303ca01f4001808b08e2425c07b8345040e004400985950aee05bc0ec8b2d16261494a318afe8023004c0f28003018612ec31b80f70022004c2848003011611c484b807d01861a4c1a282070cf2182402280c5005e11c404585950aee14ec1e8809f03b22d245a18b53165a066c20a85230a4a040409c80d908b22d3c8618afe8187000c0458471212e182407b8013036201f41038593054e0d142ca81a28027000c009812700fa000c23880f70022004c02390c9078a0684304808b212e124c54885d105b6081c061806b0a02102490f84c10a8a1c5c38e86730506067c171838f0a32169c37e834509ba2d445968b4322d62d3a061c493030a1c5c212866d03da23f487281110185004e00880f70006022c2389097092601f40e586790d260bec2a893190436004c0cd41cb8396124c3048003011611c484b8551225e169c17d41cb856603dc001808b08e2425c249807d0c1205bc1038551225e0bec39d82db12c2072a159c01101ee000c03e8045011611c484b84930c12081c2a8912f0a320614035850108120d140ecd4171689004600892c7000600440ec81270006022c238909700ce011c0c284930e2e18240f6832f018604442128bc883b34324008418589260d4a008c01100ce124c8bd8661022b451c28984128133019c249917b11be19842c1401180fa03dc001808b08e2425c103860903b202640c780108133022c2389097092618242a88185225e454404c8519184a151435f84c105b6072c08a8b41168e2cfc06990b283972c6459081cb16250766001804521c203dc0458471212e01f43048185002300442c981d9054f18fc8628ede83b3081c1a281a384360f440d185bf20662d0c7888ecc834744bc3a486df169a2d0c5a787851d990616033808b08e2425c24986090aa20e5c27d4127a0a218d4548411583f6049a009c41d005e061420e802f022a07ec9338df1002637020cdc21b1b963e447a68f1f08f601340d141858bba499c6f141279e723c4c0ab8e20822b36e40648f3e81ef000c0458471212e124c304869704923b7c28c863f0dce1d24181854509821544212921e81cf0e7c8b140d196aa2d5c1958b588007000c758408982fe05349a14013875222e2001c0891a360f8c001807d024e03441038185082a107407387050026247447e81fb20de066c78f40e78a7a14fc08a8e9a81a3000c093807d040e034407b891d03f60764073858f1da903de249846d0c12117429b853f0a7a0a9a068c07d040e034429b858d123a07ec07b40d183b20342153cf85022b43cc90540d1883a00bc79f92850466497c3e9892723b204543eb880f0b7e13340e78107058e03447ea8e590d1a47f415383a91eb9049e93a8127106623e40c28415044e23c43e9880f1d363a3c3e0920b077638120c2c477005e0bc2093c5891d81000e75c8003011301f46394003800611dc68d8089006a0f8c249807d0c12049c0c2820705660c142e48e8103f64a14119891d0f9627047f690010cf223ac12c912507064612182cdb9250a1f3443e84b1059f169c6f842b3806a1074904838b10fe08cc5578db8830b20cc15984151d3611a43048697006a0614864830512a24f3c3e98721101e18ec2df8e8f06ae3812159c477006a0bc2126c5bf0565049e0018d1b01120f8c01a84931cea11dc8a4915b0f96105495e8d9e800702240018d1b07c6049c18e845b049a079479f83f3059d0c7624d841d0639126e2ca8de6824f02240018d1b07c6049c22d849b03ca3c1224dcd1b0112000c093845b006a45240a787cb200201f468d803507c6124c126847b009a02a498982590cf244940f2820703b23cfc2d587972309116e6e58f851e3e0fcc2c98f90824f049c76a8da904663422093c41d07ce4f1c09390691bce1a342c98df080070f8c0448d1b08b6107474d81e508d2105401a8227219206144788e591eba1f4c3e782c90566203c3f581cf0b7e01bc00183f488b702f4126831d806a11ec178c227071509366e581e51bcd022668d83e3049a0bc403e803524ea14bc23b8c97250a08cc3e5808907150bc61f18d1b049a49d42b3808d006a45ec12c81ff082a10745e491470cc20bc418e81fb250a08cc82487d30d1a203c24986090a0e169c7c881d308d23fb42df85450a3218ea18ec4fd0a5e11dc78f90cb044e38842d388f1208249447a487cb0eea4c72178c52f08ee499445687cd22964a1476a424d9a360f8c03e824d24ea45ec12c8067006a325c94282330fa6) (ReplayFast.packedGroup 6 0x377c24280c3128e3fec6618f57009a07ec1d48231104d030e0018ddf090a11c47dc8ffb1eae0ea411882611caa46d4661804d03f6209a02fc0190022017c3a9848301861a0c15c82b78c060adc9de40c38022006469a8db300be0c0478c405f81a6006602f80190022000c06183950006004400c805f01861a0478e8db708f200e42528f2710fe40dc64a841d009a2abc17f40c39f123d0c6f5868d08f600e42528fa910fe40dc0918cd3083a474a02fc01908ee030c340805f128e3fec19c834905f20ea434084a511061f5c9be42f985f2310a1a4c7530d0211dc13284a511062354301865a8673004419c8d9080bf030c02f868108ee0e0a02fc0c300220ce402f8dae8673004400c80c30d0211dc252887d10363fec2518f128187167406140c989c24c02061c0190022000c6f78e850d1a11dc01c83391ff6030c7ad8f55019240dc65043398d1a11dc7fd8f4f23d6110a00cc59d0031070e1da887c8033004400183390032070c3408479069236dc8ca8cec86930d241cac3b31b7d0d2601e8681289234e20e1cf431aee0fcc6f5401988ee004419c81c30d020d2402f919507ae0064675405f8d020f5c02f8db486930ce400881c30d0211dc1a48383876612921a4c339007a00440e1868107ae512469b868100bf180c02f41c388ee000c0e18dbb19e61a348ca41c38692000c1c18d7b007a070c01c8a0b1e590e0e01e83830d1a18646b880c918790e0e79e80c919350d26001834908ee36ec6798de507fa363a1a4cd7b007a070c79e93cb1c490ce6008800324960ce434084a510fa1f341a48f1d250a353a1a4c00300220ce4340924b094a220c46a8011000647ac8cd43399e4635541f98dcc802300440018249210a469c0df8335858a0b04146c1e3051a0822080c04d06e1034e0018fc08023167400880d31eae1dc408042b79046196a008c00300220d246b983631af50046008800301a60d2419a8f5d1fa61a0423c82b7006e153c1808de0856f3dec15b8338866b0cd41b1c681260d0cd619a8fcb007214bc35881ed1eaa184471843498ee20ec43b38a01254a1aec0c2896505850cd67c08f4f063350ac81f840681a71dc406941ed847a45b2008c77101a60c64001839b03da00f400883351876311c23d931283db492c0f68d51067300d498943199eae0406080823d1acd004600883351875004605e8011083a4e9a0f6c3191aa1034e00180d314020f0c0f68106866b20cc6778d73019235b2193cbdb17be2f820f6c3c3048e034c00183ba81a73fec00181ed01a604f400183b103ea09ec234940f112e1744141c52307e907b600180d3027a061400181f5071e07b20fac39507be3cc209ec469048e0f0c31e940d0c82174403e860d0dfa424c17181f481a70cd400180d3030a0ec41f1827a81a70a0c19a8003071e424c19383e303da2e945ba940f0626225c1dc83630dc204f44f180ef172a2c941ab83830a9a034c72780391c850c9e849863d261e1b8437e940f05c60c9a141c3350006081c19c8185076206fc0e08283097217741ca8ba5072e15345ca4339840e000c1c7833907c607b45d28397169a2e541b185dd0a9a2c9219cc0030c7a1b84a0783e303d90cd60018247078618f49878767054b01f437082a485f70bec22e433386662f045f4833517dd0cce199834906723002199cbc506662f0a1fccbf70ef62fca1f1c3951eea3f046ee8d671fea3cc21efc6831f81049e2918126878b0f7c55b843907890f7e0158037193a4cc41ef8cae878b4f3c25a931283b32d7c0ec8b82877726f49f19088873f347c989941b1c110e6e3408d7b1f1e20cc66c4397974a2e9c3b9851d17450e5634686811e8d0d0e1a18ba4871f1db43b382e30d761bf21c1c5150a4610321abc44127410d0e5c1834316e90d4e22693a4832b10740ca434583f63362088c00f02210a7620e85ea85370a6c14e4013892a004a0f2c1e510a50cfe0b384e6867b1a0c8e6433785ee427a197c4231dd90cb6213833c863b106c7ca84851ba1049e0938b80860b1af4360874886073fbc8a142f1806e4c4a088c4c70221067e0cf8b90854b503c152411182221432159ce990af23652153c061085a0de496c4185830a0a9c3c1878517510a9e5c2877f170d01a62498068854b4bfc162429189fa240a141cb29164e1dfc592427b97462e9c3b98ba483eb0f0c19341ed9706103c5d241d1963a2c9c3bd8b2a820f041c0e887850efa2eaa0ecc33f16e907465d1877b174d06165d28ba30f022e0a068c18501a1072e6048c03066e303a008c0111ead042e085802681b34be406c84c3170907065a8938b169d068e1cf8296833f2e3c3b98b92833713cc0774185830a0ccc196418596da0cfc5bc4127971a1df45c9410797062e143bc8b888203359c13d8f7481ef0e7c1cd867281eb3d8c69081591d7d00460088c9e80fb304c60b8c0d05221dfc60a4011883a3d32001ceb1097a3a9c03e8c7300060044a058003011611c484b801100fa03d4103853d0a7e03dc20a841d266607040ec40f7800600444398003002201f407a820701ee30cc74040f781ee000c00880f504363a040fd859d1cea04e40fa88b881ef000c0088e9b237a086c08385bf01ea0d1481940f5811611c484b84930a6e182434b8249282a46f41ca85e9274902660a582a4802301f425e80991972))) (q (q (ReplayFast.packedGroup 6 0x310210fc75304e2310c6c2841d023230642928bbc82d3406c2814019849245348d384770032129443e887b110a13fc800880702d20bc41d582f91892087c6c742f982fe1fbc9a1814918bd0bc66e187ef194105a6124837302d200a417840199b5a0064645412781120634236801300221dc40018d1f0ea60be4697812704364c1c3b6839911b20ec450082e30c7644840e590bf19cd072e1d581ca824f11b43b887530006049a17cc46d05f106760ce8e78819316140b4824b0191067600180110026063474f8753011211b43b8819d025e0a94124833d281a2fec05085630c82309c38d8c0b06763a22152c4770576352a0cec0030022004c0c68e9f0ea602242368771054a469c124914d281a39d419e819d07560acc179419d9b7a3274714817f02322f545de819d27690cf6124858502d20322152c75308ee1dc46748d2702fe0a946a083ab05e60ec478a8bd285e72f542e28c10854b4cac2fb826f24de50e2044c18d0026004400186811d3e07d4340846d0ee2000c044822b04925034a0590f50142002c2b1863d25fa02c490882a48457000c68f421f82324d22044c0030d0239d404491a719b211dc904887b20021fbc6d1408980061a046bd40198af21d72009c4770022000c0c680890032004c01b822b05e639d41548039094a05340a3887d046e3c4c3e6821f1c350bce01b8ed9094a4c4c43e814d028e1f347898e25043f087c8fa422b806e11dc001807b045604bc73a82a9094a0ce40a682371d150aee2528237892a019c3a98477069108ae01b847705e6322c0f683390455004e00c8089031a11dc00180131e461d4c01c84a51e2e21ec03384950679004e23b8011000601ec11b8753025e39d4252887d10f61f3443b87bd00260cfc033849504c20aec32b433f9e96328c0a68950802704bc1238013067e38ca1a4c87b067b098432b8877057709642ef88e9238a104a11bcef1195e00ac989814d028e3d3c71e8247067d0066044818d0022000c00c81f50d0211dc3b8800300f608dc15d807b08ee000c748814d230e1f3443e920919b10aee03d800325b616fc0ca8cd8846f438c20e81ed2412086c43e82bb0c5902260c6846d08ee00443b8800303fe08dc3a98089094a21f43e691f50436049a138c477094a21ec43b900100721d4c3b893bf02fe49cc02b8bd523c615c42b9819d15ae09c429a8503182222641d6883c8673091c01b84a5262621f40a284ff05e10226008818d03fe08dc3a98771000602246d78ed1060305fc636408988ee00441808339094a221440380891b7a0534159934281130224744433988ee3b6c252887d0f9a50aa180c75308da1dc417cc003048e049a11bc477000608dc01b82f91b763b6498989c1029a051c10d8f13067e389217cc03708ee000c78582f3894a4c4c43e8145029a1f3427f91f504363a44178d2db253e4c0215dc745045708ac771423788ee3bc46e684a5277e05fc4f38001029a051c4e08f4f1c7a087e10d833e83ff1a0406940198d0200620c6c011023b1dc42d540d380063b2a008c59d0021017e21c8ab68023017c757805f0022000c069811d1d323b147ae83a90d1a0a3c10f85ed119a3a940c68c70823b017c75b80030022017c0698f5d023a3b14340872b1eba346487082251cfe42141248bf9037e30945f982c517de49641958be8823b3d7404789b1023a08dc04a87cd10fa36fc7e9411d811e26c47ae811d1d8a1a0423c803707ae08ac3018097225a1f2c41a81ff1e6e01ec66241ffa66201ec73f411d811e26c47ae8f1d1ef601ec39583c481a7017c7fd8d7300be000c0698e99006e41fc3e6887d23ce3f4a069c1ff0576017c3b8800305e639fc12383c30602034c23c8755065206843bd82f12836089c89682f917ee149c5da82fd02390c061138bf305f3091c73f42f39e3a091c1138b5e83ff017c00880031f123d0c03d844919a6096420e81fe8577017c00184b4856f097c15b42b98d06120c179428b876a234202fc05f1d61098624a80670d02120c3a9888310f6195c46a88770bbe27a4209843d0575063621684d480bf00443b8800300be1d9c987818c80bf0d8c02f40138cae177c009418d8eda2804952818d06ae02d2118d40d17f5049ea068ba681a72e9c1d892a50581017e069805f000608c474f8261024e05844a3821b18ee1a341478771083a07ec4668b8d169a0e8429189990eda041a130c003024e43847b08e0904c23f2a093c4770d1a049a118c05f0d1a11dc0018ffb024f46546bd40c3806e4c54252405f81a60044001805f01863a7c0938f4683db1074228412788ee000c8a28d7b002201ec0018cd9083a4a72061c0031d3e3a1423b807b0186049c61e8ccb08e2438484282490a5e0fa462f41278186107468f90e1210a05147e5852f232e3822061c07b08ee030c66581ed1941030e904887d0f9a384c4a8405f8022000c02f8f470ee2000c1e18449254a01ec66c841d024e041a02fcffb0ee23c8c6aa824707861124952822716b22d943be8b5e8033000c7c740118022006402f80c31e5e3d74001833d1f79030e00c805f01863fec6b240c38032017c0018fbd00223cbc6ed8ff51ee5017e00c801100be030c11886830ea60ae43b880031ff63d5c1d482f9254a0a2c60842f997fe0ec45fe42318032004473d40c380be006400880031e6a) (ReplayFast.packedGroup 6 0x183a098c15b02622732096c12d1e3d0b5601c8d32857700e4794418d9d0205260c681491d350aa620a85df228d05260a48ec8854b00e46ea4283825a367a0a4c1491d6109c681b81fe80470a64011426d91ba37120a4c18d0291093601c8e928463172c5a54223890a06020ffc0391f5906060158180831b063476441e182da40d20c6ceb11d8206343458477239621f4105840106d9063675881ff031a072e01c8d5c831b06340308427154216bc0e58fe50a224b9c220840c83732374677418d9d623b040f081ff1afa00e4345894d08ee0634926887d0b364dfc6ad418d8d16253423b8425044630bc926887d10f6166c43b8c370a5e06348dc9265187a17dc615849302fe06e2111c59b084a11dc8e5887b200221dc69787ef1ada3d4c677421f8d1607c20f0ceb10b4e07fc61f81fb0d1607820ffceb10d163b040f8c477232907be1038b3a83c3081c5a641df8d7e17520ecc46b25764b9c2d78fe4815f10cc5398a47008e022c02d89631a26407c8d581e101c202ba0e5d2bb0882010c21383fb0b5e4b920e1c059175906ce297814f05b9067602c8b38831b19fc2fc894d256104462428ffc8043008408841859bce04b47c2415d82663e120a4c68b026504f62128825243e451c2d98a748267172c9b9412f884a45ec905904d228d03266f3808988f63ff2012c25116bd004e0068eb0801f11a49738fe527dd00360448013001a088c023925d0a362092006c0030ee20224500800f001a004c23480250b561d141e88b83020e04e484981b31dc218e40ec402580061dc40448a01001e4c1c01280890e42003c009859d00060674113815c804b000c3b8808914021c8400780130e8a1ce4983800302660092044c0390006003c06987530385003e006800303e90036044800d001e1d4c00987710b5627940018ba70eda0ec495282d4801f0034044800f08ee004c3b88003025e16ac2ad85630abe07c40ef814901920d841aa813d066606346a440c98026000c06441498072086c31c818d24163582064c469027a0322097c0030026022400684770ee216ac09781850ee211dc13d812f89d211a40d985150a46173c2e8921f07ee272c37e800b005215941728039028a412c98984111ac10036044800f00261dc400193210d02000c78583e70ee216ac274826d00723ebc90590c9084a43a4a1985cf0ba2398400685330292125409784b2811302243a981ca83bf11a44de83c1058a18e40d941cb8d021dc400181cb14022e9a0e5c681000600e40e1c01308d21dc40e18ba7030b0ec40c241c3871e424c293851d0a4606cc28a8c07177a307460c92ff183e2f84037833683671474141419d88ee000c0c68d711a921cac0ae418d894a21f43e680350125057601c8d711a9235840e481572192341a09ec225044e3522044c00f011200e40098ae900063d846bd8faf2192482c1268e608113003c009800300722ba47b08d7b1f5e3f2c3958ce10a5e056455b802b19b1003e0ff801308d21dc40018247281a02243a2932b25b63b7c2e884e904f6145429190670996003c3264089823a07fc0098003011211a43b8824704e103263b883f9046102260098ae9000616743b8813d0e421ce40998fcb011235ea012c025019207246b8413388d20124278815d026603b426f8a2e819311dc01a839e811302240aa8e6081133f2c2978035156d0096704941b1a3d004e0098eaf0ee200440618025031a02240ce8681019207ba0cec089004a1dc400880c3031a032409c83d10026000c7a1868d1705030e01280130022000c0618fbd1dfa35947978683075e097c11083b51265030e0098025011200443b880031d8a1a0406181ee82cb05340e140c38006004c762818d0e8a06746df887d0f9a13fc0618d1a804b004c7578165031a004c0018089049245348d3833d1eba0eac0128ec51b7e221440381b3133631c20cec0131f0905960098fbb002600440018f0502ca3d740ce8ec5133e34640e1c037055106761d58d4f1f12437c1548dbf00562214654880700f60acc9a241658006004c0c68e991fa61a0423c83391a31004e0098eb0825f05fc3f790b92685006636884f68027004c04483af00321a3414780110ee216aca0581de824f23643b3871708b902260088e748033004c34684770032493444188d501121d4c0b240c388da00dc8fa91870436051431e8edf2541022634684770006030c68f40198022004c147868d031a000c73a83af003200e474f82a50d1a070c92640198ee2000c5c185bd07a20ec49b0874504f62e9c59a85150ad62e6a009c0110ee2000c009818d08da022400c81271cea04bc0bcc0031e8d04bea0587531e260f4409c8c110eda0e6446c81ca824f1dc40018d3f0ea6049c23b8039094a08dc69941279a460c046724019833a063423680110ee2000c00c807b024e0924a0590f50142002c10f82bb02f204bc6354179849211b40508179057706542df85630c79087e03d849522f6237c14a827524220b9c10482c4824f006403d819d01120634236801300221dc40018e75024e08ac3a9812f043e2e9c3b6839911b20ec40e5ca0105c64cf40e54271a81a4c1a10fc4770576350a093d2db0b7e06546164019833a02240c6846d00221dc40018127234e09248a6940d00321d4c73a80c9043e0eac1798c1102fe21545de8d830232)) (q (ReplayFast.packedGroup 6 0x33bc2128d7903ca432c0268d2f1ae640ac6824233804a00ac23c823304d602146d4426b8c8e12cc6f69087051a403a119c02b04661f643e68552804b009418084250cfa16dc1364025804a0c020f2c46903c90096212802504d609b6677860308f208cc13787df2002235443d8659249a177c5358d7284d71a042d38d7c804b191c76490c904d62b4c012426b8c8e2b4c2d384b2839f129443d809da00208ca016c1cf0059009e8a38067011a11ac023921f013a439401388de83931c9c34381c883b3000c0ff41cf824a3b2a0bdc4770a5e05ea0c1c47725d9049693a8300823f00e493a849d057900b674d8d9f005a3b2a053c49d1ec600347ae402d83b200b413685a700561274001804d08f606842ca8fdb1fa20c6411388f113820c343e5867904b209ac1339001014e060c13888f10f9e048c3e9880f005601c40e782f705c241cc08f812525c109c67af83c3151109b6016826d03b102ee05d8fb084db00ac2d3824108963b32016c02d1a35017e393805f0809076601682dd04da0ad419c847b00720cfc0ec818106b610541388fb32196392a138cfd908d209c219fc04d007235846bf84692192341c08c90bd04e10ce624e82d085bb00b46cf8d1b1cea00ac026847b029e42ac2028ecd0b260832105c87d0416504a16ac5791e0900b60168ae905aa00e42a38ecf03be3aa216ac04724b611ac82d8ae900720b547558e091d221cbc54a837e85ab3a9c2a381df88d6022c2128825243e077c3768a7503620b72035ca6b00d6412a0d8c425243e2094235808b14d606c4955402d805a127476582d180063b2215ec0031f590ade6ec80031bad0ad67858285893a000c78442719fb207947e9426d893a37bc0018dec805b39d401c846b005a3a9c8738e04805b00e47538119005a367c0269219217a1054412921f0c263b2c7608a750bd229aa12fc49500ce142c2848294846b092423890f5014201140b7422d8cfa08b2119c04d04de47ca10fc52f2775084e0018f8c83eb452c3e888050fa61ed4407814f0056180c113821325f609644748177035e49ec0d5806f226a0ad40e741f1a4ea3daa0f4c67d0ff5076608c88f5074246343e6887d0f9e048c3e590010066013423d88eb00e2129412c8a8c837f172c1ea8b3283731cbc076c5cb222603b4431843d268d03b62aa911281bb126402d808d08e2443449b909d07b60a144b489a703d20372075c2bd01d5038688887cb252503062a280c1098203b2013c0e1004d03e623b80f8830b097c6f74133a6b2509204fc0031f5d00966f78d8b08f24942009c0130b4e0092044c753056d009635780030d59004e09989e502660094044846925ce173c2e8919d03b2061404f8013000607d48809181001a03e469c8f3724a2387a0c2c013026600940448003013e07d48ce81d92202003407c91951ae5004e0448025013e440400941338112009404f8011a2020042044c089057639ec044c08911ae04ca044c0250112000c04f81f503090226044813311ae3772044c0a5004a000c04f82870111004e0098fba82670094001809f0022248c099868d030b00e41438b6904ba097c6ec4133804a027c008892300060a1c6cc80899d6a09943418b68804b02240128f4481130224670813282bb088412e843d26ed04ce04489e5013e04cc3468025011206149fb815c830b027c09980250112235c01c8d5f07e6375a099ceb3004b02241ee808919c204cc01282d50112235c04f8133004a090401a8039089636c2099c0251e61032623d847719d9009604f8689046a0092044c0c91e8a032478f8133013e1a1c0648089128e40dc0c29257043606e4792803d13bd06e692b821b206e027c39386870fee4dea0c2c687128e1dc4789874f0e520ce20aec7710e9e3d7c01c895d17490326064813304e20222064c09f02660224064815d0d1a251c0dc843f124610540c2939b10fa082c7be8727270506e681b868d128e371c6e2872708ea06e41f0849e837340dc1e48dc482bb40dc01c80a504d9032681b868d05a102260448f45011239e40448d3b02660d0401b809f01771a1c11789c081130224099809f0d1a02ec6a980391eda44040f88f86817702246bc81330112027c05d868d046600dc4e04089811203246a840898266032404f808900721a347b59101037244140ae8029284106e610f8dc88113022409940c981923a340dc8132819304cc7468037284206fc88080c8837f00e40df433da44e2892099cf311f7e3a5404f868902650ce62e583d518410c862979111118a4e0a168c13303fd06fe0448d96833700e40afd1011e51027e2f1809e82a744040e54017881a005c08540cd85a2066a04fc321206e0e140c6832108e246d484e815f019a16b4758803f013e000c2d3815320063d8c31c81bf068503360c68003109e3ac41908471213a057c4a391b5019a251c19c833b80723a8a19cc039066e290c1eb8e92866f14bc7524333807237f2066c0cd00723e8a066c039019a3dba07cc47b01f10c860c685a71e9235f40018fc31fba1a1423c9194860300e475340cd9f52033472583211ea90256448809485f313f417842f382fe17fc7f942f180c2187a171c4850a5e48f4171889f0bf24eea171c17f0a5e48f40a8889f1152400443b93bb100e42d493980ab0ae217f40d7805722fe0e241d242dd8a42) (q (ReplayFast.packedGroup 6 0x30e0188479083a0f5c061859501ea21f43e684ff0a96461a07ac03911fe3e92061c479083a3f84018849d031e169c07a80c30cf24624266813f1c09030e1f380c31d9903d623c8031083a03d46df8681046e153c7ae40f581ea461c3e681d390fa08e2079c227159e47d2053c6030cb101a6012841d2115009e01285c1083a4c0c6bd40259d0231cc1808069004a009c74d409d893a000c7e44027808e43a424e800303bd00960348025004e093457481ff20a2086c19d8039256a10544f68faf0b7e2dfa013c069013a0094033849511be009c7be91a311a6029c0798589052a0b9c08182d31cda3a245818e3881e7451474e40a7813a01a401280271efa167412f81011d3d02761808069004a3a6c02390e9013a378c02390e9009a029c079409d808e43a46cd8425104a16fc02390e920a2086c75e9391013a231204dc045013503ce5748fce814f414410d82fe80d3029c01c80f303e201a2079c025014e346c034830101e609f44748177093a000c0e98ebb13ee09820e9d2c71d72482c2df859b045e23c43e987a903a610ec23b86230d0e3f520e9c8f10f9a21f40658ecc81e700e493a859d1f3d01a674d8d1b0072029c01288e301e601a473a8dd5007212740018fad0b1208bc01c88f10f96501c7d2406981e6238c212920b247616fc6cf8069044e127400188f10f96400478487ef1fa101a611783790056127400188f10fa61f2c3d4880f200223ac12c941303a619e40f9930905860afc12a83bf00d103ce4718de3093a000c968849d00063f2423d88f10f9640043e6887d1e021fbc065837a814f3a6c18080a7004a03ca0bdc4771d8904be23c882e81e704bc0794101979210545ae81ea81e704048bd8259258e35b40bd8fcf01e63fdc47841019f9635b4015917b04b245743e987cd11aa21f430d82a92589029e05382a50072072c5698fae814f0094053923b020207947e44101820248ec6f141f583fa09ca080d23b020205ae8838fca820348ec6b640a78602009405381011a36482c0b58def0b7e090432488f082d7441c76541019bc635b4117816a814f040433c80a703ea08442cd840284234cac96d85d109ca43a4212943320cd07d67e481f5265e3f2a0fac42508d218141a385cf0c1a2b0487994330c99029e08081f521d2482c0148ec90b7e19e407c859d0b36029c00684b3285608f43e987cb0fa20e2c4079001100a23ac12c81d303e601bc16183a1276608cc785400d8cf212746b9800d1af907d61088de31eb207d40b5c8f10f964004475826f1f95040607c810102d63f244fb826d1af105ae07c846902d61d1427490e9241600a42e885cf04e205149898d1a82d735b46f18ad31f95040676480f902d600ac08089f70b3a4c4c11693e51b1504067ac8de302023f2a0b5c469042213a44fb920b0ba2173c16d859d0b3605ac1388c250c660a7c053427193961592136c02b2626506c703426b8af24642116c02b289108466a28ceb020235c20fac23d1ad907a66df8681046d06360a88e74823b1aac08e818c839f109426a41c980063d12012c0251d01069e24e86790d0e06320c5c15103920b8a012c02518e505ee0c58bdc82e72e8410f40ad806a5122024c603280900b62fc826f0452292c00380ac804b3a6c0168301004a0124013c425004d028e46f849500ce02340b940499d3600b40128301014601240e7849d034e05ec2128bc909fa4b1c46f81770b6e34b4921835d0305073e0bd86470a8e3fbc0e78d1d12a21f3443e802b0a8e191c0e7847926261a0425081f51e11073e2128bc90a16451c9638495011a0a3446f417b884a2f2427e91470bbe4b1c323854722f609640c5817b0c362354441924282f7237c0bb8d1d074e254416787cb10ee05ec1f5418ba2f61254046905f0cca09c2024c4f1027e10948a3864700920fec5e4850b258e09aa09fc18b027e08420b9c22d0529028e24e81e9034e237c0bb8e75084a451c96380670c8e151c0c5933522f609b41e3831f1362073c7ae8173014509b633e924d110621ec46a887703d613f40c141e98c8e07a413688df02ee0ad415e42cf90fa21ec3e6887712a2060c6ba42bd9af2098672f82611e110ad62128bc90a16451c9638495011a151c146c19905d217bc29c82718a423fb2136c4251792142c8a392c70c8e012427883fb04d716cc135819905d217ba135c425228e191c02484f107f616cc82f88e884c30464857422d85da043c20985ef0a7214c20f4c0670c8e151c0c7818b266a45ec1e3831f04b210948a381cf05b205cc2d380a31ec63d741308dbe839f109402484f1209a0fea051cb1d16360cac19883b6804b00946cf406b884a01ac4444025860200940e780a3048a1d940a2822d084a487c2668ec9009a079473a90ef1d81028e11681e9084a487c266804d008e07940518145046643bc0808f5c846701341b88ee0845b4fdc57481e982023d7a012c30108f20094119822d005609ac136867d03d202146d2426d84660c04012822d04d600ac212854710f237046f690cb03ca05d46f389150b8d09ae180802504662b4c116c47904d6339c136822d19e109b66738ce302a2151c21290cb02ea337c08c830a846700941198cef04d704046a34233804a2b4c6e0815912a21f3443e8dbf059d009601285b719de073e33e8479039d009601283010466) (ReplayFast.packedGroup 6 0x2bf200bc039002e32e401c80171f5a12740018039002e3ebc002834f0049005e067801700ce012c24e800301c6001401280fb18920d1466985cd0b8503ee24e800301c60014012821d223e2272025c1e5092212740018005004a3114657868508f608741ac82ff223e177c0258aa7240d005e00b80cf80ce335a00bc0cf093a000c00b8067000a32aa067c06719ae12740018005004a03ec06740e3800a179401240cf893a000c0028025186232bc035c28b01c5019e067810f008e43a4067810f022e019c00280251bda11ec03581b101ea3604800887b116901ae0028025019e019c08b810f1bda1094412828f093a0a1c355935b00d6052412e8fc91fa23f6451a852f0571043e002802500ce045c6f6847b1b02043c3ec4117800a00941478067093a000c14381fb040e2cf412e818480cf019c067813d00ce00140808024821f35e4086c7cd20190406147928f04a207ec0f74017808e005a07dc28f039d019e0028025051e033c24e8003039d005e21290c900ce1254046801681c711e434280e30629033e0028f8d000a009424e800304b500160028c72815300dc1eb814f229214bc9e791c90f95001600280cf083a013423d91f100621074054829923a2048c9ed40a9809a11ec80980a8819f033c24e8005051e0a0a07ac28f093a19e4346814881c7105452f914681af177c93b8882819f033c63940d582c63982067c0cf093a034a068c49d0455033e002841d0745030e0018fd2814f089485f40a382fe50ec92640798da22932034cc6f031a187463d404f85d60a52002c0051d01009e0ac9014800b0094018841d093a009c002804f08de468c469806900f2000c124914521ea028473a800b028a00e42cd8589109e482443e888509fe201c1f785bf0146158c98840a381620a540bb834b24220b9c0d582d3023203447154079804a009c002804f00d200e420e81871d5101a6237808d24ea019c24a917b11be41dc13a80690492451405085890332043c50b904b0cca157422e4069a2f609648d1927511a61074a0c81a10b361624034849500ce41dc46f819905ce0b4c0879211063e45ec0808f5f01a20ab42018bea80d32064767404f800a009c0128031083a127402780030b12506401c8069109e482443e87cd09fe0fb41f784cd0b7e072c8c38145029a27447454069a832162424e800300f201a4051817b093a000c20e81ed2412086c43e862d0f9a1d148c3814d1d21028e20e80a303d205946df8f5d10fa091c55940a3806210740e987cd09fe461c1f683ef028a053426685bf13a23d8a034c49d000601a423c817a80f3162424e80030b3635ec24e8003161248240068d73046e35f2034c73d083a4824a0e81ec809f3b241348024800b009c0128069014e033c02780a30492453420e8de711fe21f443f807909fe048c0be8d8b023213ac00280d51b25028e8a28da8809f033c0538069004a10741f3804f048a035c071404f804a009c03480a7019e453405183e70186046402780d797ea0652027cde92762013a061cd8d03be3622051c41d01ae086c12280c31b42107410a831b0145038e08d8de881af05846d440cf814e01a40138025083a01340678249229a035c9e08e03083a00c408b40d7a28a39d2067c0a7004a033c026841d27823b02067c0a700d2009c01280d7048a167423d8031083a0f9c06789010fb213fc19783ee81af009c03481611ce9033e2bc8e6b11763c1a061cdab11763692053c589004d028e1578df2809f10742e59039045220648fc88632066076c02787b503e9009e06180f5023e03d401c80270186009420e849d014e03ec09280a31cea213c0dd84a110f6033c87a804503e21b4472240cf8072038c7d940a3814e028c07d80a7083a04bc08680cf01ad043605384950116011408640cf827e06ec25080cf1cb504960128027018603d407d80a7024a07ac01c8337031e3eca0f5c039066e1074071818fa1c242140a28039083a465c6fe40e38072038c7d34125804e030c092924f2109049607a8ec881f700e47cf80fb014e3f24051c471014503ee01c8ea311be3aec0db9084814f00e420e81250b2a029c07d82351d5103ee73a81bb007203fc6fe40a791be45ec13a81250b2a1264045818f01fe029c9c0853901ae11c42bb845c81af399406b8f0e814f049420e8595031e03fc8bd827504b2126423c93810bbe412c82f86c501f611c483086792482220c46a80a6831f08d4764412580723e7c0928fcb22f609d412c849901160f5c23c8fc908e24e0430185df209614e4302845d265e2882092c039024a08d47e44125831e13d47d0800b21e903d6061812501e9061e24e8186821b019c46f825f052a104c2eb810c83bf172c0ca40f581ea009c061802503be07ac07f841d260607c4140917a83e300e473a81bb1c9507ae20e93030511077e01293b11f9503d6012841d07ae165475c8e8326063b12061cd9f018603d419c413f9c2e0c2478340fb9e1206ec72f40f58186009424e8003004e11ec018804d007210741f3849d0b960f541f79305053a18ac07a8b8b10b607f40fb84372002142448091f3173203ec1c385048187367c76580c3004903d6018841d0b9640e49828ac5048a046a061c04d2059009e01280271a36107409280bc804f01a401380251a363ae47648ecb0186107423c835b1ce9))))) (q (q (q (ReplayFast.packedGroup 6 0x440398d7280cf0264002401180ce004402f849d00060124785401180ce028c33c800f093a001401c805f000601242d38faf00223f72051c0ad00cd027e01c849d013e017a04cc05f234e072a042d1a70109019e73a805f000a127441b801280bf3b24051868b00be019c3f887cd10fa493401c8005093a3a3404c93e08147001405d805f0146019c24e8e8d0132003c03683412202457c6f387cd08ee21f492680cb015237c42cd8380817700e40338005093a3a3404c8dd48147001402f80670146127474680991b51028e002849d03ae004a033c00501461a2c00780172202019c02f92850145019e3e6887d00cd02be0078e9e8147003c002849d014601ec09640a3801e372c04cc05f08f63ff404c409d828e279a04dc00f1e3d026602f809d08f6001403685cb22be1f3443e80cb22be1f4c3da880f0f521f2c12083f1006e0f5c2ff80f304ce4444313854901c501ce0bf943880bf01cc04e8d1b00be069c2e580af00be069c24e80051d1a3cfc49f8de680bf026c002849d1d1a003c1ea85cb0176032402f8099019e03b407f80a31b8103b606780a31b15033e77080ff1c29026673a80cf0a5e0262067c00500da0e04051c17f0145017e002849d1d1a026c00783d50176032401f806d019e03b40cb8e7501ea0e04308805e81eb003c0bf81be81db385472b818b1b15033e19485cb000a031406782c906762dcc21684548193001401f837311a6381474785cb000a0b24264841508aa2dca05dc09b1e0a001424e8e8d1bce003c0cb820d037d026e7608477000a00fc92d89470b9603247ac852f01da38bc098815b0136105405d821b03e64de2076c3d706a22892064c005007e496c0648131082a22ea064c005007e281c06480cf0665032600289470191033e11f84d702ae06e2064d30d117502ee002851b13c102be105924c8147065c599409d801e3a6a042c00f1aa101ce00291010601017e2e5800506521cbc11f815101da0f3c26684d7082a105c723813714fe021c4e38b9e805f066c0024017849a003e017849d001e000c042805f00e6032400b80f5013900be24e800f000602140178ec2813b11dc8a94017802e00bc24e80ba80bf001402f919d015d017e01c805e810b0014880849d001e000c01c802f1f59017e017809d001e191c24e805f056d00be02f8005015e127400b80131cea021401780a2815f001400b81cb015e00e46ea809d80be027205dc1c9001d027604e849d03b2003a04ec05f11ba021601c80171e5101ce24e8005002e004c73a405f801e00142d78017893a003c001800500f6005c6f68005010a0184213800f11fa13f4249807300be005c24e8003013a053c48180ba813b003c04e8017050902ee8808fd0813b00146708085801e1274001801703fd017e00289e5002e02740074017802e01cc002849d00f6003c001822f017627946708de31b5200d42ff915f029e017c3e98df10f6a021205dc00500f60a9400bc0cf00e6001424e800f0006005c2138061092623f467084fd006a09048af844b0fa61ed42ff80851e1a053c4819282810b109c03088fd0926010c0424017819e01cc01c8005093a003c0018227017639d40a78017251219e434387d30f961f443e687b5207a21f40b99203082a3ec47d2930b04ad02ee039849d001e000c01c8227000a00d42ff9377017609641e581f3226a16fc219869b008604ac98589830ebe110433940cf80e611ec002849d001e000c02180a3084e018424988fd13ca09048af85ff0fa61f343da887d01963f34042c69b010a033a071d135231e075417a88150c49033e9858858819300144f28eb8810b1d7c2858084814700e400289e51f3d01ce24e800f0006028c3f280731af1021647282a680e7003c00280a30fca01ec067806122020bc403980c909fa02146978cef1ae605fc935852f0306001c9ce408581461f940428d6c819f028c3f281ca8147028c0428005121a127400780031af20014051808500f6351c6b68005039644046978cef031635ca051c0050086281c180408593ca0012007c00513ca003a017c68b0476005a007c00f060100961df93cc801f00940078004804b009405180cf010a00bc07180491f95038e002807b1bc502160178005021e35b2017c025014600bc07180851e16001403d80f927de133407d8deb044e06ca07dd33f1fa503e60a78061084e37cc7eb933f099a4aec220829108190216071800500f6028c04280491b510216071800500f6009407c80fb065a4fbc23484cd009202142598de7068e06cc11e8dc0810b00d404240fb81c6001403d8025014600bc6f68fd1006a0ddc61140e3800a043c6bd8005021e028c6978025000a043c051807b005e35e46778005084e4fbc26690cb1ae63fbc6fa40a399c20012017c02f000a043c07d80a31ae205ac6f240a38146090407140a38cfa03ec002810f004a00bc6b58d2b014633aa07dc02f004a03ec7858117045e053c94480170f961f4481e8fd302e637ba08bc0051af6043e21388251fca487a07dc22901c700149e985bf154201842138a6c802f4a243e6887d094a10e421d8016819f127408e402fa33a0012012d1010009005e00280432512053c8e3400598e600bc0028025002e184c080402f80723a9c0028e9b000a009400b868b03f600bc54a814080cf49347c2404b80de) (ReplayFast.packedGroup 6 0x124c0998591195104ce21492bd172e056463e403580ae335c03080f300ae00d40c585cb0266313c0d287f08267172c12083cd0266324a0d2d3590fa5062e098806100ae03cc214849303ae06946268c5703161f2c95e859118b1069602b8061026209042e583cd03ed03ce2cc813080af04c403080571f1a4b5c27e842b01e644042d28eed09263e149f58f7c81e710ac01a808f014a11842d0859f2586440473c922b0fa239d468882b3100a4d34750405782624b5c27e842b00c2124c02b91010b4a16647848fd127d63f2202bc0610262069470285a52202172c2cc8241079a3c048af87cb20021ecc12083cd07fe07847e280f3090a2ce481d886b24e6015c131902703f242420f0c241079a3ce20e2c17f2699069624983d525ae10ac01a808f0d3a4b0c22384610a1e07142d2850b0a2e1454043820311ca09dc9e480f70582086c12a819102da0ca404b8bc70f9e217c0d28f030846289470b41a5811e05b40d281e116420a6c59341c588564b0c23083d5011e172c0eb8e7302da2c82098c09d015a029c1ea80610262172c0478241236504c603080a5017a02a40eb8099092610b493685df0b960ffc3de81470fa62aec3d487b509a6136c12085ff0b62463c313870708fe03ca030c06118e645d46a891751a0a10ac2cc91010b4a35cc697849303fa35b2030c09d015a0f5403040d582620352030c061014d042e24280e305e6043a030c42d06f211140e285cb12860bc4030800f007e042a105cd3b1ae607fe0dd8d2e83fb4af452641f78b32331a0a0c003091a0584304814104f205ac123830527e217c48b141f58e360c9422e41f189020f6441a85f7208d07be81e8b968367510c7a4410d83663c6a03ac031009a01d408687c483db044466741eba88638820f4cc89189a32342ff803b0b9608a439388c883cb08bc69341dfa2ea3be20edcc85090a3ff463c41d99e123be4a218ed483a7000c23181610c1205ac1b7863a839f000c24681610c1209e20e5c249254d07262be845c8283000c246846302c2182413c863a815712140b0900110ee02ac2b882590ea205020d2cb2f162e06945b341bf8b963e120ddc25d02fe121405591090fb106e6401934c8367510c7b341b19f4a06a6a218d72834f4074033419b875e1c9c9a841959aa646a46bf418f8c6a2cea0c6c14f001d062e8d6918d18a1061e0bf80948257051c0954185a17624020c1c0fb022d00b6243802c81bb469c06e417d88ae0d4a0bdd3d90005050609f9124804305048b2401b803600820bcca83000505ce2b0800282d729840014165a016000a0b0c6950005057e1eb922482b709bc9d141598b5232c20abc0bd015903562bc80d481f703ec0eb80d082a702b40eb80a68293090c04b414188c6000a09fc48d000504f61438b2e826305fc04d412f82fe3462002c0050971036e00280da825b0014692412b800a369a092c0051141047e0028efa823b00147ab411b800a35a208bc0051869043e0028d2881f7001466040f9800a3e6207ac0051ca503ce002842081db001420f40e3800a358a06bc0051ac903560028efc81a7001465e40d1800a3292067c0051eed032e0028f64819300147b940c3800a3de205dc0051dcd02ce0028c54815f001475840ad800a3a52054c0051bfd029e0028eb281470014756409f800a3cc204ec005197d026e0028fba8133001477f4085800a3e52039c0051c8101ae0028cb280cf00147cb405f800a356201cc0051f2500be0028c80802f0014648400f800a359a006cddd000b001424e80d300bd0016002802f00ce01ac1804005805e003c01b806700721274002828f00261a1423c800d1b52375430882ab1b15003e033802f001a003c6e5806b002d019e00283bd001a367a017c005005e019c9b3830080cf019c3428005005e11e401c8d5d220210b46b9914701ae4932033c005005e01ec03393670575019e00280b3005f00bc02f80050d0a0a3c006849d0006019c8808de7249a21f440d84a680cf00e40068dd4805f017c0068005005e469c6dc402f801a33ba008c14f1d2d003624e805f01a6019c017868500e6004404283d7001a06a473f400d805e1a14039800d1cf902160178685013601ce024800500be469c03983d7010a003401780111ae606a46b64085800a017c8d38152801b0124033802f0d0a004402f8005001a026401f92ef010a3c4a04cc02f0d0a003469d4085814e3cfa006c06700be00bc00291a70b360032039c005010a017a033c049005e1a1401c805f000a44040e591a7013100be008847b00ce00bc039809f232a027204fc011005e02a4039847b093a017c00180ad013e028c252887d10f622144958807015e02ec0bf923724aa035424e805f00063d8205dc49d0186017a057d00108f6127402f800301763f1a056c49d00be000c05740a9815a02a204ec49d007211ec02f8003000a3cb47a1861102fe493404e8e24815301cc008847b013e028c252888310f61f5c80080a9017705fc91140a9800a017c01f92ef1eba09744c840a3805e004423d849d00be000c6bb817f249a44ac43d409f805e019c24e817900bd01ce01780052202027a017c02f08f60e0a017c01108f6129443d900100e6019c0178e7e8133057c0024067815a019c002805f234e0342033c049000a017c8d3847b094a21ec80080672202)) (q (ReplayFast.packedGroup 6 0x184473a80a70136002407f811d00ce028c2ff934a81a702e408b80e301ae14bc242810f02360f5c063d10f02fe12143ec88ad203a4bb417c805e81731664004801791a6003a004ce9b002e031c00b80030b4a02e472c81310012034c05c84851cae060470a40d3802e000c2d280b91cb202e4004801702c2000c23180d3091237f413587db024640946fb40d3890a04c405c8009002e18240b08003091a118c0698cf71a021fbc0bf852f0fb61f7443488af0ae21d4433685df2812122467e40b9802e000c2d280b91ce9034e001848d02c2182490682490852168c13c816a8173005c00181310012046406981650062105421487ed01723e72069c003091a058430480d28013002400b80c78b22000a004c0fb001102de4a590470436216c05b816a801300240868131002e39d473991870f96023c0638e028263018400b410d801204340048c5a821b005c0b08003091a10d48d78d048013002407dc0170b4a000a004c0170006164400440c7a002000c231848d0c1205fc81d80ab04b214b40bc845d14a6179a004c017000600240308165082a10d42148cb718fe04ec65a4009802e018402c83ff000612340b086090b46059420a8435208e200442d8c4b02820f5c6498cc51906333485a817f038a1f6471380c7001101862cc8002802f3a6c764801700af1644057401780c2396403080af006a005c018804d090a015c72b81bd01f6075c70a40579cae015c02680fb94ce388202bc5a50a5e121401883d700ae48342e5841506a20fba02bc52f090a015c67b406180c23b02069d39703b9018601a8017009a12140308b390c2e034c7fe8f3881a7075c7804061890a02bc01a80170062018406984d70a5e03ec2d2804d14ce045476a40fb8d3a48341ea85cb082a057c91486150a36306a069c0d3009a299c79c40d38062483420a80b9286901860578017006a35b42d281151a5d015e45887ee807704640bf87ef2172389a01ac599015d005e02b8cab00ae335c03085910076015c0f68016805f29c466a40178076015c01a8017005e314c6478cb703ae31fc2cc81a9196900be64b8059090200dc0eb802f18b231342cc817f102642aa017c1d700b2120401b83d70b3200bc6428c830a5e0554070402f9672333a00bc06b0166034c00b8059167203ec017403b80761644030403b80ae00d465c803b00ae316a01dc0610076015c08693b9192a324c09885a518f104c626b81c2821b1664030403b80c2015c01a8c3b0b22166490684150076314c65a8cb70276043201dcc5b0b3211949068415011600ec086c5a50b4607a4641403b8076120434e848d07ae168c2e583ef10b62184433903d236e177c0be845d0bee20d466384d70a5e052c87e8cd480c3027402bc0611f1a00d4030813100ae4b74056405780ae02b42cc810d1e2e3d9c53885a31ee104362cc81331e3e165c0868a71036504ce02c94431c322ce478e4057815a166421a81a11aa2119485b92610b2240242d1928d03ce19e402b8f171ee226fc7b34057a4c2086c0d090b7251a051424083d900ae04cc78e89bf1f1504ce2ff81bb0a5e083c7a4889f26b9015e7bd8f8300ae3c6a098c03500c202b432381311c763db421a85a50b2201649068eef1f0e2ce40ca4131806a018405681310266023c05685990b4a16442d18ee91c1e3bcc77591770a5e07948204133826210d42d2920d1a4d04c609885990b223dac0d08e3500b204cc71b81a582fe08bc04a413396723e12098d4030b3206846a58d4d04320f6424085910b46353c6ab852f172e444444f4061806a018405781310266069472341b9890a05fc29791cf207506960f594451c45062e11789a8826704cc2d28e148267029405e8415258611840998e491c8646b40a785a30b221f4472681ef1c8904ce05280bd082a00dc2408059258611842c88e57037a3962098c0af00c200d409881330b4a0762098c03500c202bc099818b1f5a1ef43e987d7034a168c3de87d1207a051c0988f9f14e23ec2098cf2502623d220d2c59f034906a626b933e834b08bc7d88f2904ba18020c5c061006a02bc09982a10b22016459c808f03623cfa0acc1a91e7d04ce05280bd082a04cc0ac85a51e1105660eb92c308c216447828f010a5e08bc8df4133814a02f420a92c308c21ef43e8903d026605647d092370b223e9a0acc7bd0fa240f40a38415258611842d1859102b23eac0988f9c82b31ef43e8903d246e3e7a099c059167212dc05280bd082a051c3de87d100b22ce481e92c308c2168c2c88fc51faa04c626b90fc80c300d4057859900c204c40998e5f08ca42dc9308e57086a16942c885a32012079c7108e1524c242dc94689bf03763972099c0af006a04c4030859902663f2485b81450b4a16442d18f0909ae3d140ac8fa71f6a05fc0dc923682b301641ba4133815e00d409880610b3204cca1a8465086a16942c885a3201219e476a81df07ae12047829173064104ce09984d724c2086c85b814508ca10d42c885a3201219e40ac81bb10523f520accf490e4e43f445387a920c904ce2328435201219e449f8f38826335e403085a50b22082a030c061280616946974061a80634142cc85911af235746b680611ae503ce2d28d2280c317fc9194057875e0f9201ac0610262015c0798035195a3144653824102aa28cc3e587d1207a) (ReplayFast.packedGroup 6 0x7c0138599092605947e8802f090a01d4110825d116d00be64c8cc9191233448ff931a804f00140578591006d007e057801b000a00e4017801f00623c1200fc04d0852168c2cc8493007a46b43e59001004e007a01ec04d045e26a47e2402f815e008c00280390b4616640ed801b0852124c002803d235a1f2c95e802f192900f60028c930222331201cc0af000a00de011801b1cea16642148493006e3ae49f38ec0806f166434e849307ae21c48c387cb18de025c667402380361844004401f9daa4af479f401b803e3dac002801f003605847c6802328861a7478f4023815a007e75380af0b4a006c05780050b2216640b0869d0d320164240803700ba008c915801f0f96400480e82d5004f29c485a8fd48037006c74d40259dda3df48a58caa8037006c00185a50036000c2c8803d003600140128003091a002403081650b461054292851b016e009c01c8fa4816f000c2318609039e05ac31d81d306d5009e63f8ef51dee009c76e403987ae00e40bf8485196a3d440a68a8e807b006c002803d082a059201ec003091a182405b40258036000c21a8591091a4b7c2cc85a50b46001401280b91e2e3d9c7728f711ed2053c1d7852f007902e600185a51cea001400185990b2202f410b80b8817b02e402c80030b4a168c0028f7b1dd23e0c0bf90b50fba201407d934c8173000c246843525be39e2012c003086a164424692df0b3216941eb802501723a8c98d87cb1cea000c2c8848d012e3a9205cc003091a16942cc843525be1644a22802587ae00947698f271e4a00e604b84f6804b00dc011c05909023b5479c81bd1e7d006e0118f6b003600140118025007232b4015855680730014a21801b8036008c78f4025803602e4011801b000a00942cc80391dde3db47bf82171e4100e6002801b004a166401180390b4603da01cc039004600940028599047600147768f7d029e02540bf85911f0900e600d8025004616440028ed10b323c6c0a781a51e39008e00d80050072008c05e82a11f5902f6753848d011e02f43f887cb2002219c2c8901d173a07c48cf8569036102f69578c9680eb3d0479d8c9903023b5a011c005086e09fc5c68067014e027404f80750476008a01cc01b007202e62d280128073001400d8035004a00e4753409790ee400410780858bee06e201cc59100720164240803700bb3b0c0c88579215500e62c88037003e076402c8481011e06f40ac401f9e723f1400f8f00804b006c0028067014e510c04f401b800a006c2d281528037015c002801b004a00e4075848101e600140758eed1f0a0014117817f0022025201cc0a5017a00dc1eb8039018217fc117915d01721f2c1078fa48073016420c8cd7190e062c6674025803600140478009008204dc0128039086a49c453f820302e2415201cc11d023e00e405d80cf0196032412181868073047c05580a5006e02f490e8243012e03343e88e75010a1ccc01c4025801204dc020801b000a038421a9271052629fc101805d04ee0094160821b06d2133407e80d301f60294159809481fb023c41c881f1d91038605680ab014a0f5c01b80bd243a033473a80850072053c29780e0819b00dc02c809b013206f4051401b800a006c0478599023a035409280cd019e032c1218094819b03540528037017a48740a487cb018740040d3401b800a0024052859b0036166421b827f017a2e34a2e80c28037166c0b384ed014a04dc2cc8473026a033400d86fd0a5610540ab40fb802239d207bcee51e2e3d9c5388f7081e73bbc7c38f7f030232b2075cee51ed23d9c1118ca281a73b947b4933f1ecd03060c891870f96400463a826b08323e9a05cd1f50f96400405c826b19f502e66628c830bea32d2055c0a509020c72002c005015e49fc0044005800a3a6a00ec46524d1001602b8009000a007446986090006118c246808b08ba058c0b08551225e07242d186c2803b0014001846302c2007405281970b461224697800308c612340b08609025e246422e817d0bbe35cc24287ef0fb621a4a048d5c800b001473a4031809a299c76a40059a3600747608ec9006200142cc87ef0fb212140558eb8800b01b405280d5032e081c0028b2c8063002406f80b9023a026c06f8031014d02e606f804506e6026c05387ef0fb212141eb937f014500c63f787d90062172c07e40ab8a5e4eb2034c3d71475007605c801d1cea000c246800911a605849b1816300d231c4001808b0012058c06f85a30c12000c231848d08ba14b409c803c803b02e461d8e75000610d424692df0b3200242d180a51a7600741e88139032e04bc4ca8171177d00f60bf80ab12f9007668c812f000610d424681610b3204dc02085a308c61824060852f01562004404889f003a008431d821b0b7e00f40a281c51a4100f6020803c803b1c848b08145003a3482060c0030b32345a01ed429007a07540f982c701d5007600e87390182117205cc0b901a603cc64380f318ea03cc00480f70376333a07bc0df18c903ce00480df216e49842d1928d014a00240cb846524d2037c73a8139041a2cc2069c0b901a603dc0798d3103fe34b207bcd1d1ae606ec68640d3817230ec34e848d001210d409b92c3010e0a4c22382010406017417791e507aa03dc697812f166502e605c80d301f6029c73a809b0376027a07dc09d0012))) (q (q (ReplayFast.packedGroup 6 0x169411a40118002123c8d3805b126e004406e804e80633c4c25685a50b22168c291876707a23d8c19386831ec100b600084710116123c22e80238b221512010c13f0c12168c16f82fa803f2ecc5d7864f1761006e0fd82a2802f037c88c40018002367a002c48300090036000800c8023283c02d90b7007e06d425f807e8013123c9b14001806a000475c40058d060222000c0af002e006c06f80210342151c88c80af0b22002400280011fa100260048005002e02bc00d80df002216442fc81bf1cb23f547c2867b0e4e0cf2004c5a3015d001600880210a5e00240028753022a000405780170036037c00f85a31ccd002601080af002e006c06f81a10a8e4464004401f804205fc297802d00210026010817f0a5e000405780170036037c00884870012007c011802d1c75008e057801724c2086c00883d70045007e2978c5d18a217e41eb883b115a004c2d18c60801302bc2d180090042004403c8f90801300840a5817f0a5e00040088487015e005c00988ad1256206c91b935d195a4a1c9304001815e005c00d80df0022121c23291a715d209240e586a3028a00c432085a30bee0004297800918b6228c65540098a5e02bc00b801b01be00440108115000a00243a98e3e8003008400b801b015e092401880df0d464bf400f8525082a18f42328ae912e21b8400085910b46190446c80331cb204645018b0d16162c3c3b98f8a806302bc00b801b000200840d08547014a00c2019c0af002e006c2c891a7199d00c635181cb0492469c19a83670469006e05785911d820084018801102fe09942b380010342029400d4031815e005c0189261043600840bf8011090e180c13785a31e92004c9fc88ac8063325c010852f002202bc00287530b463d22017d25905a60c1c16240278a861c5422e4023890e056a010c0031ce9007e35191ae8037065c09e40179a36012400840138a5e4692008c0011d95003e4b9811c800f120c5214005890a05fc94887ee80030004001c5a5015d000602b8003011e00140009355000e39d400280010006003c9aa8011002e380c8c6801b0fa21334402838d002631c200dc0332382057473f4017802200042cc8fc48023000c00780050002168c217848d090a0044111933f099a0e344e48029037a452402c87cb0fa24af440291d5038a32ea008c0050002000c00785990b464d5470087bd0fa2201473e81c51d7d003e73a8001000a10bc8d4800326aa00440078c7122961f444028e030027083493d40118b323adc0028599235212140bf8a8f18dd003e002869d091a4cfc00784cd0f9627240149148800739d400280010b464d542178003028a00440099375008e487c41280170eca13342df821b0036052c0a88e031bee382c6fc88cb0c42381a00dcc6f1d6e380475f803b1cf9004e9aa800680234834003c5991fdd000e00280010b464d54217845f091a000c2a380070026487c00b84cd09c600446388e7f1d8e291c0b7801b1d86266c0cd4011800a00042178547002e168c24680108037022c3048161049607240104011885e0042009c001000a4d540018547014a065c0978b10800f00148d4920d1a3230b408a8cf48007001400085a326aa10bc009800326ea005c75b8c6f000e3afa00bc0470116117c246817b261614c41664003800616646b54003a6aa005c2cc8002802f279468b4013800a4d5421791a9241a16640018d6a8023487c266817f157a43bc44f88a9009a016495e880719764d348ea400fa00221dc042821e800f1fbc3ee880502fe12140e2818502323872001c17f090a340461b81190309000604c809b001e000c0008c73004e029a000c007001e023c00289e505a200040c680a2800300144f2806d02fe03141f380a3267e006c06187cb1002227c2a981ab035e458400082fd0e5a005a003c0990136003c0038003002202cc01587ef0fb21f340968092802305fc2428147151e0272003ce75001e00144f2812b0022026c001801b000e03d40ce80f8800f004c003401b800a010c219933f099a0fdc22093ed05e1001e99f852f02fe12140398033231a2ce426c84d1156e1f2c00380550e4621dc10792ed0bf605a2009c17f011e000c02c80951672036a008c00513ca028a007c0050022004c278800f08d629cc8738e75000a4e64051809b023a000c053923d113e40043f7834d00d5005e090926a8027004400980990136028c08a80a88027004c04e8003000a111400b846b2401005e17884fd0022000c06b811b021e038c93580070215004e04e8011000a004c53984cd1cea028c04d8017175a02a200bc05900cd004e02f83d90156035c00880e30a5e000c08d80c7021d004600b80050022109495a800e802300144f280ab001e4ad420a80d5013a24043ed81230152162c73a4009890a2ddc034400580ae00442d28003014e026c0048005009a299c04f4005800a000c0a980108013000c008801b000a023c004801f0026027200fca0b0305004600f80110b2202b2008c01f1f0a0014008801b003e008c017842909264f9c7764011800a007c011802f0b323ba47bd817f090a0044547402f8176032410980278fde4cb43ec4023800a008c00f801b0926002406280d118fa32a4214817f0b32329c0a7933f27d64af4400889f035e06ac8b082fd0daa048200fc0230036001405784290b22) (ReplayFast.packedGroup 6 0x1de42568b5e804702bc0088771004600060008008804702bc01184ab16bd008e01a80af08c6008c5ac87850f062d840288b628047000c05780110ee2009c00b8311095200365808b3b16b601bc02c400180220034000401f80e6003c0fd8afe803b07ec0e04017811a0192007c08d00450016057805b00063b240078011003a16442d18005009201cc0fd83d50462005a002c011003e00fc01c807d000a066200bc01707aa07ec0248e391dda2b9c5a5808500be0c4427793ae80b700f402d8ff9007e01cc0fd80491675011e0298046807b0874039400585ce042408180050079017e0368142809301b4024404d809a31ca023c04718e500f601e8c7280b3021c6394053886a31ca025c13718e500fe01f8c7280830104639401f809631ca000c00101210036006801e80a31e24a33404d80960202023c04b010500f6025807e803b0074057402b811602ba013c39300470c3c032402180ce036200ac015017e023a000c0270001007e2ba857f00f6010a00bc063001e0182009c01100b212ba007c013085e011c22f800f07ed004e68d8013002e31cc0fd807280274d5400f8023002e31cc01580130f7601a2009c013003e166402f4013802e4d5400f802318e60f9c2d18089029e1f4440287cf024600ac03481192022004c03b807106fa0eb402980510079007e00b802118e5000600f8000805300a40004027809a009a049c04d03e9001602680050b0d02460268126811f0a54000408d87220002045c57b000102260028f48810b0414000407da0ee000203dc04d0a5101e6002928c80eb013428c4073800a3a02035c04d08b901a60028e2080cf00141e84065800a0f4a031c0051e3d0186002809e80bf001479c405d800a094a02dc005049d013e00282048097016c0004049800a081a021c0b5000100e60588000806f284c0004025960a2e040378b4280471694217801718e600dc01180471a5d008e4e4801718e600dc697800f8002117c01286ed091e12bc2da80390ab2130400785bb0045005e2188016806f00142d28ed50043008401281fb000a08840368049040e063a018c001000a00c2017c00100ca078c509402d800a0b9417483d28013013400081a3001202d2012c005085e1c0c28f84e925924d542d2916f18e6081c7f7816d009500660028250802f0004021805b071a147c0404005800602bc0268001000a023c03d8c73091e013c02b801708be008421785a30b324d5496181270d4617cc7f7816d16462cac00c8655162e0ac402581050a3e4f5414a40199fb2000403d8c73000a023c7f7802b01221f2c7e585ff1f5e4b047e940178b32006402b804f0b4600140478839002e1f4481e80251f0a3e347c88b971ef9009600280251fa201747d24025800a009402e8ec8804b3eb47cf8b971f6100660008057009e001403d8c7302e6166476080191f5e3e7c7b593dd1df1006600081731d96000424792df1d82105473a800108fa01ec639805307b2005c3e587cf10ce048c42f922d264a13ac2f08e9b000a48bc22981130db20064869401780020014047883900f6461c0124005805e001402b8d72800b02bc002802f002e12da002c04d0002037c232848f0d46003c00281cb21ea09242c8802c805f013400080af091e159c68d846501be017c351800f000a072c87a8249005b00b4194800b02de07d401780b10b3e484401b405f9d92005e05785a5002d013e000825f0399005e68d80af0b32013c0058016809f037c0278ff8802f000400b80df142609649b2881d10be381475c92e91d350176000807b255e31ca025cb1f00962c4a010c001091e008202cc52300f901562918106809f09140b791b0809b02340004049811e01b4080403d90d603b201dd029000100e6046848f08b900de23780a10ac62f8a019c6df0e8d00c61768063059500b684290f5036e295a00fc7690326007a014c48f235d008622f86528027046447a4011891e0002006c49909160032007c00108e202bc24792c9085e4acc8284007800a011c9718005023a41440038001023a001424784710ca500261ce8296800f18d49644005800211c4309808b000e18340048011023a3d7424785190026190c8978249001e05840028f1280274c3c00340118c1a11c41258739261e190a004c4990311001e003800928160472004c599000f02bc2c88013015e00442278f5d1eb214bc0038f1301be072c96f8145082a3d348cb8e2e800f14bc304828f0012081c27c891f000e3d82004c00124c218bc004401f873a02d2009c001015e00443058609089e3fec971800b142641dc058817700ae0a543b782e705da040c17586a325be417c9718029247e051461c81631ff6092c3098209201e0b14291836706be18f42df8e75058a0e840098ec50646396408c801f1fa9004e20a8eb90042120c01680311c720fbc42d88770026382a018c483027604640d6880110ee004c750402d98b604ec6554021882a382409d8e9e803f007c13d80210c9e1de45dd4021976e071c5dc4011815e11c4045802d0d7e1b142338037006600e400885d9004244ba008c4710002123c045802d08ce1afc3628037006600e42578011040e13e401840399e263d7434f8161000b3d8c0028f60806f00042478ffb25c6002c14a82ed00721a8c01b4039849611c42ec863e806f123c0b082ca8067)) (q (ReplayFast.packedGroup 4 0x15c025401f801a1dc400f802d020e18dc00c402d86ca019a00fc0af000e009c0088771033e0364046802d001e04a400f81c0804f014c013400780ae00340038039015e00443b8804b006a00cc017800d000e00e4001877101b201e4181401f80de007a019c035005e00340038039000602bc0088771002e00cc01f816d008100fe3b880af0022015c00680070072012a019c035001a001c01c80031fdd005e1898016805f02bc2c88007001a0dbc1b28039000602bc0088771008600cc01f802f109500fe25580ae806700d4057801100ea1dc40068003000e0d9402180210c6e00cc1b781d1006a00e47f74021804202ba003c0350006003405780110ee2019c00390d10e9e164423180430043015401d4007815e00443b88007004211940004021800e1dc400680af0022015c004846300b9001e01a87710006019c0038cf902ea0102003c7710006019c057802105ae008c00280af007e01cc2328011000e0ea404981fb17ad00863b88003004100fe01f804680970024024c4630031010e95180e7008501065958b1d0eee2ca201cc24b000900be01a8fee804f012c020804c804700bc18b804e801b02bc0118b65004e2d643be87770ef62d7c5b18b610f32149c256800c804f008c5b28003015e00443b88017001e0c44189800d16c2) (q (ReplayFast.packedGroup 3 0x82004c0070ee202bc0028463000200242568012800f1dc4057800508c60004003802700e60034008800f002e00b400e4005800a0064006400180220002004c007001a02bc00887710016119401580290b22415c00480e501d200540b2862f212601ac018852b098a143200ac0050015002601a80af001611943b880110b2200240038015001a00a401c90d100ce011406c85270a3a03c2005c01f0a4e02bc006800b009200ea005c007015e00440138073003e1dc400b80570cf2008c01283af1a5e14748498007015e004400a802700e603bc0788145001616e401b87d304b21f5c00d401f815e00340088771003e) (ReplayFast.packedGroup 0 0x2bc00085a31d99000601e8003001a02bc3b8800508c6000400380090c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31739 : (runProg 6 (evenMask 217) (s31739,get4 s31739 0) p31739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h38 h52 h72 h77 h82 h85 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6277 u13 13) u52 52) u77 77) u116 116)
  have u89 := (R (R (R (R Z6278 u13 13) u52 52) u77 77) u116 116)
  have u59 := (R (R (R (R Z6279 u13 13) u52 52) u77 77) u116 116)
  have u123 := (R (R (R (R Z6280 u13 13) u52 52) u77 77) u116 116)
  have u18 := (R (R (R (R (R Z7316 u13 13) u52 52) u77 77) u82 82) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s31739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z4310,Z1021,Z1021⟩,⟨Z1773,Z5594,Z1773,Z1773⟩,⟨(R u37 Z2714 37),(R (R Z7182 u13 13) u77 77),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z189 u72 72),Z3692,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1194,Z4524,Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z6785,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2867,(R (R (R (R Z7339 u13 13) u52 52) u77 77) u116 116),Z2867,Z2867⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),(R (R Z4736 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6911,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z3106 57),(R (R Z7475 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z734,Z4100,Z734,Z734⟩,⟨(R u27 Z1564 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2420,Z7035,Z2420,Z2420⟩,⟨Z3277,Z7757,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1098 21),Z4358,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5858,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2774 u38 38),(R (R Z7234 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z297 u72 72),Z3743,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1222 u8 8),Z4578,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z6837,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨Z2900,(R (R Z7361 u13 13) u77 77),Z2900,Z2900⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3988 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4762 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2263 108),(R (R Z6931 u13 13) u77 77),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3158,Z7649,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4136,Z777,Z777⟩,⟨Z1606,(R (R Z4896 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u112 Z2476 112),(R (R Z7065 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3305,Z7784,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1114 18),Z4428,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1889 101),(R (R Z6732 u13 13) u77 77),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z7257,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z441 65),Z3791,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1251 u72 72),Z4618,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2096 121),Z6860,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7388 u13 13) u52 52) u77 77) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4020 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1512,(R (R Z4787 u8 8) u72 72),Z1512,Z1512⟩,⟨(R u101 Z2313 101),Z6982,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3201,Z7679,Z3201,Z3201⟩⟩,⟨⟨(R u112 Z822 112),Z4190,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1644,Z5098,Z1644,Z1644⟩,⟨Z2547,(R (R Z7124 u52 52) u116 116),Z2547,Z2547⟩,⟨Z3341,(R (R Z7813 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z4470,Z1154,Z1154⟩,⟨(R u101 Z1933 101),Z6763,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2839,(R (R Z7288 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z492,Z3833,Z492,Z492⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4690,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2144 108),(R (R Z6885 u13 13) u77 77),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),(R (R Z7440 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z712,Z4054,Z712,Z712⟩,⟨Z1539,(R (R Z4810 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u112 Z2369 112),Z7007,(R u112 Z2369 112),(R u112 Z2369 112)⟩,⟨Z3251,(R (R Z7728 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R u91 Z964 91),Z4250,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5414,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2606,Z7158,Z2606,Z2606⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3488,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4320,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1801,Z5659,Z1801,Z1801⟩,⟨(R u101 Z2729 101),(R (R Z7186 u13 13) u77 77),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z193 u72 72),Z3708,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1198 u85 85),Z4542,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1985 101),Z6790,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2874,(R (R Z7343 u13 13) u77 77),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2201 108),Z6916,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3118 57),(R (R Z7483 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4110,Z749,Z749⟩,⟨(R u27 Z1571 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 (R u108 Z2462 108) 112),Z7048,(R u112 (R u108 Z2462 108) 112),(R u112 (R u108 Z2462 108) 112)⟩,⟨Z3291,Z7761,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4386,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u108 Z1849 108),Z5872,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2779 u38 38),Z7238,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3749,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1228,Z4588,Z1228,Z1228⟩,⟨(R u112 Z2048 112),Z6843,(R u112 Z2048 112),(R u112 Z2048 112)⟩,⟨(R Z2907 u116 116),(R (R Z7367 u13 13) u77 77),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z3996 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,(R (R Z4766 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u108 Z2269 108),Z6938,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3173,(R (R Z7656 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z789,Z4146,Z789,Z789⟩,⟨Z1621,(R (R Z4901 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u112 Z2481 112),(R (R Z7078 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u112 Z3309 112),Z7789,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z4436,Z1137,Z1137⟩,⟨(R u101 Z1893 101),Z6746,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2807,Z7262,Z2807,Z2807⟩⟩,⟨⟨Z463,Z3813,Z463,Z463⟩,⟨(R u18 Z1324 18),Z4634,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u121 Z2109 121),Z6871,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R (R (R (R Z7392 u13 13) u52 52) u77 77) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z683,(R (R Z4032 u8 8) u72 72),Z683,Z683⟩,⟨Z1517,(R (R Z4791 u8 8) u72 72),Z1517,Z1517⟩,⟨Z2335,Z6990,Z2335,Z2335⟩,⟨Z3207,(R (R Z7684 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u18 Z896 18),Z4210,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1650,Z5139,Z1650,Z1650⟩,⟨(R u18 Z2559 18),Z7132,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3359,(R (R Z7837 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1161 21),Z4482,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1937 101),(R (R Z6769 u13 13) u77 77),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,Z7292,Z2850,Z2850⟩⟩,⟨⟨Z504,Z3841,Z504,Z504⟩,⟨(R u91 Z1387 91),Z4702,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2154 108),Z6891,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),Z7447,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z717,Z4066,Z717,Z717⟩,⟨Z1543,(R (R Z4822 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2395,Z7013,Z2395,Z2395⟩,⟨(R Z3259 u123 123),Z7736,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u91 Z973 91),Z4270,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,Z5439,Z1726,Z1726⟩,⟨Z2632,Z7164,Z2632,Z2632⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4336,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1815,Z5749,Z1815,Z1815⟩,⟨(R u101 Z2740 101),Z7194,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3718,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1202,Z4554,Z1202,Z1202⟩,⟨(R u101 Z1995 101),Z6821,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2884 u52 52),(R (R Z7351 u13 13) u77 77),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3976 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2253 108),(R (R Z6922 u13 13) u77 77),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),Z7633,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,⟨(R u91 Z1585 91),(R (R Z4866 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u112 (R u108 Z2466 108) 112),(R (R Z7056 u13 13) u77 77),(R u112 (R u108 Z2466 108) 112),(R u112 (R u108 Z2466 108) 112)⟩,⟨(R u112 Z3296 112),(R (R Z7765 u52 52) u116 116),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1106 18),Z4404,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z1857,Z6721,Z1857,Z1857⟩,⟨Z2784,Z7246,Z2784,Z2784⟩⟩,⟨⟨(R Z348 u72 72),Z3756,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1234,Z4600,Z1234,Z1234⟩,⟨Z2064,Z6847,Z2064,Z2064⟩,⟨(R u57 Z2916 57),(R (R (R (R Z7373 u13 13) u52 52) u77 77) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z602,(R (R Z4004 u8 8) u72 72),Z602,Z602⟩,⟨Z1504,(R (R Z4773 u8 8) u72 72),Z1504,Z1504⟩,⟨(R u37 Z2281 37),Z6943,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3180,(R (R Z7663 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4158,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1627,Z4948,Z1627,Z1627⟩,⟨(R Z2511 u17 17),Z7109,(R Z2511 u17 17),(R Z2511 u17 17)⟩,⟨Z3319,(R (R Z7793 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4450,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1897 101),Z6754,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2813,(R (R Z7268 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1352,Z4644,Z1352,Z1352⟩,⟨Z2124,Z6875,Z2124,Z2124⟩,⟨(R u57 Z2950 57),Z7424,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z687,(R (R Z4038 u8 8) u72 72),Z687,Z687⟩,⟨Z1527,(R (R Z4797 u8 8) u72 72),Z1527,Z1527⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6997 u52 52) u116 116),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4222,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1656,Z5262,Z1656,Z1656⟩,⟨Z2584,Z7137,Z2584,Z2584⟩,⟨Z3376,(R (R Z7843 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3663,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,Z4502,Z1168,Z1168⟩,⟨(R u101 Z1941 101),(R (R Z6774 u13 13) u77 77),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2855,(R (R Z7299 u13 13) u77 77),Z2855,Z2855⟩⟩,⟨⟨Z509,Z3860,Z509,Z509⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨(R u108 Z2158 108),Z6898,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2982 121),Z7451,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4074,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1548,(R (R Z4828 u8 8) u72 72),Z1548,Z1548⟩,⟨(R Z2406 u48 48),Z7025,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3264,Z7740,Z3264,Z3264⟩⟩,⟨⟨Z985,Z4282,Z985,Z985⟩,⟨(R Z1737 u38 38),Z5452,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7169 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4348,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨Z2764,Z7228,Z2764,Z2764⟩⟩,⟨⟨Z290,Z3724,Z290,Z290⟩,⟨Z1208,Z4566,Z1208,Z1208⟩,⟨(R u101 Z1999 101),Z6826,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2893,(R (R Z7357 u13 13) u77 77),Z2893,Z2893⟩⟩,⟨⟨Z576,(R (R Z3982 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1430 91),(R (R Z4755 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2258 108),(R (R Z6927 u13 13) u77 77),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3144 121),Z7644,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z773 u77 77),Z4126,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u91 Z1592 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 (R u108 Z2472 108) 112),(R (R Z7060 u13 13) u77 77),(R u112 (R u108 Z2472 108) 112),(R u112 (R u108 Z2472 108) 112)⟩,⟨Z3301,Z7773,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3577,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1110,Z4410,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z6726,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2797,(R (R Z7253 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z406,Z3784,Z406,Z406⟩,⟨Z1242,Z4608,Z1242,Z1242⟩,⟨(R u57 Z2076 57),(R (R Z6852 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7384 u13 13) u52 52) u77 77) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4012 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1508,(R (R Z4782 u8 8) u72 72),Z1508,Z1508⟩,⟨(R Z2299 u13 13),Z6977,(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨Z3193,(R (R Z7674 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u112 Z810 112),Z4178,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1635,Z4990,Z1635,Z1635⟩,⟨(R u121 Z2529 121),(R (R Z7114 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3333,Z7806,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z4460,Z1148,Z1148⟩,⟨(R u101 Z1902 101),Z6759,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2829,(R (R Z7283 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z482,Z3826,Z482,Z482⟩,⟨(R (R Z1357 u82 82) u89 89),Z4680,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2136,(R (R Z6879 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u57 Z2954 57),Z7432,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,(R (R Z4046 u8 8) u72 72),Z691,Z691⟩,⟨Z1535,(R (R Z4802 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u112 Z2356 112),Z7001,(R u112 Z2356 112),(R u112 Z2356 112)⟩,⟨(R Z3234 u59 59),(R (R Z7719 u52 52) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z936,Z4238,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5352,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2591 u82 82) u116 116),Z7143,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3384,(R (R Z7849 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3670,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1182,Z4516,Z1182,Z1182⟩,⟨(R u37 Z1961 37),Z6781,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2859,(R (R Z7333 u13 13) u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z515 27),Z3864,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1398 27),Z4728,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2162,Z6906,Z2162,Z2162⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7457 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z729,Z4086,Z729,Z729⟩,⟨(R u27 Z1554 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u112 Z2414 112),(R (R Z7031 u52 52) u116 116),(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3269,Z7747,Z3269,Z3269⟩⟩,⟨⟨(R u18 Z1000 18),Z4298,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1761,Z5504,Z1761,Z1761⟩,⟨(R u37 Z2703 37),(R (R Z7177 u13 13) u77 77),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z4314,Z1032,Z1032⟩,⟨Z1774,Z5604,Z1774,Z1774⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7183 u13 13) u77 77),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z190 u72 72),Z3694,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),Z4530,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1972 37),Z6787,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2868,(R (R Z7340 u13 13) u77 77),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R (R Z4738 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6912,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3110 57),Z7476,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z742,Z4102,Z742,Z742⟩,⟨(R u27 Z1565 27),(R (R Z4855 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2421,(R (R Z7037 u13 13) u77 77),Z2421,Z2421⟩,⟨Z3279,Z7758,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1099 21),Z4372,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1845,Z5869,Z1845,Z1845⟩,⟨(R Z2776 u38 38),Z7235,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z298,Z3745,Z298,Z298⟩,⟨(R Z1224 u8 8),Z4580,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6839,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2901,(R (R Z7364 u13 13) u77 77),Z2901,Z2901⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z3990 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z4763 u8 8) u72 72),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨(R u112 (R u108 Z2266 108) 112),Z6934,(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,⟨Z3166,Z7650,Z3166,Z3166⟩⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,⟨Z1609,(R (R Z4898 u8 8) u72 72),Z1609,Z1609⟩,⟨(R u112 (R u108 Z2478 108) 112),(R (R Z7066 u13 13) u77 77),(R u112 (R u108 Z2478 108) 112),(R u112 (R u108 Z2478 108) 112)⟩,⟨(R u112 Z3306 112),Z7785,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,Z4430,Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z6737,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z7259,Z2804,Z2804⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3792,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1252 u72 72),Z4620,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2100 121),Z6861,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R (R Z7389 u13 13) u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z612,(R (R Z4026 u8 8) u72 72),Z612,Z612⟩,⟨Z1513,(R (R Z4788 u8 8) u72 72),Z1513,Z1513⟩,⟨(R u101 Z2316 101),Z6983,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,Z7680,Z3202,Z3202⟩⟩,⟨⟨(R Z824 u72 72),Z4198,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1646,Z5123,Z1646,Z1646⟩,⟨(R u18 Z2548 18),Z7126,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3351,(R (R Z7814 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,Z4472,Z1156,Z1156⟩,⟨(R u101 Z1934 101),(R (R Z6764 u13 13) u77 77),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2841,(R (R Z7289 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z496,Z3835,Z496,Z496⟩,⟨(R u91 Z1379 91),Z4692,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2145 108),Z6886,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),Z7442,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z714,Z4058,Z714,Z714⟩,⟨Z1540,(R (R Z4811 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u112 Z2371 112),Z7010,(R u112 Z2371 112),(R u112 Z2371 112)⟩,⟨Z3252,(R (R Z7729 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z967 91),Z4258,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5431,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7159 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),Z4326,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1812,Z5704,Z1812,Z1812⟩,⟨(R u101 Z2732 101),(R (R Z7187 u13 13) u77 77),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3713,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1199,Z4544,Z1199,Z1199⟩,⟨(R u101 Z1986 101),Z6791,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2875,(R (R Z7344 u13 13) u77 77),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2205 108),(R (R Z6917 u13 13) u77 77),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3124 57),(R (R Z7484 u52 52) u116 116),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z755,Z4112,Z755,Z755⟩,⟨(R u27 Z1572 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u112 Z2463 112),(R (R Z7049 u52 52) u116 116),(R u112 Z2463 112),(R u112 Z2463 112)⟩,⟨Z3292,Z7762,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1103 21),Z4388,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1851,Z6713,Z1851,Z1851⟩,⟨Z2780,Z7239,Z2780,Z2780⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3750,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1229,Z4590,Z1229,Z1229⟩,⟨(R u112 Z2051 112),(R (R Z6844 u52 52) u116 116),(R u112 Z2051 112),(R u112 Z2051 112)⟩,⟨(R Z2908 u116 116),(R (R Z7368 u13 13) u77 77),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z596,(R (R Z3998 u8 8) u72 72),Z596,Z596⟩,⟨Z1501,(R (R Z4767 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u108 Z2273 108),Z6940,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3174,Z7657,Z3174,Z3174⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4150,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1622,(R (R Z4902 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u112 Z2485 112),Z7079,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u112 Z3310 112),Z7790,(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩⟩,⟨⟨⟨Z88,Z3603,Z88,Z88⟩,⟨Z1141,Z4438,Z1141,Z1141⟩,⟨(R u101 Z1894 101),(R (R Z6748 u13 13) u77 77),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2808,Z7263,Z2808,Z2808⟩⟩,⟨⟨Z469,Z3814,Z469,Z469⟩,⟨(R u18 Z1327 18),Z4636,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2112,Z6872,Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7393 u13 13) u52 52) u77 77) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z684,(R (R Z4034 u8 8) u72 72),Z684,Z684⟩,⟨Z1519,(R (R Z4793 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2336,Z6992,Z2336,Z2336⟩,⟨Z3208,Z7688,Z3208,Z3208⟩⟩,⟨⟨(R u18 Z898 18),Z4214,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1652,Z5142,Z1652,Z1652⟩,⟨(R u18 Z2560 18),(R (R Z7133 u52 52) u116 116),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3372,(R (R Z7838 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),Z4494,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1938 101),(R (R Z6770 u13 13) u77 77),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2852,(R (R Z7296 u13 13) u77 77),Z2852,Z2852⟩⟩,⟨⟨Z506,Z3854,Z506,Z506⟩,⟨(R u91 Z1388 91),Z4704,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2155 108),Z6895,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),Z7448,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z718 u77 77),Z4068,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1544,(R (R Z4824 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2401,Z7022,Z2401,Z2401⟩,⟨(R Z3260 u123 123),(R (R Z7737 u52 52) u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u91 Z977 91),Z4276,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1733 u38 38),Z5441,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2639,Z7165,Z2639,Z2639⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z4338,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨Z2753,Z7196,Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3719,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1203,Z4556,Z1203,Z1203⟩,⟨(R u101 Z1996 101),Z6823,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2887,(R (R Z7353 u13 13) u77 77),Z2887,Z2887⟩⟩,⟨⟨Z560,(R (R Z3978 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z6923 u13 13) u77 77),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,⟨(R u121 Z3138 121),(R (R Z7639 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,⟨(R u91 Z1586 91),(R (R Z4867 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u112 (R u108 Z2467 108) 112),(R (R Z7057 u13 13) u77 77),(R u112 (R u108 Z2467 108) 112),(R u112 (R u108 Z2467 108) 112)⟩,⟨(R u112 Z3298 112),Z7770,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1107 18),Z4406,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u108 Z1859 108),Z6722,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2790,Z7248,Z2790,Z2790⟩⟩,⟨⟨(R Z349 u72 72),Z3757,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1236,Z4602,Z1236,Z1236⟩,⟨(R u57 Z2067 57),Z6848,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),(R (R Z7374 u13 13) u77 77),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4006 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1505,(R (R Z4778 u8 8) u72 72),Z1505,Z1505⟩,⟨(R u37 Z2284 37),Z6973,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3181,Z7664,Z3181,Z3181⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4160,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1628,Z4951,Z1628,Z1628⟩,⟨(R u121 Z2516 121),Z7110,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3322,Z7794,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),Z4454,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1898 101),Z6755,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2815,Z7269,Z2815,Z2815⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨(R (R Z1354 u82 82) u89 89),Z4646,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2126,Z6876,Z2126,Z2126⟩,⟨(R u57 Z2951 57),Z7425,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z688,(R (R Z4040 u8 8) u72 72),Z688,Z688⟩,⟨Z1528,(R (R Z4798 u8 8) u72 72),Z1528,Z1528⟩,⟨(R (R Z2353 u38 38) u48 48),Z6998,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3219,(R (R Z7701 u52 52) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4230,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1657,Z5264,Z1657,Z1657⟩,⟨(R Z2588 u116 116),Z7140,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3378,(R (R Z7844 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3665,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1173,Z4506,Z1173,Z1173⟩,⟨Z1958,(R (R (R (R Z6775 u13 13) u52 52) u77 77) u116 116),Z1958,Z1958⟩,⟨Z2856,(R (R Z7301 u13 13) u77 77),Z2856,Z2856⟩⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,⟨(R u27 Z1395 27),Z4722,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2159 108),Z6899,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3052,Z7452,Z3052,Z3052⟩⟩,⟨⟨(R Z722 u77 77),Z4078,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1549,(R (R Z4832 u8 8) u72 72),Z1549,Z1549⟩,⟨(R Z2407 u48 48),(R (R Z7027 u52 52) u116 116),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3265,Z7743,Z3265,Z3265⟩⟩,⟨⟨Z989,Z4290,Z989,Z989⟩,⟨Z1752,Z5460,Z1752,Z1752⟩,⟨(R (R Z2645 u116 116) u123 123),Z7170,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z4350,Z1095,Z1095⟩,⟨Z1825,Z5803,Z1825,Z1825⟩,⟨Z2766,Z7229,Z2766,Z2766⟩⟩,⟨⟨(R Z294 u72 72),Z3739,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1210,Z4568,Z1210,Z1210⟩,⟨(R u101 Z2000 101),Z6827,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2894,(R (R (R (R Z7358 u13 13) u52 52) u77 77) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z582,(R (R Z3984 u8 8) u72 72),Z582,Z582⟩,⟨(R u21 Z1456 21),(R (R Z4756 u8 8) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R (R (R Z6928 u13 13) u52 52) u77 77) u116 116),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,⟨(R u121 Z3149 121),Z7646,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z774 u77 77),Z4130,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u91 Z1596 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u112 (R u108 Z2473 108) 112),(R (R Z7062 u13 13) u77 77),(R u112 (R u108 Z2473 108) 112),(R u112 (R u108 Z2473 108) 112)⟩,⟨(R u112 Z3302 112),Z7774,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z4414,Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R (R Z6727 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2800,Z7254,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z415 1),Z3786,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1245,Z4610,Z1245,Z1245⟩,⟨(R u57 Z2080 57),Z6855,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2931 121),(R (R Z7385 u13 13) u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,(R (R Z4014 u8 8) u72 72),Z608,Z608⟩,⟨Z1509,(R (R Z4784 u8 8) u72 72),Z1509,Z1509⟩,⟨(R u101 Z2304 101),(R (R Z6978 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3195,Z7675,Z3195,Z3195⟩⟩,⟨⟨(R u112 Z813 112),Z4180,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1640,Z5048,Z1640,Z1640⟩,⟨(R u121 Z2532 121),Z7116,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3335,(R (R Z7808 u52 52) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1150 21),Z4462,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1903 101),(R (R Z6760 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2830,Z7284,Z2830,Z2830⟩⟩,⟨⟨Z485,Z3828,Z485,Z485⟩,⟨(R (R Z1358 u82 82) u89 89),Z4682,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2137,(R (R Z6880 u52 52) u116 116),Z2137,Z2137⟩,⟨(R u57 Z2955 57),Z7434,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z708,(R (R Z4048 u8 8) u72 72),Z708,Z708⟩,⟨Z1536,(R (R Z4803 u8 8) u72 72),Z1536,Z1536⟩,⟨(R u112 Z2358 112),Z7003,(R u112 Z2358 112),(R u112 Z2358 112)⟩,⟨Z3239,Z7721,Z3239,Z3239⟩⟩,⟨⟨(R u27 Z941 27),Z4240,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5369,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2592 u82 82),Z7147,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3385,(R (R Z7850 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3689,Z183,Z183⟩,⟨Z1183,Z4518,Z1183,Z1183⟩,⟨(R u37 Z1962 37),Z6782,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2861,(R (R Z7335 u13 13) u77 77),Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z4732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2168,Z6907,Z2168,Z2168⟩,⟨(R u108 Z3097 108),Z7462,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z731,Z4088,Z731,Z731⟩,⟨(R u27 Z1558 27),(R (R Z4845 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u112 Z2415 112),(R (R Z7032 u52 52) u116 116),(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3271,Z7754,Z3271,Z3271⟩⟩,⟨⟨(R u18 Z1001 18),Z4300,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1762,Z5505,Z1762,Z1762⟩,⟨(R u37 Z2706 37),(R (R Z7178 u13 13) u77 77),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4316,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1787,Z5639,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R (R Z7184 u13 13) u52 52) u77 77) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z191,Z3696,Z191,Z191⟩,⟨(R Z1196 u85 85),Z4532,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1973 37),Z6788,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2869,(R (R Z7341 u13 13) u77 77),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),(R (R Z4740 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6913 u52 52) u116 116),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z3111 57),(R (R Z7479 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z744,Z4106,Z744,Z744⟩,⟨(R u27 Z1566 27),(R (R Z4856 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2427,Z7042,Z2427,Z2427⟩,⟨Z3282,(R (R Z7759 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3539,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4374,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u108 Z1846 108),Z5870,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2777 u38 38),Z7236,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨(R Z1225 u8 8),Z4584,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),Z6840,(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,⟨Z2905,(R (R Z7365 u13 13) u77 77),Z2905,Z2905⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z3992 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R Z4764 u8 8) u72 72),(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u108 Z2267 108) 112),Z6935,(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,⟨Z3168,Z7654,Z3168,Z3168⟩⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,⟨Z1618,(R (R Z4899 u8 8) u72 72),Z1618,Z1618⟩,⟨(R u112 (R u108 Z2479 108) 112),Z7071,(R u112 (R u108 Z2479 108) 112),(R u112 (R u108 Z2479 108) 112)⟩,⟨(R u112 Z3307 112),(R (R Z7787 u52 52) u116 116),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1135,Z4432,Z1135,Z1135⟩,⟨(R u101 Z1891 101),Z6738,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,Z7260,Z2805,Z2805⟩⟩,⟨⟨Z459,Z3810,Z459,Z459⟩,⟨(R Z1253 u72 72),Z4626,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2102 121),Z6869,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R (R Z7390 u13 13) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R (R Z4028 u8 8) u72 72),Z671,Z671⟩,⟨Z1515,(R (R Z4789 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2325 u77 77),Z6986,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨Z3204,(R (R Z7682 u52 52) u116 116),Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4202,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1647,Z5134,Z1647,Z1647⟩,⟨(R u18 Z2551 18),Z7128,(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3352,(R (R Z7833 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z4476,Z1158,Z1158⟩,⟨(R u101 Z1935 101),(R (R Z6767 u13 13) u77 77),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2845,Z7290,Z2845,Z2845⟩⟩,⟨⟨Z497,Z3839,Z497,Z497⟩,⟨(R u91 Z1380 91),Z4696,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2148,Z6889,Z2148,Z2148⟩,⟨(R u121 Z2976 121),Z7444,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z715,Z4062,Z715,Z715⟩,⟨Z1541,(R (R Z4812 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2380,Z7011,Z2380,Z2380⟩,⟨Z3257,Z7733,Z3257,Z3257⟩⟩,⟨⟨(R u91 Z970 91),Z4262,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5432,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7161,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4332,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1813,Z5747,Z1813,Z1813⟩,⟨(R u101 Z2734 101),Z7191,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3715,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1200 u85 85),Z4546,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1987 101),Z6792,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2879,(R (R Z7347 u13 13) u77 77),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z555 91),Z3891,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2222 u123 123),(R (R Z6920 u13 13) u77 77),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3132 121),(R (R Z7485 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z758,Z4114,Z758,Z758⟩,⟨(R u91 Z1580 91),(R (R Z4864 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u112 Z2464 112),Z7050,(R u112 Z2464 112),(R u112 Z2464 112)⟩,⟨(R u112 Z3293 112),(R (R Z7763 u52 52) u116 116),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1104 21),Z4400,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z1853 108),(R (R Z6715 u13 13) u77 77),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2781,Z7242,Z2781,Z2781⟩⟩,⟨⟨(R Z326 u5 5),Z3752,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1231,Z4592,Z1231,Z1231⟩,⟨(R u112 Z2054 112),Z6845,(R u112 Z2054 112),(R u112 Z2054 112)⟩,⟨(R Z2910 u116 116),(R (R Z7371 u13 13) u77 77),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4000 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1502,(R (R Z4768 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2276,Z6941,Z2276,Z2276⟩,⟨Z3175,Z7658,Z3175,Z3175⟩⟩,⟨⟨(R Z800 u48 48),Z4154,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1625,(R (R Z4903 u8 8) u72 72),Z1625,Z1625⟩,⟨(R u57 Z2490 57),Z7080,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3312,(R (R Z7791 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4446,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1895 101),Z6749,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2810,Z7264,Z2810,Z2810⟩⟩,⟨⟨Z471,Z3816,Z471,Z471⟩,⟨(R Z1330 u25 25),Z4638,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2117,Z6873,Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7394 u13 13) u52 52) u77 77) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z685,(R (R Z4035 u8 8) u72 72),Z685,Z685⟩,⟨Z1521,(R (R Z4795 u8 8) u72 72),Z1521,Z1521⟩,⟨Z2348,Z6995,Z2348,Z2348⟩,⟨Z3209,(R (R Z7693 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u18 Z901 18),Z4218,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1654,Z5258,Z1654,Z1654⟩,⟨(R u18 Z2561 18),Z7135,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3373,(R (R Z7839 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u21 Z1163 21),Z4498,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1939 101),(R (R Z6771 u13 13) u77 77),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2853,(R (R Z7297 u13 13) u77 77),Z2853,Z2853⟩⟩,⟨⟨Z507,Z3858,Z507,Z507⟩,⟨(R u91 Z1390 91),Z4712,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z6896,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2980 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z719 u77 77),Z4070,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1545,(R (R Z4826 u8 8) u72 72),Z1545,Z1545⟩,⟨(R Z2403 u48 48),(R (R Z7023 u52 52) u116 116),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R Z3262 u123 123),Z7738,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u91 Z980 91),Z4278,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z5443,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7167 u52 52) u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4340,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1818,Z5751,Z1818,Z1818⟩,⟨Z2755,(R (R Z7198 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3721,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1205,Z4558,Z1205,Z1205⟩,⟨(R u101 Z1997 101),Z6824,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2888,(R (R Z7354 u13 13) u77 77),Z2888,Z2888⟩⟩,⟨⟨Z565,(R (R Z3979 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),(R (R Z4753 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R (R Z6924 u13 13) u77 77),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,⟨(R u121 Z3142 121),Z7640,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z771 u77 77),Z4122,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u91 Z1590 91),(R (R Z4872 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 (R u108 Z2468 108) 112),(R (R Z7058 u13 13) u77 77),(R u112 (R u108 Z2468 108) 112),(R u112 (R u108 Z2468 108) 112)⟩,⟨Z3299,Z7771,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3574,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1108 18),Z4407,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u108 Z1862 108),Z6723,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2792,Z7251,Z2792,Z2792⟩⟩,⟨⟨(R Z350 u72 72),Z3763,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1238,Z4604,Z1238,Z1238⟩,⟨(R u57 Z2070 57),Z6850,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2923 57),(R (R Z7375 u13 13) u77 77),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z605,(R (R Z4008 u8 8) u72 72),Z605,Z605⟩,⟨Z1506,(R (R Z4780 u8 8) u72 72),Z1506,Z1506⟩,⟨(R u37 Z2287 37),Z6974,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3186,Z7665,Z3186,Z3186⟩⟩,⟨⟨Z804,Z4170,Z804,Z804⟩,⟨Z1629,Z4962,Z1629,Z1629⟩,⟨(R u121 Z2519 121),Z7112,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4456,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),Z6756,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2824,Z7270,Z2824,Z2824⟩⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨(R (R Z1355 u82 82) u89 89),Z4676,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2134,Z6877,Z2134,Z2134⟩,⟨(R u57 Z2952 57),(R (R Z7430 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z689,(R (R Z4042 u8 8) u72 72),Z689,Z689⟩,⟨Z1530,(R (R Z4800 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2354 u38 38),Z6999,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3220,Z7703,Z3220,Z3220⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4232,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1658,Z5309,Z1658,Z1658⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7141 u52 52) u116 116),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3380,(R (R Z7845 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3666,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1180,Z4510,Z1180,Z1180⟩,⟨(R u37 Z1959 37),(R (R Z6776 u13 13) u77 77),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2857,(R (R (R (R Z7303 u13 13) u52 52) u77 77) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z511,Z3862,Z511,Z511⟩,⟨(R u27 Z1396 27),Z4724,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2160,(R (R Z6901 u13 13) u77 77),Z2160,Z2160⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7455,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z723,Z4080,Z723,Z723⟩,⟨Z1552,(R (R Z4834 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u112 Z2411 112),Z7028,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3266,(R (R Z7744 u52 52) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R u18 Z990 18),Z4292,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1759,Z5462,Z1759,Z1759⟩,⟨(R Z2646 u123 123),(R (R Z7173 u13 13) u77 77),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4352,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1831,Z5813,Z1831,Z1831⟩,⟨Z2768,Z7232,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u72 72),Z3741,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1216,Z4572,Z1216,Z1216⟩,⟨Z2011,Z6829,Z2011,Z2011⟩,⟨Z2895,(R (R Z7359 u13 13) u77 77),Z2895,Z2895⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3986 u8 8) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1470 u13 13) u25 25),(R (R Z4757 u8 8) u72 72),(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R Z6929 u13 13) u77 77),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,⟨(R u121 Z3150 121),Z7647,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,⟨(R u91 Z1597 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 (R u108 Z2474 108) 112),(R (R Z7063 u13 13) u77 77),(R u112 (R u108 Z2474 108) 112),(R u112 (R u108 Z2474 108) 112)⟩,⟨Z3303,Z7782,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3579,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1112 18),Z4424,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1885 37),Z6729,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,Z7255,Z2801,Z2801⟩⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z3787,(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,⟨Z1249,Z4614,Z1249,Z1249⟩,⟨(R u57 Z2083 57),Z6858,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2932 121),(R (R Z7386 u13 13) u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4016 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1510,(R (R Z4785 u8 8) u72 72),Z1510,Z1510⟩,⟨(R u101 Z2307 101),Z6979,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3198,Z7676,Z3198,Z3198⟩⟩,⟨⟨(R u112 Z816 112),Z4182,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1641,Z5053,Z1641,Z1641⟩,⟨Z2537,Z7118,Z2537,Z2537⟩,⟨Z3337,Z7810,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1151 21),Z4464,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1904 101),Z6761,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2831,Z7286,Z2831,Z2831⟩⟩,⟨⟨Z486,Z3829,Z486,Z486⟩,⟨(R u27 Z1365 27),Z4684,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2140 u44 44),Z6883,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2956 57),Z7435,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z709,Z4050,Z709,Z709⟩,⟨Z1537,(R (R Z4807 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2365,(R (R Z7005 u52 52) u116 116),Z2365,Z2365⟩,⟨Z3245,(R (R Z7723 u52 52) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u27 Z945 27),Z4242,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5371,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7148 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3386,(R (R Z7851 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z187,Z3690,Z187,Z187⟩,⟨Z1184,Z4520,Z1184,Z1184⟩,⟨(R u37 Z1969 37),Z6783,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2862,(R (R Z7337 u13 13) u77 77),Z2862,Z2862⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2170,Z6908,Z2170,Z2170⟩,⟨(R (R Z3100 u116 116) u123 123),Z7463,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z732,Z4090,Z732,Z732⟩,⟨(R u27 Z1559 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u112 Z2416 112),(R (R Z7033 u52 52) u116 116),(R u112 Z2416 112),(R u112 Z2416 112)⟩,⟨Z3273,(R (R Z7755 u52 52) u116 116),Z3273,Z3273⟩⟩,⟨⟨(R u18 Z1003 18),Z4306,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1763,Z5538,Z1763,Z1763⟩,⟨(R u37 Z2708 37),(R (R Z7179 u13 13) u77 77),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4318,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1788,Z5649,Z1788,Z1788⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7185 u13 13) u77 77),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z192 u72 72),Z3707,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1197 u85 85),Z4534,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z6789 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2873,(R (R Z7342 u13 13) u77 77),Z2873,Z2873⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2198 108),Z6915,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3112 57),Z7480,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z747 u13 13),Z4108,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u27 Z1570 27),(R (R Z4857 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z7043,Z2434,Z2434⟩,⟨(R Z3289 u48 48),Z7760,(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4378,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1848,Z5871,Z1848,Z1848⟩,⟨(R Z2778 u38 38),Z7237,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3747,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),Z4586,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),Z6842,(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,⟨(R Z2906 u116 116),(R (R (R (R Z7366 u13 13) u52 52) u77 77) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z593,(R (R Z3994 u8 8) u72 72),Z593,Z593⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R Z4765 u8 8) u72 72),(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u108 Z2268 108) 112),Z6936,(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,⟨Z3172,Z7655,Z3172,Z3172⟩⟩,⟨⟨Z783,Z4142,Z783,Z783⟩,⟨Z1620,(R (R Z4900 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u112 (R u108 Z2480 108) 112),Z7076,(R u112 (R u108 Z2480 108) 112),(R u112 (R u108 Z2480 108) 112)⟩,⟨Z3308,Z7788,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,Z4434,Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R (R Z6744 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z7261 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z460,Z3811,Z460,Z460⟩,⟨Z1307,Z4628,Z1307,Z1307⟩,⟨(R u121 Z2106 121),(R (R Z6870 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7391 u13 13) u77 77),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z682,(R (R Z4030 u8 8) u72 72),Z682,Z682⟩,⟨Z1516,(R (R Z4790 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2329,(R (R Z6988 u52 52) u116 116),Z2329,Z2329⟩,⟨Z3205,(R (R Z7683 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u18 Z894 18),Z4206,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1649,Z5138,Z1649,Z1649⟩,⟨Z2558,Z7131,Z2558,Z2558⟩,⟨Z3353,Z7835,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1160 21),Z4478,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1936 101),(R (R Z6768 u13 13) u77 77),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2847,Z7291,Z2847,Z2847⟩⟩,⟨⟨Z498,Z3840,Z498,Z498⟩,⟨(R u91 Z1381 91),Z4698,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2150,Z6890,Z2150,Z2150⟩,⟨(R u121 Z2977 121),Z7445,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,Z4064,Z716,Z716⟩,⟨Z1542,(R (R Z4815 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2382,(R (R Z7012 u52 52) u116 116),Z2382,Z2382⟩,⟨(R Z3258 u123 123),Z7735,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u91 Z971 91),Z4266,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7163 u52 52) u116 116),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),Z4334,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1814,Z5748,Z1814,Z1814⟩,⟨(R u101 Z2738 101),Z7192,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1201,Z4550,Z1201,Z1201⟩,⟨(R u101 Z1988 101),Z6820,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2882 u52 52),(R (R (R (R Z7349 u13 13) u52 52) u77 77) u116 116),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3974 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R (R Z6921 u13 13) u77 77),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,⟨(R u121 Z3136 121),Z7486,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,⟨(R u91 Z1584 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u112 Z2465 112),Z7051,(R u112 Z2465 112),(R u112 Z2465 112)⟩,⟨Z3294,(R (R Z7764 u52 52) u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3564,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 Z1105 21),Z4402,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1855 108),Z6716,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2783,(R (R Z7244 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z3754,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1232,Z4598,Z1232,Z1232⟩,⟨(R Z2060 u72 72),Z6846,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R Z2911 u116 116),(R (R Z7372 u13 13) u77 77),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4002 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1503,(R (R Z4770 u8 8) u72 72),Z1503,Z1503⟩,⟨(R u37 Z2278 37),(R (R Z6942 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,Z7662,Z3178,Z3178⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4156,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1626,Z4947,Z1626,Z1626⟩,⟨(R u57 Z2493 57),Z7108,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3317,(R (R Z7792 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4448,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1896 101),Z6752,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2811,Z7266,Z2811,Z2811⟩⟩,⟨⟨Z472,Z3817,Z472,Z472⟩,⟨Z1345,Z4642,Z1345,Z1345⟩,⟨Z2122,(R (R Z6874 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u57 Z2949 57),(R (R Z7395 u13 13) u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z686,(R (R Z4036 u8 8) u72 72),Z686,Z686⟩,⟨Z1526,(R (R Z4796 u8 8) u72 72),Z1526,Z1526⟩,⟨(R (R Z2350 u38 38) u48 48),Z6996,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3210,Z7695,Z3210,Z3210⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4220,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1655,Z5259,Z1655,Z1655⟩,⟨Z2573,Z7136,Z2573,Z2573⟩,⟨Z3375,Z7840,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨(R u21 Z1164 21),Z4500,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1940 101),(R (R Z6773 u13 13) u77 77),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2854,(R (R Z7298 u13 13) u77 77),Z2854,Z2854⟩⟩,⟨⟨Z508,Z3859,Z508,Z508⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4716,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2157 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2981 121),Z7450,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z720 u77 77),Z4072,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1546,(R (R Z4827 u8 8) u72 72),Z1546,Z1546⟩,⟨(R Z2404 u48 48),Z7024,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R Z3263 u123 123),Z7739,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u91 Z982 91),Z4280,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1735 u38 38),Z5450,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7168 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4346,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1819,Z5752,Z1819,Z1819⟩,⟨Z2758,Z7199,Z2758,Z2758⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3722,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1206,Z4560,Z1206,Z1206⟩,⟨(R u101 Z1998 101),(R (R Z6825 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2889,(R (R Z7356 u13 13) u77 77),Z2889,Z2889⟩⟩,⟨⟨Z570,(R (R Z3980 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1429 91),(R (R Z4754 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R (R Z6926 u13 13) u77 77),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,⟨(R u121 Z3143 121),Z7643,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z772 u77 77),Z4124,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u91 Z1591 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u112 Z2469 112),(R (R Z7059 u13 13) u77 77),(R u112 Z2469 112),(R u112 Z2469 112)⟩,⟨(R u112 Z3300 112),(R (R Z7772 u52 52) u116 116),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z4408,Z1109,Z1109⟩,⟨(R Z1867 u116 116),Z6725,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2794,Z7252,Z2794,Z2794⟩⟩,⟨⟨Z352,Z3773,Z352,Z352⟩,⟨Z1240,Z4606,Z1240,Z1240⟩,⟨(R u57 Z2074 57),Z6851,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2926 57),(R (R Z7383 u13 13) u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4010 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1507,(R (R Z4781 u8 8) u72 72),Z1507,Z1507⟩,⟨(R u37 Z2290 37),Z6976,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3192,Z7673,Z3192,Z3192⟩⟩,⟨⟨(R u112 Z807 112),Z4174,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨Z1634,Z4965,Z1634,Z1634⟩,⟨(R u121 Z2525 121),Z7113,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3331,(R (R Z7804 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u82 82),Z4458,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1901 101),Z6758,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2827,(R (R Z7279 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨(R Z1356 u89 89),Z4678,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2135,(R (R Z6878 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2953 57),Z7431,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,(R (R Z4044 u8 8) u72 72),Z690,Z690⟩,⟨Z1534,(R (R Z4801 u8 8) u72 72),Z1534,Z1534⟩,⟨(R (R Z2355 u38 38) u48 48),Z7000,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R Z3233 u59 59),(R (R Z7708 u52 52) u116 116),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u18 Z909 18),Z4234,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5341,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2590 u82 82) u116 116),Z7142,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3382,Z7846,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3668,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨(R u37 Z1960 37),(R (R Z6777 u13 13) u77 77),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2858,(R (R Z7304 u13 13) u77 77),Z2858,Z2858⟩⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,⟨(R u27 Z1397 27),Z4726,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2161,Z6902,Z2161,Z2161⟩,⟨(R (R Z3074 u52 52) u59 59),Z7456,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,⟨Z1553,(R (R Z4836 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u112 Z2412 112),Z7029,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3268,Z7745,Z3268,Z3268⟩⟩,⟨⟨(R u18 Z992 18),Z4294,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1760,Z5503,Z1760,Z1760⟩,⟨Z2700,(R (R Z7176 u13 13) u77 77),Z2700,Z2700⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1097 21),Z4354,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5834,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2771,Z7233,Z2771,Z2771⟩⟩,⟨⟨(R Z296 u72 72),Z3742,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1219,Z4576,Z1219,Z1219⟩,⟨(R (R Z2032 u38 38) u48 48),(R (R Z6835 u52 52) u116 116),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,⟨Z2899,(R (R Z7360 u13 13) u77 77),Z2899,Z2899⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z3987 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z4758 u8 8) u72 72),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R Z6930 u13 13) u77 77),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,⟨Z3155,(R (R Z7648 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z776 u77 77),Z4134,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u91 Z1598 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u112 Z2475 112),(R (R (R (R Z7064 u13 13) u52 52) u77 77) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 Z3304 112),(R (R Z7783 u52 52) u116 116),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1113 18),Z4426,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6730,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,Z7256,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1250 u72 72),Z4616,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6859 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),(R (R Z7387 u13 13) u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4018 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1511,(R (R Z4786 u8 8) u72 72),Z1511,Z1511⟩,⟨(R u101 Z2310 101),Z6980,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3199,(R (R Z7678 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u112 Z819 112),Z4186,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1643,Z5062,Z1643,Z1643⟩,⟨Z2541,Z7122,Z2541,Z2541⟩,⟨Z3339,(R (R Z7812 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1152 21),Z4466,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1932 101),Z6762,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2837,(R (R Z7287 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R u27 Z1372 27),Z4688,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2141 u44 44),Z6884,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2973 121),Z7438,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z711,Z4052,Z711,Z711⟩,⟨Z1538,(R (R Z4809 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u112 Z2367 112),Z7006,(R u112 Z2367 112),(R u112 Z2367 112)⟩,⟨Z3246,(R (R Z7727 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u27 Z954 27),Z4246,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5412,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2594,Z7150,Z2594,Z2594⟩,Z3388⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3691,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1193,Z4522,Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z6784,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2863,(R (R Z7338 u13 13) u77 77),Z2863,Z2863⟩⟩,⟨⟨(R u27 Z528 27),Z3873,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1401 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2191 u44 44) u59 59),Z6909,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨Z3105,(R (R Z7464 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z733,Z4098,Z733,Z733⟩,⟨(R u27 Z1560 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u112 Z2418 112),Z7034,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3275,Z7756,Z3275,Z3275⟩⟩,⟨⟨(R Z1014 u52 52),Z4308,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7180 u13 13) u77 77),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31739 ok31739)
