import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s29259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 8486340029205837201436) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 6051225691885624573972) (lf 1843421) (lf 1843421))) (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181033507) (lf 1035937874786959432) (lf 7181033507) (lf 7181033507)) (node (lf 4899512329) (lf 9371846801737359360040) (lf 4899512329) (lf 4899512329)) (node (lf 17114718383) (lf 122057602613296) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 14161191059) (lf 14161191059)) (node (lf 12953460905) (lf 1144052856904466556) (lf 12953460905) (lf 12953460905)) (node (lf 1843345) (lf 9298167918430513791028) (lf 1843345) (lf 1843345)) (lf 70926889607261)) (node (node (lf 10404368998033204142098) (lf 1116999920575774750) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451705688218) (lf 1035937875122503752) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869851) (lf 122054918258696) (lf 6241869851) (lf 6241869851)) (lf 17248821441))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 1116991672963498036) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664705568816) (lf 8412724189696705167388) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 8117306064141126238228) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 1035944475614822484) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246157188972610) (lf 9372062974519473537064) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056419) (lf 122059079008326) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 711654512359882780) (lf 117108525670547) (lf 117108525670547)) (node (lf 846777897163456660) (lf 1035913685866692636) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295916741) (lf 9372062987713613070400) (lf 14295916741) (lf 14295916741)) (lf 9445872513900345000124)) (node (node (lf 33537051025429) (lf 963862688562855976) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 1135032460087623780) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556701) (lf 8781641045777941495816) (lf 68725718556701) (lf 68725718556701)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 6912598055) (lf 1026927929907249210) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 9371720695450234617886) (lf 1614019) (lf 1614019)) (node (lf 1071983720075411622) (lf 108861986488346) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046280383705464964) (lf 102264246198330) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1135024766928781398) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679557) (lf 8265042159511796252716) (lf 1679557) (lf 1679557)) (node (lf 16712114405) (lf 108862657576996) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 963877533110681628) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 1008898685172187176) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 9372062992111659581512) (lf 14967038151) (lf 14967038151)) (lf 140203773386943)) (node (node (lf 121508719730843) (lf 878304193461829676) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 9150296715071022415900) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811278492) (lf 103363488743436) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 3288670217) (lf 1035933476740448320) (lf 3288670217) (lf 3288670217)) (node (lf 1630279) (lf 7084360464600666636328) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 8191345245313766752282) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 136349106659448) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369129474381430828) (lf 1117018065000661092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1695887) (lf 9150611975841031946284) (lf 1695887) (lf 1695887)) (node (lf 2056315) (lf 130855037943876) (lf 2056315) (lf 2056315))) (node (node (lf 1261038683667218452) (lf 878297595452440606) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526425) (lf 1144008873016803372) (lf 12953526425) (lf 12953526425)) (node (lf 15101239449) (lf 8117206978352254140424) (lf 15101239449) (lf 15101239449)) (lf 70926620958785)) (node (node (lf 122606218076303) (lf 837765197531136046) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298010295745849426076) (lf 6862963500321660567580) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202699579551) (lf 120955675049996) (lf 140202699579551) (lf 140202699579551)) (lf 3309867)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 864790093830291508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8265042150715703230492) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 90169885884436) (lf 6913040483) (lf 6913040483))) (node (node (lf 9740205152083657170948) (lf 3539321) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342130966965354530) (lf 1135017066589290568) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1646791) (lf 8486511172588747358248) (lf 1646791) (lf 1646791)) (node (lf 2105583) (lf 120958896275516) (lf 2105583) (lf 2105583))) (node (node (lf 15944596496403) (lf 1008889888743620632) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 864774701003046936) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 9298167921729048674362) (lf 14698586323) (lf 14698586323)) (lf 14020102025499227422780)) (node (node (lf 87421711769747) (lf 774711504212951080) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 1008922874427998292) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846135515) (lf 6936714436824497684488) (lf 16846135515) (lf 16846135515)) (lf 3227907))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1144013270727770164) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 9150611967044938924060) (lf 141300197744817) (lf 141300197744817)) (node (lf 134155788370084) (lf 8117414150532183326740) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1155211) (lf 85771571781660) (lf 1155211) (lf 1155211)) (node (lf 103365905588388) (lf 1135023667417153620) (lf 103365905588388) (lf 103365905588388)) (node (lf 1925325) (lf 9297969755648862617644) (lf 1925325) (lf 1925325)) (node (lf 2007157) (lf 130856648556636) (lf 2007157) (lf 2007157))) (node (node (lf 117108525703317) (lf 783712106397941788) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098981675319459988) (lf 774706006990356510) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443482325) (lf 9298113886230101524552) (lf 16443482325) (lf 16443482325)) (lf 2089087)) (node (node (lf 51131384569883) (lf 1026927928699289640) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 1135043455203901560) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890978005) (lf 5682263784414951669772) (lf 123709890978005) (lf 123709890978005)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 1135009370007896122) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 7379472340983537303592) (lf 1613893) (lf 1613893)) (node (lf 8121016393) (lf 140747824168986) (lf 8121016393) (lf 8121016393))) (node (node (lf 25840603750407) (lf 109960827592776) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176731410598) (lf 1026943873429831776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13758931085) (lf 9371846803936382615596) (lf 13758931085) (lf 13758931085)) (node (lf 16980549845) (lf 140748495257636) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 1026927927893983260) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 1134999474738790440) (lf 8120639541) (lf 8120639541)) (node (lf 15101255893) (lf 9298185950421209350228) (lf 15101255893) (lf 15101255893)) (lf 1153061708313116862)) (node (node (lf 121508719730829) (lf 900827139401121836) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 6862945485923151052828) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825498701911) (lf 122055186694156) (lf 69825498701911) (lf 69825498701911)) (lf 3277083))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222821) (lf 1135012668542779456) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023060679) (lf 7822284270745919422504) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 96768029491236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731956873) (lf 139647641542782) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783081) (lf 1144039662764933220) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 9150485876150976970798) (lf 16040845519) (lf 16040845519)) (node (lf 8523833403) (lf 140750776959046) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 900806796221415454) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 1135006071808557108) (lf 16711622809) (lf 16711622809)) (node (lf 16711950537) (lf 6051198663690790535176) (lf 16711950537) (lf 16711950537)) (lf 17249067257)) (node (node (lf 855771350710796430) (lf 900827139535339566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 8264916049926136627228) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 81373390077966) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 954862086377865268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9298059818845317169180) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 108861583835156) (lf 15369789603) (lf 15369789603))) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288702989) (lf 1144024269602144328) (lf 3288702989) (lf 3288702989)) (node (lf 13490495625) (lf 8486529186987256873000) (lf 13490495625) (lf 13490495625)) (node (lf 17181819056) (lf 140750105870396) (lf 17181819056) (lf 17181819056))) (node (node (lf 46732801155093) (lf 1035911486507892760) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950966136852) (lf 756690508969213980) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8043744303020015894674) (lf 8265042170506912530496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224768189)) (node (node (lf 120409073901723) (lf 878300894658461736) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 1144031962760986710) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070875) (lf 8117360100739585015816) (lf 14967070875) (lf 14967070875)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855906) (lf 900822189384204346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118384) (lf 9298194926834138529820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 120956211920916) (lf 1892455) (lf 1892455))) (node (node (lf 147336437276676) (lf 92368641548328) (lf 147336437276676) (lf 147336437276676)) (node (lf 846773498580074636) (lf 1008923977362178134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 9150422824656682041388) (lf 1925327) (lf 1925327)) (node (lf 8121131061) (lf 140752387571806) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136283269) (lf 837755301926486044) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396149973103722518) (lf 1134993977180651550) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16443416725) (lf 9298167929425630068808) (lf 16443416725) (lf 16443416725)) (lf 14093889002893577273406)) (node (node (lf 51131384569869) (lf 1116999921246863400) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 6641584554839210524696) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218709) (lf 8117234002149041668108) (lf 139103322218709) (lf 139103322218709)) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 954868683447631936) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 8412490009113151242280) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8120999977) (lf 8781442897289941483546) (lf 8120999977) (lf 8120999977))) (node (node (lf 1216014783430770703) (lf 117657408987222) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 1117015865977405536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 9298113870836938735660) (lf 7449731143) (lf 7449731143)) (node (lf 16443416757) (lf 120958090969136) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 900814493138354220) (lf 3825541145) (lf 3825541145)) (node (lf 15101255881) (lf 9372063005305799114848) (lf 15101255881) (lf 15101255881)) (lf 70927023841377)) (node (node (lf 990895282651873420) (lf 1026927928967725100) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103915996946589) (lf 8264898035527627112476) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364418591) (lf 6936714439023520940044) (lf 69825364418591) (lf 69825364418591)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173604) (lf 954873081494143048) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489772093634) (lf 9298023796645367906344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13503584176538181550126) (lf 122056797306916) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456909) (lf 756688309610414104) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 1135033563021803622) (lf 12953460911) (lf 12953460911)) (node (lf 1843407) (lf 8264979113515059462196) (lf 1843407) (lf 1843407)) (lf 16980598971)) (node (node (lf 12416393365) (lf 963857191004717086) (lf 12416393365) (lf 12416393365)) (node (lf 4228341787) (lf 1026922979286351930) (lf 4228341787) (lf 4228341787)) (node (lf 1117015867253227720) (lf 8191020976244990836744) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358772929)) (node (node (lf 999903581552427150) (lf 1008901983371526190) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 9297933718055750565916) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 120955809267726) (lf 70925010329693) (lf 70925010329693)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1026919680415924276) (lf 99517413499043) (lf 99517413499043)) (node (lf 11806208975238779568176) (lf 8265105201110486532124) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 9150620980841263448104) (lf 745551) (lf 745551)) (node (lf 1666398940121808978) (lf 1605700) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 83418980840616371656237060) (lf 1134990678310223896) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 900805697045331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 9150593972437638709312) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 141304224522429)) (node (node (lf 8043618171440365453450) (lf 900812293779554344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 1135030261064368224) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810525) (lf 8191246156226359771144) (lf 1810525) (lf 1810525)) (lf 3211529))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 963872584167505978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231119024) (lf 7822194193255813709854) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130857387704518) (lf 90170288537626) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 95118293082253) (lf 95667176431662) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 1035945575126450262) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9150449846254446313516) (lf 1925339) (lf 1925339)) (node (lf 7852564565) (lf 96768029491236) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 900805696709787676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564839) (lf 837761899331797032) (lf 1564839) (lf 1564839)) (node (lf 1540278906820018198) (lf 9371972920119112007752) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141304358985919)) (node (node (lf 103914386186389) (lf 1144021519011135528) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665325) (lf 7379409283991684235292) (lf 103916399665325) (lf 103916399665325)) (node (lf 139103053717661) (lf 8117261023746805940236) (lf 139103053717661) (lf 139103053717661)) (lf 3375385))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1008911878976176192) (lf 2751782921) (lf 2751782921)) (node (lf 7822338331541218279556) (lf 9371720700947792756776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361843396739112) (lf 8117450182627737239578) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 6420178585566483398790) (lf 125353990381668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622121) (lf 1144037463741677664) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 9371909854331165917228) (lf 7449731087) (lf 7449731087)) (node (lf 17249018101) (lf 140750105870396) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 1144021518205829148) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1026915282704957484) (lf 12416622761) (lf 12416622761)) (node (lf 14430052505) (lf 9371981942711529554020) (lf 14430052505) (lf 14430052505)) (lf 70927023611969)) (node (node (lf 52231030431759) (lf 1135001673426501676) (lf 52231030431759) (lf 52231030431759)) (node (lf 7084401006900703232156) (lf 9297915703657241051164) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862815) (lf 96766418878476) (lf 140202833862815) (lf 140202833862815)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828759099802157192) (lf 1008916277022687304) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646665) (lf 8412616109902717845544) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 103365904662576) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 878300893584719896) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1135043458626453624) (lf 106114751766673) (lf 106114751766673)) (node (lf 1679505) (lf 8412580087702768582708) (lf 1679505) (lf 1679505)) (lf 16846250171)) (node (node (lf 17044376608787) (lf 1026907585788018718) (lf 17044376608787) (lf 17044376608787)) (node (lf 104466222637210) (lf 1008911879311720512) (lf 104466222637210) (lf 104466222637210)) (node (lf 1117015867253129368) (lf 90169080578056) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249050817)) (node (node (lf 11208532131) (lf 1035923581135798318) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9150368772665060474908) (lf 8523341855) (lf 8523341855)) (node (lf 15101321437) (lf 8117360104038119899150) (lf 15101321437) (lf 15101321437)) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1144009972192886830) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 9150422815860589019164) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 6936669407425293664276) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577880981538) (lf 1035937878545055816) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490512069) (lf 8265096200508301541416) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485231) (lf 1441840) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161240211) (lf 954846693215076376) (lf 14161240211) (lf 14161240211)) (node (lf 11879653521) (lf 702645114417414168) (lf 11879653521) (lf 11879653521)) (node (lf 1008919579920498832) (lf 8265006138411358617658) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 70926889361469)) (node (node (lf 10404369013426501156891) (lf 1134993976845107230) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1117002668415320136) (lf 1548349) (lf 1548349)) (node (lf 6376087579) (lf 1114120) (lf 6376087579) (lf 6376087579)) (lf 9482770506747171569856))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 1116999922052169780) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664571351088) (lf 9150593952646429409308) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 125909316706469) (lf 8191093040436098662420) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 1117009265149542484) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695949) (lf 9372080988917983051816) (lf 1695949) (lf 1695949)) (node (lf 2056403) (lf 1622086) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 756690508633669660) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675520925860) (lf 1116978479159509020) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295916693) (lf 9372081002112122585152) (lf 14295916693) (lf 14295916693)) (lf 1153060609606779068)) (node (node (lf 51129237069845) (lf 1008898684836642856) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311901) (lf 1144039659342381156) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839366271999406669852) (lf 130851011411976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 1035930178205564986) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 7084360459103108497438) (lf 1630403) (lf 1630403)) (node (lf 8121016421) (lf 120956614574106) (lf 8121016421) (lf 8121016421))) (node (node (lf 7527046286980976582794) (lf 107214867136570) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 1144031962425442390) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810637) (lf 8412616112101741101100) (lf 1810637) (lf 1810637)) (node (lf 16712114389) (lf 8781541981979301953572) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1008892087766876188) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1026913083681701928) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 9372081006510169096264) (lf 14967038103) (lf 14967038103)) (lf 1153061709118554334)) (node (node (lf 103914386137229) (lf 864785695783780396) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 9371657643955939688476) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298154428528259072156) (lf 107761535320076) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3162395))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 89462576903014139050622984) (lf 1035935129564659776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 56630687899719) (lf 9297969753449839362088) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 120956614574106) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015053) (lf 136352529252472) (lf 97316511015053) (lf 97316511015053)) (node (lf 1369129474381414440) (lf 1135032459752079460) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14966972615) (lf 9298276000423524368428) (lf 14966972615) (lf 14966972615)) (node (lf 8523849851) (lf 120959567364166) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428896601853558792) (lf 810734803673841694) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 1116988374764159022) (lf 16711688377) (lf 16711688377)) (node (lf 16711852233) (lf 78074452492296) (lf 16711852233) (lf 16711852233)) (lf 141304359002361)) (node (node (lf 122608365592731) (lf 878304193596047406) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808193998979228) (lf 7084324429206577840156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194702) (lf 9445723834631716569100) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3178813) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608610) (lf 878307492533633076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 8412616103305648078876) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 96766955749396) (lf 7181475939) (lf 7181475939))) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9150593959243499175976) (lf 13490512009) (lf 13490512009)) (node (lf 17248936113) (lf 122058407919676) (lf 17248936113) (lf 17248936113))) (node (node (lf 29138736029715) (lf 1008913529116033048) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538930286613) (lf 1134990678645768216) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 8486529196882861523002) (lf 14295916691) (lf 14295916691)) (lf 14020088513050675216444)) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 1135023663994601556) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853147) (lf 7231862342004387381256) (lf 14832853147) (lf 14832853147)) (lf 3318163))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1144021519816441908) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728441) (lf 9298185919634883772444) (lf 141300197728441) (lf 141300197728441)) (node (lf 125909249589412) (lf 103364025614356) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1171595) (lf 107212853870620) (lf 1171595) (lf 1171595)) (node (lf 96768634421388) (lf 1144030862913814612) (lf 96768634421388) (lf 96768634421388)) (node (lf 1679499) (lf 7084387488397454164012) (lf 1679499) (lf 1679499)) (node (lf 8389599349) (lf 140752253354076) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 878297595318222876) (lf 99516071190661) (lf 99516071190661)) (node (lf 516153) (lf 963857191340261406) (lf 516153) (lf 516153)) (node (lf 14832803989) (lf 9371900862525073948744) (lf 14832803989) (lf 14832803989)) (lf 70927023726687)) (node (node (lf 33537050976269) (lf 1035920282600914984) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1144050654458658936) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 81373255860236) (lf 139103053766869) (lf 139103053766869)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 1144016569262653498) (lf 11745419427) (lf 11745419427)) (node (lf 55531042054213) (lf 7822194198753371848744) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016361) (lf 6936714446720102334490) (lf 8121016361) (lf 8121016361))) (node (node (lf 43433863667727) (lf 109964250185800) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071953480082833550) (lf 1035951068926492768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832738445) (lf 7896161321232462676012) (lf 14832738445) (lf 14832738445)) (node (lf 16980549813) (lf 103365904662576) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 1035913685531148316) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 1144006673993547816) (lf 4362543145) (lf 4362543145)) (node (lf 14430150857) (lf 9298276022413756923988) (lf 14430150857) (lf 14430150857)) (lf 1148555359906676926)) (node (node (lf 846763051944411276) (lf 954857688331354156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557073053) (lf 7379454319987958022172) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690001951) (lf 1146892) (lf 53332690001951) (lf 53332690001951)) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3260783) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 1135014321366990912) (lf 97318121808009) (lf 97318121808009)) (node (lf 118210990497927) (lf 7896071247040891846696) (lf 118210990497927) (lf 118210990497927)) (node (lf 13503584176538450182222) (lf 107763145932836) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 11879456911) (lf 139651064135806) (lf 11879456911) (lf 11879456911)) (node (lf 97318524493969) (lf 1117019160754192486) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966972559) (lf 9371846805035894243374) (lf 14966972559) (lf 14966972559)) (node (lf 17114833147) (lf 122060555403356) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 1144013271063314484) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101141145) (lf 7231790284410349322248) (lf 15101141145) (lf 15101141145)) (lf 141304358969537)) (node (node (lf 999886538786652302) (lf 954858787842981934) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 8412490002516081475612) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 81373390077966) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 963869285632622644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260913) (lf 9371846795140289593372) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772475619) (lf 120956211920916) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009381) (lf 963886877818667092) (lf 4094009381) (lf 4094009381)) (node (lf 13490495625) (lf 9150611973642008690728) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 108864805060676) (lf 1007733) (lf 1007733))) (node (node (lf 46732801187861) (lf 1035935126880305176) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716797751741415444) (lf 774704907478728732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1744981) (lf 9150485886046581620800) (lf 1744981) (lf 1744981)) (lf 139105067049149)) (node (node (lf 6862900449933387776138) (lf 837761898996252712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 1026943870007279712) (lf 33539064438813) (lf 33539064438813)) (node (lf 14698569883) (lf 96766150443016) (lf 14698569883) (lf 14698569883)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545776) (lf 9298275991627431346204) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 9445723839029763080212) (lf 7449927751) (lf 7449927751))) (node (node (lf 147337511018500) (lf 107213659177000) (lf 147337511018500) (lf 147337511018500)) (node (lf 1433647) (lf 1026938372113596502) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 9297996777246626889772) (lf 1695883) (lf 1695883)) (node (lf 8389566565) (lf 1949806) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641530511650192507012) (lf 878304192388087836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 1144001176435408926) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 9371954905720602493000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102)) (node (node (lf 10478164998020038606868) (lf 1134999474403246120) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557187757) (lf 9297915701458217795608) (lf 106115557187757) (lf 106115557187757)) (node (lf 123709890928797) (lf 9445399575458545303564) (lf 123709890928797) (lf 123709890928797)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 954870336271843392) (lf 15503515783) (lf 15503515783)) (node (lf 125907840344261) (lf 8486276985408123666472) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778593321) (lf 8117414153830718210074) (lf 6778593321) (lf 6778593321))) (node (node (lf 9961593105864873598982) (lf 117660831580246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 1135030260728823904) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 9371900847131911159852) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040562678857908) (lf 122057602613296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 1134992877333479452) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 954857688666898476) (lf 8120639529) (lf 8120639529)) (node (lf 16711950551) (lf 9372081019704308629600) (lf 16711950551) (lf 16711950551)) (lf 70927023841345)) (node (node (lf 990895282651824268) (lf 1035922481624170540) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905971885) (lf 8412471988117571960860) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664121374) (lf 8117306059743079727116) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 792726454291169416) (lf 954873085252239432) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7896134315035445444742) (lf 9371810772940340330536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943847) (lf 1343524) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 878294296514854936) (lf 11879456905) (lf 11879456905)) (node (lf 11879702673) (lf 1144040758518464614) (lf 11879702673) (lf 11879702673)) (node (lf 1695889) (lf 9297996781644673400884) (lf 1695889) (lf 1695889)) (lf 17114816747)) (node (node (lf 12416393353) (lf 963877533244899358) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091610) (lf 1116994971833925690) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1008923978503880856) (lf 81372987424776) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17249050873)) (node (node (lf 8191210140077751713934) (lf 1008913530592428078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9371720694350722990108) (lf 8523341883) (lf 8523341883)) (node (lf 1585337444088922204) (lf 1163278) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506485)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1026927929504596020) (lf 125905692565667) (lf 125905692565667)) (node (lf 96718788228421268288241712) (lf 8412679153700431380508) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 140747421515796) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538393350157) (lf 1026937272601968724) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 9298194933431208296488) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 130855037943876) (lf 2056437) (lf 2056437))) (node (node (lf 86321931657363) (lf 1135014318682636312) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996881045) (lf 954848892573876252) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879316) (lf 9298167925027583557696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664395965)) (node (node (lf 8043618172539877081226) (lf 900827139132686376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 1144037460319125600) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057749) (lf 108860778528776) (lf 68725987057749) (lf 68725987057749)) (lf 3227913))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1008908580441292858) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 7895981169550786134046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130857387704486) (lf 96767358402586) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552868493) (lf 107214061830190) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 1117010364661170262) (lf 7449468943) (lf 7449468943)) (node (lf 1794187) (lf 9298023798844391161900) (lf 1794187) (lf 1794187)) (node (lf 7852564533) (lf 8117414159328276348964) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957683957892) (lf 900827138327379996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564823) (lf 864783497096069160) (lf 1564823) (lf 1564823)) (node (lf 1540282755446259734) (lf 9150620998433449492552) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 141304358887647)) (node (node (lf 121506572230805) (lf 810742500255236140) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399665309) (lf 7895918118056491204636) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344076) (lf 8191048000041778364428) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1008913531800387648) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 7379481348182792060968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843262521384) (lf 8191237158922709663770) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 7600770206283894702214) (lf 125357412974692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416605737) (lf 1035953267949748324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695943) (lf 9298167914032467279916) (lf 1695943) (lf 1695943)) (node (lf 16712114361) (lf 8781541999571487998020) (lf 16712114361) (lf 16712114361))) (node (node (lf 13745439023113) (lf 756691608145297438) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1035922481959714860) (lf 12416622745) (lf 12416622745)) (node (lf 16711868569) (lf 9372081032898448162936) (lf 16711868569) (lf 16711868569)) (lf 70926889590881)) (node (node (lf 10551960982613777399830) (lf 1144008872681259052) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401697964) (lf 9371702679952213475356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699612375) (lf 8117414146134136815628) (lf 140202699612375) (lf 140202699612375)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 3154485283) (lf 1008916280780783688) (lf 3154485283) (lf 3154485283)) (node (lf 4899528773) (lf 8486403086197690269736) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 107763951239216) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 864774700667502616) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1144050654123114616) (lf 12953460909) (lf 12953460909)) (node (lf 1843401) (lf 9298023803242437673012) (lf 1843401) (lf 1843401)) (lf 16846119099)) (node (node (lf 32437673631771) (lf 1026927928028200990) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705696443) (lf 1116998270368809024) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117015867118911640) (lf 96766150443016) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224555201)) (node (node (lf 15235063971) (lf 1116988374428614702) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 7379535384781250838556) (lf 12953575611) (lf 12953575611)) (node (lf 15101321437) (lf 107761669537806) (lf 15101321437) (lf 15101321437)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 837768496066019380) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 9371783744745506291740) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 8117261028144852451348) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740205152082650513412) (lf 3473785) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1342130966160048162) (lf 1117002668079775816) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13490512069) (lf 9298113868637915480104) (lf 13490512069) (lf 13490512069)) (node (lf 140203773255855) (lf 130853695766576) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 945840594210685075) (lf 954870333587488792) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953460881) (lf 756688309945958424) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 9298023806540972556346) (lf 5839167571) (lf 5839167571)) (lf 14020102025499227619388)) (node (node (lf 10404369013426366930962) (lf 1144001176099864606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 1135017066924834888) (lf 35738222026805) (lf 35738222026805)) (node (lf 14967087323) (lf 130851011411976) (lf 14967087323) (lf 14967087323)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 1135006071473012788) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691421873) (lf 9371954881531346681884) (lf 106115691421873) (lf 106115691421873)) (node (lf 134705543946405) (lf 90169885884436) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7379454317793767399558) (lf 83572548526104) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 1117009268907638868) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679555) (lf 6862999537914772619308) (lf 1679555) (lf 1679555)) (node (lf 1859795) (lf 122060555403356) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520925844) (lf 1134992877669023772) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 8265096218100487585864) (lf 121510330785941) (lf 121510330785941)) (lf 1139548161054572732)) (node (node (lf 33537051025421) (lf 1008913530189774888) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1117019161089736806) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441861148) (lf 6493893502061884063756) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 1116994971498381370) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 9371846796239801221150) (lf 1728707) (lf 1728707)) (node (lf 6913040457) (lf 122056126218266) (lf 6913040457) (lf 6913040457))) (node (node (lf 7527046286980775231620) (lf 105562781081664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 1144031966183538774) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679501) (lf 9150485875051465343020) (lf 1679501) (lf 1679501)) (node (lf 16712114357) (lf 120957285662756) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 1035920282936459304) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 8412724220483030745172) (lf 14430036119) (lf 14430036119)) (lf 1153061709118554302)) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138605) (lf 6346436651858344083484) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298167940976408625308) (lf 108861046964236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3195163))) (node (node (node (lf 4764852231) (lf 3309929) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 1116998270033264704) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 9297996775047603634216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 137454927306978) (lf 130852219371546) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 9731956877) (lf 138548129915004) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 1135032463510175844) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714439) (lf 9372062976718496792620) (lf 16040714439) (lf 16040714439)) (node (lf 8389615723) (lf 122059079008326) (lf 8389615723) (lf 8389615723))) (node (node (lf 1261038683667218440) (lf 878304192522305566) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416524441) (lf 837768496401563700) (lf 12416524441) (lf 12416524441)) (node (lf 14295834777) (lf 5682263782215928414216) (lf 14295834777) (lf 14295834777)) (lf 17249067261)) (node (node (lf 122606218043535) (lf 864786795295408174) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 122055186694156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178801)))) (node (node (node (node (lf 548899) (lf 3277117) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 900818890849321012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 8486403079600620503068) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 103364025614356) (lf 15504023779) (lf 15504023779))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288703013) (lf 1144024265844047944) (lf 3288703013) (lf 3288703013)) (node (lf 13490512009) (lf 9298167911833444024360) (lf 13490512009) (lf 13490512009)) (node (lf 1958065) (lf 1540156) (lf 1958065) (lf 1958065))) (node (node (lf 29139004497941) (lf 1026904287253135384) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 1143997877900525592) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 9298185936127558189114) (lf 14698602707) (lf 14698602707)) (lf 14020102025498824769596)) (node (node (lf 120407194837147) (lf 783718703467708456) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504365) (lf 1144030863249358932) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070931) (lf 8117306057544056471560) (lf 14967070931) (lf 14967070931)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 864793392365174842) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 9371972895929856196636) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099004218327990436) (lf 108861583835156) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1269899) (lf 86871083409438) (lf 1269899) (lf 1269899)) (node (lf 103365905588364) (lf 1144030866671910996) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695939) (lf 7822257251347178405932) (lf 1695939) (lf 1695939)) (node (lf 8121131109) (lf 1818718) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 810733704162213916) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 1008893187614048286) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 9371909869724328706120) (lf 16443416773) (lf 16443416773)) (lf 14093889002893577404510)) (node (node (lf 51129237020685) (lf 1035935127954047016) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919622172) (lf 1144052853481914492) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 121510733455517) (lf 6051198665889813790732) (lf 121510733455517) (lf 121510733455517)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 900825487919087680) (lf 15503515811) (lf 15503515811)) (node (lf 11953868501719538221060) (lf 7895981175048344272936) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912811049) (lf 90170288537626) (lf 6912811049) (lf 6912811049))) (node (node (lf 1216014782356905990) (lf 116557897359444) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1071961176731410574) (lf 1035951072684589152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695823) (lf 8265096202707324796972) (lf 1695823) (lf 1695823)) (node (lf 16443547861) (lf 107763951239216) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 1035935127148740636) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 837764098355052588) (lf 4362543129) (lf 4362543129)) (node (lf 16711868629) (lf 9298185957018279116896) (lf 16711868629) (lf 16711868629)) (lf 2105473)) (node (node (lf 990878240020267148) (lf 1008900883859898412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139101174472877) (lf 7822176177757792567324) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825498701855) (lf 130851279847436) (lf 69825498701855) (lf 69825498701855)) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 1144019867797536832) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007083520135) (lf 8265006128515753967656) (lf 127007083520135) (lf 127007083520135)) (node (lf 13503516619794991923246) (lf 108862657576996) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 97316510998665) (lf 702645114081869848) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702697) (lf 1117019164512288870) (lf 11879702697) (lf 11879702697)) (node (lf 16040714383) (lf 9150620984139798331438) (lf 16040714383) (lf 16040714383)) (node (lf 16980599019) (lf 130856648556636) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094446217) (lf 954849991749959710) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 864793392700719162) (lf 1531963) (lf 1531963)) (node (lf 16711950489) (lf 7305577260705321746440) (lf 16711950489) (lf 16711950489)) (lf 17249067233)) (node (node (lf 999903581552459926) (lf 954870335063883822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 8486276978811053899804) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 8781343811501069385742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 1008905281906409524) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222010417) (lf 8412670146501176623132) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504007331) (lf 122055723565076) (lf 15504007331) (lf 15504007331))) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020201997) (lf 963886881576763476) (lf 3020201997) (lf 3020201997)) (node (lf 1646729) (lf 9298185926231953539112) (lf 1646729) (lf 1646729)) (node (lf 958547) (lf 120959433146436) (lf 958547) (lf 958547))) (node (node (lf 83417800140907063963435012) (lf 1116976279800709144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716799950764670996) (lf 783712106733486108) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 51132995510293) (lf 9298059838636526469184) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719069)) (node (node (lf 8043492070650799079562) (lf 864783496760524840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 1035951069262037088) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846119067) (lf 107761266884616) (lf 16846119067) (lf 16846119067)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 954865384912748602) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 9372062967922403770396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143526599) (lf 130851816718356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147337511141389) (lf 94567664803884) (lf 147337511141389) (lf 147337511141389)) (node (lf 3288719375) (lf 1026938375871692886) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 9371783753541599313964) (lf 1794243) (lf 1794243)) (node (lf 8389566549) (lf 2097280) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822122132367603810436) (lf 864776899690758172) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 774711504548495400) (lf 1515687) (lf 1515687)) (node (lf 1761367) (lf 8486529204579442917448) (lf 1761367) (lf 1761367)) (lf 141304358985967)) (node (node (lf 10478164998020038606860) (lf 1135014319756378152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187741) (lf 9371846792941266337816) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890863261) (lf 84671790792716) (lf 123709890863261) (lf 123709890863261)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 963875882702389312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 9150359772062875484200) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120770601) (lf 8191201130125690634266) (lf 8120770601) (lf 8120770601))) (node (node (lf 96217938927759) (lf 123154967126112) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365801) (lf 1135030264486920288) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 8265105209906579554348) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 130853695766576) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 1135014318951071772) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 963864887921655852) (lf 8120639513) (lf 8120639513)) (node (lf 15101255833) (lf 9150621013826612281444) (lf 15101255833) (lf 15101255833)) (lf 70927023808609)) (node (node (lf 1302559) (lf 1116987274916986924) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 8486258964412544385052) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 90169349013516) (lf 140202833862871) (lf 140202833862871)) (lf 3309861))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (node (lf 828755251310133384) (lf 963880280748900424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486430125394151096454) (lf 7822320299542938452008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718443) (lf 130852890460196) (lf 17114718443) (lf 17114718443))) (node (node (lf 792713258540826760) (lf 774702708119928856) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751766697) (lf 1144040762276560998) (lf 106114751766697) (lf 106114751766697)) (node (lf 1679561) (lf 7896071253637961613364) (lf 1679561) (lf 1679561)) (lf 17114816731)) (node (node (lf 828746454143238280) (lf 1008893187278503966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105016045559963) (lf 1135009370343440442) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867253227672) (lf 84671522357256) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224751809)) (node (node (lf 2617548835) (lf 1026916381881040942) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 7379481341585722294300) (lf 4228243487) (lf 4228243487)) (node (lf 193522637217886) (lf 140747018862606) (lf 193522637217886) (lf 193522637217886)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1035926879670681652) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705601592) (lf 9150548916650155622428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778806341) (lf 6936714443421567451156) (lf 6778806341) (lf 6778806341))) (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 1026937276360065108) (lf 33538124849165) (lf 33538124849165)) (node (lf 876611) (lf 9371981909726180720680) (lf 876611) (lf 876611)) (node (lf 2007267) (lf 140750642741316) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 1143997877564981272) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460773) (lf 1008892088102420508) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509764628) (lf 9371954901322555981888) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1153060609606975708)) (node (node (lf 1286173) (lf 954855489308098600) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1035953268285292644) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555767837) (lf 8781541966586139164680) (lf 53332555767837) (lf 53332555767837)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 3154452519) (lf 1008913531397734458) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 127008761233574) (lf 103364428267546) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 6346382602072256233604) (lf 98965711314996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524477583) (lf 1117010368419266646) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925259) (lf 9371810775139363586092) (lf 1925259) (lf 1925259)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 954848892238331932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 900812294115098664) (lf 1368215) (lf 1368215)) (node (lf 14967038163) (lf 9371981927318366765128) (lf 14967038163) (lf 14967038163)) (lf 141304358756543)) (node (node (lf 103914386186381) (lf 878300894926897196) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 8264852999531353325596) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265136760400524181660) (lf 9445426597056309575692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 3288670245) (lf 1026926277485690944) (lf 3288670245) (lf 3288670245)) (node (lf 8412670170696942895236) (lf 8412499016312405999656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 8117459189826991996954) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 126453502009446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215908654132681343016) (lf 1035953271707844708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1827023) (lf 9371954890327439704108) (lf 1827023) (lf 1827023)) (node (lf 17249018041) (lf 120959433146436) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 774706006654812190) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622837) (lf 1116987275252531244) (lf 16711622837) (lf 16711622837)) (node (lf 15101239497) (lf 8117197971152999383048) (lf 15101239497) (lf 15101239497)) (lf 70926889590849)) (node (node (lf 87421577519247) (lf 810743599766863918) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 6420241642551826022428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 122610245099679) (lf 108861046964236) (lf 122610245099679) (lf 122610245099679)) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3375481) (lf 22541666164743) (lf 22541666164743)) (node (lf 3959808045) (lf 1026930675532202056) (lf 3959808045) (lf 3959808045)) (node (lf 40136939708425) (lf 9150485872852442087464) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 108863462883376) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1144050657881211000) (lf 11879686289) (lf 11879686289)) (node (lf 15101141137) (lf 9371810779537410097204) (lf 15101141137) (lf 15101141137)) (lf 9372081034554964132026)) (node (node (lf 50029859676187) (lf 1035914785042776094) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 1135012668878323776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (lf 17249018081)) (node (node (lf 124255955353763) (lf 1116999921649516590) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575599) (lf 8264979100320919928860) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9445615749340171108366) (lf 1843423) (lf 1843423)) (lf 3506487))))) (node (node (node (node (node (lf 286727) (lf 3506491) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 878304193998700596) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 7822320292945868685340) (lf 17114325179) (lf 17114325179)) (node (lf 2105569) (lf 84672327663636) (lf 2105569) (lf 2105569))) (node (node (lf 9740205152083657170950) (lf 3506553) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965370924) (lf 1117002671837872200) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 8412724196293774934056) (lf 110514274869385) (lf 110514274869385)) (node (lf 9372022478413690945710) (lf 140749300564016) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1220629) (lf 963853892469833752) (lf 1220629) (lf 1220629)) (node (lf 7084346957107568115856) (lf 774702708455473176) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150867) (lf 9371846811632964010042) (lf 14430150867) (lf 14430150867)) (lf 114852675792889672658288700)) (node (node (lf 10404369013426501148690) (lf 1144021518340046878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 1144024266179592264) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853203) (lf 140746616209416) (lf 14832853203) (lf 14832853203)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 1135014320561684532) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744829) (lf 8486529180390187106332) (lf 141300197744829) (lf 141300197744829)) (node (lf 134155788370116) (lf 96766955749396) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7379454317793767399556) (lf 107212585435160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 1135023663659057236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794253) (lf 7084360466799689891884) (lf 1794253) (lf 1794253)) (node (lf 137455329886418) (lf 1802332) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 99516339658901) (lf 774704907143184412) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296204436) (lf 1144000076923781148) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804037) (lf 9150539933640156676168) (lf 14832804037) (lf 14832804037)) (lf 1153060609204125884)) (node (node (lf 51129237069837) (lf 1026913083346157608) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 1144040758854008934) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492372788973043740) (lf 9445372553860781031436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 11342766215) (lf 1116999922454822970) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 6862963506918730334248) (lf 1859779) (lf 1859779)) (node (lf 6913040425) (lf 1261594) (lf 6913040425) (lf 6913040425))) (node (node (lf 1171471) (lf 107215269789760) (lf 1171471) (lf 1171471)) (node (lf 855780697969049742) (lf 1026943869671735392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 9298059827641410191404) (lf 14832738501) (lf 14832738501)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 1026906486276390940) (lf 10268893331) (lf 10268893331)) (node (lf 3825639449) (lf 1116985076229275688) (lf 3825639449) (lf 3825639449)) (node (lf 999917328870719638) (lf 8486511196778003169364) (lf 999917328870719638) (lf 999917328870719638)) (lf 1153061709118423230)) (node (node (lf 121508719730837) (lf 900814492802809900) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 6420223628153316507676) (lf 106115557138589) (lf 106115557138589)) (node (lf 1826911) (lf 120955675049996) (lf 1826911) (lf 1826911)) (lf 3244315))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1116999922857476160) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 7379562412976084877352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 140747824168986) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 138551552508028) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702701) (lf 1144039659006836836) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 9372080991117006307372) (lf 13893165199) (lf 13893165199)) (node (lf 8389615675) (lf 130855172161606) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261038683667202056) (lf 864777999202385950) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711622825) (lf 864790094165835828) (lf 16711622825) (lf 16711622825)) (node (lf 16711852185) (lf 81372987424776) (lf 16711852185) (lf 16711852185)) (lf 141304359002305)) (node (node (lf 122608365592719) (lf 900815592314437678) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 7822194192156302082076) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 140746884644876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309885) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414891845003001860) (lf 900827139937992756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588751483038) (lf 9150485866255372320796) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772459235) (lf 107762072190996) (lf 15772459235) (lf 15772459235))) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094042157) (lf 1144024264971190339) (lf 4094042157) (lf 4094042157)) (node (lf 1646789) (lf 9371954888128416448552) (lf 1646789) (lf 1646789)) (node (lf 2105521) (lf 130854501072956) (lf 2105521) (lf 2105521))) (node (node (lf 46731190542357) (lf 1026927927625547800) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950966136868) (lf 711654512695427100) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14430134419) (lf 9298194943326812946490) (lf 14430134419) (lf 14430134419)) (lf 141304224768221)) (node (node (lf 102814874558611) (lf 810740301231980584) (lf 102814874558611) (lf 102814874558611)) (node (lf 33539064504349) (lf 1008923973939626070) (lf 33539064504349) (lf 33539064504349)) (node (lf 16846151899) (lf 90169080578056) (lf 16846151899) (lf 16846151899)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 878307492936286266) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 9150620974244193681436) (lf 141300197695665) (lf 141300197695665)) (node (lf 134155788124324) (lf 8781541973183208931348) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1155085) (lf 107212988088350) (lf 1155085) (lf 1155085)) (node (lf 103365704188044) (lf 1008923973604081750) (lf 103365704188044) (lf 103365704188044)) (node (lf 1794255) (lf 8412553061706957799468) (lf 1794255) (lf 1794255)) (node (lf 8121131093) (lf 130856782774366) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 878300893853155356) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 1116979578671136798) (lf 516119) (lf 516119)) (node (lf 14295802005) (lf 9150593976835685220424) (lf 14295802005) (lf 14295802005)) (lf 14093889002893577404478)) (node (node (lf 51131384569877) (lf 1116985075893731368) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714816837451367415836) (lf 6346382606463792283672) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053766813) (lf 6936642381429482881036) (lf 139103053766813) (lf 139103053766813)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (node (lf 11745419399) (lf 900827140743299136) (lf 11745419399) (lf 11745419399)) (node (lf 11953940559313576148996) (lf 8264916056523206393896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121000009) (lf 96767358402586) (lf 8121000009) (lf 8121000009))) (node (node (lf 1216014783430647814) (lf 116561319952468) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8781505959783715618958) (lf 1117015862219309152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 9150539918246993887276) (lf 6375989319) (lf 6375989319)) (node (lf 16443547829) (lf 108863462883376) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 1116978478823964700) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 864785696119324716) (lf 8120705081) (lf 8120705081)) (node (lf 14430150809) (lf 9298276029010826690656) (lf 14430150809) (lf 14430150809)) (lf 70927023841401)) (node (node (lf 990895282651873428) (lf 1026915282369413164) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472861) (lf 7895963154052764991516) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364451359) (lf 140746884644876) (lf 69825364451359) (lf 69825364451359)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 1144021520621748288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 9150449844055423057960) (lf 127008023044231) (lf 127008023044231)) (node (lf 13503584176538449985582) (lf 120957285662756) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731940489) (lf 711652313336627224) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783057) (lf 1135033559263707238) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695945) (lf 7084387492795500675124) (lf 1695945) (lf 1695945)) (node (lf 16980599003) (lf 130856782774366) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876937) (lf 954870333990141982) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 1008908580776837178) (lf 4094124059) (lf 4094124059)) (node (lf 16711753881) (lf 8117233999950018412552) (lf 16711753881) (lf 16711753881)) (lf 17249067201)) (node (node (lf 999903581552459918) (lf 963865987097739310) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228341807) (lf 9150359765465805717532) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 1008913530995081268) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 9150539909450900865052) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772442787) (lf 1212436) (lf 15772442787) (lf 15772442787))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009357) (lf 1008922874092453972) (lf 4094009357) (lf 4094009357)) (node (lf 647235) (lf 9371972902526925963304) (lf 647235) (lf 647235)) (node (lf 1007699) (lf 122058944790596) (lf 1007699) (lf 1007699))) (node (node (lf 83418980840616371454885892) (lf 1116999920173121560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447573) (lf 864776900026302492) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 9371846814931498893376) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224719037)) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 1117015862554853472) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 8117459179931387346952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 954870335869190202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151792) (lf 6346436652957855711262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143297191) (lf 140747421515796) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258692) (lf 107213927612460) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7449485359) (lf 1035945571368353878) (lf 7449485359) (lf 7449485359)) (node (lf 1925315) (lf 7379562415175108132908) (lf 1925315) (lf 1925315)) (node (lf 8389566517) (lf 8117360116132747804708) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309074) (lf 878307490923020316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 810740301567524904) (lf 1515671) (lf 1515671)) (node (lf 1540282755446358038) (lf 9150611991234194735176) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141304358985951)) (node (node (lf 86322065875085) (lf 1144006673658003496) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 6198817663272125448220) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 6936669403027247153164) (lf 139103322218653) (lf 139103322218653)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9297933724652820332584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843396968520) (lf 103364428267546) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 96217938911367) (lf 123158389719136) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 1144037459983581280) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 9150548925446248644652) (lf 6375989263) (lf 6375989263)) (node (lf 1693423836756607032) (lf 8117459208518689669180) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 14429642887) (lf 1144000076588236828) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 1008900884195442732) (lf 12953526453) (lf 12953526453)) (node (lf 16711868617) (lf 9298194966416557129828) (lf 16711868617) (lf 16711868617)) (lf 70927023808577)) (node (node (lf 52228882915343) (lf 1116999921515298860) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 9150341751067296202780) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 8117360102938608271372) (lf 123710025162911) (lf 123710025162911)) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802173576) (lf 963880284506996808) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 8265042157312772997160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 140748495257636) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 810731505138958360) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 1135043454868357240) (lf 11879686313) (lf 11879686313)) (node (lf 1843405) (lf 8265006135112823734324) (lf 1843405) (lf 1843405)) (lf 17114816699)) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 900825488254632000) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117010369560772760) (lf 8117261021547782684680) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17249050849)) (node (node (lf 303139) (lf 1026927929101942830) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 8412499009715336232988) (lf 8523341871) (lf 8523341871)) (node (lf 193522637217884) (lf 90169483231246) (lf 193522637217884) (lf 193522637217884)) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 1035935128759353396) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705601584) (lf 9371909845535072895004) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564549) (lf 7231862348601457147924) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 1035944471856726100) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 9298275998224501112872) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 120959567364166) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 1144021517937393688) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 1026906486611935260) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804051) (lf 9298276011418640646208) (lf 14832804051) (lf 14832804051)) (lf 1153060609606975676)) (node (node (lf 15944730714125) (lf 954870334661230632) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 1117018061578109028) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725987057693) (lf 120955406614536) (lf 68725987057693) (lf 68725987057693)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 6912548903) (lf 1026922978950807610) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 9150359766565317345310) (lf 581699) (lf 581699)) (node (lf 130857387475110) (lf 107762474844186) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 7526974222789667537028) (lf 107214464483380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015240155279) (lf 1135024763170685014) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634058124478226382986) (lf 7896107278036934131756) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980582645) (lf 8117450188125295378468) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 104465954029718) (lf 954855489643642920) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430134471) (lf 9298276015816687157320) (lf 14430134471) (lf 14430134471)) (lf 140204578824415)) (node (node (lf 121506572230797) (lf 837764098019508268) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 8412426952121298173980) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298167940976811344028) (lf 96766418878476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 1026927930309902400) (lf 2751766537) (lf 2751766537)) (node (lf 8412670172895966150788) (lf 8486285992607378423848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909419) (lf 108861986488346) (lf 909419) (lf 909419))) (node (node (lf 7600842271574581174410) (lf 126456924602470) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1369121227842879528) (lf 1117018061242564708) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1958095) (lf 8486529189186280128556) (lf 1958095) (lf 1958095)) (node (lf 140754200461496) (lf 9445732872617296904260) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1261021641035644936) (lf 783713205909569566) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526441) (lf 1135001673762045996) (lf 12953526441) (lf 12953526441)) (node (lf 16711950549) (lf 5460875831733246869512) (lf 16711950549) (lf 16711950549)) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 878300895061114926) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 6641602571436743295004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612319) (lf 8191345237617185357836) (lf 140202699612319) (lf 140202699612319)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959791651) (lf 1026930679290298440) (lf 3959791651) (lf 3959791651)) (node (lf 4899528713) (lf 9298059825442386935848) (lf 4899528713) (lf 4899528713)) (node (lf 17114718415) (lf 120958090969136) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 900803497686532120) (lf 10403094675) (lf 10403094675)) (node (lf 106114751733905) (lf 1144052853146370172) (lf 106114751733905) (lf 106114751733905)) (node (lf 1646737) (lf 9371846808334429126708) (lf 1646737) (lf 1646737)) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 1116979578335592478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 137451571470490) (lf 1144019868133081152) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376104027) (lf 120955406614536) (lf 6376104027) (lf 6376104027)) (lf 17249018049)) (node (node (lf 1351717) (lf 1135002772938129454) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 8412553052910864777244) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 84672327663636) (lf 17248821471) (lf 17248821471)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p29259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc4d584bb0956008c00d8fa10aae154c2ad80a30b7604e41668fad1f5f2a6c3298a709f5b3eb4102890d15c629f4088859b1adf01fc6b74fad9f5a243432988fe9f5b04447108d690b3601fc5444fab923a1d4448c4f8d804a006c3a287470d0219e42a18f8c9f431b0435f869b13562acc55f8fa1155e1d7c3a88a551586100432387450cf22ada7d0c6c1156608143618a93004a1b1400982350046006c2b685690272241c0518a75022201fc6b4462f93560ccc1a0836306d23e8431785630a9a157c53a8a55120e28e4557807f07ce0e143af8759157e2b0c0b286eb0f7a1d143c78681102e27be7d589ee8c5f26ac7d0836906c60d0419980ad0c5e240c5498a510aae154c5388a9700fe1d7c3ac8aa71556059437587bd07021d143c78a350d02205c1f3838513d63eae16c84189f430d741b4836306820ccc05688f71412284c2ab8553141a285403f875f0eb2289451481650dd61ee41c087450f2a281434087f707ce27747bec23d0661292e18889af8fde1e343dd81608c5f0d8c19a8333135602ac7be89af14aa28e4317823d149627ba4d7c9ab1efa004c36d83630956009c2ab8459135e29343298a5d1e4f183431349af8026006c1b485570146154c4d58f7d135e3ea408886bd00460d7409c8341066e0cd419984b3015a02ac0138f270d4218f431d886503e63e8433c8fa49f4329e47d089749f4b1d7c3ac87bf0de22bfa7bec9af0046004c1ae836902720cdc19980ad01563df40f98fa49e4f0ccc05683810aa626ac4d78fa902221af41a0833501563c9c3df8a3b0c5e08f44f88a4b8cfa0b423dfc759149605841c287bf06221e443f94f2786663c9a7d4c36906c60ccc47d8911120e154c7d3c9091ef61d6448e86eb1e4f19e43a249af847e26bc3178f2714730ccc0568a3907021bdc3788ac30ea62afa7d2c01b0026244455b897d0222155c0518a811f4301fc6b84f7d8046004c1ae8369027212ac013801b1efa244455b81110aae1504051845915023e7e03f8d6b1adb11ec6b64f7d847e26bc3178f27066e0ccc25d84b3015a02ac51c83810dee07a42f64f27866602b42ab85530c9a29e4518875907021bdc54649af86c629542ab864d149918be35e83690db60d04255802700260f9c1c283310fee1e543f68311061e04440ff8205120e24342ab84590c5d26ae05689af1f3e268c79389951efa1d6435f89b70dbe1bac199834106d20d743a38745070223c44c785c70d0219e44c9898d13560f9c1208fa1134215342f0899d12b604440a08fa382c23c8e1988f230f713e860a183310ffa1e4442381250a762674231856313313c9e7cf89a3015a009400d83630dbe1a6c35486c10d7e1b0c4d389b3133a1d444db84010e8e1d141c085c70d0219e44c989ab04aa1b9c304833f027e150c4d085051e4e04927cfc50111613e76128867d0c7d3e6e3de8883102d3e6635f86de9f2f10043758f959ea21d1a501ca0313b609f45254f93879e07427a8c4bb096602b40558027004a006c00985e51ea207a27c8c6cf064d35c605680ab1abe35c40eb8d64859b12ac009802708b6242454b8ac7142a29e42258205059938760868e1c9f1f07a42f24f8d84aa0cfa7c5cdab1f13069c7094e2f88c638ba7c3c7910f7d3e162f081f29f072b3c25d84b314ca3d543af8af70dd61d0c3a2840d0bc93e0637b86a69eff3dfc101820114313dfe4e7820513753df64d989950ebe268a7bdc90912321d7c47d4f7980fe22927bbc16f01453dd60548f739d72376614a8dd89e071bdc7814f71913621026c5c6eb0e890b3603f8d8a85970b2c19c82cc8f6f21b43db4f6f8b160652393c7270d361c8a7b6c6f106fd31861a7834918c13dae35086289ed31b243924f6787d210841988f659e46204a315c24d0c2a18ea21dc62b0d3a18ba21bc43b066610da7b1c6cd0c4d1dc63b88f6188021d1a7afc36504ed3d760278f0e9eb702a402680be885f10bc214833e90cb1504239478b8f162192410c87b10413d66265804d038a02fa77fc0511dfd11d622184749eaf02a402884c901813d5657d8acf0eb229927a9c2a1018109e6124863e84e709cc19a82789ea305240a385e5097600ba7a7c0ab01b93d36324865513553d2e1288f498c1a18ea7a3c9990c962a024e9c9d30c9626227a2c03b05323d0e05982df1e831e8444687e69e5b11fc7964f3f898a02a426d844300e60394239802f0a0602fc78480db029e062420485d78bae07b2787c0a91e1d3cf644587da9e77098416f4f398f4a3cde436884a9e6b1b1c35347e18f161f82799c8250fab214c3ea47dd911a1f72798c2b9019d3c4e78987dc9e5f164425f4f0d80763c340594f2d80c60212795c65f056e0a12794c36108713c9e34c884310ef224c43b4829911620a2792c3310fda3c8e44d87f69e4309ac0504f11805a005c7884f1f8fb6222c3cf4f1d80ca033a78dc0cf09360a1278cc88b0f553c5e44587c29e2b1f14789c88d0f593c46260845a9e1f13140604f0d841a3c2e3d187d390f61f4a784c4e101b93c1e196832f08393c162cd86b50e0d216e42e885a824b141429b411b823604940174f03880e0e02780c4ed01c13bfe264845a9dfb0fac2104efb84a2190267cc349069e33e277cc2490c753bde2a3814d0af53bd605c81d29de70d0c1038399061d3bc610a8221005d) (q (ReplayFast.packedGroup 6 0x10047ca49af840a0d141848023002604e43df8fab08021d14323896d8cf224423dfc14302220c4c71087ed0be21e547b24701895612ec2dd80270026117c1a2830900462a5c5638ad30a0a08143298a790ade04e448481110626388470f87ed0e02187443a462f868a18bc3df8a97158e2b4c102839d061e1fbc3c687bb0ca629e42b78f7b028623be08881608f7f18bc1a2875f1f5a2b8c10287bf1ef615bc3298a888f7f050c08889af062518be25584bb0b76009c009845f0612008c5288a5914ba29a4102859b1d7e112c526856f02723dec0888e2086e326ac18482cd0a6a12ec25980ad0156008c0098333066e0d8c36d83690c5e15a42b1813911de1efc5288a5911f61af4088814312da28b451c8a6d1ad60dc2561c7b902c10dc652886bd14b212ec25580ad0b7629a42cd8e0506e2284a51cc3f3142525b605683810de21bdc534875114d91efe29a8027004612ec2888337066628e40a187bf152e1af40888ac30d4225b451d86f11f022b4c3a98ad692db1af44b64ac3815a0e0451d896d87ce284a43ac79510ea1a623dfc143066e0cd419983450a6a02b43ac896d1ade0e043df8ac315551efe0a186bd022205843df87b90e8e1e542e38f65908204926b7c1430d4235bc31e8505022211840b085391ad33dc43dc496d8eb2009c01184bb0a220d144b686a11ade1af40888d691f023e926b7cfad0dd62aaa6b4c75f068a1af408881610f7e1ee4375879515de29243fb823f1ec925b6259875909760d14056838112da17943a38d6e947312ec25980ad01563de2477c2cd0a6a009c25d862f0ac615a41b48363066e0ccc4d58345096602b4055801b11de11dc6b48a391ef33dec4848759123a35ae3758f8f0e8d28e61998345015a050c6b58a9714723eb43ac816515561ee4375879507021fdc51a8f6587ce0cc26b5c143015a141435e811102c61ee43dd87950f1a21043f7883b024a0c4428d8383070a17c41bc8a3a9ad3294452c88fb0a0a1af4088814302c61ee43dd87950f1a210441d81250be2146a477c62f0ac615a41b486db06c60cdc19a833313560d1418482cd015a00940098d69046a23bc246863d0d420e046b58a5111f6297435e8111028608140b183131ae335943dd4d6b8046004c1848139068a14d425d84b3015a02ac7d381431502178c0f98d6b0eb235be55586bd02221efa6b5c4bb0a6a12cc2f18a97158e2b5c4ba8111040a17447114d699ada1834518c4850c4d23be29a802300260c2409c83370666009411a88ef1f4e28c4561c679066a0ccc3a286a10c7528c625d84b3015a02ac2f181f315861d6454b8a3112e92b0e5558985146304446b848ef8046004c184813914a223ec52e8111040a35a2317c36906c60cd419982cd0a6a26ac2598027003611cc317855f11de050c518864d158629846b6865314b92b0e03f84b30036009c2398335158635ac6b68acb0eb22bca6b6c60d0c7935ae3298ae70eb22b1a561c33506660d140568a8115961d7c0b28aef0f721bac3ca83810e8a1fdc521868107ce3df44fc4a818cf218fa518c345015a293453c875f0eb22a2454686eb07021d1451886790d020f9c1c28a8113ce08fc16c83311eca1062477c8fb1ef6242447f8759123a1bac3a286790c9a2442317c2cd0a6a006c009836901460d8c4d58309004604e42b9862f120623fc54988ef158614047bc4d6591261fba561cac31ae2044c47680ad0152357e30081cc958702b405485f9039a23b40898d6695270cdc199896d815a02ac0f4462f802612ac01384590a6a12cc00d847306660d140a1862f14e2294403f8a3902ca1ee43ca87f706620fb41f383eb155628d44b685d914ab1bdc3a34a39847e08f454f8f9d13d518be0a185350966006c0138473066e0ccc1a280ad01561af40888f9f149a18bc2fe81f312d20fac509c34504be09647928312920f1e543fb83308c5f050c19b8333015a02ac0b18d5f1aca1ee43ca8841024a171c0eb81f312d10b364d584b30956009c011801b00260b3436f836906ba18bc2af85530ad204e422c8a931426241c2398a75014627be0888f9e8c5f0b3436f862f065e0d741b4836306820ccc4d58d6b0ac6155c5498a1314aa241c55786bd022228e43af8759070a2afc56183110dd61fbc3a2878d0d0220544f74d6b859a1b7c317836906c60ccc4d5801b0026028c6b5854d14aa2abc53a875f0eb22afc56186eb0e8a19e43268ab69ad71b7c1ae8369066e0ccc25580ad0156009c0118013027215cc22c8d6f142a2a5c4848a790222050403f8d6b1ada25d26b7c6df06d215cc1ae8363066e0ccc05680ab1ade3ea450488f70eb205045148f8512c53ea600984ab004e116401186df06ba0da409c8363066e0ccc05680ab1f52294447d8a4d0222050403f8fb312cd35b66b681f29f53004c255802708b2008c36f835d06d204e419b8333015a02ac3ac8fa902823ec44b68f8515553ea61b48fa90c9a23fa7d8c0ad015605040888fb1151a261403f8fb383e635ac6b6c5411ad93ec637587450e8e17844b4864d0cf225f26b7c023002604e425d84ab015a02ac7bd85bb02823e847d681111ade29a44c1875903e6178457f4d6f8ebe166c6b78a4c9f5b2a9c3af8a509f4328943af8a08859b26ac36086c5059a284c50c85570ca62832166c0250d8a004c36082350d86) (ReplayFast.packedGroup 6 0x8c009852b027507be1ff81e883d707ac19d81ee9b870b344d783711442253c70b84b3015a02a4013801b0226043455189150a4e153c2b28473150a38fc0cf8dc508f6370a71fce3f08f639024d7c2cd015a02a44d781cd129e3df65758f659f4206b4714c1a31b692bae05680a91f1526be7b282cd06e228844d5852f0a6238a454289af1f4a1aec7be49af93560b341b88f651c522a147d48a21097612cc05680230026253c09985610a9e2b3c55d89af1f2e3eb42f18afb1eda1724522838f1d1526be2a785611f063d5433c89af15d53eb655d8acf144212ec259802500260f344ea822f04023e5c2f18afb0b9239c27d4ca210046004c57b86b71f4a04cc2b0854f02e22b3c3a8875f15f6299420084351ea210e43a382fb0dee0f827d2c107068a02b405580a903a204a41c18915062201fc3f7878d0f76058c09f814302822aec4bf854903d2380c1ff8f549c53041c7b289ab059a0dc45108345015a02a401180130aca152c48a8133157607440a183831c520f3c57b86b7149538a62ae8e289ecb26ac16683711eca28841a28aa31f4a02a40568023002604ec0e88fa915ee0f3c1eb89d50786291409c85590ad63e0c7aa86811f4f09f44fd4fa5815a02a40e6894f02263e9c7d24fa994422a8c35e80ad0152008c0098fb1039a07440838139070615ac2ac8311159e2aec3f9859b0a0a1e4441f851a9ecb0b341b889ab0956009c0098a8508b23d947d48af70c9a2bac7d8843b004a004c7d6822e9f632a8c51080230026253c09d81130b423e927d6c0ad0152074414f83cb0d22299433c875315f53ea64d582cd150a004c255802708b23afe7b286c71d7d3dee36386271c8b1a8438e4e29959e29947aa875f15ee1bac70fc6c90e39380e2068e1e8f7b380c0d38e2886e339141668fa9129e3dec5428371135602b405481cb1f2a0e0c1e883bb078e15ac2a889d5148a299448a8abb05b60d2c1f381430832204c40b87950f1e1fdc3de833104b20592722c2cd1f52253c1b88fad038e180425d84ab015a16ec3658f6d148a39147aa8faf8dd61c7a722cacf097612cc0568357086a10041ff8afb0bd225fc2e68e8b06de39127d6c2cd1f52253c7bd8a85015a02a40e883d5078e2bdc532875f09f62b3a7d5c79310313ea61668f7b150a0dc455189ab097612ac05680a90046004c0ce8fa9026a05bc2b58acf0b7a16747218dc7034a35fc744825f063639ba7d4c19d059a3dec5428371154612ec2558fa90b7a15ac48a810f1c2d3ea61668f7b150a0dc45518fa71f413e9605680a91f493e9e05680a90b3a2b3c2b58915021e3e2e7c58dfe9f4b3e2c7024fa1815a02a46e38e13033e390a7cac4bb095602b405481cd03960f542dd4f7b859a26ac1b88f7a9f1f18042de4f858c0216ea7bfc6531efb3afc56f4f7b88f2004c255802708b2194c56f86cf1d7f19347938aea94733e6c0b247d791061ef21b8c2cd135612cc056802700360dc42ae8549150a11cc3268aeb0fae3afc51c8a451ef30fec1bc4ebf8762291451cc65315be3e746b689fb067228e23ebc2cd13560dc42a48abb0aba2a14259801b004e11cc2b0891500fe193457581430da2299475f8afb0ea60fb457b8f9d0b6227ec11e82d90fae1c727b2c65315bd1f5e1a886a10c7a0cd419887f70f2a1ee43eb816304c6041c0ff83269d7f0b344d585490aba2a14259801b004e11cc3268aeb1d7e19e43a286a10c713afe19c8a8086e31b4416689ab159e0dc455d854b0a0e2a1475f8a651eaa1d7c57b86eb0d4e19343298aeb0c1a2b7a75fc9ab059a0dc455d854f122a0d442a58a8500fe2b3c1ab8d6b15ee1d4457d84011f1a1bdc5228e1f12fe05040b287b90f2a1fdc75f87490d0228e44fd4ebf8dee291470f897f07e2150c19f823b0661387e05680ab02aa3e126b5c3570da2387a1b8c2cd159e1b444d5837106ae35ac57d875115ee387e1e483250a561c9a6b5c0ab080235ac3a286f7148a28e44fd82f1059528e61ab8a39086935be08381609ad7100434089fb1ad60f141d889d504fa29126b5c3570d1a10ca51cc3c513df09f44ea43718a6a3d547c1867915d60dc448a89af8aca193454243718a6a05642bc84ff11c10b364d584b3004e006c166853506e218bc4d785630d86157c2398a0d0dbe285419a83630c9a282450e87590c7e19e451449af8c5e0dc41668535135612ec25980ad015626bc50a89ef0d821b7c199833706c628247d087591ad628a24f7c62f142a14d401380230976144425e8025143227bc36f833306c628247d0875914521bac35387450cf218624f7c69b0d7e3e845128751145210043a286790c8e28724d7c62f0a6a12cc013801b0ad211cc506864d143a1efc3298a188f7f1b046b683350dbd18be362835d0dbd0dc61668535135612cc2558027004a008c00d801306120dc436f86c10d86117c11a862f0ada15a409c80a308e63ebc3df890d13de29f23dfc2050ca623fc380c1111c4918be012830900260dc436f86c1046a1b0c35f86a90d3626ac166862f0e021efc5538a9b0ea22aac20087450cf2191c54f47bf93560b341b886df0d521b0435f86c3004a0c2400982350e0218bc25584bb0b761a6c1a28535004626bc571875115ce10043a38f51027224343df8f7f05f610e24d7c4ab097616ec29a8653135e15bc5448751151a))) (q (q (ReplayFast.packedGroup 6 0x1c041668e031376387c4ae49bb88020d5c7c6495d8046004c09c8727015a284c1db83cd1396249c4df895d1376044c2ce817b1c0925b616687610eaa1154380802300261e3c4e1899514da0d4c375872307ae370c0998dc488ab0b344b68f8b08aa29e6536876115ad1156166896d0f1e1c0436a8dd1134619543288f9514f22b1c2ba84551ef53ec640b8fad910622026e8c2cd0f1e1bac3b08a1d932a192c3288a6114ba277633c860d0c760ce43a2496d8e020b344ee8a1d1f063eb43ad8dd11f0638fc4ff89dd12da254c1da827d14913eb61668a1d1f0626ac36a86550ca23e5453c8ac70aea1b3422a83709ba30ec41ab8dd09f2b1954325865114f22b2c56386790c1a11a431c4aaf828605045578e0312e93e0e7258ad70e9e2b4a725c75b0eaa2bfa6e8cdd10eb6292471f827d13fd38fe05582f11ef137462008dd09c43009400d86790d0209526e8cf83087125b60ce89ab13ba0a2c0128023002608bc099891507c238844b683fb0dee1d1250ec2cd0e022774145802500260f3c1e4822f1ba22874710c013004604cc7008e3f0eaa24247108a149c7f24745148e21821a08046d64e0192861d544ab4a1d8026008c09984010dd61d1450e896d0c9619e44a54a1d8cf2192c50e496d8402192c6d6810d12d936b605680a91c4238040d38dac9ba30b3438089dd076e268c3aa89b708021bac71f49dd93ba1d6c6e88727136537464ee875b10e637443938a489ba30a2c4ee875b0eaa00940098f951c961004393895307263aec2198357045e24541008dd09d770c144724dd1815a02a46e84e4b8e4e2bfa6e8cebb1c96069c6e84f95815a02a40e84aef84fa27c24eecf83086d1c0616684bb0956008c00989dd0b7a16ec38081c702721b2c54b843706ae10d42008aef1f070c1446a4aef8eaa2a8e18288e8952f3e2c7c18f8b1f5e2b5a52cc75505f6276a380c2cd13ba12ac25d85bb0b7a02b405487010396284e1e783d715dd1c0616689dd095612ec2dd85bd015a02a401280130516072c7ca83cf078608bc7c58a130ec22824528899511f608043804a1385160094009822f0daa15d42bd89a3152e242456b8a3b142a296455186af1c06080408883e7092625d46c7814114253e963658a8493bb0b3428f852b0a4e14a44ee4f8b8eaa1d5c52c4f798d020b2a71fc993136e1d14340888584fa2632439c0ad1ef11f663ec88731109387618288b49c1302a415689da950b0d5c19249dd897612ac05680a913ba072c2e08a851c1238747c584371f4a23d471f8fa985f6249a47ac2fb11e93e9617d89ba9c3b02b405481cb142a242471f89429c1302b47b680a9039602ac1928333066e0d5c0f48f8b128628ec52c897507123822542c0ad095612ec05481cb0b823db40558a85064a0ccc19b835703d238747c5c7551f071d847d78a6c9c3b02b44a18a3b14b225d41cf8e0982f638f2542c28b015a12ac25d80a9039617047b68025002608bc54289a3142a24244a182011efe3872542c28b004a004c11780ad0152072c3aa8e09150a1c7a71fc10d1c7d2a163758a8514513dfe1d2838d126138fe05680a91b5637fc0d28e0c9c1302b405481cb11e2248c4c783a5021a38324eec0a9004a004c4d785b90e26277447889a312461d844ca83c9079a263c4c4822f021a382414a8daa93bb27746e18f7f142a242471f89429eff0d4c3aa87611b8a0f3449388f5137638fe0868e169b8b0e0c05680ab1412270c53688fb126a1ac41e0810d145a0c446ff87ef02f61e344b387bb081a07a409f81609b870f241e98aef93861d844e649dd897a009c012828b13ba0f241de8aef14b21d5c56b86a71b860c9c19987450cf210ec30c4dc3804a004c119860d0c962b2a577c28b004a004c3aa876114da28b43538aef064e08cc306864b14c12bbe19987450d022aee13e89e493bb0a2c0128013045e2a8c3b08a8514120edc4ee4aa38ca210ec56349dd8eaa2a145028a2908021d14340827d13b92a1610086510876251c4868a65821a38224d7c3711357268c3ad89b2922b28543ad8a249083359443f478f8f1e2b4c3ae8a588f1f1d6c3b08a6886e3192c32883710eb62b1c7938aca86e32b8c7938aee859b02b405489ab059a0dc45108345135e16646e188410c022b3c48a852b0b72072c57b83830d6e1d7c53283cb076a275452282010dce0c3c3f8878f112a1c2a48ac915144212ec25580ad015200940118013154604e42dd811103960f5c4ea822f04023822420c9af1b8612ec25580ad0152371442081cb0a563e12420c9af1b8a3e0c166837114422bdc35b89ab068a12ec25583831efe2754100830f0fda1fcc3ca8791108220fc54285bb0a5238fa542c599015a02ac2fc85610ad615540f58aa3150a2aec4bf8505028a14e423d85169eff370c1e58f7e9f0712ec25580270026149c2dd856b08b13dfe1668dc515ee26bc532875f0c022b3a6e2c9ab059a0dc451089af1b860d142dc8aa30d7a37141c183cf07860f5c5328a4513aa0f9c10082db061e1fbc3c6881508313afe20681e89b8b0b341b88a21015a3db45228dc5070a0e3453289d51c830bec21b4dc5859a02b46e189ab06e228844d780a90396041c2dc8aa30d7a16641a283110fe61e4441f851d0a3611242828abb0ab23afc5424dc3935e0dc46e28dc29c7f15947bf8a849b8b) (ReplayFast.packedGroup 6 0x4fc2b0813b07921c8e30087268aa31a84313445589fa04fc2b082cd097612ac2e18aeb02de1154553875d14a222c44664455859a04fc57581710e4615ac22a85510eba272a22ac2cd027e2bac0b8872302de15ac22a8a490e9e2394458c0ab0152284a442c8931075115609f856102e205bc00984ab004e15ac22c85550966006c239840108720c14200896d12e202b447288ad118216840bd84551aed1c8e4d9875d0e9e26544db840108720c1445844fd8e4613f44914723827e15ac1668a4d09fb18041f74455815a396472e847d11910fbe08380ad01523d9209fc2cd08aa0fbc09f84fd110a23c43ab874f14d226cc39188ed12a612ec2558aa70b86276a476c0ad015602a40e688ed0bf216cc51281eb154e04444fc898291e313f44db8aff0eba29b44888aab11e204440878a2911da255a478c0ad015602a447881cd0bf207ac4fc898491e312ec25585c315d6255a476c0ad01520f1c0e54885859a0fbc09f84550046004c44289b715fe1d7453688ed122204d41e38aa3086d23b60118013122204e2442c2cd027e115401180130eae1d3c53489b3110a1c8c09c48858046004c4428135078e3aec21b488593661c8e2ae85518caa2a2227ec9190e9e247209fc455059a008c00984fd14b204fc391855102651c8e3008aaf11ee296447688f115d6044c481855d0caa23fa09fc4550c02115427e8a5913261c8c557813f1212221209fc4fd0e462abc09f845514b2144c2ae891500fe283448489388e47115427e8a590046004c09984fd08aa008c0098a590aa335ac09a413f859a0d5427e84550046004c49e8a59027e041c099813502c60f241ab8549086a0ffc391413f88aa13f41668355127a296405680ab155e258c0b1813f028215440f789208aa302b4055801b00262bac6b385f9014607ac2a8872292c7115427e82cd06aa24f452c80ad0156258c1ff81e9027e05924b1c35512c6264e28088a892c704344b1814102c924f616684fd08aa1eec3c687ef127a1abc28983550046004c52c8135155e144c0118013026a02b40558a350bf207ac55b892d1326258a55bc11106220e0c43984370e023dfc70e4a358a262214484811112460c44189838304023ea421b493d89fa115451a893d14b316dc52c493d8046004c09a893d155e28443008908955f0f247d24a9f8d960c9251ac915059a13f422a85b1146a296605680a91f2528d62ae8a35149b195449c4a358aba16c401180131ad604cc484897d8caa283248ac4fd08aa02b40548023002626742d8897d1ad6074448a49118aba292227ec3ef08aa0b3427e89111486157451a8757136e292632a8a8c946b28d44ca4a43815a02a40118013026a04e41ea81d0946b15744e5c6551499244627e891111f702a405681cd0eae3df44ab44fd815a02ac01180130bf216dc2d881eb026a13f43ab891d12ae2aac4c9898489fb008c0098135015a02ac0f5893514a223ec4c9896687df115416683ef09f9264e08789f892fb23c40118013079e0f2448a4911815a02a40e68f7d1269221650889db12590fbe1f789710dd6008c00988850bf216dc2d887470e8604d4203840b0cf2264c488897d13f228d44e5894b021e294251ac931021e28d24e5c0ad12960e240bd810f021a38f44f58a1107a609f44e5494b8c96252a4fcc0ad015637a470a81d71bfd264e0118013026a02b4478899312b6248c4ce817b021e37fa442c6eb0daa22144c485fd0e85262619d86eb0966006c3a0867909f611d438e869f0d92151c2bb48858dd617f43a343ef92e21bac37f84010ee238fc4b685f907de2624442899287df1dc42ea8e3f080225b42e387450cf2292439183550c9627e45218ab7047a0fbc19887fd0f22211c0928655153e15747a348f5913621f227ec45511ea180427e4a4991e22446325891092fb192c4be48f5859a23d4472875d1189285605582e71ef123d6280845489fb115447a84fd0a0222d227ec45509fa140471f88b893a710e419a82c689fb11544e980ab0152006c00984fd0146284e18280f493b7043c57549d3880225b413e88c092e302b405585d903d525b605686f7070125761008e6891eb115405580a90046006c009828b0e020f141e5813312ba23dc47688f515d6044c481855d014603d4452495d8e021154166801300460f141e5813307660e0c20080ad015238fc17d895d08722a4c4b68a0512c624b40bd8aeb1f4206b46da496d86aa1ac448489291262248411e83ef02820cc43fb87950fda0c440888655127a157449c495d8026008c48ac133131e248c484c10d15d51c8e0a1814112e11c0605482fb0559115616680a90e0211544ae89a3121227341a9896d155e1c8c3c78e3f05f627c411e82ad15a61aac3c78383078a0f2c1d98915128628ec08683ef1e4a0c42391c9cd12da24244d180250046004c37587230e3a370c50986c7142a250c0998235158e04341028dac92db3e0c56b89bb1f15257622a8701059a1d6c3aa896d1312257452c8e4b13b60f347044989936626244ddc3cd0e4d25764b68401059a1d6c22a80ad06a625744ec89191c7e27fc11e89bb13a605943dc87950fee0cc41f78a4907660de24e9c07f151213fc47249bb8286050455f8e03130525764b684010dd61d1422a8701059a1b5433c895d0aea1b2439083cd13a525764b686eb08aa)) (q (ReplayFast.packedGroup 6 0x115423c85770a0212cc00d802708e602b405580a914b207440e683d7078605a43c6896703d210244c9875712c62aec516478d88f212cc00d802708e623444ce8145015202b40e6810703a20f545288a090d5e14143ca878d108604942e8899292cf11e4259801b004e11cc4ce8966926324a4498827d124d26763ab8992932b069c6ba498f88f212cc00d802708e6004c2558459131d264e00984ab004e11e422c8993131f263c7bd897e9327004c255802708f211647bd864f15cd263e33c827892ff19243278ada92430b342d885610d9204fc22a850111ee2484180897c9243140447b84550046004c47088e90eae231452c843707922484454497d918a23843ab88e892c7270c3ab89d492af092431e493d87fa0f62490c13307dd247609d890987de22a247fc33b02e90f6612282e9058d0b3609f83d906020b34348470184e20ce421c42cd827e0f6418082cd07920f3c1e6835f08aa12f425984ab004e00940098439067210041fe827104ee255c3438237092a1b1c306862708b214bc29383ee87b3258c09f8455059a12f425984ab015602a401380250036004c38086eb10761e4448e897f06660ce419d840d132626844d1874112120f6447f82f70556263c364871d04ee088c23a845b1242186449e4909934604fc166896301561154380883b0f2224744bf8339081a264c4d0833b06661bac1eb89950d8e1c742dc899d121225f42b849a3827e258c4ce8690934312ec25986791502240c4ccc5410bc9264e6e18abb0ec22bba4bfc9a1004a009c25584bb097a04fc16684550e021bac3a286790e8e12cc4bf85e50a7a26642a189631f1602a4484828b07ae0aac47f82230a9e268c3b089929347004c011813314120d246e24909827e115438086790f221bac4b182cd096612ac1ec89950d8e1c742dc81c7134615ec27f890893470d942ac8175012e140a4d0c13f12c62676181890893331bac36583d50d4e1c7430c85bd0a4e089421d499593261d8452e864314c1264e5638643159525fe09f84550e021bac3a280ad0156380c0f48337067a05242bc868d12fb25fc09f4963827e11544b187010f2225f448e498f85ee25fe24a827692fb04fc22a896301561c0441d89fb0dd60b3425e80a9004e009413e89d507a60f5c17b82ab0d2223fc11186790d92186438e896d8a3e1a9a4b4c6c70e39258e09f8455059a0d7c18083b7079a29144ea843907fa3e9a4adc3ff0871248625d84ab1241255e700894e927b1a9c2a387130af215c40b785329243147c2de483b88161a0412282d0859b0b3431782cd0d963ebc41d491d948a28b43b08a3a859b04fc166845586ce3e62166c0ad1eda04fc41d88ed08aa0bb417b891d12421d841668a3a924328b44f2827d1385247652289ef13f52466363871e922b0ce41998276922302a415648ff897612ac01180131221115609f883b11da115425d84ab0046004c47f89118b7a04ec1f78943126a1d844a748ff907604fc476845511fe02ac05480f511c2242646a8761118923fe05680a90046004c0e588f182de04e2476c35f08020c04219483b827e0dc4380c83b1ea9115605680a908aa16e40e844558d9202b47b684551f5e04fc3808f550fdf0d9c36f4701827e0d7c36f835f097612cc0568acf148a28844a78afb071e0c0421983ff12fe17a42e6817b1ca91156364813f152e0dc61808436859b2bbc4e6413f859a1c043b0875506e2115409f88ed0fde26dc32a864b0ca22a345798ae70c1a1b1c24786268fdf0d8420087ef079e10d23f7c361097612ac7cb84010dd6153c70187ef0b7a1c72476c8ed10751c061b88455059a009400989a311e223fc325865115962b1c30686c70c5208bc1e6870091ff115409f837111e212ec2558aaf1ad60f2409385bd0e4d23c6166845513460dc441d86eb0c96194456589dd158d23b63758a1c90773e2c53c47f5835e36e227ec02500262a1419383c504650dc609f84fd059a11541b887f510761e3c7c184011c7e0d8425d84b3015a02ac012801b03d20cfc12a8e210e921d142f286a10a8218e241dc16907dd1fde25580270026153c2ac84588feb250c3ad895287df0fbc575437189fa0b3422a878f1f06100409f8361135612ac05680ab0152009c012801303a207341e383cb025205a411781e90fde0dc422f84590ab23d447b587468fdf12ec259869b0e8e3e342f244fd859a115425d84ab0b76149c29489ae88ab04fc16680ad0152115427e8d5e8f23101c4b644fd815a02ac2fe81eb0aaa15ac2b08107024e05bc27e86af0d62284227ec4fd002612ac01384590f2226744cc89a1131e256c28281450f2a1e34421853908fe11ec6be4795815a02a43f7883b0622146c1c1859903a11e4627e897d0966006c01384730fea1e441c183110fda1e543fb86550ca23d1c53a896914fa35b40a28f9d04760cc41fa89e68f2302b405481d10b3223b418987f30f2220fc28d86550a0a29d2476c0a903fe080432a82af138d1fd632a8a708f271e4c3fa44fd86a60d244c74455827e15ac1668455149a248a22ac4fd027e15ac2b082cd0046004c22a88ed11e204ec300850111fd240e375874291ff1b2c47b88e90eae272c4ca48f78dd61c72478c0ad01562bac2fc81eb13f223dc4ad48ed89fa23b447848f78caa25a2478c60115d523b622a80230026) (ReplayFast.packedGroup 6 0x3bfa435c5130b79214633785d310d621b442848a5833e03e445280b69557207c3cc4aa789ca12fa538c58914e126ae26389aa9333138c4cc4aa3857a0cfa437c85310dd2a5e395866e8927012c26384410a4e124c22c4a8980a608ca034c06900d60cfa3cec8110f39029e3d080b0814b029400880a695031104263852700ae116243bc06312f908e6198869910ee1fe2118c239002e08c206ec0ab00e20b0c06e4a798d8e1c9253ac1dd067d29c62c386a694db0a1c3f087ca8fff0cc440d87fe8f8b22343e24a69805204e2530c44109821162522c0ab0b2207845224a599b823a240d38e3c94ab09840434a518f321e8644687a0949b088c1394a4b8882015c22d4a49806228424c6c0ad1319212e52d8a6f0eaa299a411c84b10da208a522c195003a036a521ca431bbe06a46dd4a43834a06c47304a3b8dea1d1a51ac03104c202cc7a082e293e3327c646875519451f6e4f887da939b02ac4e649fb86c227ec0ba4a2d880a0df2514ca29036206a46da4a299b8e069472149b78152131407281e1136d289635086630c7a1a1a510cb7f16f21d545bd4a1d81be1a042f449cd81b6037c01089cc942b14ac2dd4a13866a0b22502c011140922062fc8880942309847964a0d809a06dc07f813a9413007c1194a05803e08ba3e8c85d0fa127fe39f86a68113008425f40878112000404349fb867610c24cec05d13391ed643d87b493f303e40c247c38f8627c6445881c908b220c42249ef848a0b224f5c54b0bc9279e055806701d2036a4f2c6630cc21a9a4f0c011003e0ab411949dd846a0c6419f49db805612fa4ecc159026927563a085e893a71a743508724939b19dc25f49cb8de20dea4e3c4470d4d270e1b084308b4b17c42d249bf863204e24dbc0db002202fa4d9c779086d26be0728f5c901b21b440647a990221ea24d5c5270b79268e3ed888b0fc926862958138933b098404249938b0a17a24c7c6c90e3d263607f85910329262665d80b916f9261601880b2930714a436d857492fb00c404247c990da1f22388c7110e2e1a9a4bac25d1e8925c601882611e85259e34087828fd7214c3f5485f807a217a2f5c4c90189179e2f584af0bcd258e25884b90bc9257e33f8675097d24b62038a5491eb0f04378871e91cb0d9c13b48e1824e23061ad8324917b02b445a48b983ee3c323d5c7ab11161e5a41cc839094122d62028378915b02ac49e479b8f461cee04283d990f61e6a0f7c1ef0f021cec0568e3b1d0e22f421b892d07b210e41fd88ad117223040bd827d11520f2c45a43d983de1cec1ec836311c223921ecc791080225c41ec88ac8e7714040f7c0ab1bde02b471d873b03de07ac74081d7130625d44c287511d0e1a241658e850576257a39dc73b015202ac07a8013003613fc47a473b815637bc0568e3b0e76075c74081ef0f2210041ecc0ad1c7602a46df8025002602ac460836f02f639e445483cb078e22d413e8295117239a41ec822e8e7702ac6f780ad115a07ac45e878d03de1cec45c82bb1d0923d6474836106be028a44cc8f511310b363a682cc92a702b405583ff02aa07a249ac6c30fdd07be25d80ad096602ac2f485e30a8607ba474c4010ede10e2470c8e10e9e23a2496c0ab07fa274a490c335087124760bd837292070cdc19981e8917b02b405588bc9137226c44c48d18b06075c0c048cd867610e2462c8190165207e446881e8f1b02b4055878c917b0ffc21c833703d122960c08f170f3d217e42f80b0910314ac2de485f889a20663d48811104d20060a18f668f1b1024163833d03d11756416887b0f5d009e4528027027e220445e87910baa23144f0898d07161b9c1a5878d083a204c40c889b1036200442f8373110202b405588cd1206257c0f589710b8e2342481c1d70a0223462fa89f0919b02ac6fa48bd93660b644ff48a5804e04fc743488181563de23c6c2db05b222d450a88b8804f009c4528791015620ec2ea88d511ca23043af88810f1a1b9c47083670c5e1b7c45e86c30686233420e8f051032206c44b48a5804e1e44055883b0baa239446088810f1a23841b3855f0ada154c31786df119a229446888bd0d520d340a18111149522063ae88808f1f05bc04f4027815620ec3c783670dbe1b0c3608903004d1fc644187f0804f009c255801308be231474e84ff13d6279c22589f492071e3c1b386df0d8618bc25d84ab015a02a40098023015614042dd80f5012e04e41f781cd12a61d7c4a1478d87161e32464c11106211e3e3c78af711921d7c2808ace91f7226c40048c9815620ec4fd88c5815637d415a8e868f1f02ac41d84110f2214043c785d5015637d47438881056a27fa3c6c0a907060e141c38a250f1a2762440c34f01521aac36b88811106205c20e838307160e741d08a05137e1e3610f82a68bab0f9c1f489e0859b175416684fb0a0223222eac2cd0c0204fc22a82cd0baa140447045d5827e248400982cd004617541a783490f1a29641808437079204ec1f7892c8f1b140446245d592420b3409f802300261e342aa85d514b20d7c1808135087210dc1f783fd07f60f3449845d5859a1e342aa8921027e115405680a914860fbc0e6893511f61bac2ea87471312240a3c6c921027e11541668023002614043c6898f12fa0c0421b83c912391e5605683bd1ed91e3609f82cd1242)))) (q (q (q (ReplayFast.packedGroup 6 0xc42815c591032d40a6017824b067d409e37686ef097d409606a81f088a7114c313502387ee1cba810c011003e08da80fc2b7050d407622084c7097d406e3748372a0331ad42d08706a02f0f1c21a501580e6139c7a750138dc61cba808c6b5069a0e74464500f80da11cc2aa809ea01b1d4c805c3ed083940261f5841ca00f257c3a24d3b89822b5a69bc3d511c134d636588e098f705044774a2d831628b263ccd3518fa31ec3218c789a6b34dc328864b1a6934de69d86471a6d40161f58fb18eba0d3c36b8fb10839400e3758746a00303c406145a58afe16927ffc58509d212fa7eec40d0e95211e027884692c712c44b185e3081a1d126bacfdd1ae93ff62c585bc9ff7162c0cc4e3d9c7a1e5a7fcc6a50cc922e614a88b89fef13ac2f247e59e321f927f8c59103e103b607682a0931b07844c64dbf8d9e3fc2106c1f704191ff66df87fc9f830acc7e0437d8de20df2799cf3304193fd6017811f046d3fce0f280da93b3183435347ff8ffe2222250c82d0941220601b844d0106144c4ec41c58b0a07144404ff184520c8a7cbc1991f2e06527f7c06d088612344294f3189b23cc27f6c4cb037e02fa575c2b915d61ebc4168db49fd73c7440e8fe99e323f9e15d8aea9fcb0cf41644fe38c2611da7e2cfc515a53f862e085bd0d921bb43534fdf8dee101c3a24fdd880a066278ec0411e393f6e29089e49c770aec71d4fd98f2e20a46da4fd7849a18540fe4fd58bf216ea0b5c17302d60cfa7e9c6c70c513f4626a87fa9547036c5518f4e9f9f3df405b4fcd8896297a7e5c2c3058a0cfa7e4c5850bf216f27e3c1e503ce0cfa551c40915453f160ef8fc3897e066437c837a9ad71e643d08d6a9f8307540704fbf843a00ba7dec33303d93eee2c181809f73180c2dd49bf82e226fa7dbc65f05093ed60378071067d29d60ef8a749f67141429b851b110a210a7d7c01f04693ea64f28e1e82d305c40b4833e9eef011c7bb4fa780ee0cfa7d2c0ff008e14ac0b781349f4314f42884e1f815a387a7cbc40513953e5602e80829f273df40584f8d8f86113278dc2b503ee3c6a085c1f7051a082408587889f1720646e147b78f6e1e927c4c2990165220e0eb88829ef73dec5754f8389ae075c0684f7f842e00ba7bec819089d3dee3d687a101653d6601e82b51eb22baa7b7c0f9033e23426ecc2951073197c0fb8dd88f530a4432f89850f5220e2427c64f17ad20c6418884e9e9b3d345244e5989a239627b2c25701093d762408aaa9e87135c7a14a89805208ca09eca89064904de09e8015026d25f6528897c9eb31eb43d08f55852202ca555c03104be3974555897c9ea7164c3534f4d8f321e847a64f518806272a7a6c29113093d1e0d6851510bd3d0e0eb80cc9e8320ac3d080b690d319b443388690fba20b4795800708cd26de3d3879f0fc23c644db4f3b9e3e3caa797c621089d3c7628a844c914b22943d687a101693c263cf80b69e03101c37b874a95f7136457d4db589a236d277fc2b305bd377e26c8dde9de7098424080851556113275dc5210a5a1a9a72cc62108f6396272ec6210902113a72cc44f0c66207441484669cab1b2439042a1809e0a8405e4e4b81f2068c0c04e3f867e054e0a78153005d38f678c80cc9c77034c78982849c43007404f4e1f89d23cba70ec4590d9a18a2704c54108e1380e23e844c9bdf37bc1424e018fd63cea6f7c7e3107137a62648051017d377e02e8f309bb30aec1424dd183f200ba6e2c1ad007202da312c6230c4a1a9a6e1c51508a136fe437866c9b7716044fc4db58c66119a6d6c4671aef19b4437882e9aeb03fc0ca4d6b806202c26b3c5831105357e02e80cc98c313942394aff89da037a57dc05d0576033a57bc05d019d2bce273807301c1291637b840706f5287615c8aea93d7075c468800501992756273807301b5273602e879f1e32033a4dbc0cf000e0a12452c2b515d5224e02e8891856a033a446c4ed1439222e27589ea910700e4452487b89da273227ec35709f921e627589b690cb13a44ea4863851a376242ec19f1f11214e2718864908f02a47a9483d9e9a3d1a226c43d0899114621e8450889f10f42274467887e119a232c43f08c9206e2758a449013206c40447c190361f023fcc8830ff12046441883c8fc720443f147cd90221f323d9c8110f6520c64468830801f2234007483f90ba211a41bc85d107d1f3e42e87ce906b224c44848039126200a407c853101d1e2643d8788906721ec431482d90f620b23fdc88b0ff51e1644587848d3321e434c44a1906a1282418c83309411ff641b84a08ff720c425043318ffa0cc23fcc7fb06611e1e3fc8330801f1e1c00747898f12003a3c2c785001d2bbe05680ab03d52bae2698f1c95af012c22d45eb815217aa476c76f11d92b4e0568f6e959f0d4c6304197815a065a0c9c0ad032506660568198833702b40cd4477888611da238c44308e1036605580d8959702ac78040e1815603820cac0ad032914462228510818702a406140c58152031205ec0a9017911662208458957f1aec7794473888611ca30cc4470c31115e220845688bf110422f445d8882117222dc44108b5037e05580de81b702ac06d4abb81563c22060c0a9018102fe05480be81bb13b406e49e789c2279a22ac77308a904fe3a6813e956f02a47ac486d8882) (ReplayFast.packedGroup 6 0x37d472482b506de27d4228d0c7147d03260558df508a206747338e871bce12ec05680a9056a27d43c689791b9e39240eb81a701923ac47558e9d0bfa26aa228ce911cce3a1c6f389cf0152251c1e883d721ea28645718a5d06861adc22882b513ea1e344bc88f1061e07fc15548f187a228641a18d65102a4022228c9471cce12ac05680a90026008c0558da711b203d424a845b1bfa00f481a87a3104211442898ec911e20732764c4bb09563e1251cc141069a28e48044e679bce273c71bc2fd11b1379e14580ad0152009400991111d9208dc1198de71cce0a4414b8e871db20c6c71b819f11b2251c17583bb13ea09f451f5111852a379a885c9cf2216444288cc6b70621445e05680a903a2251c1c48a58a22b0d5c889c6cb064544460128013046e39ca887c27d139d443609381caa2170a540548dcaa1531ac4854510984d608ca157c26b055d431e05690c6a1a3102c3a4505d8ea63ec637187309e7b100c1c047fb87a61c9a24dc0ad07823db2143c1f312f1061679e8f17050e0a0c24f800b03090a0636b870702fb20d443f417989b24342065c6ab1f6103260be817902f610f401e80b30f4e1e7c3f08f190192417424d828681930324065878505021fea883c40b2005254e05680ab03d612ec25989530ef61d9c2f151058e321702168c33d05a11a5637487308a6f1a5429b5103815a02a41ea85b703a135ae018805d1ad60212880c3590d9e089419350ff8dd2173439850fd87fe10d287dc35d064943e61ae86c5064520360d2836f016e0ebc40687a4854f02a410f82f7054d2a16368812f150943de1ec8080a18f100c1bc505d81a2033c003817b0505002600480ce914b0a4445248d591ae235401750418812410278ac0ef218d1e3e023878e90ab1b043f747b38f662152468c1d711a23c5482e50f5879610da879c1c921c543c60fb8f2a9f1300ec7c450ef8e361a9a874c58509ba43a2876c25b05320b8a875c375059103ee07d81410301018602f8060a1d317ec2f450e7836e3d6a3f2cddf05721f926afc4d71abd1f963f282dea1c7013c87150e5809e0a9406050e3854a03121d6c4170759407e32f901ea1c30cf413750df856a0b7a86ec643168d436e1ad8320a1b3197c0fb82950cda1f8c1424e0989c63822868d0d1019d435e2a0909aa18b160486250d5896e00ba869c16f014928260088a08a1a31ec4437866e9aef007c315847488cf13446bb846690e319b43f1c7e310e1433e26d848b219b01b423a50cb8c1a18e278fc2951bb23c7c6e250bb89b642ea864c0671575431e0228f0e9fb3018c23f8fd91e590eb638183aca18b0dbc0d48184a10b132c0df9084a1870c6c117498d8372263284fc65f213d195e36a862f0cb2195c12b861b0461214606d8f4f03aa0acc42850c189d6036a85fc349062542c627680730c6a11d24edc0ad0b2a0ddc4ed446589a61192525c4c11495211e26280f1108d420e2fe9082a01f125402280ef09b6403c858504d807a1132232c8291e32019423280cd0a6a4132555c48100ba2aaa85ec4db0c0242ee244850288cf018c23350b98bf6140a435c19d10d542de3799006a16b1a7429950b39e4a4042858c4c5091642be0778502a15b1a9434e90ad098214ca856c6a50d3a183422d853290a7110c24288529e7301cc28ec44310a502d679c80b48a33147434a851891df0d1c4774167828a04920afc167065a057a855c6e30e5942a61a486d6a14f13148424fa780ea3e9a852c4c908b13ff60df8ffca147025c1b28174a143136c26e8546a13f1cac335509d83563a3284dc58509c6178a84cc1a513d5117e028845ea12f3bdc2b8406180c2241a534c05314d208da84ac305086d424e282851aa1230ffc8464aa79d1a105c741460988862a9a11cc6090471423e03984e708e53ece0a28fb2a11b0d8421a508b8aaa11ca844cb23210f2c7c3288b1093b7276c0cc5085808a02fa7d7c0111f5d420e26e850291ff0d8447f8434a103210418944c7898e117a83fc2f9086d39760218e5ca0fb014c09c80290469357e0eb8d5ea0f70a7405b507989c2036a83bc1c7026d41d635786d6a0e71764838c40d0e9137ee6fb86211bf538f602b845e9957017471e80848f9303e401c87c9030932966528cbb19520e146594ca5994a32ac1c88ca6994b0e2c1ce8ca4a0df172c7d95065825a41920a3c14b028e00ba836c03d016541ae33e8474a0d31c642df49eb9e2e3c6426b89ea9f2700f47c9506782a200ba3e4c7c90f4a02da832c6d1064d404e37190130e0e20d444e50638f261a62830c5c90249417e44d88569ecf0b6411e8f66a0bb019426980d2a0b71e4c44b505991f6223a462c03d118a113282bc05d0109415602981329de700dc779505381f241467c18f1511a1413e2218fef10a601cc07a504d83aa1792825c1ad20723ce679c85a2a093207c78e45c580ca119a2dfc5bf094e1712823c4090591411626280e5017d410e3788a2ca083027c050824502d540fe2708502a07b1cac2e94e4b83920a8c061446580ca1192426c5811c951f363e6884ca077208c2d1431782da0c5c0995039807206b4058503780c6119281ac03d01612b4e008801d0b1606fc0cc8ad3018a170420283c1139540ce317822ea06319f4128863aa05f0914138502d82860d1c0b087b90f763dc46b285370d2a)) (q (ReplayFast.packedGroup 6 0x37e635890be9beb132c7254def898a40026f3c3f3203537462c68fa0838b132c0e24dbb834636ea6d3c4eb03ce102c0704da5899643ca69dc0e921912a161e38a849a6f0f2488a44c980a2429222fc4c908bd34d61ad906495df1b2c69b4aeb97562dfc3ae8bac827b04f41184ae788f636d2571c06d0916285256fc1bb1f492b6e1ab8438959f0a546f74a1580922852563c6cf0c4d2ace02491089537183477c4a7d891a3dda52ec0532185296601e8f8b207121ae826886b206917ae02885ea947f124469d4a298986180481f4a198b0a3f523c8c0e90f2128560798f2093eb130c85e49e78bde40fa4e7c06515d5271e0248f209357074c58949a7903237124cec16b014525fe01e8f5492f3136c239495389c612fa4a3c0ef214d1f7e3e987de927b047401749118376220243ac875111e1c1a486c445138d23c6240899c91db131407280c109c2122403990151e7e275423a824b08120b9c33e82c891b306fc2c584c50152138482288d1802a00647e248c1891e21b245ec5d90e8d22b62658ffc90e70434043483b9e66113a400c0510a4e42923ffc7971e321e643ee8f1a8f2b11fc6da479180ce279c82090c88f1b03e4468472f87823d42396c0ff03251a1622180771ba1150e2a185e48d071a0c34284be8d771b9c38344fd8d760c42064c6b30191126e05680a908a328a452c43718b96059a168c1130b3a424a153c6d1025a23020f9c6d1025a13f209fc3a7040e0c3a064c6e7072a1c12013c0ad004e1d340648ae303e60e0c7b68a3f054e273c1c3838d0726297450c89470eea04fc5428d3515be227c54d890d1f5a0b1e1aa9074827f02b40648ae303e60e0c7b6813f147d0a9e0f983831c6e24420f9c0c915c6009c3c880c915c607cc51f849b0f2a442a0f9c72d14ba0fb4013874d015a02ac22886e9102623ec44d901b0d2a1cbc2e38667054e27d4163837112f2102416881f286e3032457185cd02f62b1c4a3910322150b1e15389f505ce0b1a153c0270e9a1cb452e82a708a2205c7d682c701922b8c13e89cf0ee60bdc1e98adf14322b3c35886d6858f03245718027054e1c643968a5d0e9a02a405582c7147e0f9c228881311f6226c1b88ae70dd2406c3978667059627d413e82bb056e273c6d28df907ae069c4a34371804e03243b28ae2854f032457180270f2202b40648ae31eda28fc37482a70e5a29741f380270e9a02ac48889cf0f1a0dc416b881313ea226c16586670e5d1e3676582a78e5a297416982a71026226c05680c915c63db451f83e7004e445c3018ac70f1a1e463b28ae68f1b009c3a686950b8e173457789788e5b009c064877915c511461f3837181922b8c013874d083a0d3c3b98ade858f032457180ad004a004c24d87950de20e044e7823708063dd416b89f4854f02b40648ae31eda28fc013874d07ce106c1a5834f134e115456f413f81922b8c013874d0ef61d9c4a98ac715ce25e41f990fe8193009c064813f0ede2972143c07b04e904fe0648791147e0f9c1c5813f01962b7a09fc0c90ed2009a064c13f14ba0a1c4fa80c907060e2c22840c9850e27d409f8a5d0dfe009c15387830dba0b1c1a5834d134e243412282ed01910b1e16382a78c0e009a143c13f14ba009c14382a70c0e0dc2153c3a1054e273a1b8c027027e1bfc3c18ac714ba2b9c371874d058e0cb41a6890d0ace156c54d8ab31e0a4184166cf71111d0b1e163813f14ba403457342c7804e04fc37f8783158e2b9c52e83ed10260b1c44d8a9b20ba15342e48ab2854f0e0c1ce82a714310b1e573813f14ba0fb437180270e9a204c40a889b106a417478285cd07060e2c4bc88bd147d0a1e09f8a5d004e1d344d382d9047a0d2c14386ab0d6a2b7c54d854d0ace2acc400890c850f269c1668947027e297416c834b050e2b7c57383ed0dfe009c3a680ad01560b1c1c1841b1026226c82e85c70efa07ac56385cd12f10b3609f8a5d05b20d2c1438adf15ce0fb437180270e9a0e8c20d8815106a1c1c2cf877d158d0b1e25d84ab015a02a40e881cb0c062852143cae7027e29741f686ff004e1d3405680a90daa1b5c3c188890c063eac20d8383074607444a3413f95ce009c3a6828713ea0fdc09f834106c60d841af8a9315be24344d389790d561b5c11e81410ffd0a1e57386e3004e1d3405680ab115a0ff44d3877f05e22b7c16582c70d560d4c333833d0dae21f444d872f0e5a0fe42e38286827f2b9c1fb86e30dfe009c3a680ad01561e043bf8ac715be1aac09f89a706a61b5c43e889b0e62171c2e685c912f22acc1ff815503e504fe013877f15be1e04563874d060207bc15b9023113e3eb442286d7065a0d5448680c9049225fc53e85650ab22a6c8308ab2819309dc04b88d8804f12f4009801b0966008c05580c9027e0b34571802715ce1d4c3a7875114ba2b7c563893d06be18bc2b685690abe154c4fa8a190dbe243453e8a9b02722acc239869d0222255c56d86870cd238ba013c0c9027e009c1af84010872032409f802705fe2362013c79106e203241668ae3027e29743ae8adf004e18bc17b83da86e30324166813f01561e3451f837115ce21cc52e883b004e27d417b910e90e70dc457380c911da04fa1b8c0c9059a2b8c09f875306e229723c6c2cd15c61e444398ae70ea62972064c0c90706399c74380ad0156) (ReplayFast.packedGroup 6 0x24460e88e5f0912133207bc0f71d4d203640e8d8300a600f405987a31042113c30d83d90f3e2314289805d20fa244418488811d1a391c28989eb1d5a203437f912e910344a472344cd96320bf45f241e3891216448aa851d03c63e9a07bc177218a074407b800511010a7e17e89f4810f04244bc829f010e03cc24a8b50810f37cc4bc829f021200f404388c51c2e13346c1810f226d29767f8819892f3042440ec03d01661e8c4108f2f1ce509ae14b8ebc821325e41458109103a3e4c30d886b04d6282450a486b8c4239ca40ec81d10bf427470b481d9fa2067470b8dc31d4e391c2c5914f04d603cc24a89c7014a0074035914702d51e1626184650bf61e7c40e886a841f147c288410992f20a2c1078df3021213366c1827b807a02c43d183d90f3e20a43d3878b087a217c2898f931ad63e5432381590b8a385c6e18ea71d461804244868f0cae15ea084c979041e37cc145803d087a06747e88d8300ba385c6e181ab1d4e3a34723858b0986180405685bd2262144c294851f0e261134353890d103a209c78c879d20ae3e5412b81090f0a297430784bf099a09ea52ec231151244ea439c585133109961348265067d083e4bc820f1b0620965558e72841f00f42248deb1ac637dc6fd825f1e5e3d747c98825104e001c3ea879d10e6083a4bcd14f20d209ac4bc8f930c363b2c52e4e579622191c5904979852e1124145819d12f23e3c8948fa51cad41a61458df3229e021c52e4f8f9d1a06c47534a5d852e3a32043c03d087a29747c980b110be186c3d1851307b2021c6c14a5d8636014c01e819d1b0629743cc881f089e113430d8513218d38c6295906895ef14ac7c7497984d64512127c06d091625e2104c16b01490456814824f067d01f6104800500fa045213dc27b15ed38ae71581b11c613e8e6b98dc31b3d119626e85fb08c90d4601e905709a603361a8805d15ee033411e8fa28f831f040b051578e06169289ac65f226945562fe89989f4705041fa8fa29d7b0a5475e4e39852a38e28a9cea722a3069c7234e6f852a39ba8a7c2951ce5297601e8a5d04ae415a4cac9951afd40f626c858303ae40f2888c1732221453613580f321a529f60368a7ca2971b0411a5135807a44d250ac4951429434e24a90d2a2931254841514786ea066282ac4470c2612fa4eec053003e01bc4ee491181fe244252ec03d1d960c6c52e861b0052113c82a882702b21e747ca4087853e021a8a2c05306363b2c52e802903f63d8c09d514391361cc28a0c14902e944fe3948a210eae1d645cb4dc58b2e12fa3edc7db14d120666e288190081444600f823514120a7c888910ea27b1a8c38e41798e5605e289dc3bd033111962c28464a2731f741424d138ea61d3c6895137930a29447ca4ecb853e3b2a89ac4d9057626de4db80b2830b0dbc0d281851e1125b6294896ca26700f42dd85c10a2606747c251318b1607042e04ff386363fca897c4c3143144b61b781849f4316447d0512b838e16fa894c1a51d1941a60e3906893970fec1db89caa24f11f443b49bf80a626fa7ecc2611fb1449622381fb005d448e128863ea243151c2b8511f8a0e151a88ec73120be17ca88dc16f0a5615ea88bc357067d3f460cf8e16909b01cc2738475202a09447e847cd8a620c7c09c45818b021f3442645818b0214540d185a28ffb197c3fe51158ece362a1f1c2ab07c5444625784a3054e2bbc2dd510f854e0c9436585bea2171e0421b50ff88021d2283ec083010a056412b907c8a47148c87f501b8a56406a884c4bf22071be41bf50ff82023742879c2c70cb139763cc881f1cb9432611a80290275431e09d8029046d430e18c907ca17f098459a50bd87a208d27f2c33b1fc9429e1ff83cb08614296352862694db29b40bf509f843e0d641e883209e5f010c7975077838602f27e2c6331f89419619c81eca0bb09b4133833ea09b06e40cc504782920cfa820c1c70b79210642090a89f8b197c7e2503b8bc21e0a812c029045d406e18d9076a02f0b14579500588160ff43c14f6d89d607847b6819a8bdb17b42aa85e8a0030adc3374ffd858a079c5654803837a0aa23c3c8030f0d3fce07f81b920a93f562c581969fa3275482390149f8b0adc3364e439bfe16f438d8a709bff17042df852914e1217642e8dff035a390a6ffc85d1bfd3efe1168fbe951300545444f6580b63d945044f3383a63ccc0e84fb780de3fca7d0c1e1159600740cd4aa380e22a8a744c2bf01bd383674481b1035a3832744ce890356384a7c5c51520763c727c2c0b7103211323e1cf1d0f8621324d3c9a71e393dde2ec85e10ae920ee31081f7107529a60fb8fb6810f0c6c534823102b2095c0434f758afe197c7e84e399cde069c71c4f6d803a036a7b3c5fd0bd13d4e07f81b900a60c6c09d4f518b2a3d4a7a3c63308cd3cfe00c802d045d3cce07f819a9e430fec4e54f1b8d9e0c8a77cc69b0d4218b276cc155067d0f6e1ed818b07c52a5e26a8a969d970c6c118483b808620ea406c29710193b261a58f66911b02ac44647ff851a1ffa168c6bd05a1399e26a909e95a7132c56948838b06220a3e4c19f0f9131ee1a38c7a9cb31aac8024e4b8086396209fc6b3027d0c5e02383169c6f0d5c80b4e2f881240926e1c43d1e8d01060208dc29bfb0fb482e45c589a6171234ac3f30d29))) (q (q (ReplayFast.packedGroup 6 0xa6c7694be797d22fc42cd8be6a2c7156423a854695670d6c19281750d9e2aca8b0cfbf1e3524f6095893c8487091c12142cf848a035416750e186ca428c04b90e0a2bf1ba444d82b72045457634082c8a2b7198c25f506b80e6136c8359014a2b3097c240883a8f0b16143c24cd98b1633627bec0371efa261266ec21f19b9455635686d68487090c01751498de61d0a84dc51520953afe2f8904a933317e42c285410a3a266484d80751d7d084e2db83cf0e4d082e10980030415451e8a38eb704c236328a3c25d04be36423dec60721750bde0788ab705ee451c3de4e3b8cbe38ea8a3cea70e063dae3478eb48f7b03c43de8e8c9a371a6c7b54d019a020e1468d51458d4a1a842cb4dc5805a07f435286a10c2e371266cc44319b13e5673986211d31336626d84be85ef03c455b87bd05ee1a3c39342f7a28a03c417b8ba911ce131487387bd015213bc66c8f9516e9451607882f7228a2ea217bc0f1108e1ef402684c5017e0674787914705ee3e4a8a3d0f916d2451c5d082051ce5451e02a843a99b303c40268f0f05f62df434784c521ce1ef48a284fb17321d8466c8e90a28b03c40268f0f098a02fc0ce82f71f2619545c2507786720ccc1374e5d85523c3a233c65f08cd392626280ef229133f6260848f210532a62a3857882d70294050806b02d5329e1628aca8753397482b43a599520ea41d583a519f50ea66548cbb0752329a654c39f07460e6c6544cf58d9a14cc3528f6299df1b9c382905906e533761ac91128e1b091483b47098e121a4c3864cd986de392266ac359067d108e1ff81f0883f087c87c432b88460cac20f4c438ed242e261eccfd19ea174462143a7874e0e5467744b1895e12c437e4c3b9876335461e85d119b930ee66c8c3b0b92310266cc5cb0b9a3362679c38707420e64679513b8f32021240ec81d105d121e025848700da028a6c4c26104ba3622857c4c1215d41a63ab90689bd70e446f550f1869a40223e6c0530f993e9614690f09b6f0d8c6db4d7581fe35d2189c6bd0625164e2618fa4841f164c1074e2f829238ba428c4d510a13f0e0568fc29feb014c7fa4fe189723f82250c65f09421e52488c7950c66244441751378de612fa540c48f150144d62408086a25319e42f1511188f6021a3c6c2bb0f193bce02e8ef2a1ef03e40d190509f13096c0188f891e1a1e8c00390f6a21f12343c7510981ca2ada882c4891e71119e31982b708cd3fa62a4908e92eb0ae44ba4ebb8c463aea297cfe90f3d015602a852ea15f12448574801891e200252ac48114a93d2e33e8f4aa1df03ac55d50c781de421280ec4c30c02162c29385bb091e115c3638a81015a18a480e4e21802a3882862c689059542f685e8232a1731a042058744a13b005400e80a0a0fb0a64762507b9d960b22167c409059d41de2048ed8a0d31d3c3aa8d1aa05f3a643108dd485db0bb4817452f891e14ba826c443015206fc2c58601041e12fc5698fe10c2611d2297c52f14c1279e23c89e686a303a41a843778b2a0dda820c04b15ae116436686298c1e18a24a9c591015a110c4a94ff780da11d454d80a09fe317ec8204fed802201dc7a4845a9f6f070c7ad4fa589ba42e27d1c1e10bd13e561bf86fb22113e4e5ec80b916913db601880b69bb706f48714615849a185431e4db78efe1b7a189c34702220c4a0a5c1490296036a6d7cddb1b5e068c6db4f5d8e9e2df2797d13f17353cae23d89ce9d973d3c20480da8163069c05841518a1e05440824ebd8c064412729c07309ce11d20c0c7c50301022605584ed01122b2a715c0031e553816148913480fb001c03e4dfb9e560adc4d1c9a305bd2db643f86d696cf2d9c5b6839116f908460888b68807f07dc01f82109bef0a8c0e74def8b223db26f5c6b70d750dde07f837720993746309863a9b6b1b3c353420f8a7e083a6b5c6f10e410a7e14f882e9ac7038c3dec04d0f79083e081820e959f0d6c8874aab83c20382534c59103c23fda3cac0630f2925e650c8dd103c524464378e6691a316440f0819490e303fc826485f80c6392a414c4cb01563fb42c581bf11a1209615181bd1bdd20763c58658807700ec83d42bf8cbe07dc56742098cbe1e9c3cf87e11052082215ec65f10e229a2142c04b09221e42104c285000e36d2073c0e705da34ea073c0e71a760af415f8495041120364de820513a11f6e351871e84230c3410847bd854641da389c1cf0bf607b2335c4eb1f6d171666f8c510c963382266c19f1ca50d4624a8a28855f1ef40d281b11c090a7e437866a851305240f6427b8fb63cba0f1c71321dd042634e866481ef0e745f840cd8c422062043c109010e03dc066418382fe060c005849f051103de079803d015e02cc3d18821089e12545a880f71f1e13340e982af21a503de24a861b01e6130c300886b0a060bdc0248a1521a6444405240cd9be6021c084803d015e02cc462879f0f4620a41ec8821089e033407b8fa3226e415c32385c503c6074c26684891d45078e0878e2a81ef033401e80b30f462084797885f01ee360c01e80b30f46208422783d90f3e20a482b827b0c8e171414f8ea281ef20946c740cd903a20346c18f8f00a6041c01e80b30f462084227861b07b21e7c78b8f19118a144c057805d226e415c83e835106323a3407b89111d4603340f184d71d59) (ReplayFast.packedGroup 6 0x5d4024819d159e0fbc34e869f054e0e4c04c808b0ae20abc77b86890c76433a157c19d159e436c81587f708ba0abc0628219005e12b425a85e88727436c1ad817500920674567839320561fdc05f82ae8727436c1ad81750092067456783ef064a1b1434f82a7072602fc05e84a5094e08640cb845d0d0a023c036909687270ab41c98e8c923306745c49164907b320c2d08c8c8fef128c25385e88aa315443fb8b330b922caa3fbc5cb0b9a2e423fac35b002e10c2374c01706b60ff4218468586b624f401790db009205d20c2c297030919ee1ff81ec88bb0d6c08e845c84d70d6c135462b8e5a064c54490da899b07e411943ab894a12d42de42af8fea0eac15781ad09990eae3fa8dae85431cb40cc82a104990e4e1d58b7507262d7a1d5c3ab072e2d320b3c5d102cd1716609874f181d15465cd8b8f0ba22cb2229cc071822166c604442f88de12ca00bc01708531dfc31742a1895e2a8a129cc1117f60e545f24017860a005a126c3ff0d15005e15380170d9e238421782530d1e114c2e2842921220934150835b064a307c17d83010aa21f6431544538b7e2464350858908a616f2315c7270e5a18ac396855908a222a43258b208c57156422886158bce2eec745455186724232214c6cf0c1a423419c8a310c79094e217824d002e1b3c470835b064a08b460f82f105f6171418082a70c2a1ca41298429211a1d343bc8b448853144415083ff08521cb453084510b7e154448c45118a22192432a8bd484a710bc1ad80170d9e0c94126822d043a0a9c30682530c560ce431d863d15fe19ec37484728c570934153842f002e0d6c3678325023a08b410e83010d091856217824d002e1b3c1ad8325023a08b410e8c1f05e20bec2e28301054e185430682530c561a1688b860d0ae242345de86850dd31fdc313462b867210045018afe84a7094c31e846f0ae1185630a84010ede4232288cbcb0c963032217c24d002e1b3c1ad8325045a0bc42e28301054e1e048469091067210bc2b585108c2b2e1c3248655193914460b7855514c2189c30684f101be11c403c44b38a221bf4353442f8f02423419c835b0d9e0c9408e824d045a15ac2aa842f224a3efc242c4410c4d10be259883d08e635b200bcc1f049a0bc417d85c50602005c1538a09090a04ac093823303f21f645d1842f0ad6126c30a862b09ca422a217cb9316e21d54374842f17a62fdc60a83530c961abc36b8c2710fa18ac44d8667204510be17d842f1d220e4c5ac47d98802445a242c2fb049a0c04504835b090a271c0ba426386a6098c3ec86d695ff0474892893d088618f247fc08f08da01e457f863e8b8b0bc460f8b7305f617145ae468b94ba07a22e2c27d16c5131e6078bd70c9a30ba242c35b0d1509ae0938174802f0c0430d824d0b8a0c1400b8057090a131c30a826a898f0a9c30d824d060a005c22f8057098e2acc17d88fe9567049c0e948ff854e186c1268305002e117c02b84c7183e38f42538a8903322cf200bc2fb002d1a2e24a8174802f0934345801700a62aca345c5c50ad6093430d823303f228242e28c1f085e4244846840107fa1a2c0938a1511fd1a2e30d8a0901b22a24150819308f2156434588811b951a2e2f38bbb1d1637940438edf0d16396a59ec4511cad1a2e1b78bfc8b8b0c1434585c48feb2cf43fa8da9035236c23fac1a10fe92cf60d582ae94871d3c64748a991522f245ec8395178922a62f38a4318760eac1c98c648d17194c3278b468b8b2e0c3288b3c8b872f2c3288c0e89371a2c63c445d864a1a7c082426b85f608ca126c2a706b6436c78d90f91a6e049c12684ab0976009c2e1826b054e34dc12684ab21b6049c25d85c305fe126c454426b8936253c3288922849b0d6c191869d21b6049c0958d3721f23c6c60f82a7049a445c21784010b8a0a2c1808b810c7a110c7eb893d08da117418280bd1d1a09ac8178bea97030c145c08b9f1a16309c6aa8d571ab20e4c3a78e90973f2ffc5cf4b81984a3a445c0864721b92e065d2865119361d3c64e468b8d161914329864f19311a2e34586490c9a324a345cc910caa35522e2c30121b6049c1ad83230d3a34dc87c8f1b0b8a18f4221830505f63f5c49e846d0d163384628865519851a2e5a886531669171617d8b810b8909361ad83230d3a436c093811d025634dc87c8f1b183e1a2c121824d05f6343467485c49a1b3a346128bea99d30bec5c0ce8d19d2190c3288b8099d3338c5f7839719613016617864717ad2ff65fe8c030eaa3012612cc25072a0eac5e4865118053096612839317b219446194c259a1e191c6324beb97d60eac1c98d0c97ff192c5a14a5d94ba064a5f5cc2b17fe0e545f5424d849a3092345c301005a008434582f104a91a2e22183390c721a2c8464c75872a3a3262dc5a10b3e2a62612c2531279307e1fd835b211a1a3c2184b898b42167c5c44c198b42167c6a34b8197aa314c1d58c9a968b2d145c0864d0c96303c6748d411a4e34bc6628d3f0b3e0fdc33486b518312e065c0865517492d165a38b450c92316c63b8bcb18fe32046248c7507ee19a42ce86ab18330eac8094bc389ba178a5dec2fb0d16432c09e4bbb97762ef460c85d118492ef62e685cb183d2eee5de8bbb0b922f0a83cc07120f1459e8b28b1d0b362c6a8b2cb25171616745cc429b9bca)) (q (ReplayFast.packedGroup 6 0x18bc213905c804f15bc00b83c7079215ac15784b3004e025415785590ad6125400b835b02ea0c6c08e83c5078e10943db83b107920e0c88b80bd0542117c1668e6f1bc1117e12681ed09d62a8a157c305004f13fc00b838307920ec41e2856b0ab20f1c25985170fb2117c01387b706b6025405e82af063605d404d8a89222e0ffc21385e70aa2064c2348e6088bf2d545af8b4d16ae24e448c8b61111e172422f4517802e0f241e3856b0966009c2ac87b7078a0ec41c1835b0672025421c80bd0e9a25241578b5916aa2d7c5a68b531232141435986e7112a21d4408861d0a2d252604a8017078a0d6c18d84cd013605d2166cb5516be2d345ae8b1316a62d5c59486e70eb64064166837092773eb440886b9212609cc6264027802e0f243db83c71276009c75c493b8ad61edc00b83c707920d6c18d8175013212cc76840278ad6009c49d409586b604ac04a81749277123c76640278c423b444e38026923b2f9c49d891d19b524ee2d0859f199920f649d883d0b3e166c5e6493b990a32342ce8bd892731d6c3a88ce4855f41f4157483d907a2f4248ec59d19a124665af8b4d16ba1aac35d44bd897a435247fc4bb096a00ba454c3ff0846039c21c484f85223dca3dbc6010f6d1fd683b84388f6f005c1e383c906b616fc0968175002e0f1c1e485bf1a6a0f1402487b704cf099c26647b7802e0f1c1e485bf1a6a012409683c50a9e147c2b385650fea12bc25d84b50b1604142e187b68feb005c1e383c9098617023dbca09224a1ba6239862a8b8701240468f7e89df0544082850b0ae111760248a09014110be22e842e853701c414d44b39232459a234c42f08ba11a4843446d825a05d2234c469034e068c6d944699bc6067c719445d88ba11a40bd8b1d0eb62c92234cb750eb62dba22ecb2d0eb62cc2217cb2316e605ec59744298eb62c8a1cacdd7055f0a346e9429b867202ac8148f4e84d701c406d4119835a40e43db8118804f30ac60a859b1841005e1ad8017004e0ce421842538dc617341fc911c81270fc448e408f8b9a0fe47d84079872e1aea013c429053609ac886845d055e1f6400b8c1f054e0d6c4d9802700f212ac25284a70952024c047916108d1023e1ad82a7183e1f643fa82af05361174135910d1366005c01380790956129425384a901260ffc3748253011e0e542e1425386b60a9c60f87d9055e0a6c22e826b221a26cc00b802700f212ac25284a70952024c3748dbf09ea2f2c1298bf517ca0b5473c409388f2213c26386cf22c235b4306842e804f0d6c1388f5f0126023404d8225042e11ac013864f12a2253c01740279292009c017446b927224ec0174079853609ac88682af00f2213c234c5c309fe42221cac4ff11fd023e0478c051851023e0478bd30c862f52047c64b0ca2309a03cc29b04d644344d982a7002e442c2df845d055e1fd41ff86e90fb2307c1ad8dbf163611a423684b3011e13bc27f80df00f211ac30a8a311152192c6008c31072a2fb2259c35b0d9e3c6c11682a722c2449425a84b70ab212ca236c94f1296248a234c6cf1ada18347a4844308da11a43399161097612ca58dc35b0d9e3c6c116829b04d6443415782a708b23c9c2634b0f96361abc59140d980ce0362557c2d5162128c66018c33072a2fba342c6af0d6a30ca22fc89b0d2909ae14d845d002e0a9c054845f099628c457788e1024e09ac21b869f0d8a436c3018a191f7212d4557868504323c5257fc65119012abe036808f224128c622f8017054e10dc3bc910b0b7d1ae61a9907488bf117c3bc872688bf005c21b8aff05361fd458782af07fe1f6400b8b211ebe1dfc08382a708be186c42785c30ad615645188bbb155e305c5e08c33183a1ae45954aaf8d5a19445e68bb717b22cac5e7445f8256041c1ad82a708be2abc18f8b33098e3c9c288c84f0b85131e28884c696670d6c153856b0ab22eec5998dbf07252cce6148bbf182a30ac5188c1b0d562cae2cd8fb2955f0a9c1ad8f1b109e30546158bd30b86451c2b58aae964305bc57f484f9642194c4274b21985219545e94aff86b60a6c57f8b0f824e073a14dc7f507fe307c14d84a7032e049c26284c303a52ace5a88b5d0c9e2d6214dc2a705362bbc470812704d61a7436286cf21b60124590846f15662c3c80784950c552c8600b910a961f087c85180c08c5718f424d446f8b1616ea14dc017221611bc1ad8c1f0fea0ffc39683250d9e1b1415787d9053618ac8518b0f146217345dc8bc10c9e2efa587cc351826193c616462b963a2c3c2e68b268537307c3fa83ff03260d6c39683250d9e436c00a902b055e005c745829b0c560ab457fc94702e92b3e44c86948b87170c605429b86b6087c06282770536025c5894aaf8b3628c66118c210ca22f42237cc1f0fea0ffc1ad872d002e05d41ad872d064a1b3c0c980150132026c05f82ad0c550abe00b910b033a1fd41ff8017183e0a9c21b82af0e5a11bc22887790b7d280e7538e8d0352391a4e3c9c70b3a167c6a449c79a8a16846a6445f88be36fc2f5446f833a02a4157812b002e10dc1ad8947098a3d6c0628dbf08de1a2421b877f09fe09dc31f849a88df10dc153835b0886122426d877f0d1215c413b8d77093611bc49e49b3802e26ca1c9c4c501890abe00b84370fea0ffc3ec8c1f155e0d6c19286c521b6) (ReplayFast.packedGroup 6 0xc6c2518177004e0f141e383b1079207cc06c83ff080205ac00e8193012216fc2a785110bce098e2a88de482d708b424a80a081b30d6c06c8017078e0f142b581f3049a0c6c013822d094605dc1d883c9087205ac52e801d142905ae04885bf0aca05aa126c35b002e15ac013822d094605dc1e283c70762098c2a785650b860364050909d049a01ac3ec85e717761a54212816a8d2b10e41fe8e81162a2abc58945c386b6005c2b5831b04c6009c116821d094605dc36783c5078e0f2411d808b0b8623fc3158fbf124624a4493830505aa07ba315c445088212942e085328b8b25144a18fbe8b870ec418d86cf078e142c08284690b3b0ffc7ea81970a661654312426386b6005c2b5831b02ee099c01386cf078a0f1c1d883c904c608ec04c808b0ae211a41ff840112620a840a8850f2056065c2ca90a1097b27648b142a1845a08743678fbf097a23fc150426386b6069c00b856b03fe128c03d817704ce0f141e383c904c5036607380d90871098e58a8b11164a2c3c5918b1d16260b5411e875b04c515ae013835b02de3e422aad11700d20952266c1a711d21a4422ec4df0d0d0a8637e890c82ef0d6c013860702ee0894180870082ef0a843038017078e0ec41ad860102ee05d44a3856b08b905de0958017078a0f1c1ad86070a0202f418d811d0c020a840bb83b1099a38e46e545178e9e2d2a22ec09108ba1644815819907fe11a484e45119fa2391a266c72d05360ffc234c3050871117645481930a024272150c35b0c0e069c00b83c705422f1c22e856b17e9117600b83c704ce19545fc42a182ee181c1338017078e0ec41e4835b05422c4459186550ad62c62150c56b060a10e4200845d05aa0a8222ece8708ba11a45ec874f17b511a623486550b8911a632a8c1088bb09f460142a184fa2f220bbc6070ac2099c00b83c5078e0ec41e4835b02ee2c4c182823b17ba2f145f08bf117de10e42008bf30e9e3a1c8af887d08d108ee1fe82ef0871069e1fe82f1087105de1338017078a0f240bb8c5719c619542b58cc682ef099c00b83c502ee069c11d855519ad08ee1338017078a0d6c30383b119621b9c150838308ba0ffc11d843888bb339461f8093100a21140b342a191d208ee1828b5c834f05dc00b83c507620d6c11d8c47034e32d447483051699069e00b856107920e0c3a786e3034d08ee0bb86b50b42005c1e283b107060d6c373823b099a31643a782a12032223c47d889b08b913364748305166908ee37386b50b42005c1e2838306a613341f88093100a202444b80790e9e195428887d90aaa08ec3fc81450ad632fa288c017078a15ac66444cd8c0e158400b83c507920e0c1ad84cd0a22145a266c607002e0f141ad8401099a10e41828b288a2f31041ff8439060a2d82288c6e70e9e069e28b901882ef181c2b08267002e0f141d883c907060d6c6258ccf195a0d4c37385c319a61d3c2ce85110126379c61c8177034e068c1ff81e91b9e386c6b184388a23144440245c38ac2005c1d883c5195a181c1c1835b0fb21554266823b199630e41f88093028a1e1a2cec561002e0ec41e28cad04ce333c35583c900f2145e44a85119f5a11a2150cc47054230da266c4010bb222a43a3867b06ee05d2251c02702de4402234c3530ad61b5c35786ab0caa34a222ecde70d2a05dc2e3867a872b0e5414882951d6d114e4ca8d5c859b17ac21d426b872603d2133c0270d9e36da10bc4010ed610e2048c85d08d2371a046c4eb04d5009e0138567004e04b469a8017078a0d6c046842502ea099c88b408d804e04b41ad8175059a005c1e383c5004e34d4048812d0da21edc1d883c906b6099c3ec854f0ac2159422e8909011a142c082853315ae128c25385e3032e0ffc53a81f0811b023410b80490b862354455859f11cd099e0248266859b1edc166845305223b42229c091002e0f14013856515650b3600b83c7078a009c69a809103e61edc6f041f3809e02f208cc75b16ad02463db8ea7059a005c1e28027025a428c69a835b02ea02442668a0903e62a2489280990ac2153c28987b7078e0ec40ac8119049a423c31541198fb20f1c1d883090326179c229811910ba2eec70a44538fb2179c1e3846917763722166c017078a009c09690a31a6a0d6c0ba8091099a28240f98a89224a02642a783c7018a128c37442af859a114a013c2af004e372a14dc72d10e2093453a84af096a0a6a157c017055e04ac1e283c7072511a67148daa859b0b342d0859d1a610b36694859f1a490abe1ad8175004e005c1e389471b9505f66a7859d1a9502560be86ba804f1edc00b82cd004e0f141e383c90a0224747534027859a02540138017078e0abc234831b0a2202bc17f884e88d3009c04a82cd055e005c1e38468823300e408c4469a1461442157c2af08d221d400b42cd802e0f141e383c906b60abc166851702ea21d618d914e8a2f005c1e382af012a009c0b7846916322c7c3278b2288d306b470b42cd96be2c4c2d08b5281b30ffc1fe80d8855f1edc75342a18dce024c82c8078812b005c1508017012a0d6c0ba831b0ab615b405787b7078a0f1c1e482af07fe10042f3884f123a30ec75242af86b61dfc21c42a1885a18ba04ac6c5004e005c1e2835b02de0c9c0248095012e133488b84270c5d02561ad86c502de0c9c00b83c508ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e4549835f066e3ca439b83cd07960ecc219867f0e8e177c2ec8fa10e7e13e433c895f0b8200ac00c81330fa2253432589248fa30394048473f88021dbc18284330e6e0f2c7948439066e1e1c33f87470bc2177c2e38a9306c60e0c27c895f1446245c4a88abd021a40b233fc67f0cea1cfc3ec81ec8f0f1004182876f08720d8c7948737079a0f2c21990ff0e8a41cc3e885df0bc21a6c01580190f0d1f6627c89da8fa31bcc37a8401060a1dbc21c8a930a3643fa3dbc241004d1e1e099862b0ae91dae27f849a8e6f1dbc83f443386ae0f14219472d84a20cfa380c48f098240fa374c4c315ed026626180ef01310836021820c8dcb213c4318dd4859b050c16645c5809629822e1c5c50b851ae62a390a10bd11a662b989350af112be25784a70a051a5e79c8998884f09142134695891a18d4866429f8e561354319829f0f291a4e6ff8e430a3e078a342c7190d21067e0cf8e4685330a647c446379aa2354c3ae8d1c8c5b0cdc19981f08c23044c188460b86ca0d9c2bc45c58b8a32ec3a78cb88b8b1d5c3a98ce28b87339c65e875d19c9070e0e190e28b7f136c2458ff68b3b0d5c1af82348b1b1a6c31343f1837a0a8c2f54373a04e263a106c6210419076e1f8837303b61f44403458184b2241c40982610841032e1f480ca8ad7130422b45558d661b9430586988a4b00441738f4e820b2bec3d8886f0cbe0aec26c81050cd909be122826e8a37137427c84be8a1703547bc4497879610d20c0d14f1b95003e007828f1d1901de6af81d70b0603e40c087ac801f0a446e5828b051a39cc027800f1c8e06f41c9400f8522372c145800f0a3637ca007c28b0522372c1468e731b4a3a9c02782b5001e3c546c183930386385c87b8ead00ee09fe2408e9880ef137423c886d08fe3a8c28585fd10a638242a080771e9219e41e1400f856a0a2c1488dcb051a39cc6d28ea7009e3c541c98d830386017470b80f90066098482b87990f2e1f1478c8dbb019e09fc24b800e8a37131427080e50182030c7db8f570022072470b8e9901b63a9c0ea87c313ce1602080c10100a6071c18d85250275146626e858d097d144627d84ff172d142e247886d1d761322279c2610fc913be76581ec88eb01dc31b8474897b18cc15b82bc8977268c7d244b380ba415c3d58f3089633d5c255cdf71bd1128e57d85d50f2912861488e2b1ea911b612f8e7288bf013c05f42538b361d4412942818d560a02229c3630dbd10be2008a3a885b0c6c02990c88813102471f42cd8b9237f4166853a884f102482344258d6e0e74187413d86ba1b1409e90f887df0c4c6b888ee8787163c2f1439587da1d640b0873111361ee21bec6930d2e146a166c83f11410abe36290fa8543062c45a4147a1c2428c10a8221028d0a6e362835d064d055e0ab906684d70bd487a42678286141408885391ad2058a126c3c306f9091e1238ef0845b1ad418887f30f2620dc44b851b0d2e1c1a10ec13502720c6c0e841f3852a20ea082c03709022bec3d687af103e0f64082844e83df038c7ab4197887e1344250417da2223a620bbcdd91e262bea0b5c9cd130904ae16480de823b00c47ec41198912394a076c03101da02ca082c64720ad040e26290e481db294489340d991d603163ab88e2817b130c04cc4950c02140a045c64915c101e65b4838516e901a62f0840d02aa1d1c3518546804f0fd40a08906802f0d6c00b83c9078e0f1401386cf04ce05dc034808b00f205d4096831b017a03143fa82cd00aa18b430684ff01320e548a38c531892192462a40c586b6005c1e383c5004e1b3c03c806902ea0c6c05e812b04d602ac21380d9222e01c449e861100aa18b205ec30500f3022c034817704ce005c1e283c707620f241ad8175025604b408e80bd00f210b421284b30536445c062845f1b7210bc6f140c586b6005c1e483c7078a099c0bb808b00d205d403c842d025a12cc062831b1cdd03160628eaa80f3005c1e283c700d20d6c0ba812b017a0c6c08e812d020e022c0bb826707620f24259829b072a2d4c5898b5f169a2d7406286af08a601e444a8811127614642ac848116a103165af811916b9022e0348177002e0f1c1e4835b08da16fa034c17704ce009c00b83c5078e0ec41e4808b085a03142b5831b044a01a408180ed015612ac25d81ef1d7a0fbc491892705aa43144944103844a0c6c3a686cf070600ac25284b51d7a18ac0cc80910b8a24fc4a889551266249434286b90b360252076c56b004e08741168069005e125400b808b084e0d6c1e483b1078e009c1338177085a15ac18d8069045a087411286cf014213bc08180ed0d4207cc07490c481db13bc08180a1084e1a9c2ca819701d203b40f884b10bc6189c2a78a6081db040c35385950e6e07c40cb406986b6005c045842700d1036622084470c59031600b83c7128d026641e82af098e19543268c1902f9022e0bb8267004e1b3c00b83c5078e0ec41ad856b063608b406c8099011605ac05480c501da129425384391f7e0ffc082819702a215c20b5c0d901e605aa0f9c6cf13b215520b5c0d9011602641ad824d002e15ac18d817704ce009c36783c707620f2421c83ff080205ac08285bf0ae202442878197205613cc2ca84bc820b142c2ce810482d708b410e8193054223fc04884ab0b81036612680170ad6) (ReplayFast.packedGroup 6 0x359441f85cb0bce1b0469c816519d60fd416d813f0662332411e826b19010b6e1a2830b19023a2c13582da85a31b6436d86c11a721b1467f86c31a561afc6a186a905a20b9468b83ff212210e41c182e9068a0bfa174c13f0c22332424b8c1285cb1b0c69582d102921afc6a186c519fe1b0469c8343073a109427e8205020e32048518b8685a305242ad8d2d0d7e350c2b68d330b361b6c3608d390d8a33fc3f98793106e225c1688c1305d20b94675872d084e34f43238c8085cb0b94174c6d90d8a33fc35f8d4307fe101468b8d07028e37aa172c6db0db21b1467f86bf1a860b9468b839d028e1c22172d091092e0b6e1da867f199109be3628cff0d8234e46a186b5176a04441a383110fda1fcc3c98f711f0e20dc44b826f04ea154c699859b06fa1c2a13acbb50d6a144c5478d2d0ae614140a181250a72424c2f78555099e15fc41885d284df1b1463d8cfe84b318bc67f8347028a07541f5826f1a561b0c2af854d0fde34cc69685e71902172c13a8d43073a1d7c8788a39102e09643fc4275868e09d48168e8b021a304c1eb8cc904020b6c20c88170fe2211429b830e84eb0e0c1cd83851826341c2dc8d6a84df18bc67f83470d7a23bc3dd8d65119240441cc83851a86332468386bf11e905160a08145176a156c696416587fa0d8c229869d0d82059464082e90871059669c8647206234f20a3c3690ada3e64699875f1a8504c605d8501170d048e2db87770e4d02ee6a08d17017633fc098835b028e332409183831b7e34e40b28d430746304c093909f15fd05961ad83831b7e34e43e88afe8247051c66480bb19fe04c41ad8d4102461f441e9873f1901048e0a38cc91a8202ec67f812310fe20d468b8d330ec2350c3c186ab1d220ee41e88d071826167c35d41478262350405d8cff024622247d58d171a661d841a7814682bf1b9c3824147828e0d6c804841d065631141f482db19d6109c640414787420e7c6a18aef182504c66a080bb19fe048c4448fab1a2e34cc3b0834f026232040a3815f19920b6c3ec8efd1889057e0a38131190234cc68b8bb51a8202ec67f812311123eac4438f870ec20d3c137827508261dac6758165028231141728d070716057c6a142e58e5e1e1c6a183a3182505961a7858102c909d62108e8707d233ac1728b8684df051c0988c811a66345c6a080bb19fe048c4448fab0ec20d3c3c1815f08420fa41f385da82bf0e0c169876b19d62e1c3978d070712304c05c82b104521cda0a3c131190234cc68b8d41017633fc09188891f561d841a7841d06560fa41f382db19d6341c66483b90e5e1e0c74841319a66345c5da8d41017633fc09188891f56221c7c38761069e0d64098821f1992051c20e90f107d23114675870d0af1051e1a7838307421f646a18c450d9605046b78324826302ec67f83591a66345c5da8d41024622247d588871f0e1d841a7813107060c8c368857a826310741958f0707d20b4c0b28ceb00f609ba091cd171a661d841a78a91151a41d46958147176a1b5c35586ad1a8634e41de8c8122020d641128107024604c48898243070609d4138807b05a6057c7cd832a877b0d3c36b86ad1a721aac6a186d10c9634f47a5860d19d63f4c764822902863324696850704fa1f9435341479a2e0d3c699876120ea34ac153814719021fd466486511a720d3c36b86ab0c96350c69e83bd1e96341c13e8cea828f345c1a7876120ea34ac096910122aa34e205dcd411a66345c3b090a91a82345c6998809176a051c3588761069e21fc4448d651f560c3c188810720120cac20e8c4507ca0fa46758b8702920b4c0ff8a91214603547178c8103d2080466482ab059602ec33b8e1e9013051c3588761069e42a443f8887111235947c38fab061e0cac78381ff05a6059403d825b04e632020a3c761069e2a44546838307320e6c1ce83851992304c6a18d070e5e1bc48218ceb188a42a443f88891aca3eac77e82d305b22e1c64080b9056207fc6fc8107028e2ed41898d2b100b16e47b447f5a0ea19446958d39045234d23ecc3a10fb2350a1f7c14307dd1f963788d068fb30e1c1cf8d07182609360c5840504991f461e98cdc8f0f0efc150476b85aa0b646648d17078a0d5c39fcdbf0e6f194469c42f586be0bd4218467f84fa341a304c357078a10c22edcd070e5e33aa17fcc8105fe2e1a2ecc5850b8114ee358875510820c4223bcfa708ed10be361845288470cc441f853a836b44dc80341b38366067c0da41db82f6076a044cfb501c1004e18284010ede1cdc1e683cb0866004c15280bb01521004182876f08720d8c19b8f2909fe140404484230e8a1a6c37a86f30bb1108e18284010ede3ca421c833706be0d8c05484ff0a02022421185db0af1108e33c895f088210ec3b540898ede10bc7b090ff0d461bcc3048ca880271004182876f08720d7c2118f2909f213fc009867f085e3d8487f86f30d02257c04480210032028c07a467f860a10043b784330e6e0f2c1e68f29084610e41af836309f213fc009867f0bb614042bc467f8cfe12dc85b467f89fe146c01080190bb2028c34d80f5217202243a240138036004c05188b08bb3140427f851b005600642bd81330c55108e39b83cb07661dbc200830508720cdc54987870cea176434584230056177c28d45d98f0e1a0420083050ede)) (q (ReplayFast.packedGroup 6 0x12dc1af83010999099e0348a6b088e110c31e88e706720cd423441358abe04d211cc07f08c6099a092c313047215bc2b485631236155c56a862f15522b0451385c9028604441a381250f82212211cc275062608e4545431384ea109c3948eb50ea20c4c564855f026a15b413a8a1b0ad2157c00c802b0272157c54e890f02220d1c53f881f0aa62ad4217876b08c61204133442f88820064010844304ae028c7cf43138dc63ad43a8881f0d6610bc2b785690ac6242c2ab862f15322ac41898a16885f3ad43a884270a0a1874362842f15311b162af84470886194c4cf89570c8a2a8230eca7b0abe29ca282c6e31d6a1d4440f844b0a0a29ea09ac4b7096a0064015856d0d8a243437e83fb076238dc09a82ae8a0b207c22586b30ada18bc2a98901141e29dc189c5050c4218748318312884f1ca4034881f1d6a21d42af8a5304ea15a452f844b149d01a640f8eb5082201a4394875310ea1fcc2b4855f04ea2a2c211caa908962b92034c06908462be475a8411084e14e441886550bb520c657c8eb50a72111c22189570feb19242e9442788463ad427d87e4884709d40348b010fb22bc43178a27068608e454585631552108c3f785570ade1a6c560891b1886050c50088ef07d20904791442395ca191c4da423995ca207c23c844b15521b0c3f7883080d33ad43af885300d208e43fa90b90d361fbc466423980d2214c40f855f04ea15a440688c90aa6102c34090b920e61d2434d86e10dee171c2b687ef04721edc1f58427133e2a8448284231529109e22589a915ba243c55a8423869608fc0a18463084508e64cd8a7314fe240453b8a3315060d2c11f86b5028614141f3823880d3214c40f88bd00d2157c45484270ad209d44644427903e41cc2b4827511ea266c53f8679084d23d633c88f5089623de4d4864d15b923d63858aa09153207c42a8569119222a434d87ee91932a44574844b155901a675a875f103e111c22187f513e601a41f48ab11192215431787ef12ae2b2450b86c3159a0d0c54c8241089629ec2b7890b028642ca464ceb5119a1fd245ec8531d6a1d7c45e87f513e625dc46488cd919a09d456448cd934a1f643238acc91930fa475a875f103e111c22188550c5e1fbc4ab8ac9142e1b0c5668343153209042258a7b0ade242c80881411e4922f64298569117a140446548bd8abe207c28088cf089622d613a88da916327dc22589ec8f6f25ec225896e82cb0d34223844302ca1edc11e88df12ae22ca3edc44708861f6a429ceb50eba214c75a48a9881a22f2450c44b1591223e22084450da214ca43ac7f514de29ac3a88a5a871f29bc5178a0b11fa295c1c7810d0b9240b2431c6bf0e7d214e3f2850111c5212e429884a8fe71fcc3ae8757160121762238441158d09d6223844104e9214e4298ad90eae2b42429c7610eb22bf2427cac90ec22b82421c44108751216223848490831afc47b483f896a1b0c31541bb836e06e40dd843521fa0fec799483d82f6391a20cc4a50032106472080c0907725544a8875b128920de00c802b0266158409d47d9888e110c3ec4831936a2a2c3298ae4903f110474c431d888e110401680190876189c18e822e9027204c40f8ad90e9e2b5240fc7550eb62c02409caf915fa1d4456848118d9214ca406c447088619f477d4203901a08041018a1a9013291452347f58fea2c043ac8ad48feb1d7c3a98ad88fcb1f9457c876115a91fce57e875315f11f963ae875f15a11f6e541895713351f6633c86388fa3194c32a8ae08f770ce4490476b888e110c56e895713511cfe375890c8e6f299c3218a5e884b0d0c212468795ca1914545460d896e12b416d835f034e1a1a045c60d011629fa306c6450c191c2e539864515391af6325864d150d19fe13e8a468c232a1c545874f1521176e2ed89b4899f133c459460d8c862a1a2f6c27d13f9174e2e98af08bb7265c3ae89b08ba72bb43ae8a628b6f2bc432689b48b032be432589b48aab2a1c3258a828a73293c543875d151514de1b78182832b12d40ca44cf8c96238a259c4b5095a17b216ec2b304c20b72194c6d10651125e7e68a52884f191c5414387870e27141c68a0a870f0e1c1c289bc8833129400c80c1079602fa1fac26109650f963638626877b13ac055858f22b50ea612f848107510e7e19b88cc81ef2f7c07b8be2835712a4820403b835600ea1bec69f0fb506560158195077e066a1adc48105223df2198cc5f1ada3172197c7730e4d0c8e2688dac86170d9421342ff8dd61afc3b1871e85d3172444d8f711f620cbc83042e58b72395216dc35f060223a2135ce0d04d636ac0d78dc685a31bc439242758d82189a137c7651b1509ae7068dc084b316442758fa2845b0ed4516418b87fe0ff406f416582820fac48341478d561d6c36b41138efe044c22941458eea114a09fc18b0701044e3628cff0d8634ac35f8d430db21b6c089813f1a2e09bc1c183911a0e0fec21a413f8d8a33fc0898bb5068e1b0c69581110db21b0469c86bf1a8609641ce90110fda1fcc3c98f71106e09d42a98d330b361d7c11641138db21b1467f86c31a561afc6a1856d0ab634cc69682d1188a0dc44248fab0226345c1a183eb073a051c20e41138d8634ac3628cff05a2311435f8d430db215b4699859b0ab634b4354814520de044c60983711086) (ReplayFast.packedGroup 6 0x172e04d82d5119e155609485548b8b026c1e787791c810b9604d83cf05aa23ac3b386eb05ca233a20cc09b0ef210622d0c2d5119d155636484ce8aa71b2439f44cf888211142dc853285ab154c04d8555099e0b522c0c6bf11c5133e04d86eb04ae111c22286790d4e237c35f84ce8aab23ac04d844708820f9428984cd0aaa235c10088e30aa6194446d4201903e09d42b482008aab3ad404d8755028a238a266c7790135109e26684268aa722cc2a9809b06021de434845539166026c223844312ae1de4306453987fe052434544e58b8e17242858ab88137111c22188e700261a2431c88df013622cc32388b5099d13362e385c90a16234a234c03d1f9d10be358851887970f2c4da44278b9a22ba0f8c447088a36d204dc8e70026181c25284ad0a0612540f8809b085e004c3a684470886255c46f88c7114e0d7c3bf876f04ee133447188eb048a0d5436b86e309ca22ea0f8c4a5095a140c009842f096a00b400c80210056125448a84270ac61da42ab88e50bc60cf41228f4f03e223ac46a88cf04a622ba213c4cd088e110c4ab842f04e607fc21388df117e238c112864311b5109e009874d068610946b2887f08d1026e25284ad0a0610bc1b2856f013613341398f5f03fe0cf40ba81070a721594009874d005a0064010802b11aa233c21388e3069e41d2213c87d10fe3dc444284268a73004c3a688e30a3222fc00b88c68a330d2484090a88a171114221850582aa151a272c8990869133622384410d521aac359862715c112a61aa86d688eb0d541a68a6688d31b5c47144678d6e1aac51142e985d2215c2f9446381161dac541864f15d910d63349022886701a4222844302aa151c2ff903a80d301a40098a6a804f004c0138b00885f239c3478012884f15942ac88cf11a6166c1b89093115e041c8a0441b8b962b121fdc39d0716281a1f7c3e70716106a1e5c991073a265a1e3c4b912c50ed6205915c85d31d4417443b1888a1462179c2f30a150e9e23f8466872f0e841d341358b0a04d2047c751011d0d5e272869482470f5c091421786c6085a1a3c5f910e50bae2618fc8859f0bac16742138ef6084a0a2c6bf02890d1624885c485b7139423a42d588024452009c6ff002508e6244904c82171f4c085407d800201f2117c07113b905ee2548fe0826b130c7f8401382f63ad409a823900260c141a24013805a004c00c817b1d6a04d411c881305b623a41ab822f066a10048ae83970cf20d1c4d889d713fa288c16a895c872f3ad409a8239102605ec20088e9066a457400982db088e110c7ef8641061e0d1e3ad89a50c962b321a2c02d0032008401588e30eb62352009c17b1d6a04d411c8813080212d4252801900560bec87a8013086623a421b883b0b8210641b083b302660d060cc8090861f291c2f689d6847313ec09a817b004e3ad4223844304720b6c4ab8afd0c22192457a4239826a08e43ec830f1362266c32489ac861f1f642aa87d90caa19345764239826a009c75a8afd0c2219544dc41b38402207a09ac1b30ad204d2101c20313522644103898a826b06cc2af817b004e207c221830f026a044c4648aad145621543df85530ada26e457a8ac5123e0d1411c430f82f606cc229869b0bfa1dc2100c8db1196112c46741db91422a620d9c17b004e12d425280190056076c100830903662b64089856f0ac6247c2dd8aad027204442cd8e1283670d8c474840108a61a6c0d9420182f60d8c13a8027068e0c3c100802706810d1e16d83418c5e28aa187c62f1321080612b817b094a00b400c88e905f60c1411980c1030222da0edc17b004e114c23c827506c6207c34d86c31192100447481b38d1a1d120bdc06903b606cc100817a83b701a45338eb5004e29bc3ad8a5b09f6076c29c426783ae391a100c62f00d23ad40138a6f04021b3c3ec87370ba508064868a670fb2174c39b84411df2089432585da83b71f643fa41b384ea297c40f856714a6112c2b78a4e82f7282c13a8a5f103e23f40bd8a530896293c2ab8a570c420fba0bdc27514be1b0c2b187ef149e05063298996824b110422286c30a65024e111843a804f01a475a8729024a204c133874f14ce050475a874f0626009c1fd8a23005a0064015843708720ecc1da835f06c2275c4a889b1045e245c099820114c9009e75a874f14461b8c25a8447004212b40158443148e0fcc189843703660f2c4a88199004e26c41af89570c1a069c21c8aed13fa0ffc334898101c205ec72882b51bd9009e1cf8391068a024c4fe823d004e10e41ff883d1301009e1998361122e043488c87ed004e076c4834093868a0e441fe880d034e2bb41b0823f122e043488c87ed11f6241c04981db828626042eb8abc83673ad43a78a4706260e7c511839107e61adc37184450886275c0ed89fd07fa20340d38aed066a0d041af836103660b244d889170fda199c11f889b0e66241c2e381430a8e2af20edceb50e9e19fc4eb41b386820d7c18782011361050609280691d6a099c3a78a670e52204c0ed8a4702820f1c21b82fb18ea275a0a0c35703b63ad43a78a47096a00ac4a88199062610e41cf83ff002e260448b814103650c4e18288e283b70d5c1fd83b1086906ce3718397012605ec0ed88070ba21f3c55e81b30b421524552426784ce0c4c1338af1024a1602189c06914d6))) (q (q (ReplayFast.packedGroup 6 0x1f440a3c7d908c5036640b8fad01961f64576809b0886193423d89b1060639f2065ceb50eca051c062c6490fb22bc200bc0c514f6005c52780cb02ce2a1c3b0834f1d6a03643b28a8b0366205c7d68146836700b400c802100560fbc1958efd14660e0c1d1896b0dee28b423540d9949e29ec0b38a870ec23ad43c18a9107da29ec54387611d6a0d3c04d84470882111421088171f5a41d453986c903661c4473c83030c4e03620d9c2b104a5059e527820115221d641f681bb1d6a0e0c3b98a8b03660e841ce88a31392283c7d5841f13360d2c21040cb802e03140b380cb04031da443180688197031400b8167149e29ec5438761069e3ad43b28a8b019609340a388891f5608044b5900907060e741538a0e8403031453d8017149e059c54387611d6a1d9454580cb049a0d3c0a3888710b600b400c80210056080423582c78b3e17da100c149013604a4851899b05b20802126ca871516293c1a78a7b0ec229cc2cd9075110e216c53d8445088617cc2e39096819715ec5278a7b150e1d8475a87651516111c22280cb073a0e2c5078a330da23e02065ca7b150e293c3b08eb50eca2a2c04d8e59019625ac100c2f313d1059e5278a7b088e1104548875907da3ad41008a870f060d3c0b3824d120215ec364841d102e3eb425486ad0c4e29fa126ca7b15221d6475a84b5088e1114256824d14e6153c2f18a770b921c44745424d869e1d6483a88891f56402a0b3ca7b15220804543834f0eb212d422284ad0886094c1588a7320ea21f47b882c715de283c1c28a33049a17a44b58ef702ce29da163c383096a12940168019004200ac23585bd07360e245078a330d960b42158c383005a0064010802b0aaa0a9c235839b141d094e223802d00321114010802b0af61b2435386f114660e141c48a0f062611aa100c7591d6a00b400c802100561dcc54581bb07060e841d1839d071627242358a0f14660abc0978a7304a61e1c4b541bb8eb23ad43b98a8b0366228c7d5889d106a1b8c7828a73201a0d342b38900836737f404785c70b9225ac2858a76802f031400b81b3037610043b38f290e7e1b2435f857a8377005c0628a7b15221de475a8755028a2a1a0d9c01701360bbc17c89e91392272c13e8a32802f2a2c009876f1516004c0628017133606ec0d98a82837706ec54580130efe2a4453d8a770b922a2c37180130e9a2a1c1a9880d028e27a443e83f7228506ee5458a910dc6004c3a68a7b03762a0c3bf8a8706a620340a389e910fa0fdc44d8731011e171c285896a83772a2c00981b38efe1af200bca8b15221b8c009874d018a29ec12b835f0efe1f6c54386ab0366005c43e889b086a023c4f4870d12d5005e85484a9141e24040a6801683672a1c35580130e9a29dc2e481b3113e3eb44228147215212a4196808b141e24048309101025a29ca0d9c6e300261d3404d8435036642ac4f4896b0cce0b3a0d9c3f90ba23ec206cca871336194453f40c58a02026a05fc2131549026e05f81b3018a233c04d86c90e7e0c040dd80d91d6906ce2af8200818b0c040dd8eb5036609d406241b3817e13ec28981b284272a1c2258ae0818b031404d86c704250746480844b121d06ee05f8777013502fe0dd88c7005a0064010802b11aa02fc04d82d50ec2160205fc0bf1d6905961cc89c0817f026c05f870f0e2a243205fc09b003212940e880c1017e0f5c0dd84b5005a111401084ad0056110c46388d5065e080c471874d0eca0ac445f834921521bc4126872f10fa201445785e911763dc4467837102ca234c45385591ded0ac60e8809b094a006405f80c104061d9447581bb118e0f5c19788e30e9a00b4015802111aa1b2c57783130e4a229c46786e105ca0b1a0e8c09b03a20edc35f82b10ee63ad21dbc02d0056006401088d50376231c47187611ed50d5652f875915d10d260168019004200ac46a88e311d6230c21388bf159e42a2189c12f099d0b961f6887d1136109c398420387ae1c9a0e8c1d104060ac616a88d684073ad4101809b0ee6238a101c1d10136080c75a82e5040e0ab445b4207801e3a0a101c6d50405074604d86bf03a2238c46b8eb503761d8446341d183a2081c04d86cb117d081e04d871703a61afc471810701361c5c3a686c70d5206ec8548519069221fc0ff8d6505620c4410389d10732297a103c207116d0c060dd88c6840706ec04d873f109507460e8802d0056006401088d504060b5475a809b05cb111c222871085ab06ec463809b0eb2084e39f88ea840706ec463809b0e2e1afc75a876111c5074604d84b500563e5c22888aa8377026c16a88cf0d9206ec45581d1094a006405f8203076e0f3446188b7099a084c21c83fd04fa22ea109c3cd07920d7c79f86e48407111c222843704061a9a0e8c09b0ef20742101c4b500561bc4387819908a1074604d85a10d921cfc4758213095a0c0417d809b0b421b2439f81d11d6a00640dd8447005a1114015875511c609d42b3854d20661a9c1e18d37040604cc4538427117e22ac0868e228427235c0e8c1bb0136110422285a10b621b24299883707921c9a0ddc09b0426235c17285cb0b8a106404d83cf0b422a1436485b9099e07440dd87750626238c08388a7117e230c45b8355071a14ea189c09b079e3c820ddc6c9099e0f3c25a8eb5086e06ec3aa83630625) (ReplayFast.packedGroup 6 0x22a013c02b004e057c3bf8012805700ac045c09b09fe004a015c14510c61dcc75a802b027e026c223844509fe140422a827503c6005c04585670a9a0494083809515d2194c4dc4095812a28f452d8ab1121626941f9807f069a050c0b187b9120e08f411f89f3101a2b3204ac3550eb20502045c08b002d00ae3b9872701920bfc09f809b096a1294300815f08aa09d40b280d9025a039404a85bd0ace153425a802b033212b42f181eb018a3a2c091838f126d02562dc8094825b0ab40968e8c81b31c9c0af84b5005a0abc09e80d90dd105960af801704ea11544d286531591032606487731f31051e2728acc8193026c07582ff027e0064015833706660d741b486dd0e4e059406485b90266051c34582fd0a9a04b430a416585fe1c9c391815f075609d404a415f89fe026a09fc6f1027d051e25a8445095a00ac22181990d1617a42a380c51d16391c0d08e14827f1afc486412d870e28bc0b28a068247048c4978389140d048e1cd83851265022e0ed808b092d0366009812304ea0362091c3d70b720cba06cc0130d7e1cfc0918095804e3ad400b809b1192076c3ac8497079e4252045c7591191004e2238441011602541f28012812b026c22082fd060610ec42e8f3e802703640458013013612d42238441005a006422280210056110c09685010d121e0c21d8f630c72217479f857b0ae20d840a686b907fe429c4e1833f02760ecc12a80d5088a00ac22187810a7202542599096825b11040458093088e110c06c874d0026026c25a8019088a00ac42e843b0c4e3d8c0ff869b0a021e0c2bd857106c2025c0a68f5f02ea1ae41228107027608b4187842f137a277c13e8a0681b3022c00980270d8e1212065c2b9007a3dea064c5b10c0a009a045c017088e110c3e8808b08c61dac4ab864f136103160628ad90836261a062c0c512ee17244b940c58b9a174455840bf83a2241204ac4b50409004e00b80950ede004c0b387d901b22bc43248af8812b005c04a876d00d2154c06c8147017d025615880c5012a0e741c580c9144606cc52340c9802e03141588095073a0e2c1d080c9044a3ad43b284470886032c1fd89bd032a277c16c83cb12ae0b5a065c017028e11040f886f71df208a44e04095818a005c1588225025a119c04a815f069e032c4a28a17027e06ec5b688350e090816366862a8377316c22384450dc20a9a09fc13f2151032e1588017018a04b404a815f069e0894065888710b606ec163892e8377005c1588225018a04b404a815f069e032c43f8d65096a3ad43b284670622041c0dd859f0b3624fc129862a8377032c09fc13f10fd057e112809b15a22544511859f0686057c804841d13020fa417989fc82bf205409fc8350e110256062812d08ce005c158822501920b4c04d8447088a02540af8a23068606ec5238f810d9a2b8409f8213040a107440b87f1157e275c38483bf0b323bd209fc4070dee0ac41f5813f130106ee1f386e703762b841098705040b026c44a88970fe23eac21282d103fe081448b90e11361084e1a18107025213f448b8d65102a0b420ddc3e7088e110422286cd0d4e3be40ff84251aca1e4c40a889705a21aec48b8599025214ca0afc0c5025a119c00b82b1044a0d3c36b8095018a04b42338017056208942238441088a21fc4448d65106a3eac12686cd1f021a9c3708ef90e0e07fc2cc84250a66281c09483e705a223e204ac0c5025a119c00b82b1044a3ad43b28447088a057c22581bb0da6076c1098cf91f02166c0658095059d06ee15880c5025a005c11281bb112a1fc47d682d50502109216aca1714460d3c06541bb802e0ac411280c5025a057c3ec81bb1d6a1d9423386bb05020b5451182d78c92287a16ac4a5096a16ec2128d6510fe005c04d844308f6120476b8d97215215ec5238097077e0c720ddc59b03762b42140c1ff1085057e00b8aa50fb21924550412d818a005c158822501922174096828103b60b5c552834f0d561b5c43f8889106a3eac0af82cf0dee0b5216bc01704261abc1a786d710fe222441a8fab02be3c1416786e105ab0eec51690090f6d0b3e51b844b14810a0675a8447088a1b440978f810d4e223c37087390e6a1664167834f05010b3e097888f0b321b44169802d0032291c57083e70d661c1c44b8fab05a2245c4708d3507a242f44eb89ef05ae27f2096c85d018a005c15882251d6a1d9425a84a50b820b3c56889510366291c1098ae10b3e0f9c55286b30d7604b444b89171f560b4623a841c859f005c42e8146825b04b444740c5802e0ac41128eb50eca031457c42b18562005a064c01701920ac653387d90c92298a0cac09b0dee291479e82f303290a9e35382538d9a051a126c017028f19540a342258fca1cfc2a986c7109e112c54c87611549032600b80c915a21f640ddc64915990366363873e819303243f287610e7e1b2436380be81933ad43b280d906960d3c23a834313622be448b8a230366291c373838b0656205441a8f05154a34d410f822513ae032457041b3888e111437b8f8103e21b4405f40d99d6a1d9406c832b1dfa10841c183e907ce06cc500896113c60e8c37b8a2d125506ce00b8eb50eca0364195842107ce06cc065888710b63bf404d896703763c044b284331c5e15e20ddc5c70be906ce1c1880881b3036400b4167802e)) (q (ReplayFast.packedGroup 6 0x3a32204c69d1c89002678c82bb00123dd21bdc6f908110cb61bd86f9065908062c882008833139c03985450a820c4a204c6fb0365101e0c1882a880b1c0c76843fd8a0e16ea1fdc62114b10fe624c849f136d0fde39383770e390fce40886c92279000615c84d90cbe0a440b289b70f5a00021f7c65307550c4623d8fea80db01b418842dba0ba0b6a1f6c481195500060008f30819f0ad41308481019d0f9e2bd83e70af10fae4e983e487cf141c0ab43ab8522437a014c02907550f3e3018e3080fb00d403e43998abe15a422b42a7852e14da149c23b07fa284a0d0d1490e861bd40d9407d861a0a4c2c182a706de06844fc87cb00fa1f1a129c65f0576094c0af403b861a00ec785820a83af197c15d8dd90fc619ba069c4d903ae40f43d980d286f31afc1cc432d865a0de405681b287971d243a183330d361b7a1e4c28d09790eae00a83aa878714ac8954187815213140dd868909da0394340818701bd0876029821c8473136c11c43bd867a2a8a1ddc4d91c750ede6978d110eae02ea1d9c21f00f10eb634e86de8757143c0ab43a99f3a126a1aac3551709055e0ab854685b701b424682db13390e8e4f887510eb632821d0ca21227e3cbc3b08baa87372c9458e875f162d0e6631787ef04610e5e2148b24872b101480b438f802a40921c6cb1716461d5c5934389814601e474840a395d6028c7ae8b7a870f2d2428b8b4686ff27c45218c8a86e7103404b4371807a3e121aacb830e9e2e1a1a9c1df194d0d3e31b90691a9e1d4c68c434b86963404684434b86960e741c88d02869733c41c58cf680f32d9c03c838b073a2d921a4c349194a0e5c67d838d1a090d262088cf319490d0e15a80ce80831884020432f89023c7205ccb3901722f22067c05d09ae415c3d580ce828f0a3c0a3432d8df60dea03ec7d50f6a01f218ec31d18d90cae2069002863b32343a98c8e862713bc06d4311891a31820a1c06d221d00960128dc4808301044118142861f1fac77f41a9856a0dbc0d443058be215fc7c541a9851e06a41d6912d10150c063108468845b08b4138410b8f56357a040c03504b622443ff87af02160202058c0b11c8d0bfe351869b0a650bf68a281b285f302b407f802e85e7362473c42e58d92084c39042d98a7a27fa163c1fb058d0b5e83d8f4e85ab1e5c50842d1a09220aa167c65f20010b362068ca6835f06bc74642c78cc21862158c66112d90abe330869283df038c25581ee854f068407c81f706de1e243e389f884fb13a413e428189d62aaa13ec58f0cc606ca13ac69f0a52425a0c1c7c50fba060a00bc4cb002d09562c284eb0365094e3f18a96840306dc07f8d75040109360d08e468027004c1de41b5802606d2123c01306e5090e0098246847f004c28d41538026054a11ec01308110456009811482af004c0ab422d8026090a112c0130d05084e0099026840b004c7ff420180263f0a0f8c0131fe9076e0098fa883a3004c70f41bb8026257a0d9c013097d046e009811a832b004c778402f802600ba0c3c40d0bbe025a0b3cf431c8d05963d087dd0941058e14782b70cbe21a20afc2931071051e15a800b86de160c0eb8f830f5a1f143ee800b030d050e28a85a28017002c141414186de03e4536413f8df60dfa09ec7dd1f4904b601a83a8807f0a4c01f41259f8e0222091c41705c503663ad8c7e81930adc12d828d0975031670e8ad6817f093c8678a3f068a2a6c2a7848681471d4c3ab8ba881371a842c64097802628ec89b8746812b07b4044406b80d60952045c5df147501a63429130805b136c260848308e63fb4238402b8912423a013c3d1055d0086018879b1ed9006609d85650265004e009881e802f072475e40138056009c03484470886022c3be80970136158c00b86890c7216dc00989a50c9a2b32009c021012a00ac25b84b5004e022c100809b0d86243437e801900260eec15740198136008404a812f0027025c0098447088600ac01380690116026c2b186890c72005c47b802d012e0064009823510d50256045809b0d86243437080950056009c034877d040220fc49b89590a9a041c1a68941028617241ca40218116026c04b809502b200ac01380690efa12d425280190042110c0ce859f0b82158c00b80a3090211ec6cb409b8056009c034808b0efa12d425285bb0026026c223844309fe1a2400b8639017d025e015802700d2022c3be8013096a1294223844312ae025c2dd815f002e02fe0ed80bf002600ac00b8423088611ec385859b1d3d02fe0098aa108962b7204bc4470886255c04a802b004e01a4045877d0402004c2b1854d002e11ec04b80bf15e2298c56682cd157102fe00b847b012a00ac013806901161df400986870c8a2b2452f82cd1569025e574864515e90256015802700d2022c009809b088e110c27f8689002e18e404a8567121e191448940958192025422384430056009c03486890c72026c27f80170d1e022c3be8201002612d425688c9017e025c472855b048a178c458847b1b3a366433481470189032604d84ff0902005a04ac447088600ac01380690d1218e404d84ff002e022c04a856711e619344894095888e110c015802700d21a2431c809b09fe005c00988f70896194c4cf4013813613fc015802700d2111c22080130db2189a013c027060a026a013c027042e) (ReplayFast.packedGroup 6 0xe1308075000637ea03ac2b704c20b7c6fd87e9000e1cea036c0e31be90036148803109aa15fc3d48f55001a3cea00dc005018e01b4274868d003602bc67e84c1091e413c07a83450a4214b40ed80b11d462294741401b8d1a01b400280c719fa1304247805500ea03d400d80a9099221b413e85210c4a3a0c751843f09a6019470b8d83010239ca03ac06d1c92372a036cead00da135c34680991d0601d46c1409981320014036868900aa0d14289857f1d6a3afc70b40998d1a01b4063800509be02bc7538077891e130404c406d800a0154036868d1b96200403b8e471d4e068c70b4077800a06742f5828b128e13047538ead1b063a0c05684d700ed02b60d78e1680ef01746ed8e171ce60ad4449808103ee1eb424e913880db1a346e58ead000a01540368e47091e20040568d8300ee385a036cead0d123ad406380050d122004753806d0be203140de84371d06003c3938e8d154e1c0c4c440c5891e13244368051100202a42f584df1b0614b42908055091e13044f281b30b2a3d44177846d149a42b45e8855f098d01b6247886d09920144054868900aa137c4a390af01de3c5403685490ac243d471080a52202088c1168d1b066618b43a38eb51c2e3a345538e73061a30f2058c055091e130404c8090815b014405484c109be251c07781cf21ca06ac17e80c48133124c30080f50a0501b60de8946800b3a64002812d013202bc036868d1b0600f40568ed312fe1e8c1ec88f0815b360c26b8e8300eb0a4415a816a80db122403a868d209d001674c8099007a04b400280ad00da3a9c058879f1fde454c72389eb1d5901b60a180f3007a01b429f83571fde042c7418e8d0522220472384631d59042e30081e3078502b63448099025a00140a1815f12fe1e9c3f5816f14fa03cc05682571fde0a440858eb102463a2a085c099025a001453e814302be05bc07980ad021625fc3d28f3715be3e3c74691571d69042e56f8ea6815b03fc05680470215057e0a180f31d0504b674c8ea30d1a0abc04c410b83723fcc0af40d188fe35f204cc0991d31033e2958134813302643468dcb021604b42628005019e042c0e281c30d12280c7468e8301a2391c0d48eb481a3398c23b80d0821739246c140cf898a013429181b701fe16440e88201072606644f283b90a62283203ac5fd09d201d204cc0991b96001417b8ead006e033c74140d1806e23c476840998132372c6c184c5000a0bdc24a80ef128e3c5480786891f6e080c87a8ea71d1a3a0c75a8ea3082e1c0c23d8d14813300146e58ab701de360a002ce991c2e0264002810b01a212046e18ea681a3034424087851d45042e04c8005006e01ec0638dcb098a1a3400d848102161a347418ea308ca0b5204cce17000a02646e58ead006e01ec06384811b86021c23380f51d0627d47a6834281331a3404c810b9d4e14547798e828133131426f860109023a0c04c810b1c8d01d624485410909006e244851d00ea006c70486350a8217f413e86790ce6179c4a983b112061a9c0ba85730d8615e2002c0051b05026622888ad0cc60ac2002ce9901320014751868d055f3d6474140999c2e00146e580991d4e251c0ce8e490d123a8c7568eb508f60c12141c6dd0af5026626f80991b9507ae22881c1055d045e2fc858509d2179416c8992800b045c6be81eb022e120c0028d731b1e0fec6cf41eb822e120c05780c708ae27d208bce99000a120c3468e83022e385c753800f03b321ac40c41179fde433c26186730852385c0cf90350f3e3c5c7568f6f1c8d00160028d8281a3122428e801b0986108c2c281ba800b3a64241868d1c2e3a0c7f781eb007a0ad41488f5507f21e9c3cf87a30f4a1f8478c87b51e6e0b6c26b8883112203447538007000a076440c81ad0a2a426c2d38283022e187c2f8844685b700f47aa87a70fd60a4477589a707de20620f5c24f0a8a3fbc01e90cf0092130c33e86730cf20b6c214819f206a1e9c3f580c703d60ad414883f905c21044207836d0f92391a242ce09095e44a2241cd83201e372a23bc28f08ee1e5a09fd103027e06ca23bc2b5225911d634f913c88e70754153434386863b3a238c50119150816261820488d7144469f4469904a391a233ce7f1afe25fc02e826112f9042e130803720ae042c756434384c20d0a231d0991e11115e34680f488a302b42c581b2888f0e44677444585a60ab40078b4e885302b466c41018986071c08081e3085108062748200874b1e5477142ef8c4a292a123c4dd048d002626c800881ef0e9407b429385de0a4a0ebc4d903ad0a9e0d282a6877b13447e24029866a0ef2011c0230051058e2688162824b13ac0924239899608e2221c2130e3911060bb8d7e886b18cc40e443381e237d21e4c4d1079110a62fd85d8827b04f43d642478bf60bac12385d882f335e47388e7700ba05e2213c4c90b6637a2212c5d51bbd10160008e7a868f188401f43179cf210147434147828e391a120c2410ff1057e18b822c807f057c3ef803e841f0974107428d80fe2c0a107c1f7051a37ea0f4cfe5062506fe4159036825b04b47394035806a06fc10784cb09c615042fc895315a63f8c0bd4035899602a427185410b0a0d1c21181b31206103423b81e9067a3742019c03500663892211c5f921ad10862c18196883f0cf4832441b8692)))) (q (q (q (ReplayFast.packedGroup 6 0xcdc7f28124807300740088132806b00744df401b89d606f41968dee8017002c73f80011afe039c6f8400b9afe002c00d820f1d89006e00d8d3b056603a41428edd0cce01243c8847909163b8c891863316b618cc0b182091d1a41b41528de0803700046f8400b80160a441458f151bc1002e14582d30cce0a446ae80011ac226bc056400980ba06ca000c0391d4e000401a900f1b06002c01a8001091208e434b801b001200ec0648eee8077002401a800b04b6000411c88011d32010c26b826707d9002e0058e82806b002c74180350036029c7594035806a006c0008ee71b360ae407789471c92421455b819d1dca397c8298e2c806b006c0058009006a3b3c0208ee6806b002c000880100d100b67768d9f10be3b8a005c0391d4e000440084331d1a006c16980091d6600b41a38e98801339cc00088471d06002c0048e8c8017000401c8da51d4d002600d806b0072002c6cf80091dd9002e005803b0002391c11c8ea2801700e475382b50076000400d80c71d46003c01a800b1d5901ae01d8001108e03bc4a3819d00d6431c55b900f1cbe3b3c71680f91c920ad48288ee48077000442384c5007603bc8728e8d01de01ac55b90c7128e067400d8e4900ee3b547278e270f1a3b4a03bc1471d5901ae01c8ea68077118400088470072006c01d8eed1b3e3b4421283a4807700044238a8100d2365423d803a80d3006c741847f00d2273c7704069806e0fd4759403b807602a2032c96d024501761e385e3007f163c37981b2807305f400084c500ca3a0c01688471ce600e40af844900a2123c22d861b007d00e600080651d0603c401c805d02fa131424487bd2176420c7568eb50bde00044238e730576094c06984691d1900e601c8d8280cb00e46c1817d001e13ca020c13d1bbd00fe00082f701e2166474c84b107e200fa01cc01b1d6600048078ea300ca00e4000900f1d46019402084951e2a03bc00d80c7147e0d1403488470436088c74182cb2196029403582b90cbe18cc2b3833106461954676406980aa385c02080011e2a39cc0348e83054600fe01f8e8c80d300048078e7307923a8a020c001201e05f475180650002125430d886d00733a6404c8f2b005b3a0c17b8e16800300046e54009851e13ca003c47d089d00167138e2d10be211c712400182fa0004058806900aa0004002804102f9000600080071ae6002402a817d000238146ca40098002364c002c005018e00040038d7300aa0022002c0c7226a01a402a8e988003000406380f3000a124c03b89f5005a021c23d80be805b001c7074005800203cc00d8007017a00140a18e18800b02f400d80071c32000407990d304ae453405e80390036001476d802d1d85001600080f321a6095c8a680bd0072006c73a800502d502f601c8001018e02f47f78e9922223a8a05fc0071c2102f60008007017a03cc24a8e151d2e45343c781431ce2016c7258ea0817b001c05e8e17000203cc24a914d0f1e050c02d8e93018a39b205ec0bd0002001c06391111c1d02f605e8461000203cc00d914d025a434a05ec001000e385c8a6843a8073000434780f30036001c0258055147e130467e85bf219600e470d8e131c2a38442f8872b0c662e545d388dd09e20682002c47b03e5000674180051c0a0002002c0010892001475940a7943a1ec443783bc80ef434c24a86010a56446c257845502450006003807700d20154000816a80ef382c02a8e7a80d3001c70b403b939e364a01cc0071c3100b631088b8800f006c0658007007200b42a08eac80733acc01c803b000e01a4063800880d302bc0638d7b01ea3a0467e8041820a39ea004cd83226a3a62003c0071d6600e42e3804100d201dc0048ea680ef1a3c15d865f02f22a0474c4069808200e406380870902360a020ceb3007200ec06580af018e03d44fa8e7f001340e4004879e807702c46c140398082032c26d803b017a03cc30090cf049e14fc7f78eb31c0a3a0415d84c30c621364065803900d210a432e861302f619b40ce80a710cd01a672380f90215010606580bf1d3100ee06580bf1d66001c01d8e6b15c6101201dc0071ce6032c571843d219e18c47f78eb309b200ec7408e7f0afe0aec3fe403b9c0a3aca003c0cb02ee001c01d80bf1b0900ee0658007005a05dc2a080bf1b020aec06584db015e031c32f8f1f1bb211043ee807710ce1a3c54b8d86800f05dc06580071afa3a6c86784d905760a5431882bc800f05dc065803b1b0a3fbc003403b89b20aec6ec87df01c5001e00381771b06032c079868f13ea3ab475381ad0afe01042f88eb4800f07fc7ca8e991d060a4412e897f007629644ba8f0d0f3e3a3c7548eaf000e3c64261860100d2059a0bbc1771d65032e065817d80363aca0b5c0051d35032e06584a31d45032e0658d8282bf3a8c1888e98825b09e43198f951739048e26185ba81973a8c091812d02be3a6474182910195057e00d8e851eb23a6a096c4931d4e40e43cf8f191fce06b400d88a51d09048e75181230926006c7538eb30a5e40e2091cea3018e05f2085c19f20a2391a071c29504f6083432690d8818b0aec21e84d9052a0afc0fb83bb0b9e075a058c05d1e621ec43f58261075502b66d08d8d041e3642054c01b1b450266573847b05a100ee310829d007502065d8839d176501d61df8def0399) (ReplayFast.packedGroup 6 0x3e47dd87c7105a1e240fb87951d8100b6055800102ee138407580c7108e0bdc262801715763b2c17382f102be00b40368109031e106a0d5c001002e039c6c18e651c9a217c72f41a9800203c40d1884705ee03ac270801701ce360c16985ef018e05dc0ce81d50c0207bc74c8481005a15fc7c5810b1c0d03c60d4800101d6138400b84fb01e106a600081a301d6131485d41a3800203ac00b81a3032637720d1cdcd0d1e00040d1801701ce360c2108dbc8347000407389111b05066e23587571a29064e00084190055048e00080ab0986051c27081230aea084c7fc8546831f0c84194912f03090426055800109c2084c2d7871f0212051a04ac0950001061619b8fbc82ff00042ae8fe880530bec0144177800203ac27080db01be00441738f0e82cf2c641468b108053000427080eb00520bc488b8a0521dd032e1b283670ae9005e346800101d613840738d830196130c347801713ea114432e81671d69032e0658ea682cf3a8c759829f1d59032e347800101d613840bb816703c2032a0bbc5fd02cf000407584e101ce360c34680011d663ad4756865f0e5624442bf85f110a201cc75140cb81be0b04065414380020efc0a1416388fe3d1a0a0c00100de077406d4135800203bc04881cd08763e5458f80e901d6360c139813317a504b615586e5178903be00080e5003603bc67e8e490d1a360c139812c81df000409a80e701de13ac07282d31d4e1314882908308f2031c0e782a31e1e004486081d51b06042c72341359c92360c00080e5003601ec1398cfd025b10ec7ca81331685006e00084c501ca006c22f402d8002039c0168ec4818f000426280c682173a643e180051c69031e82285250185006e00d8000817f18cc751401b803603140e740418002013c822403d8002039400d403b815600042c881e109d6130c2fd90e9040a29a443282250cc23e84063812c802f00046f7881b031e000446881c103c216440cd84eb028629142da87f6800f005c7539151000200c405b87a3104203ac27580c9005219ac19f811709020cbc1808e03000e385c73985130c3609a405f4017800202ac27585c7006216642c2803d098617ec00980eb0d1e164c0048eb30a96045c1758795033a3d02009c0010156130c2fd84eb0b0a004c01d83511b06005c02081350a2644bc17581cb0e32002429a8e8300020d446c191051b963a8c0858eb2808314ac02040178b0a1a4400b8e8c826b00048828e471d06003c6e58fd11d4611f41b84041826a3a3201dc0ab0002130c72384eb00260e0c1b7813f040e060c01d8107049a010415681768083000407c803706de17ec2c280e50b2611e4020912f0a26222c0ea8f8d02fd0106000858501ca1a440b1859308f217ec275816701f2081c1b784c30086197437f826f0ee61de487485e303aa15640a0817f05661f2c7a7880f00b601c41d78041067e0c2412b836a830700041a88d828077081c01d847d022d05f68828000822f00048828ea280770dbc1c1817d0dfe00ec0d2811682fb130c2fd85852266045e70b80e31b9500ee055800100f6130c02184eb0892385c07182ad17c232cc10986650c1e185c01d8caf1f2a014c0f88237046601c448a8cd481c74424000401380023a9c756803d0026033e0728dca802700040558e47098617ec34681171b0613b42c282050cc2004c344859301ba22340dd867708f23f1c07181d50bc63d3c12384370ab2152c2ab853d00ca0074008805b033a2794365813906d6072c12b8f0f05163a34020c03706de060c89d403d800202bc72384ed0892045c6c180cf02fa0b4c148897f055a1e9c3cf87a30fc23c5c1ec835b02f6186c000803d1d1a01042408f6482fb1a3474140cf8002045c6c180cf01c603ac741411786a20002067c291015e11240bd835b0c3602ac00084ed0b0a17ec10286610986004c067869302ce01944b680e307aa0f5c38d871906f2078c11881170a7a428c7bb85e282f701ec16982ab087609cc1308f9518a104f60008297027902ae055800082f3122c6c1406180be018456140bd89c202ac06d8abb14ea0b0c05e417783962f820b8d0eb032505ae19b911f0c15042634d810882cf07942a1416589fe02ac8588e53211e40c43398af30bba08fa0b1c4dd03ce1cf47b3415f86f60e020aac2131e69051e05584e103650196300806482870cb40ef840301bd04f601e80b7030a1e9c3cf82b30fc23c5c23980de8267097c1308e68825b0bac283817a82570df41fe408f8ea2023c82f85f4824b3194631838518e1042e268847d02ca06fa082c35f19aa0d22081c6bf0e3903d62cd85c905d103ce81a8a5114a9021e043875f0eb2328a078c07313aa423c76581550bad03be17b81ee81c7138405584c3040a17ec2c285930cc219d42f186771e9e152c00e897881af13147db40d3867a01bc16b40cb9bde3f7c12c40c983ce3a22063c1c10659006e26284e103c221e46f780df0806006a026c4c51f6e013417b8e5c818b039408140a78e8a079c05340bf82e2430a05ecfe501ae0c4c16b8189049600ba058c40b012d02b627081e9157502a67ee874b014f102c06f409985ae01bc0f6812a810f31cc3a88c708007120400140778d92110a035c6a5216901a634f90a480bb10dc1728348808702ac12a4001800237ca020c1851f820a9a01dc33d0676)) (q (ReplayFast.packedGroup 6 0x4640004147828e000212ec00513c1010e021800082ab02ac0aa40c5818a000201fc0ab007d01d603a800084b700144ad413f815604fa102c0ab04090966002831684ab0a04000422d8156001411641a181560682129c0ab07cd061e0c3800084a300144fd41578156055a127c3950001093680b8000848f0b3400042438626000211fc9af0001025e0558096805700ac000423d800a0ed211cc00513dd08de002839e8467001448a41b5815606d2117c0050c11022604480008317062c0004225800a3ca2111c0ab0485054e0558152842f02ac11e411581560452109c005042d02360468000841f41ac000420da0f20002105c0051cf108260028e868403329c000414b829600020fcce53000107de765800083eb19ac00041f3931a00020f8c829000107be117800083d3423c00041e79f9600020f2c005109a00020f1ca7500010786579800083bf369c00041dd800a29320edc8d90001075e514800083a323b400041cba07e00020e2d0150001070e00290f4837f001455341bba16200020dcd045000106ce055821281bb037400041af90f600020d5c81b000106a605581ba83470014472419f800a3d7a0cacf4f000106460ef8000831f001476a417f95960002070c0e1000101c6038800080df01bc000417789da00020b8c0051cf5057e05581b2823702ac08d415d800a0b220adc0051c9d04ce1628000825b0b0c0004117800a10c2085c005086d0426002843881f302ac0ca40f5800a0ab2078c005055103ae0028e7c81d3001413840e7800a09da072c0e90001019e033800081bf0014139402f815600ba06dc0df0001035606d8000819f2aec00040b783c2000205ac1e7000101ce06a800080af0394000405589c20002028c073000100ce5848b7700fe2cea014c0010052360c02b80cf0065013600286908067123c0148d8300ae00cc0288dca8067000405584c109c200cc53086cd009a06cc7ed8001000a130481f86070d21013600084c10066013481f8a610d9a02d46f490e5084e188c7a88055039d013653080291b06015c6e58001098240fc01986cd0c52051c2d485091a3602dc2cb804d01dd02de0028de910063d5a05ac0291b06015c6e54029892200a202bc05701a63d3408b4057800a3a0c02b80550066186c05b8291130a1e9c3ea87eb1c2e3ab473981ad0afe096c14c8f0d1e8a43b4105815d02b607d41f4830d02221fe405a88170be2107205bc00109820a4402b8055091e00c42708e171d4e3ab4739901d0a4e096c723819f08b2359c05b801103aa1e9c18780e080af2a0475380551c2e3ab40698291091e015c53085130afe412c2f88eb50d1225c415b8eb281a70014741400d800a382c70a8e13001a386203bc0ab00ed034621a8794819331ac63480f518e5031e000818b200a1e0c20680de817f000400282351f5e07e416b40b180020014069407d800201c41228aba80db00143dd405d815600041b980b101bd00ce0558001000a28fc26084e1091e01544608a4b08b615ac008852d0a42149c0198689088601b40ed8ffd039a024415580ab000a09cc6c186e502be04b405f807d05e634d402e406d80020014260848f0066116c0088a4b147e09cc03683990a022aec33e849a80db02ac0028001091e292c51f803309820154460856b08b6004429685210a4e1a2437282ab04e613842218f111b0627940a3806d039a02442cb8be9017e2fc45e286f50ace24e4063406d800202ac00289e504e60d4c7a890b10c323e74070806d031a01f4194826b00ba0bcc5e2408f869e012e025875b0eaa1d84691404b80961d643af8d5a8097347c3a88d20806700140258a3f091e015401985010ad6149c52588c10dca0aac139869101a22f140e981cd011e039c064408f800a00cc280848f149628fc1398c4f00aa03ac3bf829b0ed21dcc1ed8c5918ae023c61b40eb800a123c5258a3f04e60322073c77f0a9a0a6c3b4877307b630ea068c48f149628fc2368d82818f0014743825b1ced02fe5e28be500fe2eba025c005147e123c525827300020014247856b0a4e015426088c104d602440ce8a3f00661484296845b002200545258d8309c21a4405f804b01c201b437282ab018e1dcc09980c998aa31243278c50818f0f7c1f0842b064d02fe002849b0efe0a6c3b983e280fb00141ef8adb07c101b6055837b03224154353404b8002001406a825102e100ce0008005091e15ac380817f0abe130422d80111576292c51f8273075100b600282aa805300040258067098203a41a2903f0ac2027a00bcd83001211f4068400989023a4a003c1e3039500160008005002e03ac0c9868f0d1a3a8c7598ead0002039c6c18795105e21bc3198e671d69001600080eb19fa045c74c800101ce360c23e800509d603ac064866b0d1e44142fe868d002e3acc75a800709a2217c3ca80bf051639cc417800910de1e2c01483070cae0acc89f867080130004275830301920992002c68d1b960bdc0028017001210cc0778eac80130bdc00280171d5a03bc055800101d61314270868f018e04242fd85930b0a44bc2a58008800b00040d1884705ee131407584e101ce360c16980f103521a3c28180c702ee11e40ce81d5091e3a6421e81ab021600b4008805b1e1e0a8c74680051d8e01f471a4005800210f417b80e71b06211c01982d3000a) (ReplayFast.packedGroup 6 0x131402a80670246011406a81f7037203040788107014200d406281e704be08e4125811b0139031608e81170139028602a805700ce035426280450182041c0dc80a1036e090a050c057098a01140608025037203c402a806701aa073c0c480f90141009602b84c500aa031406b814900ce011406a81b9039206f401a841f048600940a94149818a00a400281439ce6456474c413f80aa019c0728123022a012408f80d4827b0394098c115039504be1ac821f050d049e1eb80f4821f09241b380e6821b03d474883490c5e049c097857a820f0cdc0a7814902a6027410a822c80370a44083819d035a006c03d8b6116962c34087810d00fe2e345b58b870da2158c19283d30145006e32f800b014200547fd836d203e1f7443382cf152e134475081790035028608a80a081fb074c1358b1281ef03740338047023a035404e800501ea0d6407e82a101ed02a605481c4824b050406e833e8247015403380e503290486033804701aa065408fc0a10616027a03dc07b02e9016603d805881cf01ec07340df80f6037a04fc09f1b0502860508d82813b02746c140a5814a360a08ec16d1b05045e1368d82822b12546c1410582de360a07fc1731b0501160228d82808f011c6c140e581ca360a024c0491b05019e0338d8281fb0ccc08240fb82ee07aa009c057002501d603a81d281e703cc06940038006034a077c177144903ae51a80d281c725c4069408181fe020203cc0790341029e26e80a681a3295406940cb81723cb2064c7631081031e08e80d2817f2924069409f80ce027a050c06701410276033809c807f137401f40bd80ae3c3a05cc26101a502c620080ad86be0422054c67d0231026630786268103007407e824280f300fc0534063834a04f201ed07121a2036a01ac03d01dd009e0e38693079e06ec026401b841e079200bc3df07ba0c6c016401380f60154020823f009e439400980e321ce04fc013801b0d12070c0c380350416082403183b3002d018e047862f00f100d600d8187047e010434481c301ba01ec02790e50026038c013805521ce04fc03180351d6a0984043403580f600d2031c01b030e08fc02086890386037403d804f21ca004c071802700aa439c09f8017006b087c0d18388802f004c071801b09f6061c11f80410d12070c03d804f21ca009c0e8802900f6005c0cd8eb48037013403d823f009e439400980e3004e0154873813f020e07441458041033a07fc303803503ba086c11480810132006c03180ea81331d341308b411f2602e459f8b370b361ad46f5839120b60c52040c6070396041c0ce8563024200bc02d801b0e9a098459b842f168d00d630381cb009e01ec11f90e50026038c013805521ce04fc0208081006a04bc2b180bf018e0bd403c8e8c8103015405880cf04be07dc11c8335017e047c08a40358c0e072c23c8055016201ec11f804f21ca004c071802721ce07441458041033a007402d8071137e0cfc06386d500363a8c759826101a1006e105802900aa020401a82b301b6075400d408181d6063c24f8196806b03ac0b1818e804f01540d98f690e4e29e439286890d9602fc03e80e7006a097a00dce9901d6056c0c78ae706de101a009c01b03ae11e402a90e503b604fc02781d100f618042cc823f0082067472380bd0026032c2be85890b0e16b4091804d0162034c056809901521d347468547003e01c436a80270346045c2b7834b046a17dc30d88590fae098432d812510c203243e2841501020e2c4fc80fb02c1048e03d80dd0d12061c0e18eb5011e009c0d1808700f209841054087810e0c72065c60103ae01540af85bb0a52147c2b189e50133015402680ad018e01c404c40138b3200a42e380431432004c294851f02e23a4c4f283a71d3502f6872801b03b600a403d8599017a171c0098e98817b01540d9804121ca20142d7860103b6013c0e8823f017a009c5778a9f066e06140d78122817b00a402a80410b5e057c02581b321ca201430081db017a199406e81af0cee061406780e71f5d02f602781d10d4a07ec0ab823500fa032c073404b8c1e0f9200dd0e5009e08fc02080290036012c11483eb00aa073c0a081d1005201a42a38cf500f6077400b814302621b04313860f028e063406d811702ba0ccc20586df0c0e02f40e5415d80aa045c06d820d005201a42a3807b002e0cfc0ae86dd0d023ad40cd84fb00f21544745419b970a09640cd82611901066e12c875304c2319a08bc18b06c6045a098c07b04ce0944132810a8097013c0e8807b0052005c02a90e50082073c0a0801b047e067c117823305ea01f40d1820700ba3ad4047804b09f604c4689819a845f01ec00d805521ca01040e78141033e013c0e88029002e08fc1178267004e02fc7d780d5019e063433b815e84cf0154103805d1d6a023c02584fb0262066c12c874f04c231f2117d0e5009e08fc02a818b021608bc34480be833f013c0e890e500aa06cc7b487270e4a181c34486d90d3e1b2c2a380bf0aea01f40cf42078c0e1a24103878284cb181c2ba40bd80f202f4745420780aa02a43798595028d02f630387830dba155c000855100e2078a002c005040d004e00280128003000400280bc815702ac1b94099800a026400040ad800a02b400040a981520002053c0a7000105960b2800084bf001416b80008233))) (q (q (ReplayFast.packedGroup 6 0x2c8a00ac035004e0f041eb83cd00260134001874d00aa010c253801500520fcc27b84f5074200ac08186a1003a052c1b4807a803b059c2b98037003a008c06790310231005602a80670246045406a81f7023e005401b8199071a0a2401580a4809b000c02a81b30e9a009c01a8013079a010c08183d707420e34026813f005901360018055002602440a084fb03661c7434e8077020611d44b4804d01ba02a431e849b0a8e01e42bb40358e9a01d400180550e9a024c04e84c5006a017204ec0f5004d02662fe839a8127000c3a6810b002609ac0e9803a80f3052c1b2807a80eb000c39340658052013c74d405b80060f4c1eb81f50dd6029c38e80dd0e821b24363833f005a04dc1b2842c8097103409980da8087441c19580da808301045bf8b7d0ea22de2020c041175a1d7c5cd40418ea61d645cc403b964e2c5c3a98b24806f000c0ce8340805f0414023809e805701f41b38041027e03a2013c02b16c200bc5a787530eb21d5c5af8b5716ba11542b684fb004d00be0158b6100aa1d3405a80a106c20d8c0138b5d0eaa13ec5ab402b80aa1d34015801f803e0172015c0550e9a13d40158b4f016202d41b080268057000c27b8b570ec21d7c5ae80c916bd009e5838b3516a201fc052401f80aa01e43a081b50d02177c06d400780ea000e00380030e9a0132003c01300523a640c180d30156001430080290006001c27f80b90902027400f803b004e00dc640809304420854015859d06ce02ea015c6010986060c0738249044603ec163802e804f000c3008005003e00ec014818318ee024c1108215004e00ac073806500e20924111817f058e00bc12a805a805f0ce40178101009500be19c860100960544061402b8b3a0d9c1db40278c02130c028802b004e00bc07d8150806f060c24080b9006e000c3aa875905c61f9c3f487a107b220cc83680cb0cb202646ee403b998202b4664401f8c02130c0bb80030e9a19d433c81a9008604642c3803b003d02b63aa87590ea2331465b8145198d02760028183005a037c62440078306034c0028601098605dc001874d017e001c04e802d217d02ae07a80030e9a042c0028029015a02ac0c184ff04fe32da056c1bf000502ae07a80030e9a042c0028601098605dc06980bf16ae2d843ac8444800700a474c80131d6a1a240c180d31b960a440018eb2813318c408c40958026372a041c0a101722c12034c289030a027c052804905d9019612280e680b71a24261817700b606cc032871f00d21b7c07d818480d305dc261805b03661a24032871f03960394034857b0ae2425c07d814d0d4a061403d81c71c8501a626185ab0a3e27940a340658d7e09d202dc4c3039605dc344805b0d361a74034808309720192034c69d0d36162c032405b80b6130c0e5807302ee1a240558069066a06140778451056211ba034c00504b61b7c2e18eb480b7130c00981770d1202ac07a9131030a096c36f808f1d69007e34080970156038419d83330022007c2a382530ae614a436f403b8b1612e400380e50986004c02a805b0d1201a41b4855b0dbe07a434e86c101060254340803b01c102562ad81e906d21b7c34e8f99011204b40d380e70159022602a808908ba0ce431e408380e6107c055863d08b901a602d86890b16161c00380e50986004c02a806906760ce4199813301ce01ec029852b212e01440f081bb049e009c123867b14e203d418f8231071e04ec0aa808f021901a6344858b0b0e03942618055012e0a241128069212e144c2d5808f090202f2034c11903c206ec818405b89fe001a025c055067a04b404a403b80e201bc03d80e71f5e0c6c12e40078986004c02a8689039611e405f800702b2052c09e85590aca00dc061804b0b16090c02d80830f321e8401d404b8986004c01485bb028e16f433b804b15de033c0939020807700148368dca800f01542618689017e02a40e584790026030407880070a26152c05e80c3074208dc0c5810b000a03ec46281ed04c5001e07884c301520264344801300aa01a42ba80d7008600ec50c82eb0a7a198400340d7866e151c34f850d01ad03c600980c10986072c02a8689017e158c2ab806913060cdc19980c301ae162c00281ed01b6154415980e31bc9035e2dd81af0b7a06cc38f81c10309030e2c28bc28183130c09840bf80ba19d402140bd806e1134413879d01963ba205ac18b021101a6261868901ba015409e804100d207dc06780c1021208f42ba8f99015b3ad4043c0b9010d01a6261813d008202a434480dd00520154008801f00de079c19f80db016a01a42ba862f22961b7a034c5470a1a01a42de90bd02550266054868901ba004c01480ad017a02fc80d852b0f9a03d436f8575018201bc5048069013208142a340c180aa07dc76c80d4817f130c0e580ad017a010408a40bd80a60c644d040ad8986015400e8081019e19dc02140a1831602b204ec04106be0d9c1d0406ba06201340358282809f372c0be804581a625fc3d183d9017e3a8a020c07d01cd00960198b4b0ea61d5c5a48b470366040a009c057098a0154012804100262adc0f88045009e08fc04e806701aa07dc0838713027902760508045804a015c00280f1017a0114069826101be2cd2020c057098a030c02080f0802700a404e84c5000a004c0a140a1898a004a04ec02500ae) (ReplayFast.packedGroup 6 0x407280131b9626143d28f37003a002437f801500221694756401580063a9a008c0030022004c6e580090e9a005438e86c922a206b47a98e16802b000402a800909f206ca006c00300121d3400686cb0e3a1bb43778019028d003600084ff0002039402b8dcb0022003411880291d32005412481f900890056001800101ca00243a6805500220034118837901ce0d9400c80770a0215ea006c009001a00a41f240118022000402b81808023000402b8029002205ec069400d800600243a684088013002400a835f0e9a04240068010802b0004072801501a6015c014800904ae372c14889850f460f6400b8e9308fe21da00bc00101ca015c6e5801501a60a44004825701da3a8a00ac0190002039402a80090e9a014400f8017002a091c0b28096802b06840ef8014803f043c08c401989f20002006c3390666039a004c00101ca003400480010172006400f8c9f0ec21404646401f80021d743af8470803300240008c6f18e21d6c2808c6c802f0004280808e801b003400080571b950036006800508220044069802900aa00c405987a70fd6005c16e80e0802f01440228e9880230394000400d800201cc09180010a0202e4004800d0022005c27f8000802f002463e80d918ed0046001874d07fe022c12d8361046e042c23c8029002202dc496874710e20bfc2bd401188f207b42f0857880130024008800100ae039401480550e9a1a0427c8675000a051c31780d3002e007c00c8faf02f5007e02a874d0666007404b4017848e022c0704011802200040728501010d004600480010e9a0d8c109801104b608ec00b824d06c6114c34e8088802f00243308001042600241b1874d000a0394008825b049a034c100806d00ae114c317863d0d823ebc28084ff005a0984627801f18ad002600084f90002140400b833900021d34004829308020ffc0f0800101ca034c3a684530c7e1b0413084ff0046007c64a8c9b0c8a31fa011cc89190e191463b401f8e9a114c3608751022632743228c968013002400b401d8002015c01280e48013000407284ff0e9a00740fc80d3003e0f2c130800918fe319c3af8c768013000407280570052372c00480c700c9007e000808701c900761998339075a18ea00bc00101ca1d340088055002a005c04340198d821b7a00bc5010001005604b803f0e8900461b1810880030014000400d87460dfa000c003001a0004003802700aa1d3400880a1137600743a6801f01720e1a008c00300220034000802700aa1d340098017002a1c9c1eb8023003202042fe83a10ac615bc09b4017801a1d3400b85690082007e27a8055003d004600680270e9a18bc0088033002f01543a680a309ea007a008c3c50215003600980030002009c02a874d001a007400b802f010200ac0a5856d0ace010435f82030ff60fdc09d8011048500ce00187fa8057000402a8007001a1d3400e8017005e009c0158dcb006601042af862f00020154040800701a604dc09c819d00223db406787a705663802019c0030d7e080c1fb915302cd00be0018001004e1d342fe8041095e080c3fd8bc30a9a156c09b40178e9a00340008007004e005c012c029009e3a6200bc00300520154040803d01ba012c0b4874701ea00b41bb821d0abe153434c809b0d0207bc0ca400d8002009c02a874d001a005c02e803d01ba012c0b4874701ea1a8c1bb819309ee1a042bc850501b5005e0068001004e01543a685fd013a005c0e1818b00da0f140b480390af2178406a401780021d34006809d03e617f4013801500aa3c0c00b80250bc215e40948570804b023411e80da802b0154021805b00e900360018001004e01543a6800d002a0e842fe82030ff613dc04080770276008e029802c802b0f34085400d8002001c02a874d06aa028c0c5806d014205a40068386800f045401740018006001c01480550e9a000400a805d007a012c3a386a305fe13d405484f7212d0056000801500aa1d3405180b501420d841c380b900370454052400d80fe020a000c003000e00540138035002601543a6801d004a006c0118041007615b42b4855f077e0f440e68001032207dc2078067026600ac0198dcb001a00dc3a98b8b04222c2a000c00300aa004c0e6814107a200a4092833f00e201f40528033000201641158dcb001a00dc3a98ba117162e142258e98806f2dac58681111719008e001801b004a1d3402a801d000e00540138035002600f406e804b005a049419f81cd00de008c06780d5044e086410b401b80060094003801300aa1d34048801b007a012c092401b80aa00943a6801d002a01042b68569003604fc052807d01d1006e0018055004e00d4009809102820674012874d003a005400d807d025e078c19f83dd0806036a00dc0030e9a015400e8015006a004c048819d004a001c6e5801b0c5e0f7200dc00301a601540a08375024a0cfc0068071035a033c7528ea905661cac00d40258e9a015400e8015006e01042b484f700060d9c1b480a50e9a015400e80b9004900de1ae86db06ce0ccc3a68055000e009c0098029007a1d1c350802d0c4e3ebc34080ce80471d341ee892d007500761b180b4800f000c00a8027002601543a685fd000e06ac0488099163a02d41b18396802b000c013803500260f341eb80150bfa06ac0488b17163a1d643b08b270192)) (q (ReplayFast.packedGroup 4 0x2a008c009027d00063448000801f002408a400d8c0e0002001c003004a0082003c003016e0032001c025003a0024013800d022a001c09f800300d10006000801300350006004813f0046005400080170522004400740238012001a008c0cd0021007601180250039003601180250019009e0048122804b002407240238012019a001c029000604d2010c0550281007e0148f9480030004104401d80aa07da00dc0011b9d0066014843a802f00040018eaa802b00a40008e9c8023000470d400f800239da006c05501a900260048095000a03aa003c0e5000d002e00180e5022a048c014801b05da0d9c035857b023205aa004c095001a002c00080d3052241b43d183d90f4e1e2c01880090706120405c80e301a2231404283e9069a017c20e88171f5a0904879400b80523a6408a8003012a034c148805501ca019c06a81231d4e047c090804903b2385a004c0d300123a34209841500063a9c746800d0902002a006c0291d31002e00780b90026372c6e181b100420184079400981ca025405780f5000e000c7468095001206c405780e5001e26aa004c00308223a3404a80af01ca019c02a81f70052003c0058e951d5203d40318e47024a03f4001814100ce037402382f901ee03144e981fc8003000c00480010e9a1c9a000c00d0516) (ReplayFast.packedGroup 2 0x58009000a001c001864d0001002e008801e800f001c0078cc2800300040038c508007000c0038cde80130044009802c8003000400882ed004d000e000801d00061cb401340018002002407f400780220062000c0110012001c000800d0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29259 : (runProg 6 (evenMask 217) (s29259,get4 s29259 0) p29259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h54 h80 h85 h104 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6337 u16 16) u54 54) u80 80) u118 118)
  have u89 := (R (R (R (R Z6338 u16 16) u54 54) u80 80) u118 118)
  have u59 := (R (R (R (R Z6339 u16 16) u54 54) u80 80) u118 118)
  have u123 := (R (R (R (R Z6340 u16 16) u54 54) u80 80) u118 118)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,Z4416,Z894,Z894⟩,⟨(R u91 Z1586 91),Z5133,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7174,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨(R Z162 u8 8),Z3860,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1055 21),Z4570,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u52 Z1834 52),Z5381,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u120 Z2841 120),(R (R Z7429 u16 16) u80 80),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1245 120),Z4732,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u120 (R u104 Z2057 104) 120),Z5636,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,Z3161⟩,⟨⟨(R Z640 u5 5),Z4244,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z4863 u8 8),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),(R (R Z6788 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4458,Z921,Z921⟩,⟨(R Z1631 u16 16),Z5172,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2557 52),Z7209,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨Z1133,Z4604,Z1133,Z1133⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5416,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,⟨(R Z1354 u89 89),(R Z4763 u8 8),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u108 Z2145 108),Z5751,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3207⟩,⟨⟨Z677,Z4282,Z677,Z677⟩,⟨Z1515,(R Z4892 u8 8),Z1515,Z1515⟩,⟨Z2348,Z6872,Z2348,Z2348⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z954 27),Z4492,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5221,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2646 u123 123),(R (R Z7298 u16 16) u80 80),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z296,(R Z4002 u8 8),Z296,Z296⟩,⟨Z1184,Z4644,Z1184,Z1184⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5466,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z2974 121),(R (R Z7536 u54 54) u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4160,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,(R Z4792 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2201 108),Z5787,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3257⟩,⟨⟨Z707,Z4324,Z707,Z707⟩,⟨Z1535,Z5070,Z1535,Z1535⟩,⟨Z2379,(R (R Z6935 u16 16) u80 80),Z2379,Z2379⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1008 52),Z4534,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R u101 Z2738 101),Z7383,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,(R Z4038 u8 8),Z352,Z352⟩,⟨(R (R Z1225 u8 8) u56 56),Z4684,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5496,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3105,(R (R Z7766 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4200,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),(R Z4812 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2262 108),Z6742,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3283⟩,⟨⟨Z765,Z4374,Z765,Z765⟩,⟨Z1551,Z5090,Z1551,Z1551⟩,⟨Z2427,(R (R Z7024 u54 54) u118 118),Z2427,Z2427⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z904,Z4426,Z904,Z904⟩,⟨(R u91 Z1596 91),Z5150,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),(R (R Z7188 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z167 u8 8),Z3864,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4582,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5398,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z7438 u16 16) u80 80),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,⟨Z1307,(R Z4740 u8 8),Z1307,Z1307⟩,⟨(R u121 Z2096 121),Z5691,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3182 u54 54)⟩,⟨⟨Z645,Z4254,Z645,Z645⟩,⟨Z1503,(R Z4869 u8 8),Z1503,Z1503⟩,⟨(R u101 Z2310 101),Z6795,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4466,Z927,Z927⟩,⟨Z1641,Z5180,Z1641,Z1641⟩,⟨(R (R Z2589 u116 116) u118 118),Z7242,(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3978 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4616,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1892 101),Z5441,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2946,(R (R Z7477 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,⟨(R Z1358 u89 89),(R Z4769 u8 8),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2155 108),Z5759,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3211⟩,⟨⟨Z681,Z4292,Z681,Z681⟩,⟨Z1519,(R Z4901 u8 8),Z1519,Z1519⟩,⟨Z2356,Z6901,Z2356,Z2356⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),Z4506,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z5317,Z1712,Z1712⟩,⟨(R u52 Z2655 52),(R (R Z7306 u16 16) u80 80),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z317,(R Z4010 u8 8),Z317,Z317⟩,⟨(R Z1196 u85 85),Z4652,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1938 101),Z5472,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2978 121),(R (R Z7565 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4168,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R Z4797 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2250 108),Z5805,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3262 u123 123)⟩,⟨⟨Z717,Z4332,Z717,Z717⟩,⟨Z1539,Z5076,Z1539,Z1539⟩,⟨Z2388,(R (R Z6941 u16 16) u80 80),Z2388,Z2388⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1026,Z4546,Z1026,Z1026⟩,⟨Z1799,Z5364,Z1799,Z1799⟩,⟨Z2824,(R (R Z7399 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u104 Z386 104),(R Z4046 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1232,Z4692,Z1232,Z1232⟩,⟨(R u101 Z1998 101),Z5548,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z3118 57),(R (R Z7795 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4214,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1430 91),(R Z4836 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2266 108),Z6750,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u120 Z3295 120)⟩,⟨⟨(R Z771 u80 80),Z4384,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1558 27),Z5095,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,(R (R Z7038 u16 16) u80 80),Z2432,Z2432⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z4434,Z908,Z908⟩,⟨Z1606,Z5155,Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R (R Z7193 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,⟨(R u21 Z1098 21),Z4588,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u104 Z1857 104),Z5403,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R (R Z2907 u116 116) u118 118) 120),(R (R Z7443 u16 16) u80 80),(R u120 (R (R Z2907 u116 116) u118 118) 120),(R u120 (R (R Z2907 u116 116) u118 118) 120)⟩⟩,⟨⟨Z475,Z4102,Z475,Z475⟩,⟨(R Z1330 u25 25),(R Z4752 u8 8),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2112,Z5710,Z2112,Z2112⟩,Z3188⟩,⟨⟨Z660,Z4264,Z660,Z660⟩,⟨Z1507,(R Z4882 u8 8),Z1507,Z1507⟩,⟨(R u101 Z2317 101),Z6823,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z931,Z4474,Z931,Z931⟩,⟨(R Z1653 u80 80),Z5185,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2594,(R (R Z7280 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3986 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1147 u118 118),Z4624,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1896 101),Z5451,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2950 57),(R (R Z7482 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4782 u8 8),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2159 108),Z5772,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3234 u59 59)⟩,⟨⟨Z691,Z4304,Z691,Z691⟩,⟨Z1527,Z4939,Z1527,Z1527⟩,⟨Z2367,Z6911,Z2367,Z2367⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z980 91),Z4518,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z5321,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2662 52),Z7341,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4018 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z4664,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),Z5479,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2982 121),(R (R Z7675 u54 54) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4180,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),(R Z4803 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2254 108),Z5851,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3267⟩,⟨⟨(R Z721 u80 80),Z4348,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1543,Z5081,Z1543,Z1543⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u116 116),Z4554,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1812,Z5371,Z1812,Z1812⟩,⟨(R Z2831 u56 56),(R (R Z7406 u16 16) u80 80),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u104 Z395 104),Z4058,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u120 Z1236 120),Z4704,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5591,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z607 108),Z4222,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u21 Z1461 21),(R Z4843 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2270 108),Z6759,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3300⟩,⟨⟨(R Z775 u80 80),Z4394,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1565 27),Z5100,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,(R (R Z7076 u16 16) u80 80),Z2438,Z2438⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z4446,Z914,Z914⟩,⟨(R Z1627 u16 16),Z5165,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2537,(R (R Z7200 u16 16) u80 80),Z2537,Z2537⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨Z1107,Z4596,Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z5409,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7450 u16 16) u54 54) u80 80) u118 118),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z485,Z4114,Z485,Z485⟩,⟨Z1347,(R Z4758 u8 8),Z1347,Z1347⟩,⟨(R Z2139 u44 44),Z5735,(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z3200⟩,⟨⟨Z669,Z4274,Z669,Z669⟩,⟨Z1511,(R Z4887 u8 8),Z1511,Z1511⟩,⟨Z2329,Z6851,Z2329,Z2329⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,Z4482,Z935,Z935⟩,⟨(R Z1657 u80 80),Z5213,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7293 u16 16) u80 80),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z287,(R Z3994 u8 8),Z287,Z287⟩,⟨Z1158,Z4632,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5461,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2954 57),(R (R Z7509 u54 54) u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z509,Z4150,Z509,Z509⟩,⟨(R u91 Z1387 91),(R Z4787 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5778,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3241⟩,⟨⟨Z703,Z4312,Z703,Z703⟩,⟨Z1531,Z5063,Z1531,Z1531⟩,⟨Z2374,Z6926,Z2374,Z2374⟩,Z3432⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨(R u52 Z999 52),Z4526,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1760,Z5326,Z1760,Z1760⟩,⟨(R (R u52 Z2672 52) u56 56),Z7356,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z347,(R Z4026 u8 8),Z347,Z347⟩,⟨Z1206,Z4672,Z1206,Z1206⟩,⟨(R u37 Z1974 37),Z5487,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u108 Z3090 108),(R (R Z7731 u54 54) u118 118),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z565,Z4188,Z565,Z565⟩,⟨(R u91 Z1422 91),(R Z4807 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2258 108),Z5856,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3274⟩,⟨⟨Z744,Z4362,Z744,Z744⟩,⟨Z1547,Z5086,Z1547,Z1547⟩,⟨Z2418,(R (R Z6979 u54 54) u118 118),Z2418,Z2418⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,⟨(R Z1041 u116 116),Z4562,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1818,Z5376,Z1818,Z1818⟩,⟨(R u120 Z2837 120),(R (R Z7423 u16 16) u80 80),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1241,Z4724,Z1241,Z1241⟩,⟨(R u120 (R u104 Z2053 104) 120),Z5602,(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,(R u121 Z3149 121)⟩,⟨⟨Z619,Z4230,Z619,Z619⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z4852 u8 8),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2274 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u65 Z859 65),Z4402,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2462 108),Z7112,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4418,Z896,Z896⟩,⟨(R u91 Z1590 91),Z5135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z7177,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3861,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4572,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u104 Z1845 104),Z5383,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2847,(R (R (R (R Z7431 u16 16) u54 54) u80 80) u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z450 65),Z4086,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u120 Z1246 120),(R Z4733 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u104 Z2059 104),Z5656,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3174⟩,⟨⟨(R Z642 u5 5),Z4246,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R Z4865 u8 8),Z1500,Z1500⟩,⟨(R u37 Z2291 37),(R (R (R (R Z6790 u16 16) u54 54) u80 80) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z4460,Z922,Z922⟩,⟨(R Z1632 u16 16),Z5175,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2577,Z7210,Z2577,Z2577⟩⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,⟨Z1135,Z4610,Z1135,Z1135⟩,⟨(R u101 Z1889 101),Z5417,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7458 u16 16) u54 54) u80 80) u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,⟨(R Z1355 u89 89),(R Z4765 u8 8),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2147 108),Z5752,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3208 u118 118)⟩,⟨⟨Z678,Z4286,Z678,Z678⟩,⟨Z1516,(R Z4893 u8 8),Z1516,Z1516⟩,⟨(R Z2351 u38 38),(R (R Z6881 u54 54) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),Z4494,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5236,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2649 52),(R (R Z7301 u16 16) u80 80),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z297,(R Z4004 u8 8),Z297,Z297⟩,⟨Z1193,Z4646,Z1193,Z1193⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5467,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z2975 121),Z7537,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4162,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R Z4793 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2203 108),Z5788,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3258 u123 123)⟩,⟨⟨Z714,Z4326,Z714,Z714⟩,⟨Z1536,Z5072,Z1536,Z1536⟩,⟨Z2380,(R (R Z6936 u16 16) u80 80),Z2380,Z2380⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1010,Z4536,Z1010,Z1010⟩,⟨Z1773,Z5350,Z1773,Z1773⟩,⟨(R u101 Z2740 101),(R (R Z7385 u54 54) u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z382,(R Z4040 u8 8),Z382,Z382⟩,⟨(R (R Z1227 u8 8) u56 56),Z4686,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),Z5506,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z3106 57),(R (R Z7784 u54 54) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4202,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1427 91),(R Z4823 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2263 108),(R (R Z6745 u54 54) u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3291⟩,⟨⟨Z766,Z4376,Z766,Z766⟩,⟨Z1552,Z5091,Z1552,Z1552⟩,⟨Z2429,Z7026,Z2429,Z2429⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4428,Z905,Z905⟩,⟨(R u91 Z1597 91),Z5151,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2493 57),(R (R Z7190 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z172,Z3866,Z172,Z172⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨(R u104 Z1851 104),Z5400,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2894 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z462,Z4096,Z462,Z462⟩,⟨Z1319,(R Z4749 u8 8),Z1319,Z1319⟩,⟨(R u121 Z2100 121),Z5693,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3183 u54 54)⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨Z1504,(R Z4874 u8 8),Z1504,Z1504⟩,⟨(R u101 Z2311 101),Z6796,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4468,Z928,Z928⟩,⟨Z1645,Z5181,Z1645,Z1645⟩,⟨(R (R Z2590 u116 116) u118 118),(R (R Z7245 u54 54) u118 118),(R (R Z2590 u116 116) u118 118),(R (R Z2590 u116 116) u118 118)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3980 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4618,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u101 Z1893 101),Z5443,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2947 57),(R (R Z7478 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,⟨(R u27 Z1363 27),(R Z4776 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2156 108),Z5760,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3219⟩,⟨⟨Z688,Z4294,Z688,Z688⟩,⟨Z1520,(R Z4902 u8 8),Z1520,Z1520⟩,⟨Z2361,(R (R Z6902 u16 16) u80 80),Z2361,Z2361⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z973 91),Z4510,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1726,Z5318,Z1726,Z1726⟩,⟨(R u52 Z2656 52),Z7309,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z320,(R Z4012 u8 8),Z320,Z320⟩,⟨(R Z1197 u85 85),Z4654,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1940 101),Z5473,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2979 121),(R (R Z7640 u54 54) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4170,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),(R Z4798 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2251 108),Z5814,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z718 u80 80),Z4334,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1540,Z5078,Z1540,Z1540⟩,⟨Z2389,(R (R (R (R Z6943 u16 16) u54 54) u80 80) u118 118),Z2389,Z2389⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,Z4548,Z1027,Z1027⟩,⟨Z1800,Z5365,Z1800,Z1800⟩,⟨(R Z2827 u56 56),(R (R Z7401 u16 16) u80 80),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4048 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1233,Z4698,Z1233,Z1233⟩,⟨(R u101 Z1999 101),Z5550,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z3132 121),(R (R Z7834 u54 54) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4216,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1446,(R Z4837 u8 8),Z1446,Z1446⟩,⟨(R u108 Z2267 108),Z6754,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3297⟩,⟨⟨(R Z772 u80 80),Z4386,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1559 27),Z5096,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,(R (R Z7050 u54 54) u118 118),Z2433,Z2433⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z4438,Z909,Z909⟩,⟨Z1608,Z5156,Z1608,Z1608⟩,⟨(R u121 Z2525 121),(R (R Z7196 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨(R u21 Z1100 21),Z4590,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z1859 108),Z5405,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),(R (R Z7444 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,⟨(R Z1331 u25 25),(R Z4753 u8 8),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2117,Z5714,Z2117,Z2117⟩,Z3194⟩,⟨⟨Z665,Z4266,Z665,Z665⟩,⟨Z1508,(R Z4883 u8 8),Z1508,Z1508⟩,⟨(R u101 Z2320 101),(R (R Z6826 u54 54) u118 118),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,Z4476,Z932,Z932⟩,⟨Z1654,Z5190,Z1654,Z1654⟩,⟨(R u52 Z2600 52),Z7282,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨(R u101 Z1897 101),Z5452,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7486 u16 16) u54 54) u80 80) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z506,Z4144,Z506,Z506⟩,⟨(R u91 Z1379 91),(R Z4783 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,Z5773,Z2168,Z2168⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z694 u16 16),Z4306,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1528,Z4950,Z1528,Z1528⟩,⟨Z2368,Z6916,Z2368,Z2368⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z4520,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1750,Z5322,Z1750,Z1750⟩,⟨(R u52 Z2663 52),Z7347,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4020 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z4666,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z5480,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2998,(R (R Z7679 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),Z4182,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R Z4804 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2255 108),Z5852,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3268⟩,⟨⟨(R Z723 u80 80),Z4350,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1544,Z5082,Z1544,Z1544⟩,⟨Z2406,Z6953,Z2406,Z2406⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u116 116),Z4556,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1813,Z5372,Z1813,Z1813⟩,⟨(R u120 Z2833 120),(R (R (R (R Z7408 u16 16) u54 54) u80 80) u118 118),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u104 Z398 104),Z4060,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u120 Z1237 120),Z4706,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2047 104) 120),Z5596,(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z611 108),Z4224,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1470 u25 25),(R Z4846 u8 8),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2271 108),(R (R Z6761 u54 54) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u120 Z3301 120)⟩,⟨⟨Z776,Z4396,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5101,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R (R Z7079 u16 16) u54 54) u80 80) u118 118),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z916,Z4448,Z916,Z916⟩,⟨Z1628,Z5166,Z1628,Z1628⟩,⟨Z2541,(R (R Z7201 u16 16) u80 80),Z2541,Z2541⟩⟩,⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1109,Z4598,Z1109,Z1109⟩,⟨(R u37 Z1880 37),Z5410,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),(R (R Z7451 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z486,Z4116,Z486,Z486⟩,⟨Z1350,(R Z4759 u8 8),Z1350,Z1350⟩,⟨(R Z2140 u44 44),Z5736,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3203⟩,⟨⟨Z670,Z4276,Z670,Z670⟩,⟨Z1512,(R Z4888 u8 8),Z1512,Z1512⟩,⟨Z2341,(R (R Z6853 u54 54) u118 118),Z2341,Z2341⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4486,Z936,Z936⟩,⟨(R Z1658 u80 80),Z5214,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7295 u16 16) u80 80),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z289,(R Z3996 u8 8),Z289,Z289⟩,⟨(R u21 Z1164 21),Z4638,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1902 101),Z5462,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2955 57),Z7516,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,⟨(R u91 Z1388 91),(R Z4788 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5780,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3245⟩,⟨⟨Z704,Z4318,Z704,Z704⟩,⟨Z1532,Z5065,Z1532,Z1532⟩,⟨Z2376,Z6927,Z2376,Z2376⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1001,Z4528,Z1001,Z1001⟩,⟨Z1761,Z5330,Z1761,Z1761⟩,⟨(R (R u52 Z2673 52) u56 56),Z7357,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨Z348,(R Z4028 u8 8),Z348,Z348⟩,⟨Z1212,Z4674,Z1212,Z1212⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5492,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u108 Z3094 108),Z7739,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z567,Z4190,Z567,Z567⟩,⟨(R u91 Z1423 91),(R Z4808 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2259 108),Z5872,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3276⟩,⟨⟨(R Z747 u16 16),Z4366,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1548,Z5087,Z1548,Z1548⟩,⟨Z2420,Z6986,Z2420,Z2420⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u21 Z1043 21),Z4564,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u52 Z1821 52),Z5377,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u120 Z2838 120),(R (R Z7424 u16 16) u80 80),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4078,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u120 Z1242 120),Z4726,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5606,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R u121 Z3150 121)⟩,⟨⟨Z621,Z4232,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4856 u8 8),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2275 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3306⟩,⟨⟨(R u65 Z866 65),Z4410,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5128,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 Z2463 104),(R (R Z7134 u54 54) u118 118),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4422,Z898,Z898⟩,⟨(R u91 Z1591 91),Z5137,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u104 Z2475 104),Z7182,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z164 u8 8),Z3862,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4578,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z5388,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2852,(R (R Z7432 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z455 u89 89),Z4088,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u120 Z1247 120),(R Z4735 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u57 Z2067 57),Z5661,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z643 u5 5),Z4250,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,(R Z4866 u8 8),Z1501,Z1501⟩,⟨(R u101 Z2304 101),(R (R Z6791 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z4462,Z924,Z924⟩,⟨Z1634,Z5177,Z1634,Z1634⟩,⟨Z2587,(R (R Z7212 u54 54) u118 118),Z2587,Z2587⟩⟩,⟨⟨Z192,(R Z3974 u8 8),Z192,Z192⟩,⟨Z1138,Z4612,Z1138,Z1138⟩,⟨(R u101 Z1890 101),Z5431,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2942 121),(R (R Z7474 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,⟨(R Z1356 u89 89),(R Z4766 u8 8),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2150,Z5754,Z2150,Z2150⟩,(R Z3209 u118 118)⟩,⟨⟨Z679,Z4288,Z679,Z679⟩,⟨Z1517,(R Z4895 u8 8),Z1517,Z1517⟩,⟨(R Z2353 u38 38),Z6889,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),Z4502,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5276,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2650 52),(R (R Z7302 u16 16) u80 80),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z298,(R Z4006 u8 8),Z298,Z298⟩,⟨Z1194,Z4648,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5470,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2976 121),(R (R Z7554 u54 54) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),(R Z4794 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z5796,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z715,Z4328,Z715,Z715⟩,⟨Z1537,Z5073,Z1537,Z1537⟩,⟨Z2381,(R (R Z6937 u16 16) u80 80),Z2381,Z2381⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z4542,Z1016,Z1016⟩,⟨Z1787,Z5361,Z1787,Z1787⟩,⟨(R (R Z2748 u85 85) u118 118),(R (R Z7395 u54 54) u118 118),(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4042 u8 8),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1230,Z4688,Z1230,Z1230⟩,⟨(R u101 Z1996 101),Z5507,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z3110 57),(R (R Z7788 u54 54) u118 118),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4208,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),(R Z4826 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2264 108),Z6748,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u120 Z3292 120)⟩,⟨⟨Z768,Z4378,Z768,Z768⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨Z2430,(R (R Z7028 u54 54) u118 118),Z2430,Z2430⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3602,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,Z4430,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5152,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R (R Z7191 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R u21 Z1096 21),Z4586,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u108 Z1853 108),Z5401,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R (R (R Z7441 u16 16) u54 54) u80 80) u118 118),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,⟨Z1324,(R Z4750 u8 8),Z1324,Z1324⟩,⟨(R u121 Z2102 121),Z5696,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3184 u54 54)⟩,⟨⟨Z648,Z4258,Z648,Z648⟩,⟨Z1505,(R Z4875 u8 8),Z1505,Z1505⟩,⟨(R u101 Z2313 101),Z6800,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z4470,Z929,Z929⟩,⟨Z1647,Z5182,Z1647,Z1647⟩,⟨(R Z2591 u116 116),(R (R Z7262 u54 54) u118 118),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3982 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4620,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1894 101),Z5445,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7480 u16 16) u54 54) u80 80) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,Z4138,Z501,Z501⟩,⟨(R u27 Z1365 27),(R Z4777 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z5767,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3232 u59 59)⟩,⟨⟨Z689,Z4296,Z689,Z689⟩,⟨Z1524,(R Z4903 u8 8),Z1524,Z1524⟩,⟨Z2362,Z6903,Z2362,Z2362⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z977 91),Z4514,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1734 u38 38),Z5319,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2657 52),(R (R Z7317 u54 54) u118 118),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4014 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1198 u85 85),Z4656,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1958,Z5474,Z1958,Z1958⟩,⟨(R u121 Z2980 121),(R (R Z7649 u54 54) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4172,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),(R Z4801 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2252 108),Z5841,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3264⟩,⟨⟨(R Z719 u80 80),Z4342,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1541,Z5079,Z1541,Z1541⟩,⟨Z2392,(R (R Z6944 u16 16) u80 80),Z2392,Z2392⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z4550,Z1029,Z1029⟩,⟨Z1801,Z5366,Z1801,Z1801⟩,⟨(R Z2829 u56 56),(R (R Z7402 u16 16) u80 80),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z391,Z4050,Z391,Z391⟩,⟨(R u120 Z1234 120),Z4700,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u101 Z2000 101),Z5578,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z3136 121),(R (R Z7840 u54 54) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z605,Z4218,Z605,Z605⟩,⟨Z1447,(R Z4838 u8 8),Z1447,Z1447⟩,⟨(R u108 Z2268 108),Z6755,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u120 Z3298 120)⟩,⟨⟨(R Z773 u80 80),Z4388,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1560 27),Z5097,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z7066,Z2434,Z2434⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z4442,Z910,Z910⟩,⟨Z1617,Z5159,Z1617,Z1617⟩,⟨(R u121 Z2529 121),(R (R Z7197 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R u21 Z1101 21),Z4592,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5406,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2917 57),(R (R Z7447 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z480,Z4110,Z480,Z480⟩,⟨(R Z1332 u25 25),(R Z4754 u8 8),(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2135,Z5715,Z2135,Z2135⟩,Z3196⟩,⟨⟨Z666,Z4270,Z666,Z666⟩,⟨Z1509,(R Z4884 u8 8),Z1509,Z1509⟩,⟨(R u101 Z2322 101),(R (R Z6845 u54 54) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,Z4478,Z933,Z933⟩,⟨(R Z1655 u80 80),Z5191,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2632,(R (R Z7290 u54 54) u118 118),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3990 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),Z4628,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),Z5453,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2952 57),(R (R (R (R Z7487 u16 16) u54 54) u80 80) u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z507,Z4146,Z507,Z507⟩,⟨(R u91 Z1380 91),(R Z4784 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2170,Z5774,Z2170,Z2170⟩,Z3239⟩,⟨⟨(R Z695 u16 16),Z4308,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1529,Z5020,Z1529,Z1529⟩,⟨Z2370,(R (R Z6917 u16 16) u80 80),Z2370,Z2370⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,Z4522,Z985,Z985⟩,⟨Z1752,Z5324,Z1752,Z1752⟩,⟨(R u52 Z2667 52),Z7348,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z334,(R Z4022 u8 8),Z334,Z334⟩,⟨Z1202,Z4668,Z1202,Z1202⟩,⟨(R u37 Z1972 37),Z5481,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3052,(R (R Z7685 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z557 91),Z4184,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),(R Z4805 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2256 108),Z5854,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3270⟩,⟨⟨Z724,Z4358,Z724,Z724⟩,⟨Z1545,Z5083,Z1545,Z1545⟩,⟨Z2414,(R (R Z6956 u54 54) u118 118),Z2414,Z2414⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1039 u116 116),Z4558,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1814,Z5373,Z1814,Z1814⟩,⟨(R u120 Z2834 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4062,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1238,Z4708,Z1238,Z1238⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5600,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z612 u80 80),Z4226,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1476,(R Z4847 u8 8),Z1476,Z1476⟩,⟨(R u108 Z2272 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3303⟩,⟨⟨(R u1 Z833 1),Z4398,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),Z5105,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R Z7081 u16 16) u80 80),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z918,Z4450,Z918,Z918⟩,⟨(R Z1629 u16 16),Z5169,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2544 52),Z7204,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1112,Z4600,Z1112,Z1112⟩,⟨(R u37 Z1883 37),Z5411,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2932 121),(R (R Z7452 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,⟨Z1351,(R Z4761 u8 8),Z1351,Z1351⟩,⟨(R Z2143 u44 44),Z5737,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R Z3205 u118 118)⟩,⟨⟨Z671,Z4278,Z671,Z671⟩,⟨Z1513,(R Z4889 u8 8),Z1513,Z1513⟩,⟨Z2342,Z6854,Z2342,Z2342⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),Z4488,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5215,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7296 u16 16) u80 80),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z294,(R Z3998 u8 8),Z294,Z294⟩,⟨Z1180,Z4640,Z1180,Z1180⟩,⟨(R u101 Z1903 101),Z5463,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2956 57),(R (R Z7519 u54 54) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z511,Z4154,Z511,Z511⟩,⟨(R u91 Z1390 91),(R Z4789 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2197 108),Z5782,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3247⟩,⟨⟨Z705,Z4320,Z705,Z705⟩,⟨Z1533,Z5066,Z1533,Z1533⟩,⟨Z2377,Z6931,Z2377,Z2377⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u52 Z1002 52),Z4530,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1762,Z5334,Z1762,Z1762⟩,⟨Z2700,Z7364,Z2700,Z2700⟩⟩,⟨⟨Z349,(R Z4030 u8 8),Z349,Z349⟩,⟨(R Z1222 u8 8),Z4676,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5493,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u108 Z3097 108),(R (R Z7756 u54 54) u118 118),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z579,Z4194,Z579,Z579⟩,⟨(R u91 Z1424 91),(R Z4810 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2260 108),Z6725,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3277⟩,⟨⟨Z761,Z4370,Z761,Z761⟩,⟨Z1549,Z5088,Z1549,Z1549⟩,⟨Z2421,(R (R Z7006 u54 54) u118 118),Z2421,Z2421⟩,Z3519⟩⟩,⟨⟨⟨Z149,Z3858,Z149,Z149⟩,⟨(R u21 Z1044 21),Z4566,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1822,Z5379,Z1822,Z1822⟩,⟨(R u120 Z2839 120),(R (R Z7425 u16 16) u80 80),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1243 120),Z4728,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u104 Z2055 104),Z5607,(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z3155⟩,⟨⟨Z622,Z4234,Z622,Z622⟩,⟨(R Z1496 u89 89),(R Z4857 u8 8),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2276,(R (R Z6783 u16 16) u80 80),Z2276,Z2276⟩,(R u120 Z3307 120)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4412,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1584 91),Z5131,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7136,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,Z4424,Z901,Z901⟩,⟨(R u91 Z1592 91),Z5148,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z7185 u54 54) u118 118),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R Z166 u8 8),Z3863,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4580,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1848,Z5397,Z1848,Z1848⟩,⟨Z2858,(R (R Z7433 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,⟨Z1248,(R Z4736 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2093 121),Z5671,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3181⟩,⟨⟨(R Z644 u5 5),Z4252,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R Z4867 u8 8),Z1502,Z1502⟩,⟨(R u101 Z2307 101),(R (R Z6792 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,Z4464,Z926,Z926⟩,⟨Z1636,Z5178,Z1636,Z1636⟩,⟨(R (R Z2588 u116 116) u118 118),(R (R Z7235 u54 54) u118 118),(R (R Z2588 u116 116) u118 118),(R (R Z2588 u116 116) u118 118)⟩⟩,⟨⟨Z193,(R Z3976 u8 8),Z193,Z193⟩,⟨(R Z1142 u85 85),Z4614,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1891 101),Z5432,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7476 u16 16) u54 54) u80 80) u118 118),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,⟨(R Z1357 u89 89),(R Z4767 u8 8),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2154 108),Z5758,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R Z3210 u118 118)⟩,⟨⟨Z680,Z4290,Z680,Z680⟩,⟨Z1518,(R Z4897 u8 8),Z1518,Z1518⟩,⟨(R Z2354 u38 38),Z6900,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z970 91),Z4504,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5315,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2651 52),(R (R (R (R Z7304 u16 16) u54 54) u80 80) u118 118),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z300,(R Z4008 u8 8),Z300,Z300⟩,⟨(R Z1195 u85 85),Z4650,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),Z5471,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2977 121),(R (R Z7564 u54 54) u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4166,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),(R Z4796 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2222 u123 123),Z5797,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R Z3260 u123 123)⟩,⟨⟨Z716,Z4330,Z716,Z716⟩,⟨Z1538,Z5074,Z1538,Z1538⟩,⟨Z2382,(R (R Z6940 u16 16) u80 80),Z2382,Z2382⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4544,Z1018,Z1018⟩,⟨Z1788,Z5363,Z1788,Z1788⟩,⟨Z2806,(R (R Z7396 u54 54) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z385,(R Z4044 u8 8),Z385,Z385⟩,⟨(R u120 Z1231 120),Z4690,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z1997 101),Z5508,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z3112 57),(R (R Z7794 u54 54) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4210,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),(R Z4827 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2265 108),(R (R Z6749 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3294⟩,⟨⟨Z770,Z4382,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5093,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,(R (R Z7035 u54 54) u118 118),Z2431,Z2431⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3603,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4432,Z907,Z907⟩,⟨Z1603,Z5154,Z1603,Z1603⟩,⟨(R u121 Z2519 121),(R (R Z7192 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨(R u21 Z1097 21),Z4587,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5402,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7442 u16 16) u80 80),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨(R Z1329 u25 25),(R Z4751 u8 8),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u121 Z2106 121),Z5700,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3187⟩,⟨⟨Z650,Z4262,Z650,Z650⟩,⟨Z1506,(R Z4876 u8 8),Z1506,Z1506⟩,⟨(R u101 Z2316 101),(R (R Z6803 u54 54) u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4472,Z930,Z930⟩,⟨Z1650,Z5184,Z1650,Z1650⟩,⟨(R (R Z2593 u116 116) u118 118),Z7263,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z247,(R Z3984 u8 8),Z247,Z247⟩,⟨(R (R Z1146 u85 85) u118 118),Z4622,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1895 101),Z5448,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2949 57),(R (R Z7481 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,Z4140,Z504,Z504⟩,⟨(R u27 Z1372 27),(R Z4781 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2158 108),Z5771,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z690,Z4302,Z690,Z690⟩,⟨Z1525,Z4906,Z1525,Z1525⟩,⟨Z2365,Z6906,Z2365,Z2365⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z979 91),Z4516,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1735 u38 38),Z5320,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2661 52),(R (R Z7340 u54 54) u118 118),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4016 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1199,Z4662,Z1199,Z1199⟩,⟨(R u37 Z1969 37),Z5478,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2981 121),(R (R Z7657 u54 54) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4178,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),(R Z4802 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2253 108),Z5850,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3265⟩,⟨⟨(R Z720 u80 80),Z4346,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1542,Z5080,Z1542,Z1542⟩,⟨Z2398,(R (R Z6945 u16 16) u80 80),Z2398,Z2398⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,Z4552,Z1036,Z1036⟩,⟨Z1811,Z5370,Z1811,Z1811⟩,⟨(R Z2830 u56 56),(R (R Z7405 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u104 Z392 104),Z4054,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1235,Z4702,Z1235,Z1235⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5587,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z3137 121),(R (R Z7846 u54 54) u118 118),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4220,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1455 21),(R Z4842 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2269 108),Z6758,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u120 Z3299 120)⟩,⟨⟨(R Z774 u80 80),Z4390,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1564 27),Z5099,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,(R (R Z7070 u16 16) u80 80),Z2435,Z2435⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4444,Z911,Z911⟩,⟨Z1621,Z5162,Z1621,Z1621⟩,⟨(R u121 Z2532 121),(R (R (R (R Z7199 u16 16) u54 54) u80 80) u118 118),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R u21 Z1103 21),Z4594,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1878 37),Z5407,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2924 57),(R (R Z7448 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,⟨Z1345,(R Z4757 u8 8),Z1345,Z1345⟩,⟨(R Z2138 u44 44),Z5716,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3197⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨Z1510,(R Z4886 u8 8),Z1510,Z1510⟩,⟨Z2325,Z6850,Z2325,Z2325⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z4480,Z934,Z934⟩,⟨(R Z1656 u80 80),Z5193,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2639,(R (R Z7291 u54 54) u118 118),Z2639,Z2639⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z3992 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1152 21),Z4630,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1899 101),Z5454,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2953 57),Z7506,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z508,Z4148,Z508,Z508⟩,⟨(R u91 Z1381 91),(R Z4786 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5776,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3240⟩,⟨⟨Z702,Z4310,Z702,Z702⟩,⟨Z1530,Z5057,Z1530,Z1530⟩,⟨Z2371,Z6921,Z2371,Z2371⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z4524,Z989,Z989⟩,⟨Z1759,Z5325,Z1759,Z1759⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z7350 u54 54) u118 118),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨Z343,(R Z4024 u8 8),Z343,Z343⟩,⟨Z1203,Z4670,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z5485,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7699,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R u91 Z558 91),Z4186,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R Z4806 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2257 108),Z5855,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3271⟩,⟨⟨Z739,Z4360,Z739,Z739⟩,⟨Z1546,Z5085,Z1546,Z1546⟩,⟨Z2415,Z6976,Z2415,Z2415⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z4560,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1817,Z5375,Z1817,Z1817⟩,⟨(R u120 Z2836 120),(R (R Z7410 u16 16) u80 80),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,⟨(R u120 Z1240 120),Z4722,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5601,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R u121 Z3144 121)⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1483,(R Z4849 u8 8),Z1483,Z1483⟩,⟨(R u108 Z2273 108),Z6773,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4400,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1571 27),Z5109,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z7092 u54 54) u118 118),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4452,Z920,Z920⟩,⟨(R Z1630 u16 16),Z5171,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2555 52),Z7205,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨Z189,Z3883,Z189,Z189⟩,⟨Z1132,Z4602,Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z5415,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),(R (R Z7455 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,⟨Z1353,(R Z4762 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2144 108),Z5750,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3206 u118 118)⟩,⟨⟨Z676,Z4280,Z676,Z676⟩,⟨Z1514,(R Z4891 u8 8),Z1514,Z1514⟩,⟨Z2345,(R (R Z6871 u54 54) u118 118),Z2345,Z2345⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),Z4490,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5219,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7297 u16 16) u80 80),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z295,(R Z4000 u8 8),Z295,Z295⟩,⟨Z1182,Z4642,Z1182,Z1182⟩,⟨(R u101 Z1904 101),Z5465,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2973 121),Z7525,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4790 u8 8),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2198 108),Z5786,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3251⟩,⟨⟨Z706,Z4322,Z706,Z706⟩,⟨Z1534,Z5067,Z1534,Z1534⟩,⟨Z2378,(R (R Z6934 u16 16) u80 80),Z2378,Z2378⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1005 52),Z4532,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1763,Z5335,Z1763,Z1763⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7367 u54 54) u118 118),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z350,(R Z4032 u8 8),Z350,Z350⟩,⟨(R (R Z1224 u8 8) u56 56),Z4682,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5494,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7762,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4198,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),(R Z4811 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2261 108),Z6731,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3280⟩,⟨⟨Z764,Z4372,Z764,Z764⟩,⟨Z1550,Z5089,Z1550,Z1550⟩,⟨Z2424,Z7022,Z2424,Z2424⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R u21 Z1047 21),Z4568,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u52 Z1828 52),Z5380,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2840 120),(R (R Z7428 u16 16) u80 80),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1244,Z4730,Z1244,Z1244⟩,⟨(R u120 (R u104 Z2056 104) 120),Z5616,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,Z3158⟩,⟨⟨(R Z639 u5 5),Z4242,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z4858 u8 8),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z6787 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u120 Z3308 120)⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5132,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2467 108),(R (R Z7173 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29259 ok29259)
