import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s11147 : Store4 := (node (node (node (node (node (lf 57349) (lf 9002857884217955877012) (lf 3293455) (lf 57349)) (node (lf 14161240211) (lf 663623) (lf 3391869) (lf 14161240211)) (node (lf 121508719730843) (lf 141302345474209) (lf 666607517010395144) (lf 121508719730843)) (node (lf 1417261) (lf 16712114389) (lf 84668704227354) (lf 1417261))) (node (node (lf 1335443) (lf 12953526441) (lf 3326245) (lf 1335443)) (node (lf 88520954912905) (lf 7852499029) (lf 139648580960286) (lf 88520954912905)) (node (lf 88521357615255) (lf 136904835915945) (lf 90169349013516) (lf 88521357615255)) (node (lf 33538124849165) (lf 8389615675) (lf 90166262366244) (lf 33538124849165))) (node (node (lf 1006706695) (lf 4362592303) (lf 3195211) (lf 1006706695)) (node (lf 102265185861787) (lf 6241869851) (lf 139654083887216) (lf 102265185861787)) (node (lf 1351717) (lf 139654084739246) (lf 84667764260878) (lf 1351717)) (node (lf 1062952877965025420) (lf 9445872513900345131196) (lf 14764703824) (lf 1062952877965025420))) (node (node (lf 147337511018500) (lf 96718788228421268288241712) (lf 3514795) (lf 147337511018500)) (node (lf 51129505521677) (lf 6510338141) (lf 8855392013067104190508) (lf 51129505521677)) (node (lf 57727649128485) (lf 17248952497) (lf 9932685332) (lf 57727649128485)) (node (lf 106114751766697) (lf 3195139) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 155655) (lf 1515671) (lf 3162395) (lf 155655)) (node (lf 83418980840616371454885892) (lf 860241) (lf 16107044931) (lf 83418980840616371454885892)) (node (lf 103914654638221) (lf 140752589652128) (lf 9127460872) (lf 103914654638221)) (node (lf 7315267629) (lf 16443416757) (lf 10738073632) (lf 7315267629))) (node (node (lf 1409359877) (lf 4094124059) (lf 3309867) (lf 1409359877)) (node (lf 720660063086346376) (lf 134154714497172) (lf 131952938975276) (lf 720660063086346376)) (node (lf 104464343359638) (lf 8255283307) (lf 792710505600253964) (lf 104464343359638)) (node (lf 97318390243469) (lf 2072701) (lf 140749300564016) (lf 97318390243469))) (node (node (lf 10134560903) (lf 17114341567) (lf 3178833) (lf 10134560903)) (node (lf 18143888236557) (lf 12839492374438441861204) (lf 6641602569237720039448) (lf 18143888236557)) (node (lf 95119098552483) (lf 70926084186161) (lf 96762392346638) (lf 95119098552483)) (node (lf 3288719375) (lf 2105473) (lf 17180917840) (lf 3288719375))) (node (node (lf 10470137988) (lf 106115557105825) (lf 3260781) (lf 10470137988)) (node (lf 51131384569877) (lf 8657838175) (lf 98417297195044) (lf 51131384569877)) (node (lf 97318121808009) (lf 958563) (lf 87971265249306) (lf 97318121808009)) (node (lf 1080969475564863656) (lf 3383707) (lf 1080969475564863656) (lf 1080969475564863656)))) (node (node (node (lf 548883) (lf 1368215) (lf 3293467) (lf 548883)) (node (lf 14429659287) (lf 876611) (lf 136349911810076) (lf 14429659287)) (node (lf 121506572181645) (lf 13134568226422340206628) (lf 74772159971336) (lf 121506572181645)) (node (lf 4094009357) (lf 2089207) (lf 87967239110688) (lf 4094009357))) (node (node (lf 2483200005) (lf 1126004373065261234) (lf 3309873) (lf 2483200005)) (node (lf 50031738724379) (lf 16510541974) (lf 125357211287616) (lf 50031738724379)) (node (lf 10625756967207516209176) (lf 1941613) (lf 140746884644876) (lf 10625756967207516209176)) (node (lf 130304007577741) (lf 114852675792889672658288700) (lf 129754989428796) (lf 130304007577741))) (node (node (lf 9740061028098481635332) (lf 12819226783) (lf 3195229) (lf 9740061028098481635332)) (node (lf 33537051025429) (lf 139103322218709) (lf 9297933715856727310360) (lf 33537051025429)) (node (lf 8412526040113757855906) (lf 70926083956785) (lf 770062) (lf 8412526040113757855906)) (node (lf 1450033) (lf 70926889590849) (lf 1153042459476590672) (lf 1450033))) (node (node (lf 148436083138566) (lf 141300197630113) (lf 3408241) (lf 148436083138566)) (node (lf 88521223397517) (lf 6510321745) (lf 974918) (lf 88521223397517)) (node (lf 101716705222793) (lf 2007251) (lf 792718202181648410) (lf 101716705222793)) (node (lf 1466515) (lf 3244301) (lf 1466515) (lf 1466515)))) (node (node (node (lf 1204357) (lf 4362543145) (lf 3211553) (lf 1204357)) (node (lf 2214797333) (lf 14430150867) (lf 123155906297886) (lf 2214797333)) (node (lf 52229017165851) (lf 1892455) (lf 76971182768140) (lf 52229017165851)) (node (lf 26941055082509) (lf 141303956185273) (lf 11006509092) (lf 26941055082509))) (node (node (lf 10000375941) (lf 106115557187757) (lf 3350935) (lf 10000375941)) (node (lf 10404369013426366930962) (lf 991317) (lf 131956428636256) (lf 10404369013426366930962)) (node (lf 1008911880453062808) (lf 1135039063399366828) (lf 1152998479011381260) (lf 1008911880453062808)) (node (lf 130304812884109) (lf 141304224653501) (lf 770118) (lf 130304812884109))) (node (node (lf 756688309476966532) (lf 35738221944865) (lf 3211615) (lf 756688309476966532)) (node (lf 51131384569883) (lf 138553297895580) (lf 7896017197248293535772) (lf 51131384569883)) (node (lf 3154452519) (lf 17248952557) (lf 87970862596116) (lf 3154452519)) (node (lf 62126769446953) (lf 141304224686305) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1204243) (lf 9445602264933327044768) (lf 3424633) (lf 1204243)) (node (lf 103914386186389) (lf 53332555735073) (lf 12013142086) (lf 103914386186389)) (node (lf 1342104577880981538) (lf 1728691) (lf 10335535130) (lf 1342104577880981538)) (node (lf 103915996881045) (lf 3162383) (lf 103915996881045) (lf 103915996881045))))) (node (node (node (node (lf 155653) (lf 93696104730989123072213014) (lf 3326223) (lf 155653)) (node (lf 29138736029715) (lf 5436399625) (lf 3416479) (lf 29138736029715)) (node (lf 88521223348365) (lf 17181712604) (lf 90169080578056) (lf 88521223348365)) (node (lf 3288703013) (lf 16712114357) (lf 738678305187987488) (lf 3288703013))) (node (node (lf 89070240841860) (lf 16711688377) (lf 3375401) (lf 89070240841860)) (node (lf 101715631349909) (lf 6241820693) (lf 95668786282536) (lf 101715631349909)) (node (lf 105014166282395) (lf 9150666052579048063144) (lf 738667309400621068) (lf 105014166282395)) (node (lf 59926403915789) (lf 17114833147) (lf 103365904662576) (lf 59926403915789))) (node (node (lf 1543626759) (lf 8523341871) (lf 3260747) (lf 1543626759)) (node (lf 102265051635858) (lf 6376087579) (lf 139654620758136) (lf 102265051635858)) (node (lf 88253503491431971867082756) (lf 1974385) (lf 10737680398) (lf 88253503491431971867082756)) (node (lf 1062952877763625100) (lf 2089087) (lf 770128) (lf 1062952877763625100))) (node (node (lf 147337511141389) (lf 106115691421857) (lf 3391845) (lf 147337511141389)) (node (lf 51131384602653) (lf 53332690051153) (lf 8855401020266358947884) (lf 51131384602653)) (node (lf 89464347826477860678582280) (lf 141303419347177) (lf 9932767252) (lf 89464347826477860678582280)) (node (lf 864788446912544936) (lf 3227907) (lf 864788446912544936) (lf 864788446912544936)))) (node (node (node (lf 286727) (lf 1564839) (lf 3195163) (lf 286727)) (node (lf 6641530511650192507012) (lf 663561) (lf 774702703288090648) (lf 6641530511650192507012)) (node (lf 121506840682637) (lf 126459139874978) (lf 127552476479496) (lf 121506840682637)) (node (lf 4094009381) (lf 991351) (lf 120957017227296) (lf 4094009381))) (node (node (lf 2483101701) (lf 94905178124558541550665754) (lf 3326251) (lf 2483101701)) (node (lf 828750302635278484) (lf 134155184283796) (lf 105564793733166) (lf 828750302635278484)) (node (lf 1318945) (lf 893035) (lf 846753700457709580) (lf 1318945)) (node (lf 130304007577765) (lf 70926889492573) (lf 96763332132912) (lf 130304007577765))) (node (node (lf 11208302727) (lf 12819325103) (lf 3211601) (lf 11208302727)) (node (lf 33537319477275) (lf 12839366271999406669852) (lf 7084324427007554584600) (lf 33537319477275)) (node (lf 99517413499043) (lf 62129722499121) (lf 12616957966) (lf 99517413499043)) (node (lf 11879702695) (lf 70927023808625) (lf 129757942218856) (lf 11879702695))) (node (node (lf 11543879812) (lf 141300197728433) (lf 3309933) (lf 11543879812)) (node (lf 51131384569869) (lf 6510338081) (lf 135800692539428) (lf 51131384569869)) (node (lf 128104984289445) (lf 111830139851395718072385586) (lf 720660608143589402) (lf 128104984289445)) (node (lf 483379) (lf 3178761) (lf 483379) (lf 483379)))) (node (node (node (lf 548899) (lf 2023591) (lf 3326235) (lf 548899)) (node (lf 10671546503) (lf 876635) (lf 138548935098396) (lf 10671546503)) (node (lf 121508719730829) (lf 13134604257418583777316) (lf 74773099577352) (lf 121508719730829)) (node (lf 7315365933) (lf 2023655) (lf 1153009474127659040) (lf 7315365933))) (node (node (lf 9463472261) (lf 1548349) (lf 3359031) (lf 9463472261)) (node (lf 10404224882845128286226) (lf 712789) (lf 131954281152576) (lf 10404224882845128286226)) (node (lf 123708011454621) (lf 13429734148749317144620) (lf 76972122750988) (lf 123708011454621)) (node (lf 103915460010125) (lf 139105067180253) (lf 140750105870396) (lf 103915460010125))) (node (node (lf 756688309476966532) (lf 1581121) (lf 3277149) (lf 756688309476966532)) (node (lf 51129237069845) (lf 123160135106716) (lf 8265096191712208519192) (lf 51129237069845)) (node (lf 8412490009117514285188) (lf 13577380161132188991568) (lf 17180917774) (lf 8412490009117514285188)) (node (lf 35737416622121) (lf 70926621089889) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 148437156880390) (lf 7121298999747529801888) (lf 3441009) (lf 148437156880390)) (node (lf 103914654638235) (lf 8657838173) (lf 2023494) (lf 103914654638235)) (node (lf 128104984289417) (lf 2007219) (lf 103364428267546) (lf 128104984289417)) (node (lf 33538661720085) (lf 3260685) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 1335429) (lf 8120705081) (lf 3277089) (lf 1335429)) (node (lf 2214797321) (lf 14295916691) (lf 131951999451166) (lf 2214797321)) (node (lf 18144022421519) (lf 15638257891) (lf 666609715362562060) (lf 18144022421519)) (node (lf 59926672416805) (lf 1153058410315284664) (lf 140748495257636) (lf 59926672416805))) (node (node (lf 11074117765) (lf 103916399665325) (lf 3440961) (lf 11074117765)) (node (lf 10404369013426501148690) (lf 696345) (lf 136354475212896) (lf 10404369013426501148690)) (node (lf 303139) (lf 131957302001836) (lf 9932275726) (lf 303139)) (node (lf 846773498580074636) (lf 141304224522429) (lf 15570108486) (lf 846773498580074636))) (node (node (lf 92369178402950) (lf 70922862567473) (lf 3277151) (lf 92369178402950)) (node (lf 18143888187405) (lf 12913288357932669026390) (lf 8264916051025648255006) (lf 18143888187405)) (node (lf 11745435815) (lf 16175177905) (lf 738671708118220820) (lf 11745435815)) (node (lf 11216124826914795126824) (lf 141303956250849) (lf 11216124826914795126824) (lf 11216124826914795126824))) (node (node (lf 1812111379) (lf 9445602263833815416992) (lf 3449251) (lf 1812111379)) (node (lf 121506572230805) (lf 6510223393) (lf 76974940848136) (lf 121506572230805)) (node (lf 1342130966160048162) (lf 9224480056518695862450) (lf 140747824168986) (lf 1342130966160048162)) (node (lf 9002857885867424759972) (lf 3211535) (lf 9002857885867424759972) (lf 9002857885867424759972))))) (node (node (node (node (lf 286725) (lf 1564857) (lf 3178773) (lf 286725)) (node (lf 29139004465171) (lf 860231) (lf 3408255) (lf 29139004465171)) (node (lf 103914654638229) (lf 15101296800) (lf 792708306576998408) (lf 103914654638229)) (node (lf 4094042157) (lf 16980549845) (lf 792721500716531744) (lf 4094042157))) (node (node (lf 1089541) (lf 16711622809) (lf 3162411) (lf 1089541)) (node (lf 101715094446217) (lf 134155184283858) (lf 105564391079976) (lf 101715094446217)) (node (lf 87971601793174) (lf 1117024664621465768) (lf 738667310071709708) (lf 87971601793174)) (node (lf 59927477723149) (lf 16980598971) (lf 11811733552) (lf 59927477723149))) (node (node (lf 2617368583) (lf 12953575599) (lf 3293515) (lf 2617368583)) (node (lf 1286173) (lf 1810525) (lf 6346382606463792283672) (lf 1286173)) (node (lf 88255274378863047984037892) (lf 70926084186217) (lf 87966299193358) (lf 88255274378863047984037892)) (node (lf 1433647) (lf 14093889002893577470014) (lf 15570108496) (lf 1433647))) (node (node (lf 1206988891270258692) (lf 106115691323553) (lf 3178861) (lf 1206988891270258692)) (node (lf 33537050976269) (lf 53332690051105) (lf 8855446056262632734764) (lf 33537050976269)) (node (lf 97318121824393) (lf 132507057856689) (lf 129752305074196) (lf 97318121824393)) (node (lf 8855301943827497320616) (lf 3293443) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 548871) (lf 1564823) (lf 3244315) (lf 548871)) (node (lf 7822122132367603810436) (lf 860169) (lf 116558702215196) (lf 7822122132367603810436)) (node (lf 121508719763613) (lf 1876069) (lf 129751499767816) (lf 121508719763613)) (node (lf 3020201997) (lf 1040503) (lf 10738188320) (lf 3020201997))) (node (node (lf 1409392645) (lf 105016045559963) (lf 3178801) (lf 1409392645)) (node (lf 828746454143238280) (lf 6376054855) (lf 131953073193006) (lf 828746454143238280)) (node (lf 10625756950164884652056) (lf 876643) (lf 9395814412) (lf 10625756950164884652056)) (node (lf 103915728511117) (lf 70926889492541) (lf 12617039932) (lf 103915728511117))) (node (node (lf 91269532549255) (lf 12819325087) (lf 3342673) (lf 91269532549255)) (node (lf 51129505521691) (lf 12839492374438441861148) (lf 8855211858086892765208) (lf 51129505521691)) (node (lf 99517413531813) (lf 70926084153425) (lf 573454) (lf 99517413531813)) (node (lf 12819243183) (lf 70927023808609) (lf 120952453726278) (lf 12819243183))) (node (node (lf 11544002701) (lf 141300197728417) (lf 3342701) (lf 11544002701)) (node (lf 85837127663781805736280084) (lf 70925010329681) (lf 573491) (lf 85837127663781805736280084)) (node (lf 128105521160357) (lf 2023669) (lf 738675006653104154) (lf 128105521160357)) (node (lf 1482931) (lf 3178765) (lf 1482931) (lf 1482931)))) (node (node (node (lf 9518817198302440767492) (lf 2023575) (lf 3490077) (lf 9518817198302440767492)) (node (lf 1253401) (lf 181426532859970) (lf 94568603549726) (lf 1253401)) (node (lf 1302559) (lf 128108474425509) (lf 9395355660) (lf 1302559)) (node (lf 7315234829) (lf 2023639) (lf 846766894597242916) (lf 7315234829))) (node (node (lf 10000343173) (lf 68723839311931) (lf 3424567) (lf 10000343173)) (node (lf 10404368998033204142098) (lf 794711) (lf 136352327729216) (lf 10404368998033204142098)) (node (lf 864779649745649816) (lf 13429788193594314407980) (lf 1044912086343794700) (lf 864779649745649816)) (node (lf 130304812884133) (lf 141304224719069) (lf 655430) (lf 130304812884133))) (node (node (lf 83572078723204) (lf 35738356162593) (lf 3342685) (lf 83572078723204)) (node (lf 33537051025421) (lf 1135030266232471708) (lf 8264916049926136627228) (lf 33537051025421)) (node (lf 8412526037914533249156) (lf 13577380161132188991536) (lf 6308888590) (lf 8412526037914533249156)) (node (lf 62125695688745) (lf 141304358904033) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 148437157003279) (lf 9445602264933595545776) (lf 3424627) (lf 148437157003279)) (node (lf 121506840682651) (lf 6510321697) (lf 1466448) (lf 121506840682651)) (node (lf 128105521160329) (lf 2023635) (lf 10335338522) (lf 128105521160329)) (node (lf 103916265447573) (lf 3293453) (lf 103916265447573) (lf 103916265447573)))) (node (node (node (lf 1204359) (lf 12416622761) (lf 3326241) (lf 1204359)) (node (lf 84122774184073) (lf 1744981) (lf 136350046027806) (lf 84122774184073)) (node (lf 52229017165839) (lf 15638257831) (lf 693631313126834188) (lf 52229017165839)) (node (lf 59927477755949) (lf 1121531563521933496) (lf 90165322760228) (lf 59927477755949))) (node (node (lf 11074183301) (lf 139100906021045) (lf 3211591) (lf 11074183301)) (node (lf 837756402579759250) (lf 794649) (lf 139653010145376) (lf 837756402579759250)) (node (lf 11208532131) (lf 138554573168812) (lf 81369229328398) (lf 11208532131)) (node (lf 1062952877965025444) (lf 139104664527069) (lf 15838576710) (lf 1062952877965025444))) (node (node (lf 92369178402948) (lf 70922862567457) (lf 3318163) (lf 92369178402948)) (node (lf 33537319477269) (lf 12913153249393756520478) (lf 8265096195010743402526) (lf 33537319477269)) (node (lf 8486285992611741450374) (lf 17248952553) (lf 96766955749396) (lf 8486285992611741450374)) (node (lf 11216124835161333678124) (lf 141303419248833) (lf 11216124835161333678124) (lf 11216124835161333678124))) (node (node (lf 10403094675) (lf 581699) (lf 3187075) (lf 10403094675)) (node (lf 103914386186381) (lf 8657838113) (lf 630578719991365640) (lf 103914386186381)) (node (lf 1342130966965370924) (lf 8389599349) (lf 84667764621338) (lf 1342130966965370924)) (node (lf 9002857885867424759956) (lf 3244303) (lf 9002857885867424759956) (lf 9002857885867424759956))))) (node (node (node (node (lf 548869) (lf 1515687) (lf 3227925) (lf 548869)) (node (lf 83418980732527781374738436) (lf 581641) (lf 3441023) (lf 83418980732527781374738436)) (node (lf 121506840682645) (lf 17181712544) (lf 9127378952) (lf 121506840682645)) (node (lf 3288702989) (lf 16980549813) (lf 10737991712) (lf 3288702989))) (node (node (lf 872488965) (lf 1531963) (lf 3195179) (lf 872488965)) (node (lf 101715631349897) (lf 120960574963860) (lf 131952670539816) (lf 101715631349897)) (node (lf 104464343359642) (lf 1117024664621449384) (lf 792710504929165324) (lf 104464343359642)) (node (lf 103915728511141) (lf 17114816699) (lf 11811815472) (lf 103915728511141))) (node (node (lf 4764852231) (lf 12953575583) (lf 3342667) (lf 4764852231)) (node (lf 18143888236565) (lf 68725718605853) (lf 6641530511643681980440) (lf 18143888236565)) (node (lf 88255274414894044026257412) (lf 70926084186193) (lf 90165322481678) (lf 88255274414894044026257412)) (node (lf 4228259887) (lf 1153061709118619838) (lf 15838576720) (lf 4228259887))) (node (node (lf 94568470126724) (lf 106115557171361) (lf 3195245) (lf 94568470126724)) (node (lf 51129237020685) (lf 6510338129) (lf 8855446078252865290324) (lf 51129237020685)) (node (lf 128104447402121) (lf 141303419314353) (lf 81369229738004) (lf 128104447402121)) (node (lf 1080969475564880040) (lf 3318163) (lf 1080969475564880040) (lf 1080969475564880040)))) (node (node (node (lf 286739) (lf 2023615) (lf 3277083) (lf 286739)) (node (lf 10671562903) (lf 745539) (lf 123155772080156) (lf 10671562903)) (node (lf 103914386137229) (lf 59930430971941) (lf 140746616209416) (lf 103914386137229)) (node (lf 7315234853) (lf 2040055) (lf 990879885126402080) (lf 7315234853))) (node (node (lf 2483134469) (lf 855787295844221082) (lf 3211569) (lf 2483134469)) (node (lf 828750302635262088) (lf 135254360342678) (lf 123158187999296) (lf 828750302635262088)) (node (lf 10625756967207516225564) (lf 1007723) (lf 9395896332) (lf 10625756967207516225564)) (node (lf 130304812916909) (lf 68726792364093) (lf 12617121852) (lf 130304812916909))) (node (node (lf 1122313) (lf 17114325179) (lf 3178845) (lf 1122313)) (node (lf 15944730714125) (lf 12839492372788973043740) (lf 9150359763266782461976) (lf 15944730714125)) (node (lf 95119098552453) (lf 62129454063665) (lf 655374) (lf 95119098552453)) (node (lf 104465417232550) (lf 70927023743073) (lf 120952588042320) (lf 104465417232550))) (node (node (lf 94568470126724) (lf 106115288670369) (lf 3285391) (lf 94568470126724)) (node (lf 88521223397525) (lf 53332689952801) (lf 1466438) (lf 88521223397525)) (node (lf 128104447385737) (lf 2056437) (lf 96767358402586) (lf 128104447385737)) (node (lf 1532083) (lf 3195149) (lf 1532083) (lf 1532083)))) (node (node (node (lf 1106053) (lf 9076653869361316282518) (lf 3178785) (lf 1106053)) (node (lf 18143619751945) (lf 184725470445649) (lf 105563719991326) (lf 18143619751945)) (node (lf 18144022454287) (lf 130307766132901) (lf 76970511679500) (lf 18144022454287)) (node (lf 33538393350181) (lf 113643749955258445950943288) (lf 11006427172) (lf 33538393350181))) (node (node (lf 11074084997) (lf 106115557187765) (lf 3506491) (lf 11074084997)) (node (lf 10404369013426501156891) (lf 794709) (lf 139650862661696) (lf 10404369013426501156891)) (node (lf 1008911880453079196) (lf 138554573168868) (lf 76972122832908) (lf 1008911880453079196)) (node (lf 130303739076749) (lf 141304224653533) (lf 14764703814) (lf 130303739076749))) (node (node (lf 92368171745412) (lf 35738222010401) (lf 3162463) (lf 92368171745412)) (node (lf 51129237069837) (lf 138553499295900) (lf 7084360458003596869660) (lf 51129237069837)) (node (lf 8412526040113757855876) (lf 16175177961) (lf 693635711173345300) (lf 8412526040113757855876)) (node (lf 62126769446959) (lf 141304224751809) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 1215997190170861574) (lf 9445602264933595480224) (lf 3252619) (lf 1215997190170861574)) (node (lf 86322065875085) (lf 70925010313297) (lf 2023504) (lf 86322065875085)) (node (lf 6789194545579406164104) (lf 2056403) (lf 10335420442) (lf 6789194545579406164104)) (node (lf 101716973625493) (lf 3326221) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 1335431) (lf 16711622837) (lf 3227941) (lf 1335431)) (node (lf 88520954929289) (lf 6241820755) (lf 138549069316126) (lf 88520954929289)) (node (lf 52228882915343) (lf 1908841) (lf 87970325725196) (lf 52228882915343)) (node (lf 59926672416781) (lf 8523849851) (lf 1062939679261245476) (lf 59926672416781))) (node (node (lf 1105927) (lf 139100906021037) (lf 3162443) (lf 1105927)) (node (lf 86871888846994) (lf 6376104027) (lf 136355548954736) (lf 86871888846994)) (node (lf 15235063971) (lf 138554371768492) (lf 10334978062) (lf 15235063971)) (node (lf 1062946280693858444) (lf 139104127525053) (lf 17180917830) (lf 1062946280693858444))) (node (node (lf 147336437276676) (lf 70922862469153) (lf 3342687) (lf 147336437276676)) (node (lf 33537319477261) (lf 12913288357932669026334) (lf 8265096202707324796972) (lf 33537319477261)) (node (lf 26940786647049) (lf 16175145137) (lf 792714903646765076) (lf 26940786647049)) (node (lf 106114751783081) (lf 9482761497348356702400) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 14161191059) (lf 12027736550504384708614) (lf 3219847) (lf 14161191059)) (node (lf 121506572230797) (lf 70925010214945) (lf 74772159512584) (lf 121506572230797)) (node (lf 1342130966965354530) (lf 16980582645) (lf 990876586591518746) (lf 1342130966965354530)) (node (lf 9002839869819446395028) (lf 3260687) (lf 9002839869819446395028) (lf 9002839869819446395028))))))
set_option maxRecDepth 524288 in
private def p11147 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c214ac32b032608a414a83e3081e0f9c05c800f080902d616080cd0169192607182e5057e0542323c19f00c1191618b83388c870ee419c42cb8596018a169c0ff05a508c611880c28a1b143414585c6898f07cc263401f802e007a029c01f00a51216085806c8883044c03743c585160a1c2da42d5821a0eec16a43b18bae0fe41e243a386b20cf21cfc39f07460ec422084848bab011c03b403d807a022a288c28505120a3428842458baa0912320c34b052d0b2e22982ca8c7f024c0478054836300cc0d8463d822606b403642af855e019231dc0f5017d18e6151847a8c6f0fa414b41f5814a07d4045463587ea1004030800100e11016195817e812f00b4073805e810f025c063807b010e10141fc831a871b090c1c64333805e0c3c19943a3873e0e32117c3a3045d18ce01781a300c105f6113817c8bcf00ec2f3424d849a10c2318c039022201ba30ec0270c0f038402f446d844e030a1f2c42707de0cac0ca8061000a187406140b1884e0fbc195819507ca018c03080b1000a05fa164c29508520b22235c38f06450ede1db86068807100c2264421884211b20a2c13b02890cce199846b00c118be0168060885b0fe4216462d80161882315c3f90c4d10e60c48041087207241f3840100ed118e0c484628833100c20c4629855a0b7230dc32b0832104c215861b0169189e02380708c4b00e407b80688c470cac1f24621865606240bd461f865605ea30ec22702fd0e560618395017d186e007817a8c3303fc034429980f60a62126c24d018506c60d8806a8c2f17bc2ed840308a90c6e08b831a8c2b184403a417582ce05d22f7c2e50bdd120e07d842380fa030a14cc119058602d20aac2c1022e120c05a401f803e05520b1c2990846058a309c12d0c23106c1ff460f806e0152306c11700e1176e08e8070874b01c42ed805e872b09341d24073839201ca0a1c3e70729020e09d81830286020c1154407880e1032305c19900c10e6e1c1839a8bd700dc2f54609823e01d2046c08b07120232303c30105ad09ee045808d071209ea302c3b706790e6e10f839a8c07047c038460187da0fe42f945ff876e0cda1cbc3f507da0f9c1fc83968bfb002c03945fb8bb2016a2fcc5f30bef0fec1f780628beb0fb403245f38392177a2f8c357067517be15f82ca8bb3029c2ec447b857e11ea2f6c365062e0cea0d4c03b0352019a2f5c16f00a5121e002817a8907103c1ff8070890301dc2e9817a88ff007402a447d827605ea23dc2e1059511de1d58349066911d60e4846f07f601ca237c427065607241f2801302f5118e0e485e508710c562c78052827f04fc18a41e781de10c209ec17303cd008e09e802288c309c41b081e688af039c0168064863b03bc18e4165813e0592228c2a3059511160b2805a814700f405142038406121a137c07b01710996132826e88870284228431b808201c218ac31506170c6c185431d80fa02320aec31d02b910e619581c902f90f1608f824502e30024038416582ca05c410b439780e6002c0bd438b87160e5a1c6c38d078909fe13e827e874b07bc1d2436b88f60daa101c47b040510ae21c842a884310e421044138872104a201c43908050f9623f83e4802b11fc00a441588c21052220c483090110fe2418462845711dc11543e188fa0f8221ac47d08ad0dae23a836a852b110c14a43e588820a521f1c44505290f8621f8294840710d4101401587c200521cac3e5002908ae1f1801483fb0e3c11541ed83da07f2158c3950561116e237845a8147085c05181f7011509be137858f8092163a2f4c265039a079a2c7c04b042d055e085844680bb05cc02dc05b002e01720a8c3af0599006e0ab801b02a1087610e808a82eb05d410b457f87ce1042205c47f081515ae2bf80d901c615aa2bfc58f019615fa1f7c47f07dd162e1d7833482a7007c0a94513850e144a23cc43b089509ce106827288cf0fcc20d8130880f11dc203423183de08c2204c40908fa105a20ec4390839117612c812e88a300d402c43a5874a08c2223c03300d107060e084a887ef10e41fb441b88de106a21dc47f08a110ce07182cc886301f405f440f88de103a1e3c2f105f6162a1e0c2af00c1078e0d381e2855f11ac19a424f88ba10c211fc02d01b6017a11dc391049e0aba117c391078d07ee11f83a50781052e0f7823b03fa07ec117803d029601f40114419888e0a521f4c3f7087211321cdc38f07350e9e23f846686ff0e3c1bf422b844a0dfa0f5c1eb04550916161811f0169077e106827882b709140ad81df039d080621d847b08f1049e0f68200824b04941068126873b0fbc23f8418855f0e9c1e3429987d210cc101427b83da07ea0ffc1ed03fd02461ca809105320aba057c38f073902a60578209015109de13d820504ed0dde081803900d10dc61058274855700e40888068854f0a9c1b882aa86df0dbc1bb82a48bcf06a4035439d844a0e72217c02f033201840ed83ef08fe10ba212c47d0849114e1f9842988de114a1f3c3e70851109e23f84268bcb01cc2e9c5d3084d107e017841f00c10dfe1bf839a8bc7007c00d817300ad178619583328bbf011c03945dd82de015a2edc3ed07f311f41fc45d9813e085a2ebc47d0811175620585d388fe0fea235c46b08ba0fd220fc14507e30fc40a7c477083d05260a4814f0045) (ReplayFast.packedGroup 6 0x158c210853a868b0d341a283470b890d362e5834d0b8d0da62d782290aed0c4e14085a4840f081c1b842758502141a130c3c504a71a0c2834241845202da110c2810b91077e10481de81a70b0406983e080e3011c08e80710c221172100c2bf08a107ae10081ea83b3094c1a181d903ad08660ca84870d21016e01a805a83c308840f0827483d7090413040ed83d603b420a843683b7057c02081da82c700bc0d0806082b309040ac821902c505ee0cf81c902f50c46188836906250036161800c867306d419c433f836a0cfa1c0c3010cc502be1c080af0271033e25180cf0949129e31b860a894b0a042ba43e98c8e0fa4320433d86ae0cf2217c1c9085d128e0678576892308241028128848f091c094405786be05cc2f48056891b03ec0a9824d02510e0e1b18604843f0cac0c9858a83db0e0c0f641ff8706087c0ff4167803202fa02bc057009601242fd405780aa015c0b385d886db13bc27c417b86560db400280010bca05ea23fc42708f90a560e482950be50876288821c874700cc0374323862e0c8a141c317064d087628585bb050617120a6c1890b61016e02d83a3043a05320bac1750629119e30e80e108cd108631686408573124415c848c805700ac02843eb8baa174c0bc410f821e0faa105c20b040a05da0a2c1450842178205cc0b908a911e608e837885370a6c06143eb83720faa201c5db08060a5a126c07d049911d60d5864488a3062423a442b87f60fbc30543e185e21142006c1c9023e11bc30d83fb001a01da13dc3f907c200342ed414d80b60e8c13d814d0115104e14085ac87ef097c2d943a3803211fa09ac0a1020a04d21bcc2eb08f1025e04b80e70ce50dd62f780e10c2e115400083f70c0d0dce078844686df1a4c227436d833e0724340424f837211020eec24f03b90a960dc83b9074508c608b862680470a9c03e80a506da0a9401b858f04620274011821684630a9c03e836f0ce208c21b6c36d06e90a961bc83730549014e01b805283af129c25281d7094502e6209842b01710dae27784f481630fbc3488007016105ae0d5816b062e006a0f7c0f503dd0a7e14f836a852b174c14a42cf85260b3a0a1c143080913be14084ee8c5718ac1f6469785f612ba34ac1b900dd055603d81548d27175c0094445878a141a20bc12d088a10d420b4691832a018233ec0390cf91a3e143850089fb0a1c27e45038a060a0c2cc46838502142212bc2870a11080e12b820288bf117c14c445781ce115c339c68307e5117e339841308bd1a3614285c48d170a2414085ba8d131a142974687850216e2342c2810a59161e1408586828f03940f9814700c919f60d6867c828b063c0a2457f8206111a059c57f01651a0e21486388317062c29543ad832a0eb20b8c63700c102de05980b7001e0a4c0bf40b5822e05c405a466b832216ba040c081055102e605c800f02fd0d960b98365035e19aa2cfc07d01de022a1d6c18d0b3d0dd61ba82a4867f0efc19f439d823a189a0e5c1cb07390c961c9838f06490e760e6821686cf02041bd427186ce09a2135c39d00bd09a613581e4827b09c41b3813c814703bc05141e384d2078a1c8c3910681028e03e80a2855f0eb407282ae826f04e40478136872f0e5c030468180c217f61fa83ed07ce0fe42fe861e8ce307e4338467b85d619ea33cc0c90259193e07a80c089d313a42758174836700ec0d9864e8bf705d42fd459385ce12e212dc25b0b25102608a815283e3032c0f884090cf104c604c81308cff032c0f8c22903e10cd619581890669108e01d867e83ef03dc21140a5814a07da310c465000a1094310467f836619f2089c033088e01ac08981bc8cfb043c033467b855a19ca0fbc1f7007919e608c8678852b0cac0c7847c81b30b0406c82948cf3032c22e4677833a162a2f0c1890bc119d607f82d882630374098467382320b0c16e467180fa03e401e466f81be04ba330c1af0cc117be07085ee8c8b0d9432241f18586046405b41ef83e207bc061429785de0a5a336c30705ad11ae1c9846a8157023c055465383f2006a0aac0cd02a911be0c4846e8667068c19940138582194a008c0130021021e014808683eb00d40fa45ed835617b216ac30105a919ae13481e88bbb00dc2ee4669811e04a2333c0f505ad111615f82dc863b08ac1fe429d853a03ce01a80a1063902f6079822d024602f20b2c44500aa059402b4445809601242ec84448cb706e4035462985d618a22dec5bd07d2196a332c2fb08f118b622483f90896109c0e4862d00e50fc602085da8533031c14c43eb807201ba1ebc3eb07f201ca1d0c07d0179092e12581ce84470f5c111837e83d70e840f5414787e2051a331c3bb05ad07b610f81ec8cc30efc19e45f9830e17e232fc4310b8d197617382968cb7038403146598066193a2d8c1850b61136608984d88caf03fc037460b805e182a216c04100e5076e0e48073085a076a26cc03b09b116f617c829680d300ec03444d9836601ba23cc099025910c614085bc882311e4166415381f610c208dc043023601c200bc01702a50a46017818d00c10a3e15684d880230a3c00882910ca608a420883e702fd195608481ad00cd194e11480d90171194607f84468c9f0424033464d81c61172325c45300c517c631b8096881f0b8c14b43e3830e01820dbc317036e)) (q (ReplayFast.packedGroup 6 0x16d414485ba807301ec01c405d851214d2028c2a1053d00e61b780d28047114c088402186ae03d401180210729008e07a8311066d005607980ef03ce048c011400f82e6178c02e85e9064a027c05385d9039603b2001c003001e06c40684003801e000c2f683a6800710541408003002a0fb41fc83f70a9d005614885988007003c00183a705020d9412b4003850214bc140854f00060a0400785af00720d6c3358014807303ac2e04015850200541f683ef07f2177c0e280470b86170415f82e1055a09fa001c415067a000c14085af0072037c2c44039850216bc0c8804700060a0400a83ed07f20a1a001c3a7000600e41f682810b5e0a040b1859880730a042a780f5076e003c1b5835b05020fe431385df022a0714327863b047600641a0839300ae095a00ac065005e1662001c2810a9e15dc14085af082a064414080d50b8605441d880030be9003e0078015036e0e9a007c0d10502169c0078051002a15fc03c80f700720e8a03cc281001e014400a857f021e0e042d780890722170c14085af00f2096c2a0407985021512039c2e10282136a00ac0830829003e0418281001e0054208851901fe15542a38549078600cc0458545043614f42d781f304b2037403984d704120ac41474073824e0e241de82d8802b003c1408549002a003c2084015801e020c140841502ae00cc12785af0a8a15042aa82eb03e1003e0418281008e003c294801500e616ac0ab80330b0a022c10d811d0bb6157c2d783ff01ba01c620d8378802b0a0400780830a5216ac02385710c060fec205807302ae00cc2c2824f0cfe16ba007c083001e034414085c3050201e420a80330116086c2d780150b0601c42ad40158066195c0c080ff0116005203cc28106e603d41db85250a720ab4174813b030617cc13481c907f60ffc149842708b60b740bc8115044e193a007c00f0502144c041800f081a0a0403c85af077e06e40fe4079850201e40c2815480f301e40c180ba80f30a042bb400f81060a0420a81570066093c2d780790282189c1ff845b030a055413481c90526003c314856880f30a0404184150066093c2d781570b4216042c881970462045c06583fb0816109c1204015850200540188562802b011c13e81ef0c4e0fec09d81c9002a0fac03c846c83df011c13e8115017e01e418e4155817615b20a0c11d06e1020e14080d102aa020c10281f703de03d41d3814106ae04fc18b8337042a0cfc188c3bd07660d9c1ca41f7840a033c0688155074e0a0418b833f03ee16ba102c0cf050216642a7802f064507de2a7857701aa17e2041c3a7019e03440aa82810106153c023842b050d033e14085a681070cc418f835701060cdc06783bf03ee09dc25884b3062210fc1838471095e0d4c1e983cf096a12dc1bf8205045d0c8e30083e282ab0a042d383a7011201440aa83a0842b0e4c10a820f071e13ac1f0832287430a0419e85f901d6020c2cc85af02de0e821fbc04705020a1e2c485db0b85055630583ed07f20a042f9854e81130a042e040518502170414085a7067a014404480e70bf10346140825681070c5c2cc4051850201442e0407181ba0bac0384051867a0a04068840d00a201ce143850480a30e9c1fb81b70a0600c4023828104fa01cc1eb83fd0a12057c041805081a30cf41d38281082a06dc0198089080e055408485af0aee169c068859882ab0a0420380470aee05542c4440780660a041b9821b0b5e03a42d383918b120e442e140898502158a009c089080e004a20ac2810a5d1046140828709fd103614084fc87ef0a0434743c386e61462118c0470502176c118858083bb077403943a785021a321c8c2e500e10cf6140854e84b70b940f841f78b5e07dc12d858483fb0cf410e41e3822a0fec313410582d2078a01ec1f9020a00f2029c39b03fa014a1acc0a10ce10ce61df8338813b06d404e431986b217fa185c10503e902761ac864280b3027402c42ed8602164a167c3a708760ebc33b80e9059d0b6e1a382ed02e109fe21e845904fe0b6c18c839084df0e9c19a402180420c2a0eec40103920772115c2bf05c6104420740d1806209f4023826905260342084c1090d290346068807b027608a4115840d04dd05460238150863b17cc09d831c816f045c11480cb016d0e860da8652873b0bec17f439187860d02134c2690be50d8e2058427016d0bfe12c8130859b0c1c16641f783ee16a412e85a2859b0b342d485a305fe097425742cd83ee1a5a163c0f700fa0e5424942698306072423f83fa81fb06b407e83a2848b0afc20c839c845b0ebc21941f784b20fda0e3c22d074105760d3826881db163c0ae40b1884e0e9c19a80b10c46187c20282c7038e03b20a8c2450c0502ee0e4800f84520b0c08f860907f6102c21380bb001e05e20a5c0b30809044615f82e30599004600880d8819f0d8c2ff409387260e42047c1ad08810236075815081170444318803980fa00e40fb80bf049a04a4248808f012602340a5808a805b00b40678064871703242fb8230850b09b41ef41a581be0694031427385120a12104c20904e50e062b585ae843703f434a41eb86fa086c0f5838a850b0a142da41478062051a157c1a5055d053e08683808107053c04141a185ca105a0a3c1a1028d0abe01682ae87c305bc2744371823e15a21a6c5650aba) (ReplayFast.packedGroup 6 0x30605d8023011a00f41ac82e70c82112c1f7834d0182032e21085148183067c31740bd82f61532000c64108920fe422583ef07d218bc00085590bb614ea05dc08d016f05341a581c0804700940898022816b150c2a580cb0a7d02ae2c385ad019615d2011c08d069602ac01140af824a014424d40ab8336067c290408d811a153a053c17d01810236012803d014e02bc2da8589023a189c1ff841b08b6023426c80ab0b5d02be2cc82950b6902b614c85768157162417582ff0cf6158c0458576814f00940ab808c813f0104201406d80da054a00bc6190076005a036c24d0cd219c200bc61901fe006403680c3017e124404f821102ee06f411c824b002d027e09482470416094400b408182160c041698667076a0e5403e8080812310b423181dd07f608d4137406189ca0af415a82b7099a138c04884e0804b197c0128061050216da04ec4210a99018601e802506960182012c0250a12170401e854f00820802039c12509290096012803d0b8201cc04e854f0b82162415f811d00bd02760d985af075e0afc2da805b04fa0b842b182a306560b22039c5990b6a0a542a7405b8142040c02d83a280bf11bc0e483fb00e9009601e807f004a1a1414085b70a0e0b8c039402580fe00f4342834b033e0a042db82e3057e103c2de85f1094e0fa402f844b0b0e15842cb80250b5a0fbc05081f90b3e018c06b857480c30afc2078061089502360bd852e80ff14bc0bd854e80f314242a783f10b1101ce01383e880c312243114059860204341368059015e0b5202fc0eb0c96023202cc30107760a12029c0dd098d0136180810d04da0eec09b813907be08940564043892202aa01ec6870b85008e0df84a88043067c1958335039218841e0401f814200f200dc0cf0b49005e0eb801703b2027a00bc4b303a612b2009c2210b7d000e001836d004601e41ab8013062e0cdc1de83b3027e17b419d801f06f60ce400b85ff04ee00840db8207013a006c029816f02b607842df8341041a0c840268043029204cc168807f057201cc2d6405380f20d5c0098317066e005c11182828087014c02184bf079a1302029c4bd09760f2c25c402380b20ea40018079002606dc029831706ae018402f8022813b0924117409387a207aa006c18900190226195821880c306d419d4053802617b403c401f8426024a00bc01300f2029c00b831706ae05bc193801300f20c5c1ab83370632014a00dc05f0035005e0018079002606dc00b8317003e027402c805f0752008e2da85b70a5a16b42dc80610046018a02cc07906ae004c18b83368037006c295401f802601e418b8357014e05bc193807900260c5c053816f0736007c2ee405382de014a00dc5330a2e02242934017802601e4001836d062e0d5c053816f08d611d40d5801b0772005c01b81e502d60c9c1cc81ed00b2072a00dc0a7002601e418b816f03560d5c23a801b064d029e00184448127083c0e78092813f0754255401b87360dfc0b6801a811302ec28e407381aa03942ab40618a5a03ac2db405f80be168c0c3852a80bf06140c8852680a301442a8858d022e15e2028c1410a86046429f404387a60f3c26140138086004c001828b0a0d013e226841d0892047417783b1025e15cc12c856e8027004c021c0030b69004e001854d0006165c0098043006606c4001804f03720a9404f84410612169409285b70b72060c039404f8026161c02181b10006014402f85ad0b720724155811d00ea15841ff841b009d017e02181b100061692028c0030b4a161c2d685b7078e072405e85b8809f0e742d240438006165c001801300f20d5c021804f0a9a000c05385870a5a00bc03083ed07f216940e48075023a16e2027c1730cc21534027818d0a59013e0d78587066216dc17c852d005e038402f83ed07f2175c05a804f061213542db82f90aea03e42b082a70546137a027c52d01c2074418f83c900a209c2021c003002601e402181bb009e03442a6404f8b0e0e0c13b82cc8087000c00980790a9a074400180890b0e0c7c02785ad01a2010c05b80c50196037c06e851d0a3601f41ca866c816f0bec29685bf005e017c12e83f507da0fcc1f385d7083602dc098866f0aea10242b0404386320c3402180df0a59010e29684f109da16e409d82fb005e017c08e841f07da0fcc1d283f90836010c03a81590cdd034600185870b5a03442db4051838a0be429684f109da00bc2de839706aa0a4c197832d08e6014416540d181c614b42dc8375023a0acc15d81a0817b047430a864c814f06340c18526813f00cc10d40898112148c0c88594811306340c5405d8a9a02242d2401380ba111c0628033021215fc0ab83730006027c2ce85af0afa17342b381f300f600c41518012813f017401981090afe055c1b98003007316b42db857500721582044c5ad0aea02ec2dc408382c210ba02ec0030b6a017400180830a5a15342cb85a50c160fb41f7844b0b7219741a885bf076e031407a83b10ae9017600185b50006020c02e852d09de15342cb84f30b6e169430583ed07e610a404480c501ce03ac06b85610b5a15d401a80a100fa079c0fa80bd024205d2044c0890aea0ec42dc40898b72025c23d829d0ac1017600185b50006020c02e85bb0b2e16dc2d2802f03320d3c0b882e30b71020e03c836b06b6003a03cc00300cb))) (q (q (ReplayFast.packedGroup 6 0xf741ea849d093e125c250837d04b209541cf400b8016014200cc2eb05ea0172005c00b007a009408e80428017197c014801b000e008412980ff0c32002c00c81150186089c21c401b805200cc00381d1007a016413982eb055a015c22f800d008e0c1c00d4029807a01bc344401b81fe195c01c82d3070a07ec14d82a8800f006c0168069055600b403480290066179c22386510c7a01ac062818100a2197c01f8047000e04ec08b807b029500a6016806901520144129865f00420104014804d01fe06a401f8053031e04ec119808f035a0064262848b017e030c08a82270286101404283e7099210040ff823d046e01dc26784d109960a34049402d8036009432f82f500d200f408e802d00870c1417a8051054e026415184d300861372034c0690d1100b633e801580c2038c1d78015058e011a013c0c90136009c135802c80d301a402880db047e0fcc20d8479007901a632f8059032a0e2c023807d00d2009407d815307ca078a034c32b00d200f2031c11700c501be06d823f023a01c41f9406d81360bd4233405f85fa0bd402f406984fa0912006c003001900060e8800080cf00141294065874e0192029c0ff00c2014c0938387071219d2010c04d00a2094c0238087018e0adc010404d813602640264063823a0112003c00706d1018600385ae80bf001c2e8405d800e173a02dc0070a6d016600385b480af001c2e24055800e153a028c0070ac5013e00384f6809b001c2804047800e15da022c0070b0100fe0038598805f001c2c44025800e170200bc00702ae1422003c003000d00260198654800f10c4028800702f60c4c004836b000e00bc345801706be0a042dc8587023a18d41f38045038a00940b4803f034e05742df8307068e0182022c5fd011100fe2c382ef023a0a040128413009e06941f683f307f2106c2ed812d007e02543074017802e1a2a017c195000d005e14084f3004a00dc02b400985021694345800705020eb401285970b7200bc31982db065604ec1cb83f507da0fcc2df81c507ce106c09e84050b0e089c08e801704f616dc16185750906158406d8664800f1a1c003828100120bbc04e85a48013009400380050b0d001e02886850bce1a1434580250d0e0114095811d0502165c27684f10656063c00485b7000e16b40d680fd00e50026140812b004a00cc047865101560022022c587004a00cc1b5828109e6015a01dc1070149002614085ad0a9a00242ba403981fe0b5a018c36100b100b608b8678804b0a2c13a400b81fe059c30c40098452045c1b183fb0c1a002c00480b302fd005619580148043045c309831a802b033416081930029001e071800707560d1c1154015802a08b200bc2bf04f5005611480b88023064c008400d87920d7400b4005803600140ab80150502003429640158a9e00140ab80150a5d003600a854c800b0034019800500420dcc32d857f00490086002865f050216dc178809c802b000c0bd865e801b0014140852d0006197c02680058006003400285c10a9e171c00a80210ac600e401681b30cb216640c0832b039211f4212846508ee0d742e4402d8b82171c1a185af033a0b3c1fd85b504fa011c195821f0392036403b84650aee045421280f1014d00862e384f700660dac050810300aa019c01f804b0092060402d81b30076166409a832b0276072408a8480802b171c00680050686171400a81b30b320ddc0b0830f0ac600c40a24015800a17042e3800d068616bc02d856301d2087c23484290c72170a006c0030a9e14bc2e08005001a0d0c2e383ab0041003600285c906ba000c2a785c50a5e170400283430b8e00b40068563012e170a006c5c1002a15dc06b800d0b8500b62a7852f01061662002c00300ba01142188045005a00140ab82810b6e0bdc04e4005800a01761898044800b0114002843080a30a042a6404d850202f2022c0450b4d007e050801f003a17aa022c5c7008a055c01683c906921704179804d054e00e418184e6809b0ddc022c07f0b8d00ee1338263042d00e61518562805b000c00b4025850200e2011c62b00c5005e000801a800f0b9408e82bf0c92038c227845507f210d413d841d0bb6046c03a82df065204bc022838d0486080a000c65f007a0094003800100460aac016858900f2158c1fd8017081602b2016c34b002e02ba011c03d004a00b4011814f0af6154c161811f00bd008e0168023004a0004026810b007601bc0c0828100b901361a58189037a12a2016c023069600940008007005a13640a7859b0a1e154c0cd81da805b008c003834b005a143c2a985b300820674048402d804a02040004023804a000408580070b9201a41558485009a06f2000c03d004a001c03f8023069600b41a580b7033e12a40df800105de05ec2a1404f8b0e037c2d6402d8a3e13ec04f8514804701fc012803d06960bb4298817b0aa5001e0118025000e13640ab808d069600f4016805100da0bbc14b804f084202d2027c44d083a0bbc027845d0a9501b62a185690586017a016c08d004a001c0ab802309b200f404582e70c820d34226841d005a0bfc210854a805b10842a140078046023401e8025017600141738001869602bc00380cb033e0002003c10100d9001605d803d011a030417380cb0c82112c1f7812b04660d2c0cf83e9005a018c00280070161) (ReplayFast.packedGroup 3 0xabc0304001805e000c000800b001a006400d8007004a143417a8014800f001c2118253007e010404d815f07ae00aa00dc02505ea1a241298027008d00660068001001600640308625000e0964012868900da094a00cc00b0c4a002c07c8001004a0bd434480e1060a123a006c00d0002018c092830500321262006c001060a002c03e800703a2003402f801304be12bc13b81df01f207d412381c704f1003600381d1001a0192000c26100020aac00540018016197c00382c50036018c00082eb00b601142dc819f0192008a00dc03502a618fc2464001824a018c0038499060e0f2400083c900c6049424c83db07b2)) (q (ReplayFast.packedGroup 2 0x9940258049062a07a4007830b0385003e027801f014600ec006c061008e00440124007800e015c000800b86be0dac00740078002197c0288007007e197c0d1800b004a115c01e400b8002197c187813b028e0184195831f0062004c1a28332800f013c1b58037065605940b481cd0bd2118408283430026) (q (ReplayFast.packedGroup 1 0x240064011800e0004078844704a5003e00380170001001e1e2800100ce1a241298001000e197c02780a1006a0dac139805702e60d7c22185e9003a) (ReplayFast.packedGroup 0 0x154001865f078a001c129800100160012003c011001e08740008005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11147 : (runProg 5 (evenMask 217) (s11147,get4 s11147 0) p11147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h72 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u119 (R u103 (R u101 Z1987 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z1996 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z1998 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2000 101) 103) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s11147 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1358,Z3388,(R u1 Z3 1)⟩,⟨(R u65 Z450 65),(R u44 (R u36 Z1823 36) 44),Z3874,(R u65 Z450 65)⟩,⟨Z707,Z2477,(R Z6756 u104 104),Z707⟩,⟨Z1095,(R u121 Z2975 121),(R (R Z7372 u104 104) u111 111),Z1095⟩⟩,⟨⟨(R u65 Z31 65),(R u91 Z1425 91),Z3496,(R u65 Z31 65)⟩,⟨Z602,(R u44 Z2129 44),(R (R Z4783 u8 8) u72 72),Z602⟩,⟨Z751,Z2682,(R (R Z6949 u34 34) u98 98),Z751⟩,⟨Z1112,(R u57 Z3112 57),(R (R Z7541 u104 104) u111 111),Z1112⟩⟩,⟨⟨(R u1 Z89 1),(R u27 Z1558 27),Z3663,(R u1 Z89 1)⟩,⟨(R (R Z668 u69 69) u109 109),(R u37 Z2285 37),(R (R Z4900 u8 8) u72 72),(R (R Z668 u69 69) u109 109)⟩,⟨Z883,(R u119 (R Z2854 u117 117) 119),(R (R Z7060 u71 71) u104 104),Z883⟩,⟨(R Z1145 u85 85),Z3206,(R (R (R Z7742 u34 34) u98 98) u104 104),(R Z1145 u85 85)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z1628,Z3763,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z686,(R u44 Z2436 44),Z5477,Z686⟩,⟨Z1002,(R u119 Z2894 119),(R (R (R Z7248 u34 34) u98 98) u99 99),Z1002⟩,⟨Z1238,Z3319,Z1238,Z1238⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u91 Z1381 91),Z3441,(R u1 Z9 1)⟩,⟨Z484,(R u44 (R u36 Z1835 36) 44),(R (R Z4035 u8 8) u72 72),Z484⟩,⟨Z711,(R (R Z2487 u104 104) u108 108),(R (R (R Z6840 u34 34) u98 98) u104 104),Z711⟩,⟨(R u21 Z1099 21),(R u121 Z2982 121),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u21 Z1099 21)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1455 21),Z3524,(R u1 Z37 1)⟩,⟨(R Z613 u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z4809 u8 8) u72 72),(R Z613 u108 108)⟩,⟨(R (R Z775 u71 71) u111 111),(R u37 Z2708 37),(R Z6974 u104 104),(R (R Z775 u71 71) u111 111)⟩,⟨Z1133,Z3158,(R (R Z7651 u34 34) u98 98),Z1133⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1586 91),Z3689,(R u65 Z116 65)⟩,⟨Z673,(R Z2350 u38 38),Z4953,Z673⟩,⟨Z910,Z2874,(R (R Z7110 u71 71) u104 104),Z910⟩,⟨(R u21 Z1151 21),Z3264,(R (R (R Z7747 u34 34) u98 98) u104 104),(R u21 Z1151 21)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z1646,Z3814,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z690,(R u44 Z2441 44),(R Z6370 u104 104),Z690⟩,⟨Z1027,(R u57 Z2916 57),(R (R Z7297 u34 34) u98 98),Z1027⟩,⟨(R Z1253 u72 72),Z3341,(R Z1253 u72 72),(R Z1253 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1390 91),Z3447,(R u1 Z16 1)⟩,⟨(R u91 Z548 91),(R u37 Z1883 37),(R (R Z4765 u8 8) u72 72),(R u91 Z548 91)⟩,⟨Z715,(R Z2564 u34 34),(R (R Z6848 u99 99) u104 104),Z715⟩,⟨(R u21 Z1103 21),(R u121 (R u91 Z3038 91) 121),(R (R Z7463 u104 104) u111 111),(R u21 Z1103 21)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1495 u85 85),Z3550,(R u1 Z43 1)⟩,⟨Z628,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z4853 u8 8) u72 72),Z628⟩,⟨(R Z803 u8 8),Z2753,(R (R Z7000 u34 34) u98 98),(R Z803 u8 8)⟩,⟨Z1137,Z3181,(R (R Z7694 u34 34) u98 98),Z1137⟩⟩,⟨⟨(R Z162 u8 8),(R u91 Z1596 91),Z3743,(R Z162 u8 8)⟩,⟨Z677,Z2367,Z4964,Z677⟩,⟨Z931,Z2879,(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),Z931⟩,⟨Z1201,Z3277,(R Z7807 u104 104),Z1201⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z1652,Z3827,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z699,(R u44 Z2446 44),(R (R (R Z6535 u34 34) u98 98) u99 99),Z699⟩,⟨Z1032,(R u121 Z2933 121),(R Z7335 u104 104),Z1032⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3375,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1399 27),Z3470,(R u65 Z21 65)⟩,⟨(R u44 Z578 44),(R u121 Z2093 121),(R (R Z4777 u8 8) u72 72),(R u44 Z578 44)⟩,⟨Z728,Z2594,(R (R Z6893 u71 71) u104 104),Z728⟩,⟨Z1107,Z3096,(R (R (R Z7523 u34 34) u98 98) u104 104),Z1107⟩⟩,⟨⟨(R u65 Z66 65),Z1528,Z3613,(R u65 Z66 65)⟩,⟨(R Z643 u5 5),(R u44 (R u36 Z2237 36) 44),(R (R Z4885 u8 8) u72 72),(R Z643 u5 5)⟩,⟨(R Z829 u72 72),(R Z2801 u117 117),(R Z7015 u104 104),(R Z829 u72 72)⟩,⟨Z1141,Z3199,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z1141⟩⟩,⟨⟨(R Z191 u100 100),Z1620,Z3752,(R Z191 u100 100)⟩,⟨Z681,(R (R Z2380 u102 102) u109 109),Z5119,Z681⟩,⟨(R u27 Z941 27),(R u119 Z2887 119),(R (R Z7192 u34 34) u98 98),(R u27 Z941 27)⟩,⟨Z1219,Z3304,Z1219,Z1219⟩⟩,⟨⟨Z406,Z1657,Z3860,Z406⟩,⟨Z703,Z2450,(R (R Z6570 u99 99) u104 104),Z703⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u121 Z2944 121),(R (R (R Z7357 u34 34) u98 98) u111 111),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1350,Z3382,Z1350,Z1350⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1377 27),Z3390,(R u1 Z5 1)⟩,⟨Z462,(R u36 Z1825 36),Z3875,Z462⟩,⟨Z708,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z6796 u34 34) u98 98),Z708⟩,⟨(R u21 Z1096 21),(R u121 Z2976 121),(R Z7403 u104 104),(R u21 Z1096 21)⟩⟩,⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u91 Z1427 91),Z3508,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z603,(R u44 Z2130 44),(R (R Z4785 u8 8) u72 72),Z603⟩,⟨Z753,Z2695,(R Z6950 u99 99),Z753⟩,⟨Z1114,(R u121 Z3132 121),(R (R Z7633 u34 34) u98 98),Z1114⟩⟩,⟨⟨(R u1 Z99 1),(R u27 Z1571 27),Z3666,(R u1 Z99 1)⟩,⟨(R (R Z669 u69 69) u109 109),(R u37 Z2291 37),(R (R Z4902 u8 8) u72 72),(R (R Z669 u69 69) u109 109)⟩,⟨Z904,Z2859,(R (R (R Z7072 u34 34) u71 71) u98 98),Z904⟩,⟨(R Z1146 u85 85),Z3211,(R (R (R (R Z7743 u34 34) u98 98) u104 104) u111 111),(R Z1146 u85 85)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z1635,Z3776,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z687,Z2437,Z5484,Z687⟩,⟨Z1014,Z2896,(R (R (R Z7249 u34 34) u98 98) u104 104),Z1014⟩,⟨(R Z1248 u72 72),Z3321,(R Z1248 u72 72),(R Z1248 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u91 Z1387 91),Z3443,(R u1 Z10 1)⟩,⟨Z506,(R u44 (R u36 Z1836 36) 44),Z4063,Z506⟩,⟨Z712,(R (R Z2537 u97 97) u117 117),(R (R Z6844 u34 34) u98 98),Z712⟩,⟨(R u21 Z1100 21),(R u57 (R u27 Z3003 27) 57),(R (R Z7447 u34 34) u98 98),(R u21 Z1100 21)⟩⟩,⟨⟨(R u1 Z38 1),Z1470,Z3525,(R u1 Z38 1)⟩,⟨(R Z614 u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z4815 u8 8) u72 72),(R Z614 u108 108)⟩,⟨Z777,(R u37 (R u21 Z2710 21) 37),(R Z6983 u99 99),Z777⟩,⟨Z1134,Z3172,(R (R Z7662 u104 104) u111 111),Z1134⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1590 91),Z3690,(R u65 Z117 65)⟩,⟨Z674,(R Z2351 u38 38),Z4955,Z674⟩,⟨Z914,Z2875,(R (R (R Z7118 u34 34) u71 71) u98 98),Z914⟩,⟨(R u119 Z1181 119),Z3269,(R (R Z7763 u34 34) u98 98),(R u119 Z1181 119)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z1647,Z3816,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z691,(R u44 Z2442 44),(R Z6372 u104 104),Z691⟩,⟨Z1028,(R u57 Z2929 57),(R Z7299 u104 104),Z1028⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3351,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u91 Z1391 91),Z3449,(R u1 Z17 1)⟩,⟨(R u91 Z555 91),(R u37 Z1885 37),(R (R Z4766 u8 8) u72 72),(R u91 Z555 91)⟩,⟨Z717,(R Z2567 u34 34),(R (R Z6858 u104 104) u111 111),Z717⟩,⟨(R u21 Z1104 21),(R u121 (R u91 Z3040 91) 121),(R Z7467 u104 104),(R u21 Z1104 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1500,Z3572,(R u65 Z62 65)⟩,⟨(R Z639 u5 5),(R u44 (R u36 Z2225 36) 44),(R (R Z4855 u8 8) u72 72),(R Z639 u5 5)⟩,⟨Z819,(R Z2776 u38 38),(R (R Z7004 u99 99) u111 111),Z819⟩,⟨Z1138,Z3192,(R (R Z7696 u34 34) u98 98),Z1138⟩⟩,⟨⟨(R Z188 u72 72),Z1606,Z3746,(R Z188 u72 72)⟩,⟨Z678,(R (R Z2377 u102 102) u109 109),Z5022,Z678⟩,⟨Z932,(R Z2880 u55 55),(R (R (R Z7136 u34 34) u71 71) u98 98),Z932⟩,⟨Z1206,Z3281,Z1206,Z1206⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z1653,Z3828,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z700,(R u44 Z2447 44),(R (R (R Z6536 u34 34) u98 98) u99 99),Z700⟩,⟨Z1034,(R u121 Z2934 121),(R (R Z7343 u34 34) u98 98),Z1034⟩,⟨Z1324,Z3376,Z1324,Z1324⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1401 27),Z3472,(R u65 Z22 65)⟩,⟨(R u44 Z583 44),(R u121 Z2100 121),(R (R Z4780 u8 8) u72 72),(R u44 Z583 44)⟩,⟨Z729,(R u119 Z2621 119),(R Z6908 u99 99),Z729⟩,⟨Z1108,(R Z3101 u108 108),(R (R Z7530 u34 34) u98 98),Z1108⟩⟩,⟨⟨(R u65 Z67 65),Z1531,Z3616,(R u65 Z67 65)⟩,⟨(R Z644 u5 5),(R u44 (R u36 Z2238 36) 44),(R (R Z4886 u8 8) u72 72),(R Z644 u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2802 u102 102) u117 117),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1142 u85 85),Z3200,(R (R (R Z7737 u34 34) u98 98) u99 99),(R Z1142 u85 85)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z1621,Z3754,(R (R Z192 u72 72) u100 100)⟩,⟨Z682,(R Z2403 u39 39),Z5215,Z682⟩,⟨(R u91 Z967 91),(R u119 Z2889 119),(R Z7207 u104 104),(R u91 Z967 91)⟩,⟨(R Z1224 u8 8),Z3307,(R Z1224 u8 8),(R Z1224 u8 8)⟩⟩,⟨⟨(R u1 Z411 1),Z1658,Z3861,(R u1 Z411 1)⟩,⟨Z704,(R u44 Z2453 44),(R (R Z6721 u34 34) u98 98),Z704⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u121 Z2945 121),(R (R Z7361 u34 34) u98 98),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1355,Z3384,Z1355,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1379 91),Z3412,(R u1 Z6 1)⟩,⟨Z465,(R u44 (R u36 Z1826 36) 44),Z3882,Z465⟩,⟨Z709,(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z6821 u104 104),Z709⟩,⟨(R u21 Z1097 21),(R u121 Z2978 121),(R Z7426 u104 104),(R u21 Z1097 21)⟩⟩,⟨⟨Z35,(R u91 Z1430 91),Z3517,Z35⟩,⟨Z605,(R (R Z2164 u98 98) u108 108),(R (R Z4788 u8 8) u72 72),Z605⟩,⟨(R (R Z772 u71 71) u111 111),(R Z2698 u100 100),(R Z6951 u104 104),(R (R Z772 u71 71) u111 111)⟩,⟨Z1115,(R u121 Z3138 121),(R (R (R Z7643 u34 34) u98 98) u99 99),Z1115⟩⟩,⟨⟨(R u1 Z100 1),(R u91 Z1584 91),Z3668,(R u1 Z100 1)⟩,⟨Z671,Z2329,Z4906,Z671⟩,⟨Z906,Z2870,(R (R Z7074 u71 71) u104 104),Z906⟩,⟨Z1148,(R Z3233 u55 55),(R (R (R Z7744 u34 34) u98 98) u104 104),Z1148⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1640,Z3810,(R (R Z272 u5 5) u38 38)⟩,⟨Z688,Z2439,Z5490,Z688⟩,⟨Z1021,Z2898,(R (R Z7254 u34 34) u98 98),Z1021⟩,⟨Z1249,Z3325,Z1249,Z1249⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1388 91),Z3445,(R u1 Z11 1)⟩,⟨Z507,(R u44 (R u36 Z1838 36) 44),(R (R Z4759 u8 8) u72 72),Z507⟩,⟨Z713,Z2541,(R (R Z6845 u34 34) u98 98),Z713⟩,⟨(R u21 Z1101 21),(R u57 (R u27 Z3012 27) 57),(R (R (R Z7448 u34 34) u98 98) u111 111),(R u21 Z1101 21)⟩⟩,⟨⟨(R u1 Z40 1),Z1476,Z3545,(R u1 Z40 1)⟩,⟨(R Z615 u108 108),(R u44 Z2175 44),(R (R Z4822 u8 8) u72 72),(R Z615 u108 108)⟩,⟨(R Z799 u8 8),(R u37 (R u21 Z2719 21) 37),(R (R (R Z6992 u34 34) u98 98) u99 99),(R Z799 u8 8)⟩,⟨Z1135,Z3173,(R (R (R Z7688 u34 34) u98 98) u99 99),Z1135⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),(R u91 Z1591 91),Z3696,(R (R Z139 u71 71) u99 99)⟩,⟨Z675,(R Z2353 u38 38),Z4962,Z675⟩,⟨Z920,Z2876,(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),Z920⟩,⟨(R u119 Z1183 119),Z3270,(R (R Z7770 u99 99) u104 104),(R u119 Z1183 119)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z1648,Z3817,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z694,Z2443,(R (R (R Z6533 u34 34) u98 98) u99 99),Z694⟩,⟨Z1030,(R u121 Z2930 121),(R Z7312 u104 104),Z1030⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1392 91),Z3456,(R (R u1 Z18 1) u5 5)⟩,⟨Z565,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z4769 u8 8) u72 72),Z565⟩,⟨Z724,Z2571,(R (R (R Z6891 u34 34) u71 71) u98 98),Z724⟩,⟨(R u21 Z1105 21),(R u121 (R u91 Z3041 91) 121),(R Z7513 u99 99),(R u21 Z1105 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1504,Z3575,(R u65 Z63 65)⟩,⟨(R Z640 u5 5),(R u44 (R u36 Z2228 36) 44),(R (R Z4856 u8 8) u72 72),(R Z640 u5 5)⟩,⟨(R Z824 u72 72),(R Z2777 u38 38),(R Z7005 u99 99),(R Z824 u72 72)⟩,⟨Z1139,Z3196,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u104 104),Z1139⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z1614,Z3749,(R (R Z189 u72 72) u100 100)⟩,⟨Z679,(R Z2378 u109 109),Z5095,Z679⟩,⟨Z933,(R Z2881 u55 55),(R (R (R Z7147 u71 71) u104 104) u111 111),Z933⟩,⟨Z1208,Z3298,Z1208,Z1208⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z1654,Z3837,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z701,(R u44 Z2448 44),(R (R (R Z6538 u34 34) u98 98) u104 104),Z701⟩,⟨Z1035,(R u121 Z2937 121),(R (R (R Z7353 u34 34) u98 98) u99 99),Z1035⟩,⟨Z1345,Z3378,Z1345,Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1422 91),Z3475,(R u65 Z25 65)⟩,⟨Z593,Z2117,(R (R Z4781 u8 8) u72 72),Z593⟩,⟨Z733,(R u119 Z2627 119),(R Z6923 u99 99),Z733⟩,⟨Z1110,(R Z3102 u108 108),(R (R Z7531 u99 99) u104 104),Z1110⟩⟩,⟨⟨(R u65 Z69 65),Z1533,Z3644,(R u65 Z69 65)⟩,⟨(R Z665 u69 69),(R u44 (R u36 Z2241 36) 44),(R (R Z4888 u8 8) u72 72),(R Z665 u69 69)⟩,⟨(R u65 Z859 65),(R (R Z2803 u102 102) u117 117),(R (R Z7045 u71 71) u104 104),(R u65 Z859 65)⟩,⟨(R Z1143 u85 85),Z3201,(R (R (R Z7738 u34 34) u98 98) u99 99),(R Z1143 u85 85)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z1622,Z3756,(R (R Z193 u72 72) u100 100)⟩,⟨Z683,(R Z2404 u39 39),Z5278,Z683⟩,⟨Z985,(R u119 Z2890 119),(R (R Z7228 u34 34) u98 98),Z985⟩,⟨(R Z1225 u8 8),Z3310,(R Z1225 u8 8),(R Z1225 u8 8)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),Z3866,(R u65 Z437 65)⟩,⟨Z705,(R u44 Z2454 44),(R Z6723 u104 104),Z705⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u57 Z2947 57),(R (R Z7362 u99 99) u104 104),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1356,Z3385,Z1356,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u91 Z1380 91),Z3415,(R u1 Z7 1)⟩,⟨Z481,(R u44 (R u36 Z1827 36) 44),Z3883,Z481⟩,⟨Z710,(R (R (R Z2486 u104 104) u108 108) u111 111),(R (R (R Z6839 u34 34) u98 98) u99 99),Z710⟩,⟨(R u21 Z1098 21),(R u121 Z2979 121),(R (R (R Z7444 u34 34) u98 98) u99 99),(R u21 Z1098 21)⟩⟩,⟨⟨(R u1 Z36 1),Z1447,Z3519,(R u1 Z36 1)⟩,⟨Z608,(R (R Z2165 u98 98) u108 108),(R (R Z4795 u8 8) u72 72),Z608⟩,⟨(R (R Z774 u71 71) u111 111),(R Z2699 u100 100),(R Z6973 u99 99),(R (R Z774 u71 71) u111 111)⟩,⟨Z1132,(R u121 Z3144 121),(R (R (R Z7644 u34 34) u98 98) u104 104),Z1132⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1585 91),Z3670,(R u1 Z101 1)⟩,⟨Z672,Z2339,Z4908,Z672⟩,⟨Z908,Z2873,(R (R Z7087 u71 71) u104 104),Z908⟩,⟨(R u21 Z1150 21),(R Z3260 u111 111),(R (R (R Z7745 u34 34) u98 98) u104 104),(R u21 Z1150 21)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z1644,Z3811,(R (R Z294 u69 69) u72 72)⟩,⟨Z689,(R u44 Z2440 44),Z5798,Z689⟩,⟨Z1025,Z2903,(R (R Z7257 u99 99) u104 104),Z1025⟩,⟨(R Z1252 u72 72),Z3326,(R Z1252 u72 72),(R Z1252 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u91 Z1389 91),Z3446,(R u1 Z15 1)⟩,⟨(R u91 Z544 91),(R u37 Z1882 37),(R (R Z4761 u8 8) u72 72),(R u91 Z544 91)⟩,⟨Z714,Z2554,(R (R Z6847 u34 34) u98 98),Z714⟩,⟨(R u21 Z1102 21),(R u121 (R u91 Z3029 91) 121),(R Z7462 u104 104),(R u21 Z1102 21)⟩⟩,⟨⟨(R u1 Z41 1),(R Z1494 u85 85),Z3546,(R u1 Z41 1)⟩,⟨(R Z617 u108 108),(R (R Z2219 u108 108) u111 111),(R (R Z4852 u8 8) u72 72),(R Z617 u108 108)⟩,⟨(R Z801 u8 8),(R u37 (R u21 Z2720 21) 37),(R (R (R Z6993 u34 34) u98 98) u104 104),(R Z801 u8 8)⟩,⟨Z1136,Z3178,(R (R (R Z7689 u34 34) u98 98) u104 104),Z1136⟩⟩,⟨⟨Z141,(R u91 Z1592 91),Z3742,Z141⟩,⟨Z676,(R Z2354 u38 38),Z4963,Z676⟩,⟨Z921,Z2878,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),Z921⟩,⟨(R (R Z1195 u71 71) u85 85),Z3272,(R (R Z7803 u104 104) u111 111),(R (R Z1195 u71 71) u85 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1649,Z3823,(R (R Z298 u69 69) u102 102)⟩,⟨Z698,Z2444,(R (R (R Z6534 u34 34) u98 98) u99 99),Z698⟩,⟨Z1031,(R u121 Z2931 121),(R (R Z7333 u34 34) u98 98),Z1031⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3373,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1393 91),Z3469,(R u65 Z19 65)⟩,⟨Z576,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z4773 u8 8) u72 72),Z576⟩,⟨Z726,Z2580,(R (R Z6892 u71 71) u99 99),Z726⟩,⟨Z1106,Z3074,(R (R (R Z7522 u34 34) u98 98) u99 99),Z1106⟩⟩,⟨⟨(R u65 Z64 65),Z1527,Z3595,(R u65 Z64 65)⟩,⟨(R Z642 u5 5),(R u44 (R u36 Z2234 36) 44),(R (R Z4858 u8 8) u72 72),(R Z642 u5 5)⟩,⟨(R Z827 u72 72),(R (R Z2800 u102 102) u117 117),(R (R Z7011 u104 104) u111 111),(R Z827 u72 72)⟩,⟨Z1140,Z3198,(R (R (R Z7735 u34 34) u98 98) u99 99),Z1140⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z1618,Z3750,(R (R Z190 u72 72) u100 100)⟩,⟨Z680,(R (R Z2379 u102 102) u109 109),Z5116,Z680⟩,⟨Z935,(R u119 Z2886 119),(R Z7179 u99 99),Z935⟩,⟨Z1210,Z3303,Z1210,Z1210⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z1656,Z3854,(R (R Z326 u5 5) u39 39)⟩,⟨Z702,Z2449,(R (R (R Z6540 u34 34) u98 98) u104 104),Z702⟩,⟨Z1036,(R u121 Z2940 121),(R (R (R Z7354 u34 34) u98 98) u104 104),Z1036⟩,⟨Z1347,Z3380,Z1347,Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1424 91),Z3491,(R u65 Z26 65)⟩,⟨Z596,(R u44 Z2118 44),(R (R Z4782 u8 8) u72 72),Z596⟩,⟨Z739,Z2647,(R (R Z6936 u34 34) u98 98),Z739⟩,⟨Z1111,(R u57 Z3106 57),(R Z7536 u99 99),Z1111⟩⟩,⟨⟨Z88,Z1535,Z3661,Z88⟩,⟨(R (R Z666 u69 69) u109 109),(R u37 Z2278 37),(R (R Z4898 u8 8) u72 72),(R (R Z666 u69 69) u109 109)⟩,⟨(R u65 Z866 65),(R (R Z2804 u102 102) u117 117),(R (R (R Z7058 u34 34) u71 71) u98 98),(R u65 Z866 65)⟩,⟨(R Z1144 u85 85),Z3204,(R (R (R Z7740 u34 34) u98 98) u99 99),(R Z1144 u85 85)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z1626,Z3757,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z685,(R Z2406 u39 39),Z5474,Z685⟩,⟨Z1001,(R u119 Z2892 119),(R Z7230 u104 104),Z1001⟩,⟨Z1232,Z3316,Z1232,Z1232⟩⟩,⟨⟨(R u65 Z441 65),(R Z1791 u39 39),Z3868,(R u65 Z441 65)⟩,⟨Z706,Z2455,(R (R Z6740 u71 71) u104 104),Z706⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u121 Z2973 121),(R Z7371 u104 104),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1357,Z3386,Z1357,Z1357⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11147 ok11147)
