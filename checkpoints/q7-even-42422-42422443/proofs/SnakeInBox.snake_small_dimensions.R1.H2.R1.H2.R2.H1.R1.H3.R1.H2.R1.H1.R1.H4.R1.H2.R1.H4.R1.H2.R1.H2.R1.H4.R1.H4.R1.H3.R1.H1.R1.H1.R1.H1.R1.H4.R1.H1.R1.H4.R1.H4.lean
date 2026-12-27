import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1080980470479323182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341791) (lf 999902480496836668) (lf 4228341791) (lf 4228341791)) (node (lf 1144046262788374702) (lf 8191201133424225517600) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887652997285959254020) (lf 1144001176099864606) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723179) (lf 129754385678444) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449862223) (lf 1071933684510441484) (lf 7449862223) (lf 7449862223)) (node (lf 2023639) (lf 1062977067220303920) (lf 2023639) (lf 2023639))) (node (node (lf 101715631349909) (lf 138550143057966) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 1071944679626792992) (lf 132503030849705) (lf 132503030849705)) (node (lf 123710025195679) (lf 1062927584633110542) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808577)) (node (node (lf 52229017165839) (lf 6641611578635998052380) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 1152998479548645388) (lf 16711688377) (lf 16711688377)) (node (lf 132506789404841) (lf 1062977065341255700) (lf 132506789404841) (lf 132506789404841)) (lf 3408169))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 9298276011418640646208) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 5903597691702104670220) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177961) (lf 1062939679261016100) (lf 16175177961) (lf 16175177961))) (node (node (lf 86871016292486) (lf 1144037459983581280) (lf 86871016292486) (lf 86871016292486)) (node (lf 130304812916909) (lf 806241099718197260) (lf 130304812916909) (lf 130304812916909)) (node (lf 16376307922) (lf 1062977064804384780) (lf 16376307922) (lf 16376307922)) (node (lf 16980598971) (lf 1071984269562069086) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 135802302988330) (lf 1466531) (lf 1466531)) (node (lf 8657838175) (lf 9445732842930482954254) (lf 8657838175) (lf 8657838175)) (lf 141304358772929)) (node (node (lf 122606218076303) (lf 1026937273742819356) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 81372987605012) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040943843) (lf 8707601877799440515098) (lf 16040943843) (lf 16040943843)) (lf 3473719))) (node (node (node (lf 1105927) (lf 10470121500) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 9372081028500401651824) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557105825) (lf 5903651734897633214476) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056439) (lf 8781650068370359042084) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931262867980292) (lf 102265185058846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 61027123601455) (lf 846775145766289422) (lf 61027123601455) (lf 61027123601455)) (node (lf 991329) (lf 9445399576558056931342) (lf 991329) (lf 991329)) (lf 141304224719037)) (node (node (lf 1946378253) (lf 131956697071716) (lf 1946378253) (lf 1946378253)) (node (lf 9002857885867424759956) (lf 999902477677985843) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15772475619) (lf 6936696429023057936404) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 35736342732825) (lf 9150368781461153497132) (lf 35736342732825) (lf 35736342732825)) (node (lf 33538661785629) (lf 1071941382837223450) (lf 33538661785629) (lf 33538661785629)) (node (lf 132507057873069) (lf 8781496940485470027802) (lf 132507057873069) (lf 132507057873069)) (lf 3293509))) (node (node (node (lf 92368171745412) (lf 711652313336627224) (lf 92368171745412) (lf 92368171745412)) (node (lf 32438747504683) (lf 9127223338) (lf 32438747504683) (lf 32438747504683)) (node (lf 15436791942) (lf 8707583855704349605900) (lf 15436791942) (lf 15436791942)) (node (lf 7852564533) (lf 1071978764487606314) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 14228488236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715618958) (lf 127555362570266) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1126021967331868826) (lf 1044923084009897998) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304358887647)) (node (node (lf 103914386186389) (lf 954858788715085848) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361316282518) (lf 1071986461069115443) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9003074085041039229092) (lf 1153002877057581076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277077)) (node (node (lf 8265006124671624773784) (lf 1135023665873649708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472877) (lf 1062939681140604964) (lf 139101174472877) (lf 139101174472877)) (node (lf 110621361578709332567834670) (lf 8707601881097975398432) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3293533)))) (node (node (node (node (lf 286727) (lf 3309935) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 9150611976940543574062) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 1153024867827712060) (lf 12953575611) (lf 12953575611)) (node (lf 62129856946225) (lf 1044957170078826528) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918820095354028164) (lf 1008901983371526190) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926672416805) (lf 130853897306222) (lf 59926672416805) (lf 59926672416805)) (node (lf 16107962572) (lf 8707655913298387664908) (lf 16107962572) (lf 16107962572)) (node (lf 1153058410315284712) (lf 9445795912016963928112) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 720660063086346376) (lf 131953475846196) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132504104607917) (lf 98417296883748) (lf 132504104607917) (lf 132504104607917)) (node (lf 140202699612375) (lf 1044931880103051278) (lf 140202699612375) (lf 140202699612375)) (lf 70926889525313)) (node (node (lf 86441664369572614550798358) (lf 8855220867485170778140) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 738668413341433870) (lf 1531963) (lf 1531963)) (node (lf 1117024664621465828) (lf 9445804903823055896596) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1135030265627770976) (lf 15503515811) (lf 15503515811)) (node (lf 70922862567457) (lf 1044913188270882828) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175177905) (lf 8191147092427720228900) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 127555362455564) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497172) (lf 9445795892225754628108) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846250171) (lf 1071986469256413292) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539944263818) (lf 138551351017536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93091568025198314593337380) (lf 130853897093162) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838113) (lf 8781713106670514438158) (lf 8657838113) (lf 8657838113)) (lf 141304224555201)) (node (node (lf 7010483411371519295630) (lf 1135023664799907868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 127553282048020) (lf 33539064504365) (lf 33539064504365)) (node (lf 68726792478821) (lf 999883785980166170) (lf 68726792478821) (lf 68726792478821)) (lf 3178813))) (node (node (node (lf 10134560903) (lf 11678081070) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289445) (lf 98415821258766) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 6936669403027247153164) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056419) (lf 1153049058962571300) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026049810447) (lf 1071955127135223822) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549304248956272664) (lf 6493947546356924235790) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445872513900345131196)) (node (node (lf 2214830101) (lf 136355548954736) (lf 2214830101) (lf 2214830101)) (node (lf 1564857) (lf 1112518862949941308) (lf 1564857) (lf 1564857)) (node (lf 7315693667) (lf 6493992585651732906004) (lf 7315693667) (lf 7315693667)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 9297969755648862617644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95507501207548606221221916) (lf 792721504474628128) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298240007368016167116) (lf 9445732849527552720922) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244363))) (node (node (node (lf 1138699) (lf 1008889888743620632) (lf 1138699) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 98418102960176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 876635) (lf 6493992581253686394892) (lf 876635) (lf 876635)) (node (lf 16712114357) (lf 1071986461069115434) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 136350985551916) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1112479278651703328) (lf 35737416622121) (lf 35737416622121)) (node (lf 191323345518682) (lf 738668407033200654) (lf 191323345518682) (lf 191323345518682)) (lf 9445881521099734106334)) (node (node (lf 103914654638221) (lf 1080980469002928152) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639541) (lf 639588122027474956) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 8707655917696434176020) (lf 1892455) (lf 1892455)) (lf 3244315)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 103363220308010) (lf 139100905906333) (lf 139100905906333)) (node (lf 132507192090855) (lf 846764694902751264) (lf 132507192090855) (lf 132507192090855)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 9298023803242437673012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 1153043559525384286) (lf 12819325103) (lf 12819325103)) (node (lf 1657395039200722992) (lf 1071984265401319456) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1171471) (lf 1008911878976176192) (lf 1171471) (lf 1171471)) (node (lf 33538124849165) (lf 806222408020246540) (lf 33538124849165) (lf 33538124849165)) (node (lf 1966304) (lf 1044938477038698508) (lf 1966304) (lf 1966304)) (node (lf 1153058410315186360) (lf 8781650081564498575420) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (node (lf 1080969475564863656) (lf 127555362652196) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1144037465621479638) (lf 8191201123528620867598) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002361)) (node (node (lf 122606352326811) (lf 7084387479601361141788) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 999877191729397774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117024664621449384) (lf 6936696432321592819738) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3178801))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1117024663211278448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 5903624713299868942348) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248952497) (lf 9445525689442251440164) (lf 17248952497) (lf 17248952497))) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 1071955127001006092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134423) (lf 6051198666989325418510) (lf 14430134423) (lf 14430134423)) (lf 8658067565)) (node (node (lf 18143888236565) (lf 15302557796) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447573) (lf 127555362750512) (lf 103916265447573) (lf 103916265447573)) (node (lf 141302345490593) (lf 6493947549655459119124) (lf 141302345490593) (lf 141302345490593)) (lf 141303419248833)) (node (node (lf 8191210140627843072142) (lf 954857689606094878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 720660611901685786) (lf 68723570860077) (lf 68723570860077)) (node (lf 68726792429613) (lf 1153006175592464410) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 1736843) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 98416626565146) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595480224) (lf 8781343810401557757964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859763) (lf 127555160375338) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458762415) (lf 738671706172063764) (lf 131404458762415) (lf 131404458762415)) (node (lf 1007707) (lf 8707556835206096961550) (lf 1007707) (lf 1007707)) (lf 1153060609204256956)) (node (node (lf 33537050976269) (lf 139654620758136) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564851) (lf 1153043562411065438) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 8781388850795878055956) (lf 7852564517) (lf 7852564517)) (lf 3326221)) (node (node (lf 106113677910169) (lf 8412580083304722071596) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187757) (lf 1062937482117349408) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298226494919463764140) (lf 8781713113267584204826) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162451))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 103363220791356) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679499) (lf 8707601870102859120652) (lf 1679499) (lf 1679499)) (node (lf 16443547861) (lf 1044938479454617648) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 102266258800686) (lf 10671546503) (lf 10671546503)) (node (lf 11215908654132681343016) (lf 135800423792672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 191323345518620) (lf 1044925283033186318) (lf 191323345518620) (lf 191323345518620)) (lf 9408965512754617893054)) (node (node (lf 846764701413228684) (lf 954855490448588828) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3825541145) (lf 738667313829806092) (lf 3825541145) (lf 3825541145)) (node (lf 16040927463) (lf 1044938477575569428) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 15235063971) (lf 9298276000423524368428) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 130851011412010) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132507192058031) (lf 1071944679626719264) (lf 132507192058031) (lf 132507192058031)) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1135023667215827008) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 1071986462813962348) (lf 17114325167) (lf 17114325167)) (node (lf 17248952559) (lf 9445804910420125663264) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593105863866925062) (lf 136353670062200) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511141) (lf 806234502648332300) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1044957168736649228) (lf 14295916691) (lf 14295916691)) (node (lf 8523833403) (lf 8781713131959281877052) (lf 8523833403) (lf 8523833403))) (node (node (lf 85232590831888008332066826) (lf 138550948364346) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 1071946878650048548) (lf 417827) (lf 417827)) (node (lf 1843297) (lf 9445579720543152078862) (lf 1843297) (lf 1843297)) (lf 141304358969585)) (node (node (lf 122608365609119) (lf 9298023790048298139676) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004373065261234) (lf 1152999579060273166) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7449960491) (lf 738675004102967322) (lf 7449960491) (lf 7449960491)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 1333096279248805924) (lf 1144052858045317244) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 106115691323553) (lf 1044916486805815308) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056437) (lf 8781496945983028166692) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 806232303759261710) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 8191020979543525720078) (lf 6510272537) (lf 6510272537)) (lf 8389500989)) (node (node (lf 15944730714125) (lf 17047388286) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702859460757) (lf 1153018270220443696) (lf 134702859460757) (lf 134702859460757)) (node (lf 7181475939) (lf 9445426601454356086804) (lf 7181475939) (lf 7181475939)) (lf 9482770504547611443392)) (node (node (lf 35736342749213) (lf 7084333445201925619756) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311925) (lf 846761401468289050) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788191944845590572) (lf 8781442897289941483546) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 16107266160) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 87970058002464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503908999) (lf 6493974566855176880140) (lf 15503908999) (lf 15503908999)) (node (lf 8389599349) (lf 127555965780010) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822122132367603810436) (lf 95669054717996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855780697969049742) (lf 1071955127537877012) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846151899) (lf 720654008523685902) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634747966)) (node (node (lf 88521223397525) (lf 954848893110288408) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564823) (lf 129757942308972) (lf 1564823) (lf 1564823)) (node (lf 130307766132901) (lf 999880487445282836) (lf 130307766132901) (lf 130307766132901)) (lf 3293455)) (node (node (lf 123705863938201) (lf 9371810775139363586092) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021037) (lf 792723703497883684) (lf 139100906021037) (lf 139100906021037)) (node (lf 69826572574767) (lf 6493992592248802672672) (lf 69826572574767) (lf 69826572574767)) (lf 3178845))) (node (node (node (lf 1155085) (lf 963857191004717086) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 15570722952) (lf 33538124898341) (lf 33538124898341)) (node (lf 128657491853450) (lf 846753699786473484) (lf 128657491853450) (lf 128657491853450)) (node (lf 974951) (lf 1044957171152568368) (lf 974951) (lf 974951))) (node (node (lf 88520954929301) (lf 125356003328046) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333661736) (lf 127555362619424) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 105784551419033653416149022) (lf 792711602964348942) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841377)) (node (node (lf 18144022454295) (lf 6862963500321660567580) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622745) (lf 999876092217769996) (lf 12416622745) (lf 12416622745)) (node (lf 16040911015) (lf 1044957169273520148) (lf 16040911015) (lf 16040911015)) (lf 3326241)) (node (node (lf 55528894308389) (lf 8412580084404233699374) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 127555161096240) (lf 4362592315) (lf 4362592315)) (node (lf 140203773485231) (lf 1044931881311010848) (lf 140203773485231) (lf 140203773485231)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 1117009267498352686) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 127555966402620) (lf 8523341883) (lf 8523341883)) (node (lf 1144046262788341934) (lf 8707709967489032486944) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049477) (lf 1008898684836642856) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964941) (lf 129751499858028) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989263) (lf 6936768482219049484300) (lf 6375989263) (lf 6375989263)) (node (lf 2039929) (lf 1071984266475061296) (lf 2039929) (lf 2039929))) (node (node (lf 101715094446217) (lf 139649654702126) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607919) (lf 1071955128343183392) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202833862871) (lf 1071934784022069262) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743041)) (node (node (lf 17044242358287) (lf 7084333436405832597532) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416524441) (lf 666610819303374862) (lf 12416524441) (lf 12416524441)) (node (lf 136904835915945) (lf 1071984264596013076) (lf 136904835915945) (lf 136904835915945)) (lf 3457321))) (node (node (node (lf 729663413244969092) (lf 3424633) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11342766215) (lf 1026943874570682464) (lf 11342766215) (lf 11342766215)) (node (lf 35738222010417) (lf 6051171644292049518604) (lf 35738222010417) (lf 35738222010417)) (node (lf 132507057856689) (lf 1071946878649974820) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95667109314694) (lf 1144050654123114616) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304007577741) (lf 846775145632071692) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295908500) (lf 1071984264059142156) (lf 14295908500) (lf 14295908500)) (node (lf 17114816747) (lf 1153049062854885470) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466515) (lf 15570722858) (lf 1466515) (lf 1466515)) (node (lf 6510338081) (lf 1062977064938602510) (lf 6510338081) (lf 6510338081)) (lf 141304224751857)) (node (node (lf 122608365592731) (lf 1035944472997576732) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 792714907404861460) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846282987) (lf 8781388854094412939290) (lf 16846282987) (lf 16846282987)) (lf 3522871))) (node (node (node (lf 1543626759) (lf 10604339230) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 135805658841139) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 6051225687487578062860) (lf 141300197728433) (lf 141300197728433)) (node (lf 2023651) (lf 9445732855025110859812) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931263069331460) (lf 105563719991326) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 61026184060943) (lf 127555362471950) (lf 61026184060943) (lf 61026184060943)) (node (lf 794649) (lf 5903651735997144842254) (lf 794649) (lf 794649)) (lf 141304224653501)) (node (node (lf 4093878299) (lf 136354743648356) (lf 4093878299) (lf 4093878299)) (node (lf 9002839869819446395028) (lf 999902479355985980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15504007331) (lf 1044923084412551188) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 53330676293661) (lf 9297942734051098345516) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810925) (lf 1153006176130039834) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104127639781) (lf 1044957169676173338) (lf 139104127639781) (lf 139104127639781)) (lf 3342661))) (node (node (node (lf 756688309476966532) (lf 864774700667502616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 58827831894059) (lf 12013600810) (lf 58827831894059) (lf 58827831894059)) (node (lf 745551) (lf 8781370831999322030092) (lf 745551) (lf 745551)) (node (lf 16980582645) (lf 129757942218794) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 123156845821996) (lf 5838675991) (lf 5838675991)) (node (lf 1071961176664227982) (lf 1071941381091909658) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402715) (lf 8707583856803861233678) (lf 8389402715) (lf 8389402715)) (lf 141304358887615)) (node (node (lf 103914386186381) (lf 954868684319883288) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 1071986465699643500) (lf 4362543157) (lf 4362543157)) (node (lf 1062977070778040484) (lf 6936768486617095995412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326229)) (node (node (lf 1008911880453079196) (lf 1144030865128407084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472861) (lf 1071946880395362340) (lf 139101174472861) (lf 139101174472861)) (node (lf 110620845065368920025317422) (lf 8781388857392947822624) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 9371972905825460846638) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 127558248104030) (lf 12953575599) (lf 12953575599)) (node (lf 70926084202545) (lf 8707863089876363362336) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 918828891447050372) (lf 1008905281906409524) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350157) (lf 130851011485806) (lf 33538393350157) (lf 33538393350157)) (node (lf 1835212) (lf 8781442889593360089100) (lf 1835212) (lf 1835212)) (node (lf 9445854497302812360888) (lf 9445804919216218685488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635278484) (lf 136351522422836) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080961229026328744) (lf 806241101328810020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610245099679) (lf 8707655914397899292686) (lf 122610245099679) (lf 122610245099679)) (lf 70926889394241)) (node (node (lf 88521357615255) (lf 6862999529118679597084) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064422427) (lf 78074452721678) (lf 33539064422427) (lf 33539064422427)) (node (lf 1080992019110461608) (lf 6051252716781923729434) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260715))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 11745419399) (lf 1117018066141511780) (lf 11745419399) (lf 11745419399)) (node (lf 35737953509409) (lf 8707502790911056789516) (lf 35737953509409) (lf 35737953509409)) (node (lf 17248952553) (lf 1044931881579446308) (lf 17248952553) (lf 17248952553))) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 130304812884109) (lf 135805256433676) (lf 130304812884109) (lf 130304812884109)) (node (lf 16376307860) (lf 9445804899425009385484) (lf 16376307860) (lf 16376307860)) (node (lf 16846119099) (lf 1153051262549229676) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 139650862661696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 93091568025198314593337364) (lf 140749501890602) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8657838113) (lf 9445795893325266255886) (lf 8657838113) (lf 8657838113)) (lf 141303956250849)) (node (node (lf 8191075032088930599054) (lf 8855446047466539712540) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504349) (lf 1062930885047582740) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930565189677) (lf 127553683931162) (lf 59930565189677) (lf 59930565189677)) (lf 3277117))) (node (node (node (lf 11208302727) (lf 12080734260) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 135799216603150) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197630113) (lf 8191048000041778364428) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056403) (lf 9445795905419894161444) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657349) (lf 139648580960286) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524477583) (lf 1152999578522771470) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794139) (lf 6936669404126758780942) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 33537319477261) (lf 138554572243056) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515687) (lf 1071960072789655603) (lf 1515687) (lf 1515687)) (node (lf 6778806309) (lf 8191093040436098662420) (lf 6778806309) (lf 6778806309)) (lf 3244301)) (node (node (lf 10625756967207516209176) (lf 7084387488397454164012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 846764700003172384) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298240007368016167084) (lf 1062977065743908890) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260747))) (node (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 90068884532266470469812234) (lf 135801498304560) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1486246157188972554) (lf 6936714439023520940044) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16980549861) (lf 1153051255569743914) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 138550008840236) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688745) (lf 87964353118240) (lf 62125695688745) (lf 62125695688745)) (node (lf 191321466421276) (lf 6493992582353198022670) (lf 191321466421276) (lf 191321466421276)) (lf 9445881521099734106302)) (node (node (lf 103914386137229) (lf 1135023664531472408) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543145) (lf 666609719791747084) (lf 4362543145) (lf 4362543145)) (node (lf 1612353544697692198) (lf 8781442893991406600212) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3277083)) (node (node (lf 2885984291) (lf 9371972904725949218860) (lf 2885984291) (lf 2885984291)) (node (lf 7084401006900703232156) (lf 122054918258730) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140203907735787) (lf 999887084515049504) (lf 140203907735787) (lf 140203907735787)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 9298023806540972556346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 129757942448236) (lf 12819325087) (lf 12819325087)) (node (lf 16175194349) (lf 1153049058694135840) (lf 16175194349) (lf 16175194349))) (node (node (lf 43433863667727) (lf 1116998270033264704) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723173) (lf 806229005090111500) (lf 59927477723173) (lf 59927477723173)) (node (lf 1522266157846519826) (lf 8707709956493916209164) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8523849851) (lf 1062977068025610300) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 127554355650596) (lf 1466419) (lf 1466419)) (node (lf 1008928926708973726) (lf 1044938477172916238) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304359002353)) (node (node (lf 88521357582479) (lf 954868684588318748) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 127552879394830) (lf 105016045559963) (lf 105016045559963)) (node (lf 1925227) (lf 1044923084815204378) (lf 1925227) (lf 1925227)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 1135039061720793200) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 6051198665889813790732) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445818464107210014896) (lf 8191201135623248773156) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161191059) (lf 14228357148) (lf 14161191059) (lf 14161191059)) (node (lf 1062952877965025420) (lf 1112519959240359948) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14967038103) (lf 666610812995141646) (lf 14967038103) (lf 14967038103)) (lf 70926889492541)) (node (node (lf 18143888236557) (lf 16107864176) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 1062947930162167856) (lf 101716973625493) (lf 101716973625493)) (node (lf 17248821409) (lf 6936669407425293664276) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700928)) (node (node (lf 8191210140077751713934) (lf 8855211861385427648542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 738675010411200538) (lf 68723570860061) (lf 68723570860061)) (node (lf 13429788193594314408036) (lf 8191147086930162090010) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425))) (node (node (node (lf 1171591) (lf 14362435670) (lf 1171591) (lf 1171591)) (node (lf 128105521225897) (lf 84671523119130) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602264933327044768) (lf 9445426597056309575692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1728691) (lf 1062946276330831914) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 14228455464) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221903) (lf 738671710735466516) (lf 131403519221903) (lf 131403519221903)) (node (lf 745499) (lf 8781343811501069385742) (lf 745499) (lf 745499)) (lf 2089087)) (node (node (lf 1946329101) (lf 139654889193596) (lf 1946329101) (lf 1946329101)) (node (lf 1466535) (lf 1153057309192093790) (lf 1466535) (lf 1466535)) (node (lf 130307766132963) (lf 9445471637450629873684) (lf 130307766132963) (lf 130307766132963)) (lf 3162383)) (node (node (lf 123705863954585) (lf 8855301941074556616748) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187741) (lf 1071944681372106784) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298240007367613317292) (lf 9445795899922336022554) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342675))) (node (node (node (lf 1155211) (lf 1144000076588236828) (lf 1155211) (lf 1155211)) (node (lf 33538393350187) (lf 122054918258739) (lf 33538393350187) (lf 33538393350187)) (node (lf 1925339) (lf 8781388846397831544844) (lf 1925339) (lf 1925339)) (node (lf 16443416757) (lf 8707709976285125509168) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429708439) (lf 105564793733166) (lf 14429708439) (lf 14429708439)) (node (lf 91882494649641645491191848) (lf 1112485875721568288) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1826911) (lf 8707601871202370748430) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 846763051944411276) (lf 8855193845887406506012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8120639513) (lf 76974941093900) (lf 8120639513) (lf 8120639513)) (node (lf 131407277777063) (lf 8707709960891962720276) (lf 131407277777063) (lf 131407277777063)) (lf 3178785)) (node (node (lf 1017911383462019235) (lf 9372062976718496792620) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 140746616209450) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140203907735727) (lf 1153009474127347744) (lf 140203907735727) (lf 140203907735727)) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1144030866470584384) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1153051256106778732) (lf 17114325151) (lf 17114325151)) (node (lf 141303419363505) (lf 792723697592254500) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9961593105864873598986) (lf 1008923973604081750) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318390243469) (lf 1112479277309526028) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8707863078881247084556) (lf 14698602707) (lf 14698602707)) (node (lf 17114833147) (lf 9445795918614033694780) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590957989897477251082) (lf 14228652096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 1071955128611618852) (lf 417811) (lf 417811)) (node (lf 794719) (lf 1044957168870866958) (lf 794719) (lf 794719)) (lf 141304358969569)) (node (node (lf 87421577519247) (lf 9371810766343270563868) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126003273486450842) (lf 693635715602530324) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16040960235) (lf 6493992588950267789338) (lf 16040960235) (lf 16040960235)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 9372026976508780085344) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 8707529812508821061644) (lf 141300197744817) (lf 141300197744817)) (node (lf 2007267) (lf 9445579732637779984420) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 26941189349391) (lf 806234502782550030) (lf 26941189349391) (lf 26941189349391)) (node (lf 991319) (lf 1044916486940033038) (lf 991319) (lf 991319)) (lf 114852675792889672658419772)) (node (node (lf 33537051025429) (lf 136354475212896) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702322458773) (lf 1153019922709741616) (lf 134702322458773) (lf 134702322458773)) (node (lf 15504023779) (lf 6051252713483388846100) (lf 15504023779) (lf 15504023779)) (lf 9482761497348356702400)) (node (node (lf 35736342749209) (lf 954858790057263148) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221912093) (lf 999883788799164442) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429788193594314358828) (lf 9445525683944693301274) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178821))) (node (node (node (lf 92919001325701) (lf 16644137080) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 135800424562720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1884374) (lf 6936696424625011425292) (lf 1884374) (lf 1884374)) (node (lf 8121131061) (lf 1062952873400696874) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 98967589650476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1071961176731410598) (lf 1153019920830693396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070875) (lf 6493974567954688507918) (lf 14967070875) (lf 14967070875)) (lf 115457138711704186634616894)) (node (node (lf 88521223397517) (lf 8264843990133075312664) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023615) (lf 130857454428270) (lf 2023615) (lf 2023615)) (node (lf 134705812644005) (lf 127553281277972) (lf 134705812644005) (lf 134705812644005)) (lf 3326223)) (node (node (lf 123708011454621) (lf 963886880033259564) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021021) (lf 846766899026427940) (lf 139100906021021) (lf 139100906021021)) (node (lf 69826438291535) (lf 6936714450018637217824) (lf 69826438291535) (lf 69826438291535)) (lf 3195229))) (node (node (node (lf 1206980094170578948) (lf 1008893187278503966) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 24741897609229) (lf 15570370679) (lf 24741897609229) (lf 24741897609229)) (node (lf 1941709) (lf 999876089398771724) (lf 1941709) (lf 1941709)) (node (lf 2040055) (lf 8707863098672456384560) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 126455514972206) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 135805256597536) (lf 97318524526761) (lf 97318524526761)) (node (lf 105785658228184424664121374) (lf 846754799298101262) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 18144022454287) (lf 7084324429206577840156) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 127552745177100) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266394278) (lf 8707863083279293595668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941)) (node (node (lf 55528894341157) (lf 8855301942174068244526) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 1062946278210371632) (lf 4362592287) (lf 4362592287)) (node (lf 140203773452463) (lf 8707655924293503942688) (lf 140203773452463) (lf 140203773452463)) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3260783) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 1135023666007867438) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 1062952875280138300) (lf 8523341871) (lf 8523341871)) (node (lf 1974385) (lf 8781496943784004911136) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1008900883859898412) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350181) (lf 135805524836460) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731087) (lf 8191147079233580695564) (lf 7449731087) (lf 7449731087)) (node (lf 13872528070710259515448) (lf 1153049059767877680) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 1112519960582537248) (lf 106114751766697) (lf 106114751766697)) (node (lf 123710025162911) (lf 1152999578522697742) (lf 123710025162911) (lf 123710025162911)) (lf 70927023611969)) (node (node (lf 34636696870927) (lf 954858788983521308) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622825) (lf 693632417067646990) (lf 16711622825) (lf 16711622825)) (node (lf 132506789388457) (lf 1153049057888829460) (lf 132506789388457) (lf 132506789388457)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 1080987070099226720) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 639588115719241740) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952557) (lf 1153011673150603300) (lf 17248952557) (lf 17248952557))) (node (node (lf 95668115988618) (lf 94568200896536) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915460010125) (lf 999897532962947084) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154714497172) (lf 1153049057351958540) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816731) (lf 8781713150650979549278) (lf 17114816731) (lf 17114816731))) (node (node (lf 6862900449933387776138) (lf 131954281152576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482805) (lf 129754385449002) (lf 1482805) (lf 1482805)) (node (lf 1056865) (lf 1071984264193359886) (lf 1056865) (lf 1056865)) (lf 141304224751841)) (node (node (lf 122606218043535) (lf 1080980469271363612) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026781) (lf 846758102933405716) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126030764565946594) (lf 792718200034115610) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391803))) (node (node (node (lf 2617368583) (lf 11275427880) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 98415687041036) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728417) (lf 693631311247785996) (lf 141300197728417) (lf 141300197728417)) (node (lf 2023635) (lf 1062977066414997540) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 14228373534) (lf 86321931657363) (lf 86321931657363)) (node (lf 25841409253391) (lf 1062947927880466446) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120967193) (lf 6051225688587089690638) (lf 8120967193) (lf 8120967193)) (lf 139104664527037)) (node (node (lf 18143888187405) (lf 138553766936676) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 135805256826940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15772442787) (lf 8707583860102396117012) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 53330676293657) (lf 6862999537914772619308) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810909) (lf 738678308946083872) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307900350637) (lf 8707863086577828479002) (lf 130307900350637) (lf 130307900350637)) (lf 3162443))) (node (node (node (lf 92369178402950) (lf 116558434230296) (lf 92369178402950) (lf 92369178402950)) (node (lf 90067113590792198824411146) (lf 9127780394) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 876623) (lf 9445453618654073847820) (lf 876623) (lf 876623)) (node (lf 16712114405) (lf 130857453862954) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 125355869110316) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 738678303241830432) (lf 1450033) (lf 1450033)) (node (lf 8389353501) (lf 8781370833098833657870) (lf 8389353501) (lf 8389353501)) (lf 141304358756543)) (node (node (lf 88521223348365) (lf 1008922874964869144) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639465) (lf 1112519965682810988) (lf 3825639465) (lf 3825639465)) (node (lf 1099008066820260004) (lf 8191147083631627206676) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162395)) (node (node (lf 1008911880453079192) (lf 8855446056262632734764) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 103915996946589) (lf 1153011673688178724) (lf 103915996946589) (lf 103915996946589)) (node (lf 110621361578709332567638062) (lf 9445471644047699640352) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3162463)))) (node (node (node (node (lf 9518673074317735018500) (lf 3408241) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 99517413499013) (lf 7084387492795500675124) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 1062971566977810526) (lf 12953575583) (lf 12953575583)) (node (lf 70926084186161) (lf 8781650066171335786528) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 918828892453707914) (lf 1008908580441292858) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 59927477755949) (lf 140749501956224) (lf 59927477755949) (lf 59927477755949)) (node (lf 1966284) (lf 9445525676248111906828) (lf 1966284) (lf 1966284)) (node (lf 1153058410315284664) (lf 1044957171957874748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278472) (lf 138550545711156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564880044) (lf 1112511164757819428) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202699612319) (lf 8781442890692871716878) (lf 140202699612319) (lf 140202699612319)) (lf 70926621089857)) (node (node (lf 88521357615247) (lf 7084360458003596869660) (lf 88521357615247) (lf 88521357615247)) (node (lf 67623924883483) (lf 792711608869978126) (lf 67623924883483) (lf 67623924883483)) (node (lf 1117020816129425576) (lf 720660605593452570) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 1135032464651026532) (lf 15503581351) (lf 15503581351)) (node (lf 70922862469153) (lf 8781289767206029213708) (lf 70922862469153) (lf 70922862469153)) (node (lf 141303419314353) (lf 8707655926492527198244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580074636) (lf 1062947927746248716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 5682263785514463297550) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1153052362060857454) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 14363033686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93091568007182266614972436) (lf 140754065293354) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 17248821471) (lf 9445804900524521013262) (lf 17248821471) (lf 17248821471)) (lf 141303956250817)) (node (node (lf 8191210140627843104918) (lf 9372026939125384740892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 1071938084302340116) (lf 68723570860085) (lf 68723570860085)) (node (lf 68727060930661) (lf 1062934181702877210) (lf 68727060930661) (lf 68727060930661)) (lf 3309885))) (node (node (node (lf 1122439) (lf 12483387450) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 98416223911956) (lf 128105521160357) (lf 128105521160357)) (node (lf 7121298999747529801888) (lf 1044919785340747788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056371) (lf 846773490995822634) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 94569274638376) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 1153019920428040206) (lf 131403519221927) (lf 131403519221927)) (node (lf 778331) (lf 8191048001141289992206) (lf 778331) (lf 778331)) (lf 1153060609606910140)) (node (node (lf 2214830093) (lf 139654083887216) (lf 2214830093) (lf 2214830093)) (node (lf 1515671) (lf 1153024870713393212) (lf 1515671) (lf 1515671)) (node (lf 7852630117) (lf 1044925283435839508) (lf 7852630117) (lf 7852630117)) (lf 3260685)) (node (node (lf 88521357631641) (lf 9297996777246626889772) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714816837451367415836) (lf 999887087334047776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8855504637150434525356) (lf 1071984264998666266) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293515))) (node (node (node (lf 122891) (lf 1008892087766876188) (lf 122891) (lf 122891)) (node (lf 90068884532267569981440010) (lf 103363220308019) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794253) (lf 8191093036038052151308) (lf 1794253) (lf 1794253)) (node (lf 16980549845) (lf 1153052355081388074) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 139649520484396) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446959) (lf 98417028448288) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567320846489042972) (lf 6936714440123032567822) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 9445881521099733975230)) (node (node (lf 720662262378037388) (lf 6420223628153316507676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362543129) (lf 693631317556019212) (lf 4362543129) (lf 4362543129)) (node (lf 1612353545167495206) (lf 9445525680646158417940) (lf 1612353545167495206) (lf 1612353545167495206)) (lf 3293467)) (node (node (lf 2886000675) (lf 9298239971626505338924) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697964) (lf 15570370602) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132507192090799) (lf 127554086584352) (lf 132507192090799) (lf 132507192090799)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1080980471687282752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 130857454076014) (lf 17114325179) (lf 17114325179)) (node (lf 16175194345) (lf 8781713116566119088160) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961448981879698046982) (lf 1144019867797536832) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 806232303625043980) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 8781496932788888633356) (lf 14430150867) (lf 14430150867)) (node (lf 8389615723) (lf 1071984267280367676) (lf 8389615723) (lf 8389615723))) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 135805256630308) (lf 434227) (lf 434227)) (node (lf 1144037465621479582) (lf 8707709957593427836942) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304359002337)) (node (node (lf 105014166282383) (lf 8855301932278463594524) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393243) (lf 1062927586512699406) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449976939) (lf 8707583863400931000346) (lf 7449976939) (lf 7449976939)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 1144046260975550576) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421857) (lf 6493920523659648335884) (lf 106115691421857) (lf 106115691421857)) (node (lf 111830139851395718072385586) (lf 1044938478649311268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877763625100) (lf 1153019920293822476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951382) (lf 6493920524759159963662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067517)) (node (node (lf 33537319477275) (lf 16644735096) (lf 33537319477275) (lf 33537319477275)) (node (lf 103915996881045) (lf 1071953475719815216) (lf 103915996881045) (lf 103915996881045)) (node (lf 140752589668512) (lf 8707556838504631844884) (lf 140752589668512) (lf 140752589668512)) (lf 9482770506747171569856)) (node (node (lf 1318945) (lf 9371720695450234617886) (lf 1318945) (lf 1318945)) (node (lf 35738221977645) (lf 84671522488346) (lf 35738221977645) (lf 35738221977645)) (node (lf 13429734148749317144620) (lf 1044931880908357658) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408193))) (node (node (node (lf 1237127) (lf 15033524320) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 87970057445408) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602263833815416992) (lf 6051252709085342334988) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9224480056518695862450) (lf 1153018270220419114) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 127555362521108) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 9445426598155821203470) (lf 6376087579) (lf 6376087579)) (lf 70927023726687)) (node (node (lf 4093878293) (lf 6420169582758764707864) (lf 4093878293) (lf 4093878293)) (node (lf 1466519) (lf 129757942218803) (lf 1466519) (lf 1466519)) (node (lf 130307497681061) (lf 792714901499232276) (lf 130307497681061) (lf 130307497681061)) (lf 3211535)) (node (node (lf 123708011454623) (lf 9150449846254446313516) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665325) (lf 1153009474664923168) (lf 103916399665325) (lf 103916399665325)) (node (lf 1957999) (lf 9445804907121590779930) (lf 1957999) (lf 1957999)) (lf 3227993))) (node (node (node (lf 1171595) (lf 783713205909569566) (lf 1171595) (lf 1171595)) (node (lf 26941055131661) (lf 122054918463582) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794187) (lf 9445471633052583362572) (lf 1794187) (lf 1794187)) (node (lf 991351) (lf 8781496952580097933360) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 14228504622) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 846775146974248992) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825364418591) (lf 8781388847497343172622) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841401)) (node (node (lf 846764701413179532) (lf 6420241642551826022428) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526453) (lf 792710509358350348) (lf 12953526453) (lf 12953526453)) (node (lf 15638257831) (lf 8781496937186935144468) (lf 15638257831) (lf 15638257831)) (lf 3211553)) (node (node (lf 1351717) (lf 9372080991117006307372) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 846773496096194608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140203773485287) (lf 6936768493214165762080) (lf 140203773485287) (lf 140203773485287)) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 9150666030031676768320) (lf 6912548903) (lf 6912548903)) (node (lf 9371810785588751483038) (lf 1153052355618406510) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16175194289) (lf 999889283538305060) (lf 16175194289) (lf 16175194289))) (node (node (lf 81605370723245044522893318) (lf 1117010364661170262) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577765) (lf 98415686270988) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 8781650055176219508748) (lf 14430134419) (lf 14430134419)) (node (lf 16980599019) (lf 9445804925813288452156) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 117660629778496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 98418102239274) (lf 1482931) (lf 1482931)) (node (lf 8657838175) (lf 8707863079980758712334) (lf 8657838175) (lf 8657838175)) (lf 141304358969537)) (node (node (lf 122606218076311) (lf 963886878959517724) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 720657313366802452) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726115) (lf 8191093043734633545754) (lf 15906726115) (lf 15906726115)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 9298276037806919712880) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557171377) (lf 8781316788803793485836) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007251) (lf 1044957170347261988) (lf 2007251) (lf 2007251))) (node (node (lf 10182728842672787832836) (lf 94568603549726) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 61026184060971) (lf 98415820488718) (lf 61026184060971) (lf 61026184060971)) (node (lf 712729) (lf 8707529813608332689422) (lf 712729) (lf 712729)) (lf 141304224768189)) (node (node (lf 1946378261) (lf 138553498501216) (lf 1946378261) (lf 1946378261)) (node (lf 6936804533563976614036) (lf 1153018270221000752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15772459235) (lf 720657307058569236) (lf 15772459235) (lf 15772459235)) (lf 3162371)) (node (node (lf 53328528793625) (lf 8264925065921484406828) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 127553684701210) (lf 68723839311917) (lf 68723839311917)) (node (lf 132507057873125) (lf 8191201130125690634266) (lf 132507057873125) (lf 132507057873125)) (lf 3227973))) (node (node (node (lf 756688309476966532) (lf 16912572540) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 98417297653796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1753222) (lf 8191075021639542636556) (lf 1753222) (lf 1753222)) (node (lf 8389566565) (lf 1153024867290284074) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 102266124582956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071953480082833550) (lf 84665818234906) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569883) (lf 6936696425724523053070) (lf 14698569883) (lf 14698569883)) (lf 115457138711701987074490430)) (node (node (lf 103914654638235) (lf 6420241640352802766872) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 135805659840622) (lf 1368215) (lf 1368215)) (node (lf 134706081079461) (lf 1062930883167993876) (lf 134706081079461) (lf 134706081079461)) (lf 3195157)) (node (node (lf 123708011454617) (lf 1008922876307046444) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 999889286357303332) (lf 106115557138589) (lf 106115557138589)) (node (lf 69826438291503) (lf 8191093047033168429088) (lf 69826438291503) (lf 69826438291503)) (lf 3244381))) (node (node (node (lf 1206988890263601156) (lf 1116979578335592478) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926403964965) (lf 16577790088) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679501) (lf 127552744407052) (lf 1679501) (lf 1679501)) (node (lf 2089207) (lf 8781650074967428808752) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929289) (lf 131953073193006) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 1062947929088426016) (lf 132503030849709) (lf 132503030849709)) (node (lf 123710025195735) (lf 999877188910399502) (lf 123710025195735) (lf 123710025195735)) (lf 70927023808625)) (node (node (lf 52229017165851) (lf 954857689471877148) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 1062926487001071628) (lf 12953526441) (lf 12953526441)) (node (lf 132506789404901) (lf 8781650059574266019860) (lf 132506789404901) (lf 132506789404901)) (lf 3309861)) (node (node (lf 88253503491431971867082756) (lf 9298023799943902789678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 1071953477465129008) (lf 8523358271) (lf 8523358271)) (node (lf 1144046262788374758) (lf 8781442900588476366880) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 8855446057362144362542) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 1071960074534895676) (lf 8523341855) (lf 8523341855)) (node (lf 70926084202605) (lf 9445579730438756728864) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 774704907278172292) (lf 116559910625326) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 130851011412019) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079629) (lf 1044931879968833548) (lf 16175079629) (lf 16175079629)) (node (lf 141303956185273) (lf 8781713125362212110384) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 1153057305031344160) (lf 132503030833321) (lf 132503030833321)) (node (lf 140202833862815) (lf 8191147080333092323342) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 8264925057125391384604) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 720654014831919118) (lf 16711622809) (lf 16711622809)) (node (lf 136905372803241) (lf 8781713109969049321492) (lf 136905372803241) (lf 136905372803241)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3473785) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 1117015867118256224) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567473) (lf 6493893502061884063756) (lf 70922862567473) (lf 70922862567473)) (node (lf 141303419347121) (lf 6936768495413189017636) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 783713206178758790) (lf 14228324376) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304812884133) (lf 1112511163147206668) (lf 130304812884133) (lf 130304812884133)) (node (lf 134154714497172) (lf 8781713105571002810380) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816699) (lf 9445795937305731367006) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661720085) (lf 130849266098218) (lf 33538661720085) (lf 33538661720085)) (node (lf 794657) (lf 1153049057486176270) (lf 794657) (lf 794657)) (lf 141304224686305)) (node (node (lf 122608365592719) (lf 1117009266290393116) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 999880490264281108) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941613) (lf 846761396367867930) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 11543863340) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 135799082385420) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115288670369) (lf 6493947545257412608012) (lf 106115288670369) (lf 106115288670369)) (node (lf 2023603) (lf 1071984265669754916) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 123155906297886) (lf 99516071190675) (lf 99516071190675)) (node (lf 34637770743823) (lf 1112518859862933518) (lf 34637770743823) (lf 34637770743823)) (node (lf 991257) (lf 693632410759413774) (lf 991257) (lf 991257)) (lf 1153060609606975724)) (node (node (lf 33537319477269) (lf 139653278580836) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515699) (lf 1062952878165819452) (lf 1515699) (lf 1515699)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 87970057371680) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104396091565) (lf 8781650062872800903194) (lf 139104396091565) (lf 139104396091565)) (lf 3195211))) (node (node (node (lf 92369178402948) (lf 963853892469833752) (lf 92369178402948) (lf 92369178402948)) (node (lf 90068884478223274941366282) (lf 16577003562) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 647179) (lf 738667307521572876) (lf 647179) (lf 647179)) (node (lf 16712114389) (lf 140753058660394) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 131952938975276) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 738678307805233184) (lf 35737416622125) (lf 35737416622125)) (node (lf 8389402653) (lf 9445453619753585475598) (lf 8389402653) (lf 8389402653)) (lf 140203773386943)) (node (node (lf 103914654638229) (lf 1026937273474383896) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825639449) (lf 1153052355081388083) (lf 3825639449) (lf 3825639449)) (node (lf 1099008067021611172) (lf 1044931880505704468) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195163)) (node (node (lf 1008911880453062808) (lf 8486529189186280128556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971869) (lf 96766150443050) (lf 139100905971869) (lf 139100905971869)) (node (lf 110621361578709332299202606) (lf 792721498568998944) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 9297996781644673400884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 1071978766232567902) (lf 17114341567) (lf 17114341567)) (node (lf 1657386792662171696) (lf 1062977066146562080) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046286980775231620) (lf 963875882702389312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 140754065358976) (lf 59926672416781) (lf 59926672416781)) (node (lf 16107962572) (lf 8191201122429109239820) (lf 16107962572) (lf 16107962572)) (node (lf 1121531563521933496) (lf 8707863105269526151228) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828750302635262088) (lf 105565599039546) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1080969475564880040) (lf 127554355093540) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140202699579551) (lf 9445525677347623534606) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785)) (node (node (lf 105014166282395) (lf 954862087518453788) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665770) (lf 846754804398522382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117024664621465768) (lf 6493974574551758274586) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326251))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 15503515783) (lf 1144039663905783908) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 5682263784414951669772) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175145137) (lf 8781442902787499622436) (lf 16175145137) (lf 16175145137))) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 1062952877965025444) (lf 1071933684510515212) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14967038163) (lf 5903624714399380570126) (lf 14967038163) (lf 14967038163)) (node (lf 8389615725) (lf 9445804952201567518828) (lf 8389615725) (lf 8389615725))) (node (node (lf 1286173) (lf 15034122336) (lf 1286173) (lf 1286173)) (node (lf 103916265447589) (lf 846775148047990832) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101321377) (lf 5903651739295679725588) (lf 15101321377) (lf 15101321377)) (lf 141303956119745)) (node (node (lf 8191210140627843104910) (lf 7084324430306089467934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 1153002877595156500) (lf 33539064438813) (lf 33539064438813)) (node (lf 68727060930605) (lf 1071941381091835930) (lf 68727060930605) (lf 68727060930605)) (lf 3326269))) (node (node (node (lf 10134610055) (lf 12886040640) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 84671522562074) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933595545776) (lf 8707556834106585333772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859795) (lf 999895880608120874) (lf 1859795) (lf 1859795))) (node (node (lf 117108525703317) (lf 95668786282536) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015240155279) (lf 1152999578523328526) (lf 105015240155279) (lf 105015240155279)) (node (lf 745555) (lf 1044919785474965518) (lf 745555) (lf 745555)) (lf 1139548161054703804)) (node (node (lf 4093911069) (lf 138555109113976) (lf 4093911069) (lf 4093911069)) (node (lf 2023609) (lf 1153057306910392380) (lf 2023609) (lf 2023609)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (lf 3293453)) (node (node (lf 123705863954589) (lf 954868685662060588) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899516968988) (lf 127554087354400) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298240007368015970476) (lf 1153049058291482650) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342667))) (node (node (node (lf 221195) (lf 1080949681804935196) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 103366106611772) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 1044925282898968588) (lf 1925325) (lf 1925325)) (node (lf 16980549813) (lf 8191201142220318539824) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 98967723868206) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446953) (lf 87968916520992) (lf 62126769446953) (lf 62126769446953)) (node (lf 191323345469468) (lf 8191093037137563779086) (lf 191323345469468) (lf 191323345469468)) (lf 9445881518900173848766)) (node (node (lf 846764701413228692) (lf 7084306414808068325404) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8120705081) (lf 720652915320291340) (lf 8120705081) (lf 8120705081)) (node (lf 15638257891) (lf 8191201126827155750932) (lf 15638257891) (lf 15638257891)) (lf 3326235)) (node (node (lf 11208532131) (lf 9372026947921477763116) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 129751499767850) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140203907735783) (lf 1062937480237760544) (lf 140203907735783) (lf 140203907735783)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1117009268706312256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 140753058726016) (lf 12819226783) (lf 12819226783)) (node (lf 132507192074417) (lf 9445795903220870905888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593097067773902854) (lf 123159530528864) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477723149) (lf 1112477078286237708) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698586323) (lf 9445579719443640451084) (lf 14698586323) (lf 14698586323)) (node (lf 8389615675) (lf 1153049060573184060) (lf 8389615675) (lf 8389615675))) (node (node (lf 85231410240267290920763402) (lf 136351925076026) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 1062947929356861476) (lf 483379) (lf 483379)) (node (lf 1144036915530088606) (lf 8781496933888400261134) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304359002305)) (node (node (lf 122606352326799) (lf 9150449837458353291292) (lf 122606352326799) (lf 122606352326799)) (node (lf 855787295844221082) (lf 1071934785767456782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315742763) (lf 8781370839695903424538) (lf 7315742763) (lf 7315742763)) (lf 3326257))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 1333096278779019300) (lf 1144050659022061688) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197744829) (lf 6936642381429482881036) (lf 141300197744829) (lf 141300197744829)) (node (lf 2023669) (lf 8707709969688055742500) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 136349911810076) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 1153057303689166860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794711) (lf 6936642382528994508814) (lf 794711) (lf 794711)) (lf 8389566573)) (node (node (lf 2214830107) (lf 16913170556) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 1071955129416925232) (lf 134702859460773) (lf 134702859460773)) (node (lf 6913040483) (lf 8781343814799604269076) (lf 6913040483) (lf 6913040483)) (lf 9482770506746634698944)) (node (node (lf 18144022470681) (lf 1008922876038610984) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221977629) (lf 792718205939744794) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429788193594314407980) (lf 8707655920994969059354) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440961))) (node (node (node (lf 1368199) (lf 15301959780) (lf 1368199) (lf 1368199)) (node (lf 128105521160329) (lf 98417029218336) (lf 128105521160329) (lf 128105521160329)) (node (lf 21744091140) (lf 720652909012058124) (lf 21744091140) (lf 21744091140)) (node (lf 2007157) (lf 999902477677985834) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 138549740404776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 1071938082557026324) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 6051252710184853962766) (lf 14967070931) (lf 14967070931)) (lf 115457138711704186634747998)) (node (node (lf 4093878285) (lf 7084252369413516525592) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 129757942800492) (lf 1564839) (lf 1564839)) (node (lf 134706081112293) (lf 846758097832984596) (lf 134706081112293) (lf 134706081112293)) (lf 3260687)) (node (node (lf 106113677893785) (lf 9298023798844391161900) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399599773) (lf 90169080627236) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826572574823) (lf 738678302637850656) (lf 69826572574823) (lf 69826572574823)) (lf 3342681))) (node (node (node (lf 1269899) (lf 864777999202385950) (lf 1269899) (lf 1269899)) (node (lf 59926672416811) (lf 15570370611) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925259) (lf 792710503452721164) (lf 1925259) (lf 1925259)) (node (lf 1040503) (lf 9445579739234849751088) (lf 1040503) (lf 1040503))) (node (node (lf 2214797333) (lf 123156980039726) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333678124) (lf 1112492472791433248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105785658228184424664186958) (lf 9445471634152094990350) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841393)) (node (node (lf 1302559) (lf 6641602571436743295004) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 846753704886894604) (lf 12416622761) (lf 12416622761)) (node (lf 16040911075) (lf 9445579723841686962196) (lf 16040911075) (lf 16040911075)) (lf 3277089)) (node (node (lf 29140078370853) (lf 954868685796278318) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 999895883427070000) (lf 1564735) (lf 1564735)) (node (lf 131407411994799) (lf 8191147090228696973344) (lf 131407411994799) (lf 131407411994799)) (lf 3195245)))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 11342766243) (lf 9298239982621621616704) (lf 11342766243) (lf 11342766243)) (node (lf 1581121) (lf 5682236762817187397644) (lf 1581121) (lf 1581121)) (node (lf 141303419347177) (lf 127554355019812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911367) (lf 1117015862219309152) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915728511117) (lf 135799081615372) (lf 103915728511117) (lf 103915728511117)) (node (lf 981902380739747986) (lf 9445732841830971326476) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980599003) (lf 1062977070307311710) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532083) (lf 103366105989162) (lf 1532083) (lf 1532083)) (node (lf 6510338081) (lf 8781650056275731136526) (lf 6510338081) (lf 6510338081)) (lf 141304358904001)) (node (node (lf 105014032031887) (lf 1008922875233304604) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 738671711876317204) (lf 1548349) (lf 1548349)) (node (lf 16846266603) (lf 1044925283838492698) (lf 16846266603) (lf 16846266603)) (lf 3424567))) (node (node (node (lf 738671712145571973) (lf 10201686040) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 97318121824393) (lf 9372063014101892137072) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 9445399575458545303564) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007219) (lf 8707863092075386617892) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931263069331474) (lf 95668115193886) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 34637904994319) (lf 806241099852414990) (lf 34637904994319) (lf 34637904994319)) (node (lf 8120885273) (lf 8781316789903305113614) (lf 8120885273) (lf 8120885273)) (lf 139105067180221)) (node (node (lf 33537051025421) (lf 139653010145376) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 1153057306105086000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15369789603) (lf 6493974571253223391252) (lf 15369789603) (lf 15369789603)) (lf 3227907)) (node (node (lf 53330676293663) (lf 8412499018511429255212) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 1062934183582466074) (lf 68723839311901) (lf 68723839311901)) (node (lf 139104396091627) (lf 8707709964190497603610) (lf 139104396091627) (lf 139104396091627)) (lf 3260741))) (node (node (node (lf 83572078723204) (lf 17046790270) (lf 83572078723204) (lf 83572078723204)) (node (lf 8560118009301034123400) (lf 135800692998180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1884294) (lf 1044923083875680268) (lf 1884294) (lf 1884294)) (node (lf 8389566517) (lf 127558247759914) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957683957892) (lf 105564659515436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176731410574) (lf 98416625795098) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846119067) (lf 8191075022739054264334) (lf 16846119067) (lf 16846119067)) (lf 115457101795695841518534718)) (node (node (lf 86322065875085) (lf 954857689203441688) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023591) (lf 140753059078272) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611234) (lf 1071938082556952596) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227925)) (node (node (lf 864779649745649816) (lf 1117009267364134956) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557073053) (lf 127554355789860) (lf 106115557073053) (lf 106115557073053)) (node (lf 110621361578709332567834702) (lf 1044925284241145888) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277149))) (node (node (node (lf 1206988891270258698) (lf 1134993976845107230) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538124898317) (lf 129751499767859) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906480269) (lf 1062926485121482764) (lf 15906480269) (lf 15906480269)) (node (lf 2023655) (lf 9445732861622180626480) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 136351119769646) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 1112518861070893088) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202833862875) (lf 127552878624782) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808609)) (node (node (lf 34636831121423) (lf 9297933718055750565916) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526425) (lf 1071933686255829004) (lf 12953526425) (lf 12953526425)) (node (lf 136905372803303) (lf 9445732846229017837588) (lf 136905372803303) (lf 136905372803303)) (lf 3375401)) (node (node (lf 88255274378863047984037892) (lf 1008922876441264174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 1153018270757945392) (lf 4228341807) (lf 4228341807)) (node (lf 1080995317913796782) (lf 9445525687243228184608) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p27854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311a089c72f0e621c8437983e5036a01dc039884310be216442d82610cee101c34986590db620cc41b8835106220b43d283d102e23c9c420884d07660c5c089839087a30e7c35d85af108e0f7c1e88841109a04dc1fec31707210f960e081b500ee01d40d5850507ca214c427840d0e5e06a442d80e7097e20fa1f2c1b503820db4427437380ee01d41b8c34d069206a21b6c07700ea0f920e0c1b50382024c37d83711e76217a0e0c6f306e606d403b807300ea210c79d81ab09e6217c33b86930f6e0ff436d883f106607041b6883510821ecc0b8839f085d1ede42f86930cee01dc0da8075035613cc07381a906920fdc209810b109a1edc36d8317074e210441b88310f4a04dc1c847b780ee01d407381a907ee06ac279885f030619dc34986db0dbb1ecc218c83510650e363da842e86e705dc1b8c41f058f06d403b807303763c7c0b680cf10a10b16421826380ee01d41308db302f6341a130c07700ea05f40c08cc8843713540c38118822b2224130888481c73d4403e409380ea343c59e8e55167211dc03b80730126210c1c6811510920b1c16282c91d163cd442081cf1e7606ac42f860109e6141436e8853106620e441a88250f661e7c0b68183107e038c1a2837306e20d9c42d88451026212a0c1c07700ea039c06681a91096104c206884d1d62213a08ac09310860e3403b8dbb00e6323403a841705b20d740d481cf02822102049c0771b7601d4687818702f637fc0c18185167a39540398c8d1672024c0a0884103b2076c41f884f06da10c43db87b3104a20d43cf8833068a086c162884905ba0b642ea84190dba217a049c0771b7601d468781871cfe05ec6ff81771caa01cc646847508e201a479a8f530a2a1e74426838b1cee059c6b6802700f61d443d887cf0126212477e848e8127024c08a8262871b01d403b8855071a213c1f2c40d08a60d340d4438d9e6a01d468788551bfe210403b81ab09e62cf472a8dbb08ea143c42f851107fa03cc0d48413082e2134424838d07160b2413086d71cee211c41983e5106a212c7abc7b31d6121567a981cd10a93d5608c8ec10e8d215642a84c3107d3d4e79a88409ea31d443d887c29e9f105c16c8f4d86ba06a27a5c4710911098e131846a9e6b01dc6dd80730282323277ec0751e69143e0da8077003e004400b80751e9606ac287841b03523bf442a81c5107d3d2e42181bf10a906ee42181bb107d3d260df88609e8f06ec0e2887a9e8b105c16c4f1f90823c7c4214f4382822ec27a0c84f10b61c0442f45538aa6195279fc22105c50e1633d83850cc6161c34548138b0e204a451c4190bfd225644a88a29e6f19bc1a148959e6e225279cc1571ae11e7620a8f388e871d0c3ce432b862a0caa78fc1b9109d20460ed807700e63c7a3c1c8110f053cf6229834b05b13cee03b80750a0e06aa79cc077063e1a9c1ce45c78b8e18e244ac8950e1e2282411c7b7104a208a43bc1bd10ed3cde37f870111213cd62f982dc9e4f01dc18f8f269e670c741ba83408f331e6441041af81ce10340d441ab83560d640d74f31827a3102797c1c71e5b1d24795c82b0ee93c6e20d8f1a9e5305046994f2788120e5a78dc07700ea03cc78d47f390221fca409c67b0cd20dec34547458e8a204c31a47b58f6a1e6641887989e4b1a9c37647f1906a1fc2791c5f105c5203e408880e9e4305346974f1f87c605c278ec64d06c1007603b8073003a00441ee80dd02d93c6e28781b29e330c7419f4343863a0d0a78bcf151ca60a5463b4f1584f609f46444e4d852e39321ffc3ff04c23c4e34b838f862e0e3a51fce2d18d20a0c70d42df8d361baa16ec2dd06ae0b7a3b0c6d1017908c60f782308da31efc366c8070ec10cf618e833c8c731b4431c86cc8d430c7c350839a947b1a0407584950969159e18f83968ac719b436744a58cfe08a42a1857a88ab18e432584a4821f158c31d85668213043c1a6810888a311541a4845084bb0d241ab825c943b287451e86fb147d3c4601d8eb882cb0594787c07300720222786c10d03320d82224c37f03a2043221dc44908760d82785c073055211fc01d808a9e131fe43dec81d0f793c1e1c086909e0b19ec1c286909147228c44f870511253bfe77f83590ddd12ae1be838303c9128e251863d09553c0e31c864b09413c0614d808a9dff19f425a864b0dd13bf607380e50a2611d40114efb870e1a4277cc07501453bde014828700fa3bd617a8ef38e9220ac3c94ef180ea0284051806100be03cc20b83831d6d3ae60398eb884cf01c41334eef90521e12776c74d0f1b201c3ef47418e821e32775c59b08f13ba6314848e8efb1fac3be4ee78c26166c2e6478790561e1a772c2c301313af675e87869dc7136c23c477b80521dec03e4ee18c2a123203ec06b00f93b7e2cc82bd04cd3b76331868c813301b404c4edb8036005476cc25500c13b5e1c282589dab0e0c12d4ed386fe114a768c6090b693b3e2cb85b49d9b091c0304ecb8f0a20a43a34ec9849e0182763c47b0c261232762c7470ea720a43a94ec381fa0d82760c8290ec93afe3b38ebd90561d5275dc7fd0fd61d3a75cc47d01151dee0ff874b019720743bd40c5818a032c0114eb78cfe08941b041d786fe075c0854eb5844a15ea759c0eb09690906129824106c13ac61b183a1085d082e101820b0045) (q (ReplayFast.packedGroup 6 0x55c0a18c408f9f119423186b90f9d222635c8928910b11f424746ff9256247c37f8926910714a42764881871637ba226c34d089921fe21282f68f2f1ec43cb487d892a19521cbc24b072d1f3e3e785b6902b205431a47ef8036084a3b8c7ef0ee121ee15c8177014921e6233807e90ef149c275487381ce0dca41ac737106a18020e0c52d038121c623e848a8ebb20ac3ae486f8c321242436c35908991126073844890d71d343bb81ca90d303dc05e48678c2a1222431c0c10ebf20743af47658eca20a43dd486184420b6a1ccc31f0731217e3b288290ee51de63d887788b43168c2d08654814b01d4052485d884a07223dbc7b707161e2c390811a90b700d4031485988a20acc46f48558a4a28a2429c52509d11b0629886c0909f1b9c28a484d806e04141258066909718ec32486ce908f186437086008f53198c36747858f0a20a43d448458a3a13b23dbc46708ca1eda421ceef0fe9210629981c0907f14cc24748358572107c17b48338a460722409c7fb07961eae40387aa8ea31ec43a84777900e1dda408c79305ed1ff641587da8fef0e2c48c47cf8ff61e3427647b7871609a23cac0730f291ece0a784ec8f3b01d43cac04701411dee05884db024d1dae23286908a2311b4340867d0a211cd61a986510af51cc612580628e5b04cc1c880ad1ea91c86403876a8d831b8428a46bd8d7a1b0432a471f809a117a38ec1f505611c5e11682da8ddb0a3c348c4b900f91a3635c829702ae16dc75d807e8bd716dc2d7c33f0fc1143e23884bf86460c8401144b99d7616da25bc57108bd0f963f5879487bb3adc22f43d184ae0e5e0818062872301ac013814500f50dce030805f0706042a1b6c193032a0d8219fc7eb0ff90b1e1c1810c858b17ac23c426381de12d2130c67d082a3c920fbc67d0dd9071618f83d506820cfc1cb803d040e070e058802282270c7c08941c18c32123a0dbc1eb0ef5060e3e7846a8227104c1cb40938cf61a32034c67b0d210046008885d00d2024c0da83e308a206dc04981b50e2e060c08941b7802221740db8093036a1ca41b68842836f01a41318093002206dc0da818310ba0f8c38b8450836f024c008881110b9060e23a85150e621442049c0110126217208ac75501a720ac3fb4093822a06d40db83730306070403b807508ea06ac28880f30352104c1fb84f30126034c0e184c11125070e0db847500ee06d403a81ab022a060c28880f306e6070c0e281f7098221aa0fbc10b098221c4067889881a72244446889f11421a6433a84c70db621a444b88330216034c41a8f571115024e08a81b5036e0dcc0c181c1012611c4391848e83831bcc0df88948307004442e8183036e01dc0da8075035614141b981150382024c392885b07ca20fa0e0c6f31e8206fe33d8edc8307045442f81b7036a01dc03a80e70352104c42686990cee004442e83f706b606ac2798373021606fc36d883304c220d442087b3030506fe379801d1e8106ee03b80751e9d06de163884e835f1ed41954115835e06d41628f3b0022045438a852d04c621fa0d7c2c5036a3cec0dd884e822b06d408a8f3b0cfa0044421885d04c6140c00e885b0976214a08ac0930a56143c448401d870e3b72008c01d022a06bc448850f022a00740d78891036a00447a586ad00ee005c03a88a1037e1bec1b980e70352024c1ad83570c3218ac2d78734835f06d400e80111e9601dc03a81b70e3e06bc0dfc115003a11d443d851504c506de008837f036a114c20781c0822b0454008801d0d5a06d403b801700ea06dc0d5837301ce06a41ad83570dca103439041b7836e007423a847100ea06fc28a84890c320b7443a85231cfa393c1648d06837f06dc00e847109121c64260887c836f007423a8471037e098c28a871d0982224c38c84888023007423884bf096e3c6c1e884b9002204562958092802312fc00e84b71e360f44207879d036a007c0088869111a21ec13181b710da07dc3708451072204520fbc0750f3a2234207801f00220b7438e8451022b114c1ef83dd06fa083c44281151116220c0fb8e1a8e3b11c425cc71f091112de00e84b7113612f443444b7897212dc43344b9897e071429584c50972024c44e871d111d12fe00e81b508ea01dc03a84bf0a2206ac131887910f612e443044bf897e070400e81b508ea11c4398851504c621ec43084890e5a131443e473180ee01d420680f3035112fe00e86ad036a11d403b801700ea0f440d583730a221a0407981a906ae12fc390c7350e6e186431585af8d1e18ec2bd845e897f1a04238801701262254348845f0afe12221e8c3d111223d1c43443d187a23d2443143d1838a21da162c50f109d070600e81b508ea024c1b6851504c621ec37c8880822706d403b807503560b12034c2611081007600e81c1109d00761e88113012606d422884bf08a60d6c20780690b5e217c42086f5003a216c333868c8b5f06dc41f406984c212fc1e88113036a114c20780f506b611440e0851903961dd441587490b5e05ec0398077188e01a4015807a8b5f024c35680750d62342c2d788730dea1bdc438886f0c423c1a2d7c07508ee11c41ef85cf0c42342225fc11301260e041bf83d104c6216c41f86f510be140c1f2c4bf10a50f461f28842872301d42058f3c82270704089884e84c301dc0398137029a) (ReplayFast.packedGroup 6 0x3cec77c47638ec61f8a80bc74b0ebe21a280ac2d505ae0d8279dc4171e753ee628f8fb8a02702c4095501188f204ac807c6a9073120b641686baa01b05f426a8118a01716641335009809e01441b04f1f833e3c7a42fc4d302f6046442f81c69f47134c0bd8fa30231401e0818f24a00b02a405e4f5d9eba1d52801c597050609ac765807ea003049c05488689fff3af404d4ffd8302148c7fdcff3038e1d5e3bb87569ff303ec1b04ff780ae0d827f9c4831fe53fd605680bc9fe7060404b4ff1812e3b1403d4fef8b363fb603b8ee29fd714742744fe9806602227f3c47f055200ec0474fe588fe0a8c0464fe39ea2115a366c6cd0e993f86143807c81c319a40704fdf81ae19cc06c4fdd832e1e727edc59d0ca93f660c881269faf083c109855d06813f5613d8f6f8b3207ac7b74fd38f8a1f9a7e8c57b0c9e12d2070c37b0125036e070801301b53f3e26e86549dff3bfc16980a3032a064c1b68241088e0c3a7e6c23f00b920763a787470e821d4c40e4fcb801202627e4c02903d6020476586849f8f3b0c03245098936142425a45578e8e02022a9c5570aa53f162328266868b1fcc1a24fc39d96099a7e0c0a1009e0d827dfc49509693ef62a385cc9d9b00dc0238ecc9f77134c08e4fb9899a13aa761c1051d853e5e2668f969f6f1f0c7dac75100f53ece31185590b993ec633686ca8ecb1d947d34faf801202527d6c54f03d616e442182669f0300bc7c04fab809a017a7d4c0310a9e115a7d3c0ad027a04627d2c0ed01e2008a7d1c7210eae025a7d0c09d1d7a099a7cfc6b10c1a16ea2d4c5a909dd1d963b284569f3b07ac1334f9b8c9e15927ccc57108b53e5e28d84ea9f2b01340114f938c0a16d27c8c6b10c1a16da7c7c2bb1f1a1d5404c4f8d80da3e2e2cb87c49f13003c0504f879ef6099a7c2c7d909d53e0e792805c9f0316d47bfcf0908ad3df63b187fe9ef71e3c0c1458b8ae2162a7bcc6e706c13dde0ac8f549eeb095407f80649ee71a0c07a84c89ee309541874f6f8592099a7b6c4cd03053dae0f780228c37134c08d444b8896186c1874f698dbe0e3c41ec7a710793d9e0a9802701011b0626d86c09ecb03f411f4f63847e01927a3c03d1e8d3d8640485e29ebf01340304f5d899a1f127adc4d30f3d3d66056811c9eaf00dc123805c9eab02c40934f2b88723caa7a9c2d31df13d3e2b885fe9e2b13543cf4f0d851e3bea780c0f902020d8277fc2d301493bee015807c9de3145476fc6a7082a0e6275ac18704363ac600380969063165416185e4905f09bc188482b8b2e1e7a414c053096d08fe11f825106c1209602980a0903b026400482669037039c7864819808e3bc2396c06f0e59205e0138f4e902b0a3444d421b80de086a3f5c2711e291f2e33e8efe8f7301cc780426580e20992135c07104d515ae33c856a8adb19e42b6426d80e209b2134c07104d11a160388ede8ceb19d434246db8cee1b6a36bc6770dad1b7e33b86de8db319dc36c411780de045a08ec06f0239046e037811a823301bc08c409b80da026a194c31506510cb618a832c812b01b404a409d80da027204bc06d012d0fe61fc8eb080f701ac03d407f80d601fa040c06b01011e9e3dc87a68f6320943e5473f904a1cfa3d7c7b10f5d1e3e3d8878e8edf1ec43b747638f621d8a3adc7b10eb51f1641587c48fcb20c440a47d5906220ba3d2c8310f491eb63f587ac801b207400647d3903a1f523e4c8290f911e7e414879e8e7b20a439e47d190521f9231ac81b0c691f3640c86348f97205c31a44938fa6124a3e4c7d1092511ae3e5846a8f8f1f2423547c58f8e11aa3d0c7cd08d51e7e3e2846a868b1e841a2473f8f3e0d12006c73f00191cf639e800c9d67056c044846d024d007633d801c84c7127413142df8cfa0b7a403c67b1df504a603b8128824b01dc092412b80ee04aa096c0770259029e03a80a68dd319f4374439d863e0e721cdc31f07351bc633e86f08dd719f4375412780ee049a046c0730119023e039808e810f01cc043468f8cf61a3a345c67b0d151a2633d86888ddf19f437740b9864602e21a0c31d0681201633f8eb48af719fc2bd41f3864207ca050c0750141022e039808a811301cc04447358d023aca25ac6810969191e3238734870b1c8c1c244fb8bca13ec3f4c805100e1fa27a7c06b027202b47aa80809e9701347a4c0371d993d1e1b081010666035a7a0c04d1e7b03fc01a805e9e770b2c1b048098fd6202279ac6d50bc93cae2238f2580923c92793c43905a20c3a792c04b06c1019e12a806580ca003c03347b78d7213b21e8c03507a1119e23384630f6d086612683608423086400a8210814701d402882d501453c7e0cd83608b4316842fe4f1b82e222b2783c25706c13bf61c387389de71d043b647a3868a1ee43d147a98e6e1ea439c476790561d9a3edcf2b0fb53b762a385909c3700dc1278218906b14b43708619038211bc41a489980ea136c0d088989b23364462d8137189136460a681411b21226e147889a8e9320ac3a44a2988fa1232450c52f0915227e21686b11251227614782751cb5226e13b8c788ef701dc3bd47df8fbe201c3df4899824e006405048978d4a07da44ac53310dd224e35c85b685f33bcc17c48919de60bda447c52f0921216e023885a889b103422681b0911b1144458488b829e))) (q (q (ReplayFast.packedGroup 6 0x1642873c151028a380a872c021002a037286fc42921bd438e29581caa0db41b419650e1873204aa86fc4271bf54376701842d1ce5436e099901aa1b3014c22e50d786b20d2408650d580420852869c0f7114d4346246858108bd433e33686c6a19b106c377507199e2153c691497983de11d401b804b00450ebe1dd83c1075e28321d5c979074a25dc1d0897a874b25e41d283ab138d272e4e58e63052e39624e5c28304fe3a4a4e2c0ad004e41c408e497992f227141db89caa19309fc1458e4d1ca5430e8649029a18640a2864d0c91c9a320c865c28118ed43268178c88939b0e9c4e690c918e209e463f50c984fe0a4471049cd874e0a4c140829718cd0e9e1d389d713920e844e643a7874e272c1d689c6874f0e9c1dc89c4a09301c48244e4d85063932863c0e901ca008a862c5f108bd430e147902e9d6b3b043a984831d6941c6390874d0101410614b82951c4d40be8178e73052238b2817c28b050e38da814cb1319260a14638500598de153c65047438e8618d2589c28f05120a346354b118cb640ba587c67f0cfa17f251dc05508bd17be01e80d689c702bc06b41e188fa31bc0f08ddf029a2c443a6878d0e961ef43a78809005611ec7228b13161e115c7dc85490a9a38f42f7846308d2134426787b11072149c2788bdf0d6216b40268e4908be14b42b484e31c8e10162ef85e3080a1b6a36bc1a10f391a3e14786090b6d138e2ea84d11c7a1ac42d684e31c921b5c3708619147517be23e8c6f03c2377c0a68b11067341043a641e196221d343c6874b0ebe1d1c760847d18de11ec72285ef08c607846cf8141200a3534814811b071213ac27786ad0d621ae47248e35088a059c1f783310672130434788b6a05305dc23e8c6f08f63914588874b0ebe1d343c685ef03c2367c8028d4d0282118c27584ef0a321ac435c8e491c6a11140b381e2a00b0504231802b015a42fc7bbc4c3017907862f7846316221d343c6874b0ebe11f4637802b08f63914236907120523ddc6a690bf09de146435886b91c9238d4222815d03c2049c07a9004a0530634814507188fa31bc23681531a9a3ddc8389029832233c42418e3c962311f4637802b08f640a472245ef88fa31bc015847b1c8a17bc3a390288bdf11f4637806b0bde38f42668b110f3d43067588118962311ec84645ef8a5e11f46378bdf009a3f7422f849119e217bc847901b21162c446a645ef8c0a15a4297847b1c8a11f4637846d0e9e1d1c40490c10a2a1b4c2f78e470b2a177a860cec10ea605dc0c880971b3e001c0a084d3023142fe0a9908f217b3bb42754b119622367a85dc04d08b93e2e0388f8aa05340a403e50b9882e0b6a85bc47d01113ebe13b82bb05ee1e4c3c887870ea63ebc81c50b582660a3c03f50b3882e106428a50b181e2039c02f50af8056419a76ac05f00c2088476a50ad9b3e3f346ef50ab8f1a13c2854c0330ba5429e14f808ca14b0ae4851c76d0e8209a2850c0130111427e3a8880a897312e4040509d8d62215284dc6b909dd3e9e2698fa6a1331f7c27747af8f5e1f8a84bc76f0fc53f4e2cc8fd2a0e304bc236814120e2367a84ac18d01413f360c6879c962b040c19880d696232c440a68dde962304bc2368f55016204ac2098035162a2c4407f80d71f9a3c9419881571c693f36097846d1eaa063467881911c7a120c01a80b101fe062c0958413071205dc03b8b151622008c0f48e1f1f9a38ac15d809b0eaa1e1c13a8264a1271d3c3ac807d0002025a848c59704d5423e013815300f5423672285971c3d422e0a0901a8b5316a422b50298506387a2e9c47f2051172e2e5846f0ba542262f89087845a15ea842c4db02511a7e01184bf044e0d8234ec69d0d3e11e2841c3870219420620286d8a0ff003c00d821685af0b5c0ca80a4a0fb0af4134507b809a12da389c0531df10b7e38984190be60b7a162c2c50dd541e634d81f6a0ef188483ac47b0911211626688448f4b000403d47818f4a1e02839c41b0de141c60c68f54a0df1e7c3fa85b68f7300ec3dc506d8f061e6a3eac7d51ea93bfe30b8efea0d7136c834c15f1ea9419e0a6807aa0cb11ac831c78d09d141860ac81911ea93f6e2e985cd0d3a3f6a7ecc4db1fb1409e0cb80a08ee33e5c266902683131dc40c441ff83d607fa82fc0d30b69417675d807c837306e417b505b8ea61e4282cc2bb0ea63bbc77280092071415e2ba8360a0ab136c0d850538b3618023bdc1a10ef53d867b087a0a0a30e643548478a09f3f4c27c504d8f3e410a825cf3b034b069405050498b2e09dc2da9047867e1e82822c4d310ed410e3ec8876a0831e3443b482d8072057c04447458e8a20b281fc4f9095a117281ec2c3013540ee15d8264a073165c13b8266a06f0aec81ac59704cd40ce12782149033013422f881908b93b962428ee4a0631ac429484f0a05f0da433a502d8a9e3e7a815c35d05b51a9e35384150dd51f56209812a8d771f5435d50298546022a22ac4550b493e861648fa0a01f068426d80a1014a11e400c82cf201e04b2813c78d08d540967dc8ff320471d6c3f14795808e1e54439c87300bd150e114854303e540862a78ed0a03f011c79d823f0206216a768c5951da13c1e1218f06a01b134c806851f1d823e1280ec7510721406e015807aa03312043cf5017804e405c1c84f3b8142) (ReplayFast.packedGroup 6 0x62c11f8f82840309bc18b831905320a745938b4b16c242443c2822483fb003459a80cb155e09bc18b8319062a00a4040874f0efa1d043d681fd046608045b082a116962c9c1e683c904ca1ad420f82b916ce189c18742018e8209bc18b831921222c9a065c26f062e0c6418a90a905362d8458c8b272122153c3c480cb00620802112c317062a055c35c83cc801b09bc5938e9b0e821d3c0068001044a0cdc5574225862a0b9404882dd164e0aec0068041150e00cc23e845f00be123447780610b020de41048224801b09bc5938e9b0f1201b418d8319001a09bc5938e9b0e821d6488e846311e200ac55748f1804a09bc5938e9b0f161eac39082bb05ca024416e90b704de0c6c18b8315025e04744788ae307ae056c5a58b01084a0f2274dc317063240ea74bc2892041063e0ae8393031e049273bce7700be3d940304e77809601247618f629cbb0aac0454e3b808e1e7489d902722d5381e00387750eba02f26bbc51909152d365a68e96992f11ec604c62909192d3e07f8f56969b30240268c09169e0184604824f1c7643e464b91891cee2d346bb802722263a6c87e874b1a331ef47d44b4fa1f2325c5a68d772346302401b8e3b1ece1d2c3de91131f523a6a5a6cc09169e2d3401a8e071a32011c3ce913b082e45a2703cc09006a397470380ff1f55397687c8c97231239dc8d18c09215e1d3c3a387410ea641ec72e51a3a31239dc87c91a3192d46a60ba88aca31343e464b8c09005609540268061222600dc01a8e9b1c7635dc2a7829508ae3d447b350f9a312302274ec03321f1397674e8ee500121a1472e51a781961e22774c47b1dd146960638022a34709d472e4ff582be1dea098c1311fe9468630e848ca0c3136c830519f89063fca04bc1810906147c2668096a33b00e40474fc585763f1488e519b8c5e12428ccc1d300bd465e2669018a32b011c7a94ffb83023fea8c4ce9721a3462423e804d21a146260198f5e871f100c34c838f107a1b623ccd1890f322c428c9c47f011d3e267c490b6a32302c4092518f80ae3daa6c8c0eb021517e62fc847886571984195488b911636420d9c0f3036546363a7807c9a6334c40a08c34a317104416c51898cb60ca278cc66f1e31461e07381a8a30b09ec6f7518384fa31828c0c2831bad42062ec87030d324202377c1dd06210ff634b83fc8db7106437746938d261b6a8bfc3ef08220e728bec4110c0145ee09b912ca2f33bbc760826904ca11a4005811c9fff12147ff8f6ea1e300ac8785177883241e28bac35d05c519a634c86da86f70dec3348f18a2e71eac3a6517184fa16641648faca2df0a0c04047c78f7a1f1a759c18d1d6645b600c80a0a2d7105c02f8061216221cc081822106c145a603090b11e0d459e01a810aa2cb11b424551638dca066428a4f05894624ba3f4c5e70fd213da403c8071e0a019204bc09709f11fb63ad87ec9de7134c1c5912f1de641f2112c22504b545861ef8450a2bf053403f436b85ea0dac17b515d83d61a127f0c0291fc1456e11e85750461456609280a507260b6a82dd05b05e9454e01d9152a2af11f40b2515580760a94045487b89a60e2c897800b10f5454e152808ea26b109c89a507d8b3241f28a8c053104a11740bb84ad09f1453e1bc833ca29b03dc0e34397806e0e5a8a5c59903d609ec2f1914104cd452603785991eb5451e07a81caa28b0b4c38951439fbe128406c47ef801e1fba252c01b094a117a8a0c78f1015025e3f6875b012d3b2e13d8fd51d963d9a89fc4d302f6046a89ec00f1d7144ee0238ef8a27300cc75c51379dea01fa89ac6b5079544ce0c781dea2631db43a0826aa25f0e2c0a1811ca25b05ec0e487750ee61d9c3a9809b012a118c0038118a25702d40c58126a25305a40435127829e2172892c335041d448e0b0877aa243059c22283f4a23f3bb403f511d8576026288dc247062144662ae85550ca913ee0508ef902ee0ae427d5117839e209288ac6b90b2a12e229bc21d0a6d15ae01e8335042a008419081ef1e8d14de29b856aa2271884888c47b09190cde13a807c83e3084c10881f1066e1952887c06f0b2e0a041c5846b0f421c843a0811d00164242886c47f05560232885c04710e61e723dcc47d0f71440e2698137023140fe0a7851f099a1eda43dcec11dde046c43d82649fe713343e887530a3e3fcc0c08041207d43f6147807ca1c710b487150f38fbe13a256cc7c1067e16ca40ccad921e635f42418cbf00a62eb422f845d10323be41168025006600dc61e8d5121fa440c23d8d87052a44262a791079fc60202882c7bd08ad440e6be8483197e1e7407984630916123428c84b50c9e13ac2bd87dd0c421ef47d48d86a20303cc25a50ff8ab2172a87ec14d0282351c69b90fb831a2092879c46321de361c87990fb187a43f428c852f0a5a351c6c4814d0d6213b43f18751215e351a87ecbad009a117c24880610b02360a87dd0f310e214bc5d690f9809a017c22e80eb06e543de0a690f589da3ed67da87e2a1e7361c8798033175943ce8798d51006e2eb2879cc3d004a43c614a80e31f5112a6327863b095143be23d8d83093f188424640b789b612bc05b849ea1db11ec2968625091143ae85e8080887b065c4124245887a091418850dfa17a01fa7fbc47d1fd1015602a8ff6a1bb437c86e50e98c5e)) (q (ReplayFast.packedGroup 6 0x492e29d866b0b2149262b884b70b1e28ec02b868706c21b8e16886e30c0514ee2c8858f0a761592923c54f0b7104fe1c5813f22f2155a922c2b902ee0252921c02b02a63e042d48f669107053433c45a988d21d343c6874b0f7a16a233cc6b1110519de33b86790bbd488601a916aa3930cd48e44437886e1b9439c516b808e44ec8b5879c9c5f41ec717456b82ce15aa8dcc0470e6200dc7ee917323724882920c133038d482e02388f0a137133484d40af815e482a91fc153247b1ac425c523b8ffe1d4487e52398ffe1d447f047858c1a1e123a1c74306513bd677a90fca46f0a1c13a8e208ecb134c3b25129807644a291ac05308be48be389822d21713ace9178eb2a467120478a522d871641f27b0c5951ec1425e91690971f4d48c62d785baa45f003c84a43758142006406b837503bd48b6269813d09d548ae2568516a45316645f75129854a44a2913c2bd0b3207ac7c34fc79e0e3f1a912c7c5100120ae038882aa4471ae40a184eca44301d43898825032a0db434f822d243f098c2304731806e0414398521d8442096a90dcf090b7148662ca9196a42f1ae48eb4495892a1cd406b457381ee15ca90ac14310f5484e1638214a1cb43941075211a1561efa907c479241b1aa41cd5115826a0e2c88a520b816206b2904c59704ee16da80cc071203148062129200a40f08cc10a4813884e204a902c3890795480e2ca85b6a4030af413982f6a027057c80951ff8d9e1cca8edd1db0f8117be08185eea3fb1e34822502b86b240aa8fdceef207147e62a78ddea3ef165c7ad51f587721e628f9d0a3022d47c605a8022a3df0c741908214a3db000c88151eb82d6021a8f4c31d064218fc328855f0429479e01a80fb015e03621abc357035947960b0812aa3c7039c1b045ef866617ba43fc28d10fd05f60be91de9f3b165c13e8f9ca21f134c0a1910ea0af0f4482b845ea3c3104416d51c58b3247128efc13510b9476e144833f0b2e476c76751dd851a224a8b6c1a122da04b2767c2771d9d476e3a0877d03fe0bac7ce51d589a647528ecc2b90e25475e0e587db09e141be2ca860920dd204e146860d0d66204c2db51d5826e13aa8e9c6b920c94746266851f02923e1210cc23d0431473e05a812c8ae7051c0e542318ae608c2421c2bd04ee210a81fc33f0b7117ae81f86b90bd547360698792a39705247dc51c9816205842f7504f899a147c8274f1580de3c52421d00b10863a5a801c4db2005471e2a782890b6942e641290b90e25471615e85e2a387058c0d651c182be46428dfc14f0a3e40fc3ed885ca37b052c0e451bb8a5210a40e451b980ea011c01b84bea36f0b3c052840d06193c860a981411e4146d618e8321042d46ce1998210a36305d48018170a35b00ac0a091ad235f3bb404041a5809e06928d6c4d3028213b28d5c0511e75468e16780a4a2e719fc340805308c135060ab81531a8138160ab8e04a2d312542505163859e06540535133a26601928a1c4d3099a2eea80fc7350ca63b0a129c44704a60c427e4c1531a85216e8998713059e0b2c412804700ea00d47e4885b097e040c80f8fe3227f19fc23051338e260b3c4129195008e0954128845f08ba191c0798eb6a01707ac805512f829a3ee2892cbed04fe300a80cc4cd0b324062311c62321fd445626a817d023543e602390c9806a3b62841c323063e04aa820c1411b1540ee31085c8a04f068405043c9810245cc1e450218fa213da806c0b102c200f419a80de9f9f137c7e74197832e0292801c0b102593f061b68fc09fff014c22f4fe38d0203cc1b04f3589023cd27e4c0fb10b53ece073810a9f5b151c35685ca9f470cd4108431581de0c527b2c29722293d8e09b8fa28ecb00bc3b24f5b84fa3eb242fc13710bd3cae0378f5a9de70b247ff43af84e63bca1d2c3af0749271609c89c49d9304dc8064e9b84ea3f22418c60910611a36035868c8f330da43cc4e7788fa20fa2b6c21d0ad93976269912e9c9b04dc89f45318a62458a5b3c39f21912d86147904096970a3c7264b15806a2c5259ac29d1f652c9e0178456879b15141e64b1988fe3972334c4030cd12c0623e808c95c703ac84146c183221b0256bc7250039098e3408262955f16641354a8792a224ac38389529487110418848f1806e3b22477c0e70361228e2978ee88f0b10b417b47598c12178a39ec24f00c91bbe3fa85b88c4f133427c44b182ee04b21e6c6a90b490ce60a6831b867242ba18cc6b120c90c5e13d8f86844b00f4112431581d612c48a14313806a3cf407f81591cee3cac8994201914617f20fec0670c5e09543778490801b0034557831b062e0c4c80d87471d8207f47dd8ae283fb0034557802b00da0c6c18c831320361d1c39e8a87008201dc0fe8ad7006a02c401184a50402444c5b04313862a2b5c0068aaf150e00d41894315801a054c557431394860c4c097814102ae05345718b4b160202c40c780ff162a3c9402f4201862e0c64100429b86360c540138153018107f6015831b062a07f48474265807a449211fc02b1fc6423a112c335231e3c042f74201a0062c9a0fec15310c61d2a006c00d22722a1a006c00d150d062e317848c81971d048c6400d801a2cd40658aaf14860c4c1008b1903fa04bc0ab814d02a605045a58b0115ae2b8c22080ff006a02c40ef8b15031e) (ReplayFast.packedGroup 6 0xd741a5810aa4af41ec68f422b8d3e08ac1b041519b9205445e551ff869647fa924c1571ae5490e1c591d2a3ff0d2417151d388c6119408ec11d001609aa7edc2a10b961b147ed51b7829a055c66e51af8712400a8d3c02b02ae46bc8c4c6b510893ab62cc8eaca30b1ad4278517182b2035a879c17b220542468c28de0a0bb156492e50078c8a12827bac03500c2401c0324e23870e042a332c0e10126199410a42cd859a388a7a8c14501013d260b08f549e8f14b42484f298cfe19ec2c74f2782ee058477fc4cb1ea93ab601592569c4b0c74190820e9c470b441b04dc9828a052c5d2493b82f624ea6c4c59717e1354e12291b706c12c3e1418bc684630144118493b87164244005811686271c9407042d381ea4722129c6d30dfe1c04382893a807f0c4c389831304a62694129803f24b2305a129c3130b7649646a9824906260b4c15c803f005618bc248924d0a5e094c5a68825031a2fcc09f8b0f1ba9354e92c8d529ac3153c7ce91a703fd354e01f8d53057200fc0158bf317ca032c7ce4d53852a0a0c7124b5d8c6e190433e91fe964305740ef4b1f89c211e2587cdc915c340640ab8556807f0c4c8a28313007e1c4c165843d104a014c86c845f03263f42517c15924c526960239163232a45cc389913308be0b2c3238ec28c2f1acc90145a98a8e497201fc6f30626169c01580790d6218bc2dd85a9092214642979173104a1c4c01f90d9222e06340ca819303aa0b2c1248263096a0c44926865304de3d1c8d68f291781094e1378283052e46dc129830b16422c7c1658fc08b5318bc2d4403f8c5e124429785bb00ea45cc412871300a6436422f9117032a064c0e982cb04c612d47df856f0c7a194c0f985650482008c874803f01c2036a2d4c5a908de3b822d4c2d3032e0b5c58785a90c0116ee317879d00ce074c24845a99dfe19340fb4313a4b2185c18985a90b761874248852f134a3d9c0a9874d0f1a3e5c75149a5982e3d046c245bb8b520c4c92c802b00d63ab42ca8c17134a1814248852f1d46465c7a587bb0b76115a4d2d259062616a460b8ead0c2e3d2c8b885bb8a9e39222d4d2590c5e124429790f30c5e124429785190626496403585a904923d2c9268c1d173230448c48595090a13348e945a9a4b2185c189862f092214bc01585a900ce3dd412a810503b2128c2dd89a51456354c6608fa924923622515cf671ea22c9a4d2c5470a9e16b42c88d53037e054c4d445bb8b76490c6bf8d890b2a16d46b090190fe916ee2a78d5302a626922d4c06b183a30445f285951f52465c3dd43138c2e16a4189861d23421244933846f0a3214bc58785bb0d6246b451582471e92019479380190096074c0ec8ec3024e2b82515c06b17da302c5c9859724e116ee189861d2342124428c85a90c2e4a0435881e120ba3ea493085b8862716a418985bb0c0e3d2c60a45bb8c2e16a41898f4b0d6200ac60a92850b2a48fc25c8141175241845de43138b52185c92c85a7021e49e424885190a5e1ac48d69285100e16ec3038e2316b62d746e6804d08ba0c4c3e584a3145e1bf451545bb8b52185c358927f0b2a388c82e85baa4f316a430b860524f214bc942927f0b2a013479e8e2325054a1660a9273181549e693c927f0b2a01342458f3d25024a0e9218d82a503153c0f0527f8d62497a93cc6b1182a417490151718b2a41742da4e238a9e391a2d4d2590c5e124429790f30c5e12447118249249a14bc28c86171e9616a2711c62f092214bc92c8e2321e746847c0c46f1eb715c47cc8a3b0bfa080425a864b03ed388e31784910a5e146430b85a700f2388c7ad85a89e53165435886071eca48fc79484b88b531ac4015806b24fe3e046078c07090613340ab90650b5202027c0c02b0c0e3d949398c009eb70ad40fe4e238c5e124428c8f5b08d216542cb8e230d6243cc7d44f5b888218bc248852f0a32185c015806b1f0249e435891711eea3dc415c8f5b24e239046a58607247d45c6358806b24e22f748b88c0ea4f318bc248852f24fe3dc415c86b11eb633d49398cee9f0318bc248852f0a32185c03592810d6249e47ba8f8124e3120c9384f819cc238746ac86070a9e3e0293ccbf124f22faa940cd0324e633f279bc3f11e6e0faa93fcb97172249ce2409272a4fb1ac4901527b8a0617f230bc29705060a5413785a724f6185c30e91a103c2272c5f682472499185e30b81fd17d1185e30b844103fa0c441248bd6a4f70a5c141927b1cb20a5c92c8b4d04de18bc0fe84910a5e301c5c79279180149ee220927b24fa0a0c7a58beca4fb0a0c14a8e1ea4f70a5413792590c5e07f424883110a5e09245ee8b8917c62f9493cc48324e549de23592758f1a13ba939c6b10b2a01ac28e9271899a419253eca7d14f20d82937c0f5018549b62ca86070b650176026805ca4d70c7418f83eaa4d311a4274526788da1232932c3ef0569498e0588f46a4c31efc2349062a4bf00ac34852038c0e480a92ec2991f454936220924ca4b719ec33e8738a0bb00ac82e52598c62494a924c595090a1b8a3e1c6d30e6d1b8e03587c10f761f0c19f879f0ea216e427280808c5b18b42b8924914761b8c1205257890a4956164881d903a01f2924c62d2491494e2998490a4a301f43a787470e821d4c7e59034a49f05dc0f1524d85320c427b2c1571ec9)))) (q (q (ReplayFast.packedGroup 6 0x367c0b780ad0716065c8528e5ca3eb47d470f520f8b2a18248ee51f583c247d4886808b04de02243c3875d1a9a05547248e47059216641338269000a002c1c58d9f02b621a46ef51f59a9a05547248e4708ca07843aa8e1f0592166404c80090002001c5ef80331fd2022c13782670f121e2c3af8721017a397407b8d9f02b6377a8e6c46501360b2470f510d80662f7a853c169214d1cde22187369c93392471581e1234143160f08ff59fd22f7a724ce491bbe07844504b1980662c62724c1e103823b1c245848d1c92391428c86050d62220c6378e1f0b2e1e149048cf10ff63fd48554883851e457c3a7874d067e1e347c88469110511968628cf1090638f40f084651142377a232c1e1218a33c42428e47234238ac2418e3d038239242328529085a387c15d87851c8a166c7f6917b1b3d1e1613b82bb1f2247343c250c5a18a44ec5ef50c5a21a38f42408e4700a60784862848c9feb052409b8d4d1fea367a886c1e121c32094245850521b121ee309848e82fb114446f4117a1c207848868e3502fa1dd43b98767022e022c137887b1c3d045e71a800f007202846a68177015a045c1c58e1ea21b0aac886417d82fa443689c8bde82fb38d4088807503c206d41518e2b1c3e10941c5817d08a2243c1cdc39b0d56483a0bec1e10c4a123c28c852d02fa38f2870c12f026a04cc71a910d18dd401e0b191529ed709c49134d918e0e47d24c8c1dd06fe3642344c57f0d1201a431d834b0af5263625180b10bde01dc4c583ab006e3c944c680fb1ed60d824c6c4a301623c0c7ef91c90942125c870498b8c6e401a1d5c6530c7e12821d2c3ab074a26444c583a3131926461da83a913214ade01e8335042d03a607380e901414ad6129893ea5670a0c75652b18d621a427e4cef9082e028246ac8d51f92317a46ac149029a30e224ec4ff08f101ee0a0807a81df127407780b891a3199c04948cf91aa234417688ce8edf09d48af411d8ede1e3c08e52af8d8e0fb28b8c03522e14ab618f8323031a05640925171863a0c8c07f9170a55718fc329831d0646128406f52a9800a1a1294dc4db063e0c8c94d52a7853a09242ac8210a54b0c8418e803d04294a8e0b4910ca54309d4756529f966209d4591529d85762c9294dc19102591fce3f9879a95272a440bd8a92a53309dc54f5297955a09d45925295a52a0af41618abca52b2b2415d8b289c370a9c2ac8e1aa5270c7c18e8905121e0eb4494529188d213ba552c07315493e561418b0893970a544e54aa580663e52549c177063e0c8c5488a93030204b426d8aa4a0ab0d441aa831f0646049482a9082a51f09fc7564e4d87163932882c247220947f68fe874c9f2b0c841918f94a4870c8419180351f2945b626d916c835f0e840d783f8a3cb0b2458e514981b20de406f4ae184fe2b821f3c2a10492156431183e704213cee79d8c6ca1f33b04140924322910e56058839523c91cee0a790f88d7b1af439d87370d0e1b941b045418a8215ea946c74d0f1a149c278528b9dda13c2944c7d909e14176141807c87d700e41f5500f84924172042c29f00ea2264042900ea50f167c1ce501d8d6214a4278901d0fc54a163a09034a4df09e45b951eb871204b28a7c27923d5229646d914f114949b60d09002a49302c48f251eb87161b5a8cac4d3026e19e28b1c6b124d944ce14f8163160144c60aa90f98d7213c2820c52d18c93f46712829d23d13d460138f509eb3054c7b382cf859e1d32065c0cb04cd0c5e038859903d60c5a766c7f50b69216e79587d88daf07ac55745bb89aa04ec1c581eb0b3209e48988f5887d70a7c8f541ff84fa07fa165c85b05960fac76686d71fa216ec6374fd19d9a0fac87c8c6e9ac340643dd42cb85961b5e019804700c244e417d913a859f1e347cb42cb992e0fac0239195059e329c5598ab10dae458c89d85bb05720b2c7618d608daf0fac8ca82cf21f2328a167c2cf1fba44ec2dd82b91fa2358489942cf806207d464b83eb232a44ec3ce90f905720b2c16791330a9e35840738fd10e3e436436b857b0216141431d864906fe0de4248839d0c620bf40b686c707de273463c827d208135861f58065046631f4018827d1ac13f4689d82cb0f3a4654073871f1fa24362899cc9707d6328254fca9f153a0d82882c0371c4942c69378175024d410680591050f113cee36a8c749e3b05348204b6582a649225a2cb6316ca0d82590c18d1641272e592827b162d269657e8aff06c1190e096812702ba0e621f5c079008e01d476689a522761e7464b82cb059e43e44e5803500c2017c858825106020bec17f8f1d091a124428792210c6e190c0f98023018a02c406381ad073a14b41f586cb139a2d124e5c9a521f244ec16782cb192e1e7403c8047232a45cc89990d90e3e039c323857b1e76193c31d864906fe0de425a86d70a0a0e74248863105fa1b1c0b68f2107da272c45650f9992e1e7476690f904aa18bc032849101ce388c29d90d90c7a4a0e28284b4a4df04b409383d307ae0c4278ec6411e3925fe1dc897e9b930dfc08549a58b7626920a8cdc902a22e727a1c14d1e85440e29581c890ab18e435a88549eaf14bc0f147ef848e1fbc1088f57064a49ba873d0e71a8a052c6b94eb182f63ac4881528182ae0534701527f882e078a93cc3d30259498e26984eea4c3) (q (ReplayFast.packedGroup 6 0x18e40fa827d089607fc700847d0efa36f409b84d30dee19e23bec47d0d6207fc7008529105a35bc0a484f10def1f8419f927d23423a42225c2b511d507fe37b8c8f03fe3a3c8548c0083ff1bdc64791571ade26bc68887b91c6600b47d487c1067e1df43a08e570a9e165c13e81ff1f3a16e47b7823305720fb42258e90935f0b2c60047cb852a181c2ca92b08def00fc2fdcc971d1d17c6242903c8af70a0c92a44ab88b628ec7df43f18c56494a1f6c6b10d722d321cec39d07da286c3848a3887db1bdc3818a18873b28cc50a86fb14690cf614792368603054c85e8f6685ff1e74023919883c3004c00c806083bf2d8481740158036005403041d58a4a27720d9cfc905b505ce026871f08ba08b41ce81d5092217c40d983010b020b840ef840b02e506ce38f81d5092217c40d9826f073a013422e806503c2077e2f8822d0cfe11b484486470c9e3b0c859873483ab06cc1ce871f045a19fc026845d1e8211ec299852f090e0bfc02f803703be076c20581d483bf1c7c026845d0a6614bc1f6847d08f63d0433f822d0366121c17f805f006e01941ce8173067a201c0ef84a307e212ac5188703142d12ae2518a3687e30fc4380870d14690fc650d86fd1429077e0418ca5052a3aaa0b9c04d00be00dc0d9826f06b20d2420b841102e6077a17fc26f020a07644c8901f0e6a1064208863d0c96024c36383f106820e945a68205950e081450e84ab0bf5081637e87030dee28820d9c71f009a117423d8471036623c401b884d00be018428780fd07ba102c20b841908220bfc29981d90a5e121c40382630e6a082c011863d0c96081436383f5074a23b45a689af0af50bfe23684910a2a42240ebc64f0e6906ce0d9847d08f6075c3e541d583aa0bfa3e5c06505f60ac2255c70d0e0212aa2fdc6fd0dea287a255c7071481110620b8fe283af06cc1ce871f045a19fc026845d1e8211ec23e810503ae1104299852f1322407c39a84110c7a192c1a186c724c9110611684910be20bf4170840b24fd075e0ec84910be20bf416e41b3873a013422e871f08da06cc0eb83590692102c20b8419082205cc0ec84910a2a17c439a864f211207860fe82dc82e7013422e8f4108f611f4236805f03ca004c299852f025a12d40b9863d0c960d0c95741d783660e7438f822d03ae073c0e6849100ca0c042f882e083af06cc1ce8f4109461c7c0eb806503c214cc19e880705bd0fb62fd87ca867b08b412a857105c10b7e4ef84c712bd0b461aa86530969078624884ab0b0207820ebc71f045a19fc026845d1e8211f423680fd03b2075c761901f0922145418e831f25360b7c1f6817283670e7438f822d0cfe013422e8f41088206cc0bb82d105fe407c2978f2309210bfe026806503be0bfc1be82e1096e096a168c4a308f60d24205841908220b4419e81e303be0e94299852f090e1cd45a686390c7a024c2bd89e3135f1bf438189d48af7274c4f686fb13dd11062368441082e1044094444188da420c895839d0e3e08b433f83611d86019412882d883670e747a084a30e3e013422e89af03660b742f884910a5e26c4168c349086a104479b41b38e3e08b433f804d08ba07f4220926b0af6187416884911d8614bc0d981de935f0e747a084a30e3e013422e89af03fa15ec30e82d1092214bc4d8c1b3136115ee11682e30af60d6420584170c9e3d5c25a49af8e3e3d0411682dd05b23d142f885fb0692102c20889b3135e494c4da833d074a1c0c5a6439d8e3e08b433f804d08ba3d0423d847d1fba3f343ce82cb1f92064c25a91b90c7a192c327865306c23b0c0328f0706fa0ddc844925309221b1c88b82b1073a27341f790c319223a346378f591a6531be0a088ac97bf00ac883446b80563edc22b4465a0b602620f0c301243904e6291914c822f05247fe40839daa377c09c8c6f03c22f7c6a68083105a367a041c0831c7a1334232806f026e3fa4235811719e23ad48214117827231bc08b908c9fd304dc0418e3d0a3e13343c684ea97bf02ec76a813918de3a745ef4ed5827231bc0f0848b17be3afe7fb8033009a076402f4139827242bc75f41398e8e04e475fcddf17be020c71e84cd03c23d042458d4d0a3242fa09cc13919e2020c71e84651fe539268478153059d04e609c8bde8bef17dc11685408273020c71e81e10272406c3a6878d099a35dc27541399c9235340a28139215939261658047227600d476a4e47a25e053481287e30002137e3a89066872b137c1ca4e4582b63fa271ac28f05764942434c149000e21a2715d1b12109387e75e826c8f2b0af413a876f085a2242041ce1f010631bc7248e4703c2438467892b31d5a391413a8c971c550216015806b09a61e7c3a3807a81070784041910d0115020e0428e35218a05a40f0819701061e545ef4e4d82c6226271ac0851c92078471a8d9f02c63fd271accf11c8e07840cb8d4d1c6a05ec6ef81691fe938d68e68ebf1f4d065e0b58f0e810b392472381e11c6a02140b28f0f02be377c6cf819719e205ec8e687551c3e1d9c726419780a6065a813c11d0305065e0f080850072022c1378f0f02be367c0978e351c92391c0508ef902ee0ae470f85990716428c30d4085a21a38d48fa8cf11c920784045808904de387c0cb8085204e06848b68e5d80a2478405241979c92391c2cc8d4d1c6a) (ReplayFast.packedGroup 6 0x18c4379847d105a1a8404487b905ca455c039837b121e0c3c36c892701aa207c21880af0e2a2212057c9250de624ac39c84030d3214b411c85d71246150c3348459123a13d446181ab082e027c057802288b3098c22c802281ab2c4448280d512351b6631c847d0e4a123a1bdc3eb0072174c31c863108fa1ca424742398db21844407883a819b11f411c894f019a123211cc03908fa3ae41f585d30f720dec486832d0472235c183848c84730b9411c449983f2020a11cc0bb04721262196c47d031508e6330836503f20cb43cd87830471033601c8eb908fa022418388d70c5e174c3dc8083019a24340fc8499821e2512066c0cd098e22a220ac52d11090f060b583c0877f0abc75c411d823a1ffa1b3cbff09320efc6ff83670a3221c21b3c3671ada126401c84151cfe2cec59f8ff7227238ec097826f1a1e1d0c74491131d091d0e1b38d6d093211f44168dbb09a6065c5a686b909da1f843ec87411d8224ec72a46af823a1f8a289c4db20d2404c0d1900720a112666468499082a39fc1b38d6d16762cfc3578d0f0a261d343c68bff1e82013438f845d1d0a37fc2b884b313a621dc74584cb09a636ec0d18f491caa4a3c5a646af86ce35b459d8b3f07f62ffa289cc8d2036126620a8e7f06ce35b40a68dff028241846dd442f890605343d2441589e60efc6ff853517fe0d9c6b68b3b167e0fec4388d0f1c8e32321dfc367077e35b21fdcf4124410f1e05883c5831e08921dfcf4117fd0eb613e8f6e86cf00bc1d68e7f06ce32345ff80331fee04bc1df8a1b02d236ec5a680ad078a1da4760875f0fb2030484d83271d123c2c71843c5815a3e9c10d81770f3a343a1dfcbff06ce323405d8e9c875b0eb41dd80bb1d3a2ffa1ddc47d11410eb61b38c8c86d311ec43d436780f20da41d6836711410eb673f8e4919190da66468dff028a00bc07b852717fe013422e84ad211e1d2c3a6875f0fa61ddc3c680c30992071c0e584f106d20fec1dc842e86cf054c1b38dbb077e2ffa1b3c47b1d1214bc59e8b39077602b42698153004e11b47b38bdf138a205c3a3874b0e9a15342a7854902ee1d7c3c68513017a030427784ad075a0d9c35787c90e850efe2978b3b167e064426d8515114211ec74483bf17be153c7428e3111e2213400c8f25082a04b2095c499092e04aa1e0c47f055646721dfce8907770a0c72a43b7876e0eec1e383c114210eee1db89d7078a271a1dbc3bb077e0edc4e44a0f83f23642506c3771e31110611084408e571cac3444823863a0ddc1b0440188023c4a1e1c3c307622832217c42f10462c421dacf17147d0e8e1d183bd076a283a520c34b06ba04320efc8a51626077c64149b18a9e020a11ecb67136108c611e82308b1718542c5424585320912418c485106128e6138915c946f11f48d047d581621f5251ac66722d1188e14e862289f7120427d422582ce08921eec0772021015602a83dc946301c47c347e989021fa20f8d1ef03e128863518478943b1d1c80d4a1b82b642da50bc52721bd229650e8b49168e28847018c051d26013422e90d11926285c68a922124161e747e48d7321ce38dc15b902f01e63c1c07b88cd17be07e44524a17980a3a4c8688c9300561c7c2b88e991442380c50e8e73090a0b0c518846d215e391c3a787470e9607fc3a087531d821d7c04d8eb102ee36fc50d80351362285a518c48d1442380c50e8c051d264344649862b169a43742958a31006a00dc6b990e7205e03dc4358f6694633a4c602871f0b023d7a510cc051442345450e8e73146205cc7498f4120f6128c74c82c311e928ce05887d5131928c6749848b143a39cc5108d151dc23a6416188a103fe0fc45a686d51462019407f84a312721b6c47a4a31943a39cc5108d151dc23a6416183f1169a182c119824f1c6e3bdc75f8c9294432d245a38e93180a44ec3ce8173032a064c2458f0703a6019250ecc05009a117450e847d1d2618bc76c8255233600d40328991061e05cc6498b65094605d44594a1d891a18bc7494a1b99264a047018d7302ea400250bc077009a02c48018023071207a45578e5a8f4b3fcc04b87470f492856297888493df120c036879e93db028c16b8fc093c714b40ff49d3809a415a4e6c4851e561d1c833800100063d8a4d8cb4b1cb609d473949af800200147e247b1809a23c2202c595208e3b420ffce8d0f62323c20281ff1c6600ec4d786150c4218ac7488e8f169a1ac42458f1101121464137812f240642ac3fd420184020b620ffc1ff1d22101477041ff83fe26c474789b580623a5c2a78f7e936710b45a647b19d1a1ec474789b18c4226be202848c8f631ec420281ff051e26bc70083f1169a3b843068e910b2a497a4d7c7b10bf51a3e2ca868e8f633a3420287b11c020fc41f6849f1d1d1ec60da87b1169a14d435890771d1d1ec620286b78c561232202ce8d03fe11f4647847b1d1e10142fd8e0107e22d3431c860d0a4a252c243893c8bf7053494690ae880b07fc23e8c8f08f63a3c1478c0116822d0c35886af0d6e2d341f88e01029a42bc29390df17be1d3c2318469099e15242d6880920f61c7c3d88e910ad220e420241ff9cde07fc2fd444b8c6214d20ffc1ff1c663d2c60041ff83fe38042258c8f0efb053437bc29500524422225c47d089619e6318848c8897395c5a686b10b4e))) (q (q (ReplayFast.packedGroup 6 0x34e17c860501a62ac458d854f0f3a2ca2069c2c3090a16542f188010e92034c7868e971531161e17c86470c4215f42b482590c0a2a2454082c3090a16542f185871002291406987a51d2e2972227c35306a20d1c1aa871f089e18ac53e444f8e3e292417c92950e3e0d4c1a882f905c22a2453c86211502113c2c38a4514c6176c4218a5c8b0f4acc531444f95022a34326863f06a20d1c537844f0d92161a407c63f068e024a3e4c2b111b11e7617c8605102e3ab45b143a1a52a2cdc8f28abe84b30be412c834706a6097c3ce871e84b30be43ce8259049e0e8454446b380760a948da45db88fa45522c3c4270d6627f21d0c2f90f3a1614315862104b20c7422f907f0b0e0e8415287c887430e8459945878c0a0be43ce85870c56188422f804104660d4c1a882e10bb51196161848508c9176e1a8864d0dd64a5417a88ff11f6240c3c985db01a611945628acd157a1bd490447c9957e2a847568b1c84b30d4c1a3871f04b11e762c086468f373a5c55d476b806e47ba17cc2f90f911266767811522390e861b3864d0c7e0d441a3831f063a113c3648b2f0d660e8494942f9954a185430e8b310f921864309861d093218543028b570ed61e6c119879d103e0be415d82f50f261e443a487870ea6203a17ccacd157210b417c481f9656220c576479d86a60d441a383550f391e6e30a86130f92207c3cd479d956a2a4454a8a93085a3ebc54f479b8c2a020c30286150932184c5ab8aa91586153c40b8b228ed72d5c3b58233103e2d7c5548f0d0e9e0cfc81680828ed72d5c3cd8aa90ed62b3456d8153226e0aec595476b95862b5435880270ed638d4591479b8c9a18fc1a88347063a0c8c01a917101fe035c09781670d8e113c3ce8821156a1e6c5514821a26e01fc15d874d15be1e3459586b124c5207e01b91e8902f3b3c3fa87ff0ea63bbc3a8880f935e43f224cc6150932187459844998c2618543da849900ea011c25f44998c7e1854328855f05ca0d4c1a3831d0f9200dc12d82b1119a239424c88da8f93185453c47b586a60d441a3835514f91e9601d91ee874324341d089188f3b2b34560879b884e4a4a3c2cb7502a62e8a071c02b01c6115a3c1c4db24911c5679087148e8732343588c88842700dc10947398b2e1e1238ac7151e6230c238ac149026e30ba36bc13d188d0ed61da82890dad19ae013866a8dbb424414a91808db3054c37b44e792fa278427389dc8daf09dc633447788ee008a366d18318a90cf619e83b48477153c47242138476084a351c6a3189a05346c94187830e425a35dc35f23551a8e09b814118bd0de61bc88b28d43050409e8c3e8cf311ec245466f8a4a146c64f466b82a6423c36680c285f300ac19b827505f1196e1a0848e8caf009444d88a4893f2294644827318fd0de624f8936868311b428a413f84fe04fa063c379018e0d02109c1ef042515ee24285950af518ee6b88153192118462ac859086830d0431e80b8893f139c497422380a20282068c0d12349087e111821e83bf421c23041d5807642da012cbf5004a37d424f86110a5e2284738847b009a3d041f888f109462d3415b81df03a91846738849f190618ec88988a4893f4344738402597ea127c452804d004a11f4641814d0c21009632b81ff009a117438f8011093e2294245848d0a5a13f43028b4d08f21ac42c985e90c6643442c088f119063d7c0ef814d004a12e224fc47b093e39c232bc4f317ea195c23d847d114a18ec641465789e606d4245848d0a6a18ac73844df89be1f8a327c6b1108904e60c08ffd1c0e04e2324c625114918ee0ff802b00d618ec6fa90671ce21d1c83d92191ce918ee0268f411ac6054c308c6f71c4e23c473845d9830217c210fc21f0045175e296886e8ba71a8c374454580ea3baa270c4e1192e2292270cbe90b2e11f43dc8bdb04fa153c02987131ea60ae4603900b1dde1fd47c9848c87d715a47ff432b87c618e208dc6bb104102be05784e10d7200e42e9847d105a02bc270811b0d6a19e46e9411b8072174c23e882d011204bc05784e122ae0fac75c832b0a8a046a27ac5991f41046e27a826f09a6046c0bb817b0d6a209468e83f91a55046e2eb838b02361db43a086d70d6a28a4318861d1d5d175e3dc8e3f0d6a0fe4725454589c200e42e9847d105a022409780af22ae0fac19584f50a8a445227ac47d0d6a19e4735432b8d72365419586b51c2e18c420a8e0b09ea186c2a2cec10a7f1f647cb44f5830e338c1658bd089c30fac01c847d015e174c45286b10cf22d32218c53f03e5100e327864909c10fe63188414865722944408d94847347e470741af8e5e14d206ac1f30c9e19242a28b1e819b193c31d84a0815f11f4416803907d6174c17280bb00e6033431c86a10de602bc06a81af0cd6198c195891712860d8c11c437b922623e44a383f90dba4202195c6630cde242a11cc3f907421ed419540d5815e0fac01c85d30c7218c423e882d05ca01cc05d86a101aa0dbc31c86f30d3a1b3c31e86570c7619d4413880f0c2217542d2848f08f214b427040d58c721bcc48a80d5121219bc0d7c69d0d9d03561b7865b035d02be1f580390ba618e431886f31d721ee417280af05f60c1450688f3124a241406a89271622209c40786110bb224ac38a849081ab18e43928490815f0fac01c85d30c72) (ReplayFast.packedGroup 6 0x494c7a1484984420ca2410c821177d2116314803f177d210e5e08615177920ee5e1862b1779209e0f49206904318845de481f8b2e2ed240bc2831769203e340867f08b51ed601f88a48f533b1477247a5869a0d240d8479d8f3a275c37a89d48f3b1c0437d89f08f3727d44ec870713e51df60b591528ed7165c13e85b48e3b0a9c95b46dd899a1ac47f546cd88fe20b2285c50b22011a5620681b08c6b133424090648a73197434a85390c691b2627587d90fba1e7c3de85931f7a2c9a35fc4cd13dd1ace26d81268d171ac4918864e8cc30fb4516465f851e3b443fa87ff0ea61d44772800121f90c4e18986108b0f0a2401244d78dba1b3462b421384de011c630913917a1011e13a828f1bde09d402382871bae15646f64047851609d4143826f1bd2375c32f86c30d7e1b145e386510426135c0238df31be2182c1728cd905ba0b0c2c388fc89af37cc6f8860b08f60b9416d86eb22763364161884911fa240c2df86d508f237ac26b84a111e9197e2e585878c4237b2023c0471f9115866c685611b1e161c13a8c4104e2362c13b8f0b1b29161e2c38d928ca73f240d6465188f63b9a2eec0570af2117a2c3c5dd1b162ec483d8d972416161a2eec5dd222636522c3ccc321a2161c620464d899a3e7c358851d20c61fea2eecbb10bba4344620463f88fa3b822eecbb10bba41ec6cb45dd805215846c7923b1d2d161e7568d8c8b0b431c08545658b2e0a0444945618ac218bc6c945618ac2362c64b8d950a9e364c5148c41052a2ec40268ed9006a28ac69745619e962ec22afc27525520cda253c6b921e9110e01d808883a307447d9437b87021cbc4684329882e478a184c65f07720ca2090c12102250c1633081f920da08da17dc27320f908ee234851b09d10846108804b00923f1a108c05f00c2090c761409381260bf45408c97042d0546056885e812708ec17e8a4501a605441848093020f209486c85050921024e1828093025e415438a40938056041c0498217063a406c3a587bd08ae151c10882fa861318fc3298151094e0d5417e8305068e04340698351063e0c8c16890d903620c24097816d203604b43a6846d09961e34244851909d50c2616890550e2a256425e899c82a318fc32984a106aa0bf41828347021a0c7419180dd01b600f4097901b0e961ef417d40938126151c13780e305fa2912049c093020f0bf43da4093842e024c1248299254a0d541a382fd060a041c31f8653148a295c5268151094e03dc0ba8958860b0bf410b803f14890bee17e8fa914b906de2ca84850305024e137821701a612348cd846f012608cc17d83050e263d3c1848ab116362ca42a781b686130c242a78a9916124acc55d430981a619341a8831f063a250448388f91242181c1bd83090a5a1bc2049c0d30b4e18fc29d82b50b16085c8cd80d30c7e0d4c1a883470126110c296830f05a243641714211849208421d0c27b1d590bf617e83a10baa143e323871e889f0b24014827b10390e862278217192e0e82227cf4b042d0e8631f821701a60d1c1aa82550a760c0c2488065101e14cc8b3430384aa3d7a17ec2fd042e0d4c1a8834706aa325c5a2907b16ad0bf617e80d3111e085c7a5821705fa194431f85a70aca0c0c11d8aa915f20c863be80828607034c31f834704aa1244874852d01250bf602682d108b90be6297848e84bf1b843d44217842e2c2c534803701a60134287848c842f034c888823b0e3a085a11dc0d31451085e5989113166607d4328863f163a09f42b2823a81a70be410b825f16662cc4069826f05fa2c2c58e828305022a84012803b0d66161471242fd842e0be412f8b3301a609f458e425f85f2113c10bc0d304be085c13886211645085e12f82170c42020a12fc21701a6097c14482771611097e10b80d305fa2c5a10bc2171e16188417c80d3253e2aa210bc0d3042e01e41d042178abe097c069826f06a60d441a3832106aa0c742b085850606085a2b0c0d304de0d4c1a8834706420d5418e820f060700ec94c8aac84bf0be4069826f06a60d1c12f83028abf034c13780371c4a093c17c80d304de4a7c89c8aa887430a3c94b42fd84e22c9217cc0d30c520bf417c83a1155a09f454e43a181a618a417c81f513950be631480d304de0be458b910515010be617e80d304de0be48828a6305fa034c1418a448607194431f831d0abe084217ec62f0f72020c17e862f01a609f459142fd8c5e18a45ab42f99f2a2a62069c0d30c5e034c17c82cb0f690be61d080d305f21944326863f06a20d1c364862f0c5218c432386eb0d160bf4882856116ae2d7c4d889e713d627a42ee8701137e0c0c4e842fd81a618bc3148b5701a618bc1d082fd15860b245914309959a0b2459542fd81a60c1c18482fd0d920be431783510c9a18c437586290b0e194431f856113620d1c31f868b13f22824505870116bd1b26069862f0f69161e01b8fd08743034c31782f916b5096689d81730915034e17c80d306a642e2069c0d314d20be41d082f901a62cdc2c38b330b2a2afc24282590c0a2cc438f85690afa178c3b588011616153c2ca905e8b0f034c227c6211661034e227825905f2191c2be862101a62b245628a49154a1dac5488abb24721e6a069c2f90c8e18842be856904b218142c38aa50ed6034c5b1929d155a2c5c242914b1649)) (q (ReplayFast.packedGroup 6 0x10c203834492db03043b184ee92a317c40dbc75b036d205e4a88817187925460a9813d18a1204615e82750abe20424a6c14d215e3bb44f446e9a0321d1a352c02b21ed174e2e986e90d4a11e22f2c2bd0bc921f6038860b090221f22f2c5990bca28e24a5c2bb1cc125269508e1c924f166463b45e5a282179247ec291234d233e1a5834905c60c3a262c4c513b904a60ae8128902f050469b42eb919e23f440b82ea91fb249417488fc90931aac2b3807708f11c1e12786108dfb483437e46bb82a6276208dc70702351a060a68e0484f30a4413c46718d0219c21a9c3530d75170e2d385c2876b169c1da41b780da06da35dc35d0d75144e03b851289eb121427a46ff83b20192175c2eb11e5094e37f8253256a1c3c4a846a18d42212462946f59292253437a894a83df07bc493870d0e062542493c9490e02253232cc6591b9118ee31d89bf02aa30e2077c0ef00450bbe4cd89990dea265a176c2ed132a25cc174898885db0bbc17682eb12dd0bbe4b682ef13051bf676f917d0acd17be20d81f6876300f403b80b1231e28ba1d4c681227d0e9e1298a8683df249449386fd1255008601e91ef042a00840f780d70bde3fe21d1c3a3074e0ec450883a914250e8e20f83a3074d28ce058803d1466037a53ec14913e11aae355839894f300940aa8ba294df00e40af919294d3106c83c48818bba0802214c6b5110210a40bb91eb079529360a18eb48ca7194c0504a3f8ffa3e5a516c7070991285e13785ca941b0c9c07b866a94171d343c6912e94131dd43b987670ea643024fcc181029e21748cf877293eb00d40e140d5806a27d200fc01f01a927d62a181c292ef25dc17849f38a4e03dc0a849e993d208fa4f8cb270fbe13aa13cc28504f231da271c2ad0b9503e601e833502ce03e4271425b843e096a4f5c4d3028243aa4f4cfad09e11ebe8c487af2269225e0c688969287093c4a1484f8332213a4f3c42d220517fe0a68a16838701dc0e14201840217fa4f0c4a3116527660ab8ba493ab055c5f449cb8282032a4e4c283138f0a3c5f349c58a8e4ada053c22b014d157e3a487870abd26fe0a98f38836706cc77c49b389a6488a009c01321a925162cf89448c3f187c87f49af8b322dca4cec0ad027603024bfccef05962f724bed08f0e9e1d047ea8e5092f7133446d8b7292ef08cc177914700c5257e0ab91888b470aec6d7425f8b46097a4a7cb9f059632c24a3c15b1fb1251626c847892870a9c7d145a389b2168c23c4941997e057c669493b884a15ca491c91506ce10a401247b38d721eca490c15f123b02c41eec7d507b9246615e9038922f2e7c5ee906b1765173e0a785ce922b10944d949138a86008a486c285064e1ad41e7490b829e04dc5dc490982821582483c4db24f21aca482c2791edd240e4458f1a91ff05dc77f48fb8b320af413983af09a6002c5184417882e3d3417048f9871602b48f948f1900247123dbc1570f6d225e0ac919090fb166415e92251e6919ce3398f328f4b011c77d46718ce221f20e2c2c91c9d03c639d8024818702c401c9013024e1f540d887a501ce03c47ef81c501ad02fe0618003017d08be25690ba845308a4117802283ef225c51081f68b0f0a4c2c3486b884a21aa436cff91f0519d6689816b197519661a6886c897300ac25c4135826a34da1b8c3711f650dbe7838590823719641b7811b0ce9235e7d48f09238d084e1468212912718ac31086388e53304c35c8c0286cb0774769430586ca0c12270c6b918b50ffe0a188d684b309648b543c384b2442a1dec27324590bfe16584e084b30bfc12c43b1877a0f0a0e8c0f7112503961bf81d0818f0394063432b87620ffa16ac729065508c616a82308a17015c8ad449b8936142a1bac10106e9239676092148f2b182c3ca48db80e23daa46bceef21f12346013923e9153051480b489b8cf62d72449c02f026122060a791ba90f714140d6469b8cc61a6c363430986c60c22437c0cf0945217e0b490b69093054c69c484592ee25fc4bd483f82ba064484247578eae21723f5c47b0c4a20fa3cdc7eb029e1e6a421d211164d20ee24184cd1f1d1196304828f08ca0b0c0008ef490431f4c264481fa4d23e421c1c38310911b5e0a986d6902f107c30282ef119d1fae6a0879b02aa30c2262c95f098a277a3cecc5704ee31623cdc79b0caf053432b479b9a82316a024c077009247c224bc4970941145e1bf840b06520d8407585168e3b103420580a48ddb03cc94142c594420b12053d009014d1a462fe822d0c01195e0a4814f186d173e29491848b9b148c0a280f7202e001c7fd4267851e0aec71a8597000a00041338ebd22390cf61da833d18fe1fac63845c38cae08f414690ca876b0cf41da43f58f3a1e6a065cf43019600fc4229111177d032e065883b0196208435880cb0c0a2edc01586ed0b2a210a065cbb710be2f0c0658bbf102e1834358802b103e1a42065c85f17862edc0a98b9b1e86055c5dc83f50d5a032c5d98bbd0a4a3f843a690770f1a14bc8a184e881972edc5da82a708f6032c2e685591779032e13a802b0b26166c2e18bc10e3a0af40f480ca87eb11ec097815317363d0c0ab8bb910de0cd415383f507e6173c21a928690df2edc5d9828708f600ac8c6874101c6151c2e4859b176a28e45e046c38d860cd4153912090bf) (ReplayFast.packedGroup 6 0x114021845f08ba12b40fc906113962efc2698085030a3eec27784930a721e9c3d18235080107e62518bab02a602f406084c7098607e45138583136d07965b889b520ee2df20ccc6790a5e0c5c049819916ea2f640f2906120ee2fec4e586f683cb14bc83b87850dee2fea0ccc52f07e2122c1b385110a4a3c1401a80ff042206641a0840f03c92b660e6899e8e8731a43a18c890b2a3ea42a78ad88cf319e45b2c9e916172c2c5bd49e99e8227a25b1c47b114127a616184a311ea05cc4504679862e2fe42978c870cf2020c29785d51e82223c30286331d0200a47b28025088a27a436b86f68c9b0a243264b11895a2c4218bcb6316ca2ec40339113007e12146068be1099a0c5c5f74bb196ca2e6e317888e96cb2d9464b803f1e82304a5b2cc97010600fc6c08ecb1cc52d8e5b18c9716c92d9e2998b8096cb3d045b24b63992e2d8c5b2cb7b0c5e466c92c888f16fa1464242806d0b2a0c665bc8b81099a0c625b1c4a316c6019e317849100ce07747b8817309192d8e087900512612d86889808296bf00d4181431785920c5a3e3c7c71f512d760bb8b4096b70e845f34ad3a5422f5a568cd491a9e2b4c568807c96934a846f74b479bb24a846eb48b7916a130445b4b459d362fb25a1cdf9254237b208acef3022a2fba5a0c4850b320b240f58e1f01352cfe07b8b9e8da33ea436881d0967b095485d830300ca03ac25a80350c7a388c29d4805830205ec62541d783ae20124cdcbc517a2266c5e449ef84ee2dca1dec2c313dd0c3602f84a501890a8e16e88f484bb1d041de40ef88fa01cc019804d1c8a03ba0edc7b91fca18a477482a303b60c4412e830c967718c473b430788fa00cc89c848d060e3d7a2ddc5bb00492ce625289f4930305dc8d7474589a2133c3a24673930219cc4c24b3782361322599d07b19e92cc601286b506cd2cbe2668a7c9447128c5114b2b852605545574b29829e2aba519c16114651ff61ac91748f331ff43ae87d3206202fc3cc84c8964b04bc3ea888a964705ec920496d8d720c9c269802d015a25b240ed15f103a00147e14b1f94ea2e445398a9d174d126615d84991d9d1f3e0a787ce8bef17dc23c4b1d899a21f2549ca9305860aec7324b1b8ae23e6451d84b4962f4a845f743758142003c1ba4b0996122e42589c13301952c462b487e896174a845f64b09a5422faa57cc1a11049242e80c91d088c311844858bca95db2de401f8c0c85230a4493746ef8b2e20ac3774adf82ee0d023dac7b516ed2b6e80c8b72828705040a18b768b4312bc2b885a0810f00e4039815f105a021c23680c290c70e2c14091d28d5f165c357427b84f607ac7e18efa889f3a0c1648e508437113c60c413b815a00b4193813b0436218c3b4435d9efa02fa1abc35d06ad2b5636a8ca4873310441cc46af826e134c14086ae8daf1b5c6984461829e050c2b0422d893648bc230422ba056014c8b9807505b60d2c116846104c608aa566c263096a1374093481b96ee2db440d8b7c84ff0504269806b04fd2b265f68bbd221e300a562c7490ece47b48334abf957e303a561c6d50fd12b060a68153173909fe2cc827f0716409a55fce4917592af60ff8c0d1776443c5f54abb800e0262482c1ff120a2faa424d1ff0455113e5f78be10b32113a40dd10f16e51aa68438ffe87330e64354884881b303648a48a4110351ede26d83dc84bb097479f4297852e1eda55cccbb20c2333a55ac5970d191abe35787b2931b47543b181309243136c49046c589a616640388f7b229d1abe1c586ae87e70cd4153900d02c228cc4c680cd1f9e0e4c36283f2822b3a5c08a85f08ec302b401784d3026e27c45938765037a1d82519c335146527064e08f4890ff182490782c30ffe1e5c43f4aaf8d72153c7d48aad0f8211a481f4aada1323ea206ac71f009a03523abc14f0a3e1d5a204c409081a400a552c4db1c551d5e0c087570bb12a8e415874722dd1ede34684690f6d2a8635c874f0e9a0cfc3c6929123b92a7610e89d89533134c0a090bd21151b8e3718fa8952733fc15e8d24913b0a2c44e40c7851e038a009c0c7002501f6147821d00f92a4615d82c31901205640a823d093d125e7ef849701b12a364d889308bcb1b542f2421d8e9e08743a34a87857a2802448c28b112201fa540c275149b0aec2318469103928be56c8b269427054c3588f6711a21d342349274942320ac3fa92088d7b496c35e49ef859231da21ac43f086a0d824dfd07b194103be22e84a501dd00c601889be88471d7c7bb4235884608d4178436f86c21a1c1b749e9832205740f149dda0f6321a10ec3e510121d4c10e49d9851e3d9a1c7c2bb071d20ce0158181051610940a5807d0e9a1ddc41949c18faa23bc8e449bf8a9e476c7d4499b8b2a235a0d8cf550faa479c0d8449989321fd400491fa93330aec734453f949a050c29f49978faa0ec20dbc1b70bb11fb67d487df0fd926565d580f717a1262602990b9245e487c8c748818ae222024aec95d098e2702233c467221d25ce266859713dd23c62408f8b11e11256131849501bd1ede0ab911f0f6d25be0c091be8fdb133428d86b909d117fe26685fe8c4f1fb4313465f88de0802232c48304cd101e2a1845886d705ec8ef4345a0f639f210ec28f0c12165416184850cbe119477288310be20dac2f1821d0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0xec40da82950a3613349519157090a030409d88db173e061c5d9413b97d22ed45eb813b174103065ec8ba317ce16ec5db402d876206d404882952546455c02580150baa07fc16e80ef17ba2e9c5fb8beb120a07ac016832702aa0b0c14287890f161d7c3d5899d01820dbc5dd80071822056c27a85330ce6493a077c5d5012206d414a915701dd012e1d880910baa076c3dc911300962dea0edc3b1036a02442ea8295065a42a40ed41f996122fda0e2c2c30389012e14e8629048e290c88d830b088e10e40fc8b4f00960b8a0fcc247053a00dc0fc8fd687630054242806d0762179c29c866f03aa04bc60692290ee119be29c85e70cde19e4266848517c22fec46d8bee8cf30ec429c85e7065a304a337c5390bce005460645398bce0ec423e848500da165429c84cd0a361dc40f29065025e1ac40ea80830d6e2f9229cc5e70762005424285390076176c50d8abc8a73179c00a8539136a2f7229cc5e70762455c251801517ee11f41968b3b214e043c29c45e78762455c2ea80efa1a203ba1d8c3b10bce19bc58b83b10bce2fec337802b002a024402183b10bce3034609862f049249344528ae117dd19be2f383b116f9198600a86478baa15ee3d8803700bd0ec60488043002a121403685950bce191c337802b0af61dc48cb81570e8e43f40498785004a29ac4e580f90162063c1d8457b805619842bd466f8bce191c2ca8015090a01b45bc84cd0a361e8483288090d5a1ac435c8b8116ee2dec5ba85330c5611143e188308cc329d4539807c8af700ac2bd8e4e8c8f179c2ca8091008601b4323862f04924934330851b0c6a1ae43da46618bce00545764647807e2dec2f3c09100861ec40488043006e00542ea805e83af05a414f8b0080bf013485d871f1ebe075c02f4583890a01b42ca86b924ed15ae2a78fa90526486a00ac3bb002914e631c853883f3089c1714015802a14bc83b8b6503f106162ca8758802b06d4048818503f20054950802b17de2994530807c83f315ac29781b50122061400a907703f115ae0da8091030a14bc00a81f9233615165fd92b317cd005604881b50776005229cc9b10cc114460b089c08a1f182447840c382be030a285c0f90ad513de01487ca898f2c943cd442785262aba1dbc3b710890dbe213836e895f0b94814435385ca20521a5c34b06a5124e23d8eea886b11ec2a2442988f63fba200c14f0851030e03b80c286df055448641f997f200fc4518c12802b021401b81f9058614bc00a85d505ca0c5e2978037009a3d7c85d871f0e62122c4479165096611ec31985310c8e3ada0c2c085090a01b42ea831705ca0b0c0c2852f06de41dc4078a4516fa182416e8b730a16100425180cd20c22db440d84d31ec228442b486b11476116c5c08435095e18ac35e4401940227fc315852517010dbe5bd8185858600dc2978185002b093c1f8873d002a2134245866501fe05cc25189ff0982280a0c2c5d50a1e061218bc1f916f62e6c5ba41f9812602140c2c7b1009a00dc2ea852f1e9642ec38f8f5f0e622284447916509663adc23d85310c6502160429113052a010c0c2808503f2121418b8211169237ea18bc043030a021414a848503f20c5c1088bd0862f0214317818500862cf20fccddd062e07e46f0431780562b94573806d0b2a01f48cb8dd90fb23e5c5e281531e3a013476d89f51a750a5604281850086315462e84cd03ca318423d84850316316446d8c5683cb121403685950f8d06160218085030a444c0f241f988f6062c5a341e5890a07e40f2821115fe2bf46fd82c3008e1e940718bd10e9e1d1c3a6854707ca20243a9878d21761c7c25985f10ad215d40bb82351c2e149430585e30bce0bdc23486fb09d108d6296862b0cb61b941b741e583f212140f28bd1090a08420f2c62f04aa1244032852d0422385c85d83030966140c01a84a31322388c0f241f995ce2b946f0802b00fa37643178bc504aa42ec7af849100ca12cc28180350a5a128c4c88e231bca0796925839c830b010c5b7804318aa021424285d5030a318464b862121da316463282c30c160b7462b8a0111b6128c26980d50ac106164da854f1f5231643e0862f067e12448b19040810b010c0428083030a325c5a14185890a0844707408598be010e0368317008602140c281f92542079456982871fc226d407187470e9a151c3c68b09099a146c8cb84e90b261ab45f7847b2075079616185d503ca00ac4a48e4922263d0456841f9810a12140fc823512f62de211ac2c307e219bc4da8235099a42ec38f9113095a15a4654860b158508d68898c9a83f30b0c63684cd0a362dc41f88c751e76182c85d8b110e3d061618b8043010a06140fc8b5b17b108460148595052a153c37141f9810a061424283f106ce14940fc90bb1e82444c2568211099a1b5493984f71ad21f9c0a98a3e8423359436c8e7a83f30fc41b38e29222649cc716418587e2444c1b38c890c0e1d0a042c0851616021416185d5030a020c0f2cfe10e8e1d4c77280411e7a066625182a2830b0b0c04189b51932133428d8ca108f642ec38f848d095a15a43f5860515aa1fa2042cbf9190e020c7a0897d1acd010e242852f0cf2066416189e903ca00ac9508bd7050e3f844da80e30e9e1d1c3a5874d0ea20f943a98ec10ebe1e3483b8ee50be22a0c53f8041000e) (q (ReplayFast.packedGroup 6 0x10e4014845d1912149c2ca84f5190a151429c8c688a8b12142ca80c1188e136c51980250e761f643a98c77077a3f2c0e245399f521f043a08c77077a3e7227ac48500da0604117904e88bb10e401484850a4e42bc0a6846b15321d343c684eb0996111c22e8db701aa28cc012928f1ca51176293814d09d6132c278821120621cec2d68367004a14b422e89b1146636d222ec62b144a26ac0b080cf0e7a366a225d0af0e9a1e340a692b320620d9c0168e50888f391c0148e7b25660cea21cc0290a8a2dd2213c78d206200b41b343e781ee0ec21e2c027211e1d1c3a587530ebe0ece4348ee48763128c1d6c8f5065a229a1b7c14901ee045e08b8001027303dc09c435d81ee3cb48714359890a01b41ac8b7d16d62de42ca81490ee10d660488e47163e303219dcc771c8e393a196d26105c20d641a4810a864f0f04490431381621eda17ec2c305160a848af80410f510b8e24281810c4e1762150c14d084a0a2c448915f0e9e1d341f2877712ed06e6400880b10121d243cb9093037201fa10ec87f16ee29b4538828f043a457a14ec17b23aa408c2f8429585ba0cf43e442479c520e84727421b804a161c35c8155064e0d742dc412782be02c409386ab238100b63158f4680530a540168247043600a429382a1215e1d1c3a982e3053a18a4889894d17510b8e10d802d048e12145f78bab05922aec45442a1805a091c10d8029052a17540a682a117da304c756829d094a11ac4e29124854300b4123814d043600a4124911317de4a3c23585a911490a560168247043600a4959829197da18bc0a68527215e1d342358e470f1a2fac39d84f120622fa42d685b117e60a6429689e484373d2c014c02d048e12142ea8029029a149c148862f215e391c235874d0a8e1e3427886ad052a2f5c5f582110436172c87682a117e6173c5f44295890a17549598ead142e086a148c295010500a60168247002a121404885d5029a149c148862f04aa019407a82e30052419c3a3874d0ea61ddc0e5841f061e0ae48ff87fd0132042c02090c885c70a4412a806501ea18bc0f0926705fa325c12a802d048e00547108599139a368406a82e285fb095403280f50c5e3ca40f0926705ca0bf4016824700f2005404885d50b4e16544e682e3006a3dd407d8ed9002e099415a804325663662148c02d090a020c1088c9705210c2e7cb8e9e85f740c45f242e38a4e053403c84a30056419c3a68777038e05dc858816d11650a561d08bec85230e84731426982ae1ae4945916e84cb0c2c188840b1091091e123802d00f2024404280150c523d2c5e7907704924a9c1898622848f00b403c8091010a00547a58bd125662f1a04ec4db1de2400a016c06d005a1ee4123852705220a5404e847b05c64a9c311900f166a0cec35685930b3e1b2c31a90ed16f1027614a802d0f720a44123852705ca024c00a848516fa16540608b6d05c609245b982c9013a0a64806839524ba099406686710036117204ec52701822db40368b77029e1cec14081c50ee21f843ec800916f21d043a9809d04d205dc1c48aa485c700b43dc829116f50a56148802d0f72091c00a84a302122dac07b814912b205d414a8b7d07ce2dea14ac02d0f72091c2938015052204242518b6b01ee25940a4848500da16543b88b790a5a2e0430389690c5e2dea148cf4b0059091e01687b9002a3d2c5b741c58e760a0494287e0805b0714196802c8307153c8b1402d838a12140368091010a149c0168b5f16e2091c5bb8b730b320b240608b6d05222de40c084cd03061d6c04d429182c202c43c186b307122d72123c1c5005a2d7c048808516e2091c5be848500da053c5b982910b323dbc3b8878b16f21e342e790ed1701091e7d487c10e820eb45b9402d8122021429381c50c5e0b940498015090a01b4251824716e2291c5b5810901ee0524432896512b205d40b6802d16fa11ec15086c90996133423c8b790b3e02dc2a98fda805b052407b848500da16540168771170214b45bc424784aa01943178491012200542ea90bb01d62644467810a83f7312c2968c5283f3278c5a641c5838a02bc0fc8c97002a0424251810f03f62ea460980f71362259a0fdc015179d07e605781eb802a3a720e2cc97010632847d487c10e820eb463e413b884e020a060c85b23a9010e0b083930faa1e0c8b2844b24cd00b60a485950c0e1ac481887e10fba0cfc3af927d0b6607ec05f4015805a00ac060809100f2010c09d803d038a0054077812f02ae272c95580770162076c9508a67078a27520edc0b100ee29ac1e28024802b00b42ea8091002a01e42bd8042838b17540488015018200b403c80430af607e209dc02d0182024403c8043002a04ec724864717464a845d0413b8122128c06080150baa071415140ef9f6a3e5a060cc970761012e1de88f4805b012c1d88015090a01b40168f0b018203bc5bc8b75099a146c5b9859910fa18d43b887a117021d043618b7707660bea077c66100590306016804b002a02442ea84a30182133428d866116ea0b0c16e8b7313fe21f45b340c18baa15ec5bc402d80960ec40da84850122175414a9157254600b4266851b05ba03bc25180c102b604ec16481db10fa27fc46d853317c9076e2518a79130904ee25185d501220b745f38be917420b0c0aa8984818300b4077804b0122) (ReplayFast.packedGroup 6 0x5424285d501220114445817106b203346258c49084a0b744c3821d13050336293829d25422ed46d3803505f90116293808f058602ec01480150baa0244058804505ba033406c81b90229018e01a804d21da082c0318451019e27da06cc52701b1045608a808f017602c402285d50052024416e80cd009611ec03b8527058612140368c7b03fe16641398425029e4134265822f036e0f742ea802901220b7404782c3009600542e285c120ea00d438f804d231e150410580630b22033c0d789f6845f012c23d8478822b1754014809105ba02ec04780b1008a0b0c24282ad022a1d5c2668c6b11b631e208ac52718da07fc1428425029e06da066c527058600a400a81b90199036611782e2819b2ddc3ab8b78808b0b0c0258029002a1754048802b254242bc0a68e470e9e1d1c3a6846b07ca1d4c3c68ee50be221dc0228177099604b41c480cd03fe43b45a6891508a20b7472c860b0c4227ea066c42505160f2418282f0811f149c047804b005203341238115029a2a6423580d91b6a151c4a18024822b121408a4247819a023c01482170096091c1f9898b2019091e2ea80290122012c16e847b002200542428025029e03641de8359190a2514876836708a2248c35a89f71f6227f206cd0af1c8e4a3c3a68e4f0f1a43b42e78366819b149c0148485019a036408acc47124e030206cc52700522a646cd83a11b49033601480b1019a058406c8c69022a1e0c359838902ee2d0463b4115811e00a4642892709e903661ca81610a4e012c01484850baa42bc0a68e470e8e1d343a987770f1a21dc27884cb1e921f54123817721da026c0e483670dd6113c38486fb0c4226b2066c04b0a4e00a424285d5012200940a780cd18d203641ac8c8505ba0ab413c89bd022a06da1acc1811f2e408c04d41b986b223dc08ac52d1245036601483bc819b00940a790af08d61d342a3878d09e2173c35683670c4a138a047c029009601f68898bf8809701f404784a3019a012c1618029002a17540488527053a04541bd81b901b234d21bdc527011e01f402582c3005200542ea8091114a10943ab837b1af60b741ac437b884a149c01785730eea1dcc3ae8753076506e60b18ff6822b01f4047804b058600a400a85d501220f9c5d5408f819a01f402582c3005200542ea80910a4e0a7404781b9022a11f43be88a505ba10943ab83591b8906e604780cd00523fdc89c816b055d04560af8ff6811f012c293829d019a01f45df847d011e401c45287570a263032047c0cd007201f40258527053a2efc0af847d011e09bc2428be117de045447f88da8333182c2f140cd80fa0334251804b058600a400a85d50122066406c8c3a833301f402592a1078a3572066c07d0096149c14e80cd189e4a846d640cd8372066403e8015012202c41bd88a5066a28cc0b0900d072a472458a84db09ba25e482a898b019a195407d866d06c20e4c8c8869507dd0dee293804b058600a42ea8091073e10940a782dd05660d4c0db435991ee23cc10ec52d08a106e604885d50052012c1618294836f26ec4ba89bd1372033c1bd895c833301f40258b1716f9036607b83ac80fb01f40258595058600a400a84850baa024429380c1036e26d40cc887f0586175404880d91fee057c0b582dd1b4e23dc39c81f881b311f406c877d1772144c0ff40d988fa00e405d807314ba297c5d98bdd122e2f6c0af80b1072a136c06c843908f101f603e84a300960b0c01480150baa024410e81b9006e23d41968faa8373012c16181b9136a21fc2938485186603dc0a4871f217615a4256818510021e6440141b980961824161848503710876293807d0946012c00a810906b224bc453852d01ee2ebc4418b6a83730a3c0dc81850ad21c7a03ec04b0c1216541618029090a17540488527018206dc10e807d05ba311439c8c5303f6281c3158c4c80fb18242ca82c3090a00ac950828f037219dc56e807c843b012c10e8035005210540b0844714660cd426d84952175111e16185d501220a5220ac04b058600a42ea809105ba0acc1a988d8836f13340db421d8b2a012c2428527018208745b68a4f14a6079210ec04b043a149c0148091058617540588161072a1054359817705ba254445788f711ea139429690cf1201105610e8161136a00a404880150586175420a851105ba132c45781b7029a2de220acb711c8e2f720f2c02b00f9012e014804b03ca2fec10dd0d11d01079602581e50052086c09781491fee2e8a10dc4850a4e16540f280290182012c251801500da1dc410d8e9d0a4e11f45fb8bb702122e8c80380f7004a259435c852d0c7225aa10dc4850052165429380c1002a3a742518bb702122e8c5ec80f70a9e25640b1821a83cb012c0f28029088e44e47fb826f02d600942ca85270d721cec3f0833f0c2e16dc1b386050829111e02581e508fa00e42ca80290022085c00a84850baa29ac29380c1176e057c83580b109b6036423c8f03087303342d241e5887204bc014847d1fee2fdc266814f03ca00948a98bd8887301b424280290b2a00e42ea83b900bf434402f43b98ee22fda05fcf2513e9012e01480150122117425180bf186a03dc02585d505720ec205fc02908ba10e429390af029a1d2c3a6875f0fa61ddc3c684eb09e21344223844b1ad203dc05f90bb039612b41dc8b3688bb))) (q (q (ReplayFast.packedGroup 6 0x18742b8862d1f321d3450585471476306c3c68c0d0b1616242e784f1048228d445286ad08661b9c1ce4085822a066409981e5064207d429390af141602143a68db51cf203c46b341eb829a11aa0f2d07b03c903c63c684db146603c20f2c0150a4e42bc5058e8315321d3487883451b721e34717808509b61cec6b581b9946600920ccc133022a024c0cc907b1e9605fa0ccc199029a3d2c4d8846a8333024400a8f4b0c5e124428c825500ca3ca40f09267008643c46d1404381ea09543178079008642c40a6817701ca20bc05f41338266049e8fe90da822b04540a690af14161d345fc842717ed045608a8093024e1874015829120ba1d343c681990a4e05345058269206213c46058c03182e1ab4370852d0e6d066614182490b16151c0714127824e05fe8788082824f203c316814d215e1d34878878d05f5045600a8bfd002a3054293814d215e1d3423590f10f1a151c5f180850e7609245d6925d180d036600a8c0e817f3cbc03f40b789521152024c0f71759010e01a80b100ee09543178edb1eea012402182b504c902160a6852701ee0e44335874d0eee1e340e581c7226240c42788363061205fc1c6405f82f62b143ba8b2280973bb48af40458a4e05d40e383d7096100a629382688043444c5e740158042012c0f5804b00be11fc01080450052005424285d500da02445e48109058602147f382a9025e0b745e38599094625844dd82731796401c2b084d30f3e130c7c24085802a0084022802917920b0c02f84850baa02445e284a3179e188416e8bc71402236c30584cd17aa43b45e6405f8096008400a8e9d0baa00a404882dd00960084022801517922f445e3805f0586182413b84a3140226ec1528bcf1796224c35c8a0480bf00540228bd100522f24304899a8097008402280150122021402580bf016e017c85d8c5f01831884127873d0c2203ac71140b7817e012c2ea802901220b74022808500420054242806d1a7e31646f381530b320b24251898502ea05b43b88df7110e11ec4a282a715e6085c01b80b7223207c41278df8817f012c0228091010a00a400a8bc900be2dba025c029012201140428021002a012c01b80bf0182317c1278f5e80972f245b78a5514b22f4454e8b9c8043008402585d50185012e01080d90782012c0228015090a02445e38bcb011e23ec2b040d980421754061802108fa012c0228029002a2f445e3860920b21fd44cd920f0efa2f2a061cff7007201cc868804d061900860258045002a121404880850042017c5b78c570186158447d8c5b066a386c62f40c3802a01145b78091010a030c62f40cd809a2ce2061ca95152e0fcc62d82730ab2093c31085910d06013485d90770e7a27d4256851901ea07a426486850f1e1f5a02fc045002a011c9508bc70f4a038c3a585470fa642ec6f69077095a1884127873d0a323dcc2c840218baa00a404882dd008a021401e804b0586005424280c118c22dbc62b879d0b2a182402f83350042158426990491462151c0f4903318bd008600a8029008a012c04880c118c21e7462b8b6f0042021202fcc610f3a0acc270805f137500863048a970586121424c90590a8e1fd43c88c5f241e482417b824f18b61ab420f8161066a0fbc1c9802081834a846f78aef15d60792025c045005200542428bc900963fdc0af816b0ac200940608dfb1e1637643628de68183011400a804b00522f247fb815f0ac2134c0b58025025e160a025c015008a00a45e484850122021462c8de70096158413f8025066a4acc6fd8e1b1bf1012e00a80450052379c62c8091010a2f245798217017e0fcc02540bf802a01140148de718b24acc6fd405f9e06158c4e1404ba51e0092022c0910052011402582c309461754151404b8baa00a404882dd008a128c00a804b00be0b2474e8109174603dc4b0405f8096011401480151d3a2f9a025c0450946012c2ea802901220a8a025c029008a149c02582c9077a35545f3833b215e053407b874b0e9a42ec3e987770f1a43b425681cb09e228b41b34045809601141e08039005200542ea80910a4e0b7406082c3017e06e402f40bf8a4e030414e82c30baa00a404882dd017e012c02283c1002a2ee43ab81b9177503060228029017e149c02583c1004a053c2ea809105ba0054242806d0186166416480c10ee206e46d940c3829e012c01484851b4a05ec269853f1412393c8dd90ed06cd02fe02586cd0089023e537815f078211fc7fb83270162057c01c80c3092e435c4778126808b023c0258527053a011406680bf16da311406c811518860cd470d8c4c822b149c14e859916da0b0c0258485147231343c3871f20ee20042b4819903f502fe025847b019a011404782c3002a024403b80b102c2415408a8035162a036411784db0f063b8c35987d514660e242c98177033a17c43aa878704522d041368a9b03d202fa114ca9f04521c7a117c48518f62a9c1f98c6d04e2236c7938ef2822b17540148091008a058416e80b1019a149c04782c316e623dc2cc811516f2136c3c186b30a5a1f541c4817717022d042168b7111e60d948e44115890a01b47ae85d8819b01140478527053a0b0c0258485254242bc0a68e470e9e1d1c3a688090ea61e342f8887702ee11a42658f49176a36a4876871f1b6215a40cc4045811e149c14e82c30052) (ReplayFast.packedGroup 6 0x4ec04b815100860244034417d83821142034c2e500d212bc15b85d7122a05f2034c2e500d2068c0cc8c03084a175c31c84510e5224a20d1c46d08e20b9438f90bb009a490c33f857909660e5c1b084c7034605c42eb89151119068e373846f08da02c40d181f1013a121c300406985520a944528425007a0b9438f90bb009a41ec33f857909660e5c0e080690c721144755829d02e2222c9558f7905dd0aa617282cd0552070448a8858859b0b9438f804d20f60e5c0e080690c72245422882cd169a0a341598b4d0c721ae44eb42cd853a0b260b8888b11610a761728fed06a60acc2fa83f482770b0c14e809700860b9425782b702760b245bc8c0d21e22f72164c2e50122060445e844d11be10942ff8b768277025c1648043012e42ec83d82cd03fe053c09d42cd895a41ec4b7842f19210a761618097053a229402182cd181a20cc5be42cd812e0b26452804320f6149c4fc8e9e853b0a74161c47d048d0a7604b8043053a0aa4161915f14160a140ff42c396f225bc5bb42a985ca2d2c1468b76853b025c021829d05510ad68af8a0b03fd0aa685d907b095a0aa42178e5e855331ec4b78c78853b054401e809700860aec293829103fe013483d82a119310a4615d81810906133404d8f8d0ea9025e04b815104db11f40cb40978086025c0a8826d05220a74152c19918250a760a6852705ca0a3c14e82a5033318540cc42a58a4e2a645de429d8162058435988ad02ee0ac416980be852309b404b82911c8e3032148c26d029a025c021828f00fe282c148813317750a461368043029a0a3c03f8a0b05ca024404b8151053a302a136c043012e05445be8291054a149c172809116e60aec39c8b810c321b8429681c111ee11bc1368340854b02440d5880516f615c425588c485230b94048829d16f509c615888ac812f149c0a88043012241ec138809705220a9454c8dca854b0534293828f00fe1d343c691d5029a0a3c03f874f07ca220c2fd81eb0d5a16b441a8dce852342ec2568097085e02440a8827120f6149c54c8dc2812f02440a8827120f6010c04b8c4d15520a4465042a38fb6279a148c13702f642ec25985dd101e41ec02690450fb21f743f187531d821ef43bc90f31f52279c0038083194a02541cb852d05720d842938c7d05761ce44ff8ca5146a186421b40978122054413890bb095a41ec2938805189a134c64c8483012e13e400387e70ece43ca138c5dd101e42ec058816120aa2c54138829106c2068c3594247848e122a0ccc571091a3e640cc8490853b02c430a848d0bba499c23781f11e9d0a4601a871f217619fc2bc8315096a0d8426e87d485171e4c17a42858d7217ea13fc9b30fb60daa13cc93f12220e3c47b4271806a03ec8f38fdf22d109b63488f4484cb24bc243893284a342fc2318266848f14d4117c619091907c67a2918b025905460218151045e07c423e8bab17523e6425b84ad0082025c5d381c1175e1ce45d0422f83e20424114c4a321a507ee212921683e33a740a8c043094605440fd810916d607c41148995114d08a625186150bf607ac2d6893283f708a483d81f18946360429385fb110607ac7238d850b5a35e430c852d1449054625180f702a204244534151a0f603dc0218151028a0e4445485cd0e9e1d1c3a6800b000e1d043a9877703e2438c0fd8eab0437086c0e041fb851e3f140fd8e67043711bc30c852d0dc2211c922865a83f707044418e6683e33a7c1478fc51cbd054607b84a3008607ec46a8aab19422aa429381510bba313426d821b08de08bc0f8842d0d62475a117c6190a5a1b8442389650cb60ca428b8efc8437070463e873903e107ee1b78c9883cb09d47e24043808600540f281fb19162ff406180151d3a2ff20fdc04303ca07ec11782470436149c7fb863f02d6057c0128db50d5e3942123c22f0086079474e81fa845f010c0f281fb08fa3b845fc41fb93ba2dd20f2c0430126079418380430126079400a81fb194e08bc01a8303194508be00a8527187a08bc64e84cd14fa153c7a58c72845f30f46518f4b217618bc12a919b18e613f40f085050da242c462841fb8086024c0fd81e50c3a00d4117848d1e961c7c85d85dd08e215dc0f98458845f079401a861d2176203c2468f5f092212cc281846f04a20b3430041fb8086024c0f289bf03f6010c04981e50452149c7a5907b13622cbc64c41fb8086024c0f289bf09e6128c29381fb02ea195c4cf852d010a18e44d441fb8086024c0f2861d092214b40f881fb045341ec61c41fb829200bc81887dd0ebe1ef47d48b270a8e07ec14c87ee83f741ec04141f1a0f632920f2c1e5002a28dc60c87b9015e2f8c08484a3175a012459586d10292301c5e0816312b10796293801500da2df45bf81e516f2120c5bd8a4716e618b42cb831883cb2dec00a8b7f0c3a15c48d08f9908de17f4281919a833311bc93d41158b5e40c2078c7fb0f1a4652042c6b90d6207e2021c085008603c4740801520f63a1a078c08517f6010e0498085002a03c40218b5916aa3aa4293814d215e07ac7a590bb0c3a1d34505808309221e3474f854b0aa221dc278852d0a06134426786ad100e3aac3f286f5101a183a021c0f10c5e095424892671e520784032851901ea00540488f4b20f6010c02f8dd081e3005460c8a851826149c0a690af03d6)) (q (ReplayFast.packedGroup 6 0x1a9c9154069808603dc00080150122325c6458a910761016600a8059187a391c6be4059802a05240178139193a42bc4548c970e9e1d1c00580071cfa1d043a981e51cc1010e7638001802a010c034800100b2025c05b80bf084a033c29380d91ba226648bd40d98a4e005413f8bc0819f01a402c80c3016d02fe00a80c3180d02de04b8059000201a402182e5002a05bc7fb8049021202fc21280b701b2255c228852d0a4e256a05fc0151b8227cc6ba409780b211f4000809702be0c4c05f8043019e01a400a8c19002a25bc6074097817e01a400a8bad00d202fc00a8c19019e025c02140d9802a036404b813081b303646c3413186de3a9206cc96f1af9033e0008069002a301c05fc0591fee057c74e40b7828e04d202cc00100d2010c1728059019e02dc44e888b02e202fc29385ff084a22d406c821d0591033e02c8069002a306402180690002016405b80bf084a0054340889d00fe1d343bb80cf0a4e1a0403f874d0eee1d3c3d681a32379033e00a852702fa46f205fc015180d02de02c806901f5016600080690086005402c80b7017e033c6e8852702f62b143ba836a819f010c00a80690002016405b8285017f04cc6e040b7802a329c6288c950a4e09fa04ec75f0261016600080690086005402c80b709b602fc05880cf113a1a040d488a50a4e457c3a7874d0f5a1ddc200885d1d5e05dc296809c83530054067889d00fe1d3c3a687ad0eee06a421281b102ee149c0e441b1a0060e2435c83ca835300540f5854f1d2a1cf471c40cf994e325429386b9051a053c278814f084a1f843f187ad0ef20f2c4c09126817f02fc44e80cf1b0e2294293915f1e5a24ea067c79b02ea13cc03f874f0e9a1eb43bb80cf0a4e10943cd885d034705dc35c92051549033e6ba8527110603dc0fc895a817f329c64a8097187902de00080690086005405b889d0d020ad405f85ff1d4902fe293807f0e9a1e3439d4059800201a4021801501ea149c02c81a3017e329c4529281113a21ac8af40bf89e602c429380f503522274340915f110602fc3a681770eee1acc0e580cf084a07e449741a98a4e32540a781fa834700040348043002a068c05bc0b7194d068e293800100d2010c00a889d22be17fc3a681ff0eee109434081ca816f32544b78c9c80b3149c000806900860b9432c865702ea016445a88b10a5a245202cc01503460dbc0ff80971d49000602c826d00d202dc000852701f62a64086c015178103ee00a8b7e8003000402c80351f55026e8228c5080bf04dc0a68c508003000405b80690086024404d90d7230e149c00a80fb00be2f0207dc1b10351026e00080b700b201a4021801501f607c4067809b043e05ec462405f82f604bc27980f505ca231c02f852d083e0f4c1ef82d506ca44b446088bd11920fdc207869706560434465421f9ba231444418dcd005a375202fc8c7118614b42168cab00be375204dc059000203ec04d41f1816e01a40218015013606c429381a8836305ec09b88aa83533744628814d110622d42968dd4813702dc1cf806900860b9400a8091082e06a41fb841b081a104c29384f301360aec0d8842d00b609e20d8c90f12561a647b4410d907a1b7a04dc05b11ed000600a80690a4e02dc09d80f50086043409781c70ee6000403dc2bb233e3982000c7730ea61dd43a4809b012a120c0008dc700f632720c0c14d017d043600a8069016e04ec04881ab008622ac172809105ba043445f40b7816e11f402c81611e1d02de02c816100d2010c05b91c905ca0244158833d052a22b4086c14d152102de02c8161072a02c403b806900860b9404880b721ae290417081810f061acc0ce8449021a0b1c1758331070e06c401e81f11dc616941e6853d042907c62938487116e053454888f683630b94158833d052a237c17488cc83030244034804305ca02dc86b8a4105c20054477818105762a447238e608303005445f817d8302303a05bc05901f602c40b08b15006a024482a8077016e262c0be84db0faa01867928361043e01820beca3d217502de02c803502c202c4021900d01be02dc3c183d505ca0cf447040b780b2058404881b109ba1cd485d405980d2005402c80b702fa206469b852702f6134c09b8a09038e3a74024417d81ee02d402c806900860b940488371065a005425188c511ea05ec2d140b780d2005405b41178946256205bc81702da278202cc069002a01dc08b805908fa058c77180b71fee01240848bad0292256202cc069008600540be8059045102d625188a680b301a4021801502fa010c034811701220b9419680b50292278426d84a300b1016e28290ba80b3042448d88f505ce0ba447088d307ae016c02c8873239e0dca05ac0e51b9202d4483411780d2010c00a811702c63fdc024810903e2361c6be82911abd07c6172809105ba00540a4836f1296255208bc0690086068c0a480f70a4e045c00a8ea5193a094473041a3802a361c61e8d7d051e17fa0becd5f103230f41338d86827705ec0c08dc6812f053c29380f703f501a609d809700860b94034847d02fa01a40d1813b012e13cc02181f104bd0a7624e85030bea116a12fc9150c7224a4293891f0e521854492825f0c1a1ad4452425f810a306a0f8c47d00e61864296825e834704ec0a8c47d00e621c438f90bb091a13f42f4847880d3) (ReplayFast.packedGroup 6 0x240208069000200fc02a807b17f101a6020805516fa2dc4000806900222dd40188b72812308ec35f406980822dec02ac06900aa00047a0907b2176128c25680831b02054c0488e81050e0ac44704091800218748d08491111e11bc0b985191d3e0c2c3008483099a1f64369902080d3015483d817e80ab26fc02a800080bf1ac44294055a0f640140418fa90f821efc19f878d00aa27741448f9f112a329202ac61d24b2223c65286dd1931010602f805500d200040488bef01360104606852f011e304a020c4830056000404d8bfb066e1d1c3a9911d008212dc609409b8022304a04ac6b10a4a207a034c05500be01a4004c02b013643f43a387530e9e1d0419f828f000214bc01f8091011e2fb42cb82bb206e3e440048c17012a1b8456f81c081370004048803f0a5e2fe4047c8670c2a11bc440406980d201ec000803f0122015a03dcbed08ca302a034c001007e01b45fb8483007e2f9c2cb80930772272c3c2815703b5015602a805e80c31854447405580aa00dc0008f4120f6013438f8f5f1f561cc407e8d8116ae3adc72480691d3d01560008f4109460004426803720f6013485d8f5f07523eac07e8061111e01a4069805480c3098c030828f11c221441054061800200fc0368d671cf2010e241804280bf017c4df8b7c80bf000402f8f4100c1017e000809116e62dec25b85710bba1854008804104022dd4237805e80c300dc83d800100da30e463e8aab155242ec7d585dd0b2e3b0c0348c9900c2120c31d877080d314bc8b2884e80c3000464c82630a36061c0c78c4c80bf20ec244852f16f1004630e8199091a49647c04001802a00040088bd300020054008806100020054008805f005601a46fe80471c22013438f90770a322a642b0807b149a37c203dcb03160a42fc86f8d470d0202dc4fa4069992e017e000801500222f4c00a80010022017c030cc6321a2384202fc001002a00445e98001002a00447088e1500be37f402387a521e2031c3a787471bc6151c19f87410e7a42ec38f80eb0aea37c43a98b03160a165c15d8973206e3e4470680091c3202540bb823480bf384412a8f5f0f6200d46f186d91a8d012630a857108b617f451d850880230004008804900be166c51b8613012222045e7405f802201240008bc700be0044024800100c22f445e280311791018602f8011009211f40398001012201842ee880f14ae2f3c5e48571096e219c30a8f99008220ec5e681c1053a2f542d086030ab60b642c4840b0cce198c1ce406180022f4202fca37002101663f0833f1f21012623e8151048d00467638011000202440248bcf00af18542b884b7091a015c32f404980220004024907b1c1e37e46f680470f4a099c2cb874f0e8e120c19f87410ea638247c890371c26002410d4049800241ec62f4011802211ec8d04011802200040248bd100b243c45e2405980022dba024cc9720f600440008239021e215c26b8c5f14562f7c6a186a3009a1c7c01a80b1122500460008f4b00222f442cd847b166a2f3a008cf4b002a169c008824903ea0b94049861d0ae212dc2c7845b0032003c00d880f0c5a2b8c51a866501c20e0410780dd053205d43cd8639131e264c4d1897113520c243f9856c80233d2c0084043899a146c0a989f1060216ac3b84011979e0006021801500d2010c02480c30022010c02c8001002a018464b907721da146402f807b153200ac00a8db91b5e2a0418d407b802a017c6288c8b195605ec151809a80c30164021801500be01ec80d874d0f1a41146e640118002444c008804900b2010c04881ab015e024416e80150276023c54988be8023010c03080150086000402c8049012206ac64b813b006a42ec38f84a505ba11640088a9310e9033e23d86130b36140428384790376414a05fc51906d1012602c80430092005408689f31759012605f804900b2000458c816e817f01640b680498086005405f8ff70212012408b8149175902fe02c809789461c54459408f802a3a0a02cc059000202440478043002a025c08480490169025e74e805880f7005465140598086016400a80698002018e8898c1480c303ec00a8e47181d0166021800100b201a4030800108f6136c1cf891d025e00d4021801500c6406c3a6878d0a4e173c64b90ed06ce39b402682bb0541018e000847b09b60e7c48e8527002a010c0008077190204bc1cf80b10122325c64582dd01aa10941398a9100c606da030c0610a4e42bc0a6874d101e1e3427886ad09b613cc03b90bb0e3e013492180cd096627d431080d520ee274c05b873d0a0610243ea81f910de0e72030c4db006a02c403b801515662ac464a81611e922c543ea819d00c101a602c8035008600040348097029600542938c970056406c3a380ef1cfa013403d82a0812f00542938c9d192e27e4645406980b2010c00080970086000400a8091017e04bc0348680817f000404880bf02c201a682a803500ee42ec38f880f00d102fe01580ef03fd02de1f98542812f00d403b801515662ac464a90bb0e3e01a61f9840680b3128c02c839f02ea1e6c45940598002010c03b847b00b23b8c2c9801500d230f440c8d5f192e35ac13a82bb103901a6000804300b2136c2d380f7029201a4454839101521d2c3a687d30eee1e348768527217e071c0e584f109a205dc08d812d0992)))) (q (q (ReplayFast.packedGroup 6 0x45c342bb8002339a15bc00119b50ad60008c2c8553000461442a580022da2151c001184d0a760008cd0852f00046124295800232ea149c001197d0a460008c2a850b000468f427f8002343213cc0011a5909ce0008d0284cf000467242658002344a12fc00119b909460008cf88493000467f42418002336211dc001196508d60008d068453000466f421f800233f210ec0011a35086e0008b908433000468e420f80023482100c0011a5107ee0008b8283f3000468241f180022e2a0f2c0011a49077e0008b9283bb000469341db800233820e8c0011845072e0008cf28393000466b41bb800233da0dbc0011a5506c60008d00835700045cc41a9800233ba0d1c001149106760008ace8313000456541878902182c2f241858902454206bc019001e035a00dc01b0a86117a0a3c28f028d05fe31880531f9220941a590d901e612d47f1843b048218f4325868706221ccc29d82990d9d05f607b90e2817f169c17281b50c721144491889f017d05ee29a849082e71364510408788fa144c04340c3818600220afc6291451056e2968631092104e62ca813882a30a4c923414b82b642844a3414780fe3aec347413f81f2059c222862b05f211b4298821905ba0bb209dcf0d213e0612060c0c1217502f60138153017904e63038f34826b00046914133a41e16bc3d941318e7616bc907411b8ea202aa086c07f01ba1d3a07dc3d722da05b2075c14903a21d8c82240dd857a182419f83e50e823b4417a86850a8e209a053c075014d000e15e83af000604fa06cc053087a1c4c41284030936077a063c27d0ddd01a62cb882b1d9900460348010817f22245a640b7982e220c5fc40aba15e1e9204dc1410ded02660a68908812b058482a409190c6443a03dc6050ed501b605f8a9880d314bc0474007851e001a033c547145d010e2a380b71361005648a89d0801301ec74e40078c1a284a000c043000e002400a80631e820002021c043000e002400a80628087010c0158001000e11ec00480151142019c0a990ee80cf001c8898009002a03bc75040438002001c004801500f6444c6514041862e15ea003c0070012000400a804100f63062020c0070012000400a809b08fa0eec6078c15091a146c3158d8900d100365d68be31656301a003c0670082010c3568007002a000400480dd18322ff478687470e9a1e340488c0f20c22f044e59262800f0054000800901ba00ac00681b5021a2eb40998a8b018e054c4ec8e49051e15342a487470e961d3402a87530ebe1e3426184ef017a118c26784d309a2001c0558ff101321f3415f818880870054000800900823d040218d871c923a94447852f0235010e000800900823d04251871f00ce43c4021852f111e24bc26089350e461a22021c0011e82002400a806d0af639040218d508083019c0048001002a03640758ca71e821c7c61e809519460fc43d8857d195631cc292854f00810256393852f0129036600a800900022dfc4479253012b15ec06c406781f6019c04a811b80120054000811b1e82306208dc009002a128c60c871f125e04d4754410d802a002460c40b581fe1cf204ac0fb0236000401f8009002a02d47a08bfd182a3c34147862b0e9e1d3460e833f0f1a025205ac0fb0236000401f86050012005405a8133175a30541478a130c56307205ac06701f6128c00080090e3e45940868379125e130c26080b5126a073434487190a290436000806709161c7c07d811b094600fc004857b0262043409ac4c10afe24d2099c009002a2ff208dc009002a329c033800116fe328c7a083f10946427465540fd8432142a07dc067092103ae00480fa80cf00042978015001203ac40780d30c0a14640338b7f0012000400a80fd18322a6414b90f1026a11d45e08c07078e2f8a07ec009002a2afa033c00900020054075853300ce18cc7a090bb0e3e15ec395857d0b021bfc032810501fa074c0ee8735159a18f440b83430946264c4b889a713522684507898e80cf0024000801500cd03ae0758519000214bc299848d026600540048b7f18320054004880f08da000408d8a9921e204d65448bc117c6056489589968237128c08d41338012000400a8f41091a15ec06c81318946002400a811b1d4a39246c3411b8236031c13285ad126d046e004801500da39f40218d6a821b002400a89b1076a28ac6c140eb80020054004852f0a66019e0338b7f01bb00fc60c40679e96036401f80671d5103666538c9d195631cc7d487df0db901a6004801500da306460e8c0f0d6249c2004cec700d2002423e80d91dc2304a06cc09b001101a6004800122ae01a423e8ee10946043c546409b800201ee0198ff71f5607644384069800200241dd8001001201ec8ab803b00e611f42ed8a1b0736210431c81d5025e026c06c80690c7e356c72f8e670a42061a06cc009000211f401d8a1b03aa04bc7708dab0b2e01b46e184830ee1026e0ff8b4d0a42193c358860d0fc20cfc9048d57030e369a03dd157094611f442085db0c721ee4598893680d31ae43fb405582a64a2c7b340118022023c30a85331eb611bc24640418176288a004c06900820154000800917c2026c5fd828701c6304c2a380b6801301a40208055000200fc03d80b701b2002458d40d98c7a3e6a05bc5dd0ae218542c58ed70b1101ee034804100aa) (q (ReplayFast.packedGroup 6 0xcdc189832b005e223c09a862b0f6206dc0e58525050e27aa05ed01b017a42fa19bc43d066e0a54447806107e20eec3028293062e07442ca86b102820a3c25c4337887a0bcc01780ad027a0a3c4f58081017b130c3a5875f01790cc621e814102a60a74830831282532d343538128861f14bc245843d11462e6c23e81d1007e04d217bc03f06550bce1dd81d08517157c14542e386fa208c1d142cd8b2e48f212cc03b0f7201d44c4420f9822083c75391131d45083e1078b5305960d9c1668d7f16a2002412c8c9f006e0a3c721854f14550b361078b5316a20fec60842c18d5a1a92096c473212a063400c80a5025a104432142bf856a019c19442a9855218843158c1b0656032c0da80f3091611f42958a9916f90aa60ef81b5182611ec15442b580e20caa065c0cb16da06d4177847d055303cc24540cb85de06d40658bb7177a18bc24880f380a6209486c8fc901e621ea065c0cb20361d343c6874f1012293c52982ef177a11ac89785fb063619742318469099e13444148fff178215a41548bbf110615242d6813b0fca177c16088370d250aa65de82ef10522f04065901b0e9a1e348978bbb21da2f0c3ca8bb4854b17fc60542919eb207ea12ec43f02ce3c0412e853303cd097621f81671e020cc459080db01ae3c0c77c90cf22fd03c613b859701e23e420d3c1a72345046e03882a48043046c5e9823300422dbc23e848b091a14d43158bce8467046c5e9823300422dba119c11b17a60afc23e81a10ac208cc0468f0f0112110c1378b9d001e2f140508ef902ee0ae45e3900b0f161c847d34233857e06842b08bc7046605dc148856117960e2c097811b17a605bc30d80af0eda09745e4429188fa046c5e982bf0bb6065c0618bc5173a2f4413e8fa70eda1d048ec900a8467209415f41a188fa06848b68e4d073202920c1c47d032e00e405783be82370afc4148bce80430afc52d8a57179e00845e8859502362f54154860709ee0694119868d178a2f245e5834b0c5e0a646a940c78dd6069c063411b83062f341488bc909021654035811b1ed90aa65e682911792011c266848100d61ac48374291899a165415f829117aa181c36a851d0547014c27d42918902165431882bf00d61f143f384910a3245420c1cbcf0c56060a146c12f01321dec56042338c0e165415f804711a22e74119877b24da448c097838910262f2a119c6b10132051a0c1c1831e8e2f520c1c02b0b2a0afc3038f651796060c269856122462e7458788d0830700ac3038f6517961ac452d82bf14ae014c29284e90fc20cfc347818317922f14122904a845b09d40d8411d8716047204fd02b013e194c0d9811f044e008a0fbc41903ed030e88980c30b36167403886a90e25085683986f1018f106405240c388fe01cc23c8ec7192e01c4029822d104901c60388ec701860ca2038c2a32226077a033c0670a9e0a8c033807105123b443fa8eef147207c2038c07105460c62038c0af00ce01c4151854f03f62cac3b082d922660bba033c2a3018e0aa4148860900e211f4151859505b20b240a786b9084a0a34907803b0bd61fd43fd87ff03e2086c77787ab0f2e0af448c83cf05e6144c0f48325046607ec033821485530aa4148c07108fa0a8c14882b50efa0bbc07581fa856b0a8c164429188fa0a8c80382c8818f0c643dc82c880e301c415182be80e30ad423e8a1b029600ec17b81d7018e165414882cd03520b4c35c815509021334038927685232cac7d481ff1ac20b8a063c47d056a0bdc0eb8a1b0076052c8ab8291061a0c1411d854f0902133435c80c685ef0ad450d803b08fa052c17d8481099a0bdc1708fa90f7620ac12842f7943600ec17b42fb846a26d40d442b585460ad418c82a30f720b24151836f22ae07ec15a82fb06de0c3c19b436f856a0bec2698595056e02bc3dc8309039204f47d48aad0f761ac491982bb07f208a219bc2a305b2075c18c42fb85e2158419b87b903ae0bb459582fa866f15848ab830a861f04f44b642b5856a0bde15189b505910ad62ed82a985460b64151920f0fea07c41ff82ee85471754061429780de1dc2148c291039105ae0b58ff68523455c16341d1854a07443d882a883a30a940e882f7055242ec38f8571056a0a8c64b862f0922095414880651f5226443e08311061e1d0413782b920160a5a151c2b5054626d4889829085ef0aa401a804d1db20a8c0e8871f0ae20ad47a083370a4e035417b91d5052e0dbc3f040558476090411f84a30a4e01542d68a2486e30a3c141825086df1d0451c41bd89be44ba08ac11524f9027601784d320361cb485f874b037a027208ec5970aca134c08e400180022cca1b5c00124ad0d960008ab886c700044bf43598002253a1a9c00112810d160008674868700048db4341800241c219dc001158d0cde0008c20865b000466a432b80022e52194c001172d0c9e0008d0a86430004671431980022e3218bc00119810c4e0008cbc861b000465c430b800232b2184c001195d0c1e0008cb4860b000465b42fd8002345a17dc00119950be60008cc685ef000460f42f58002334a178c00119910bbe0008b8485db000466242eb8002333a174c00119990b9e0008d0885c7000467d42e1800233aa16cc001171d0b560008a4a85a7000467442cd800233b2164c00117110b1e0008cb0857f) (ReplayFast.packedGroup 6 0x545bc40639d8e018a006cec700de0ca408d802b001a0b64020821b15c207c2037d0fb1d8e0034020800500e62dfc5bc8b6d090201bc0a189af0ee101ce0209143139601cc763851b1f2e1f643e89113030a3052006c00d008201ce8898c0a801b02345b08ec708f61fac044810f05ca01ec88885bf00e6444c029800c81130a9c3f5847b000a022432885d10b96167c314862100f601f4096811d17022fcc60e802b022d047660a8b1d17d902263f58005222218a4309807d023a2dfc0448b80823b1fac888861308f60104314807b00ea174c2de807300fa034c2ae85550ab2151c08e8125031a3f3c11180a506b60b6a092c51d099a272c4f88c150daa2c745d08167117504760158a8f17e630747e7811784ea40644e5855680f701f40d5807b0651043e64b807c811b444c04680f18c4a4442046c47b011a03c400290e103a103c623d8c09000a02345c08b791d8e2dfc078807c811b077c0878c9700fa02345a2410f9d8e3052046c14d011a0082078c18716e503660028b7a817b2fcc47e8bea811b3b1c09789cb031a42540528223003247840924043800a074402082330292010c5b5404b829a012c2764089963a2dca03dcb1d03e101ce03a84788087001409781370ef62db200acbeb0f2a3042006d09501b10016002800d002a030c5fd401582be11f4006818b182500360068015008648d2006c015000a11f4057800d011244cc0eb829f00423ae4065800f014205dc514848b0c5e146484b8ba8801b1ee40578043073e003403d8bd706b201cc59d83f90042242c1b1407b8b2a1ae42b54073802a2f5c1ac8be5050205543038115023a00847598bb280870054002847d0086022403d8f531df202845f382b902ee0a040398ba322ae20b45db846108cd01ce0028be70b2e0054044828102ee11f403980bb14f22cac5ec8443007623e45db8eb30342047c0108bf70046147c0f481c480f7014c00a4043802a11f4002915500f62f5c5f3854f1ea6003c021408985fe009203dc47d002a00148aa807b17b23d4c14f913c80f711f400a854f0086003c77c82b91f3a3bbc3fa807b0919010e23e8197000a022c044885f053e058c0108ba30ec22eda00ac005063228dc15f400581860014020801508fa02344208043056a2f846068c1b1d6644a42218f110a362efc452812f17de09bc47286b52511010e021800508fa023442091550c72455c1f684a3126d010e23e8005011a21048ab8041002a0b941648b9f17ba2f9475985211766135409e804313e1023600282bf1d66010400a808d17ae2f8c5ee8bb309aa21f40418be50c5639da046c005057e010412c4005804211f4002882d017a008400a800504da11f441680390a4e032c26980f1021e0afc1728073022e02344c4852d0915045e26986af02662fc2087cbe117b604cc5f140f180420014136847d105a00e475c826f017a0084065852705ca08bc48a84510c720fb404686af17e618343e78a1f0c2a2b22046cbe901e22d32002c08d000a11f4087844302de045c23e81a103820afa08bc10f00760b9403982c313120afa087c005011a008423e801517c22f6c293813117c604260e08246800b0234084802108fa00548aa8be1173e2cfc0a4852717ae09dc08b81630196263405691d5000a3b243f08bdd0e8207043428be2811b008423e8015011a45545f08b9f17ca052430686b120621f8419f920917ad0236084802105ca24542288639094602345d58ba50d722862046c0f712c5005604680c3002a0ad4010847d0a4e02f441681a1132a128c08489650a6a304c3158a28817b0aa451440158a9e11f400a8197011a008406181f51452122c3028519017a153c1448fa911ae1f04234833f14fa3e7c5d740bd8c56128c0878930802b0a240468021018607d405e854f145200544da8c06802b0b9430a8619055e043c2288014817b0a240468b2900410236061808d017a0cac01881f0817b455c23e80c31d6602f45d58bbf114a05a47c481771aee425a05ec0411d66455c14480bd174a2ee40ff813d02522d34306854f0d1504a673b862b180502f6759915708fa05a47c4854f02ee02f40948533091504a65e18765175d02f62a782891f3e34643fc408da2ae030c046832b165607ea046c47d05ca0e7c06181f5055e023475c800f0142073c24540b5a2262fb2030c275057a0a2a020cb63061e10f4020832700c20bc417984d3028202d418380ad017902d637b82e105ce02d418c4061887a0c3c020812903a24184183832702a61bdc17082e70f620c62020c43d027e044409481d100c2052c020843d02ba001c0ee415d887a0d92020c13f00c2052c21e812903a20444020815306c9010621e812903a21b0418786f7010601040ef414b80c210f409a4061887a04fc09481d120c214bc030833107e206dc2518525133e057442a88a4825311f40a54061827e418421e8129005a0184149800704f104a6015828f0baa16543048f6507e214bc26d81910a2a418421e86a7025220fc4688304827f10f409f829d05de0bac03083f103960bd419681d1136a001c17680b50615072e21e8a1500ce185417a413f887a072c8ab81d1066e0a3c0a084d3061e00ac04089eb0dee1d34292878d09de1ae47a0880f0346077c16481ab05b2004409f4337887a072c143cf410655072e21e82f3087a))) (q (q (ReplayFast.packedGroup 6 0x18c021800d001630345f78bab099a3d9c18087470a32147480c84911836186460c400b80c201f4031804302a63d9c3a6878d00163e5c5f5400b80fa01840318f670e9a1e343a38153011201ac2cb800b07e2024c8cb864f10523072049c043002a2fdc0038c108017018403e80631ece1d2c3af829b0e9a1e343a7833f02a6022401091cb2062010c00a8bf714ea01f403188291ffe303c2b4860900161a3a044c06100fa018c021808900423d443a6878d2396302a044c06100fa00ac031808901021d1c7608053104a42540bb8fa717790226030815300f901865d4882900862e9c2668ba100fa00ac0308bad09022a8a03ec089000a014c03e4089808600145bc84cd001a2df45b9801516ea2dfc1f5850e80fb12dc5bd407393da0b5c051825c80df010c00a874f0e8e0cfc90c8bf7241e07fa034c043000a303c6038b7f099a055c015806e80c3053401089cb025e005403e86bb212a063400c805122b1004600880730086003400280611832303c5bf802b051e17fc0108069059e0202034c329000a2dfc00a8153139601fc5d6406180220054006800500c22df419580690112010c0068061181a00145be808d805603ba034c00d00c22eac9148005001a2df40a98043181a01ac8cb8a1c80c3128c0348595008600140308b790902023401081d10022010c0028b79002a01fc14b8b6c811b010c0028b791f722b6c3ec406180d201cc30489b5008600ac14780611eca02045ee81ff0e9e00f419a80dd17d501a60088043002a0014251806916f2086c044c14d139601fc010407d800a07440a981fa80d3120426680730c1226d4002806905aa068c0e882c900d600ac1478f65029a272c20282d9004202c42a380f9031e03f40ef40698902133403986090b2a26d4002807d16e200f40448021029e04dc5bb8b6d23920cd45b980e904ee0af40348a310a8e07a49094089800a29145238075025e004400a807f16da050c78a87d90dba2e04299844503c6079c0ca80c9044901fe44b9095031a397203ec12f029a272c0108897212a06349568051009e02941ba841113160d82039c01100860054006800517ee0c645358b75042e2fec5fe848100e608440308bd9025e05343c28157007a00840588025031a063c07c8375014d01ce021801517ee12040068bfb0b2a00145ba89cb000a00545ba806b00860ee2030c4cd09021654035802b1eda486493b87510f7602042d88456802301cc008802100c2018c0218829054901ce008802100c2018c02185ff0435004603980150022077a039c04313160eac4f6834d1f7e4362031c015001a018c4e38bee80c70054006828304ea2fea030c00516f6001441481d080870104119852700c2010c002801516ea0744031807d170202fc21686b100fe022444c80728113001400a806116ea018c020823303a2022444f83db22da01ca044c0630d62001400a806116ea0f7c1f189ef11d501fe45a891f07c624f203ec02d000a01845bd4073800a018402080f303a1018600a8063139201840168063008208cc00a80730632220c0d5407380c601041198015005601cc1b3814d01021d343c6903080e7018441480410466018c786874d0f1a1d3c3a0833f029a220c60e8609028e483c822807b17e5002e03f874f0e8220241f2920100f61a140f6800a80c301842eb8063008208cc00a80b680c300545fc8c1500e60104119806303be01843ff8751216a27645de91231751018653d8a7700c618242ca8041046613cc2da807d1626032c03f874f10121d045f6881100c23a6c342842d085607b411b800b0efe1fc429b407d80c618242ca85b703be01cc1cf8041046604448918ba913b205143a7874117da01ee40880611d3641f4342842b08420ff40f68781046d01ce020823322be1d3c19f8c0300c6483c60a400b9022108421582bd0b3209d48e285e108c621e43a787470e823b048bc86850cd2002c41c811902f21cfa031c0410466149c006800516fa0cac54c8af9177d00560068063182618bc1958015020e303200ac00d00c600145be832b00d613340398c190902146c00a8fd322a101ce0068063228a0caa031c00500f62dec0399145002a01ec0318c1518161204266802b007e2a8c0a6802080f701cc03182e5001a024c03d862f092245cc8a2882521b205fc376864b042901ee0398063000a01ec5bc8b81099a147403e8b7f0b2a1b5430382a280fb4514039407b8c5e018c01f817a80e700140e8807300420534031821b099a0c6a039c00503a2003417b406f8a36129a031c00500de074400a828300c60ca4020823300563bec3a7874d067e1e340ef862f029a49f40d5852d03d6149c37b826909e216b44f282c905320b62037c04100de124457c80f280df01bc02086050c5e18c400a828300560a341668c1680df0014037815b170101be0028b730696069c0d28005148e29141b080d90c5e018c021800516fe01041198115050209f45bb824516e1018e8a2819903bd00560f8914500c600540104063801a2fbc002803f16e500560da800d17de2fc42ca800516e601ac0f88bed0c5e124441280f321b205dc57c84ad17d61204827400d816a00148898b7b192e01f40318015001a00843ca911321da305a00acec7222630540068021192e01f400291110c4a005480c8b1d0e8e1dbc5c04015800a) (ReplayFast.packedGroup 6 0xa000c02b029a018404080010e9a1e340a68135036a0014293887703d61cec00a800309960d045198264800300ac0a6800501021d343c68001064e094482288770052000c17884cb03720352000c00300f200041598005006a053401580810e9a1e3429381eb0bf63e5c00581b1114a0134150907b057a0802005c5ad07da021431589e48003053401580810e9a1e343a78741073e000400181eb0bf6411414e82f900860bd42d6807a8003000c0da8005012a0584005814d005602043a78741000a0c6c37b84cb249228cc1c4800120fa0b4a005c005006a053419d831b099642ec18a87d513a5002626584cd09a611e403b82e8800f05ac002c00300220014246847b092214b400440058006001c008804103b6002c31486130c4a001c173800703ca01c40e880070009002e003829500b2002430c80110de6001c020813503b6003c0f280f700ce26d40e880830cd60a3c01b8325021a0922004c0110082001c005801900b20774292884309e20d043f181db0ef200247a5802103a1006609a86b103b9002e14a80078022010402581d1000e002c30a862f0c5618841008327064206dc3ca81b0801701bc005800d8f62000a005c01100d2012c0e880070082003415d81b7033a06240dd800b141a08fc85f85fb0aa2152c3a2400d800e012c0018069002201040068019004e0c9c12a919b00d6499c0f0805b2161009e0088003000e003400c85290096074403480590082325c075908f217e253417880f711521d34265826f030202a43bb8177008a1aca00cc0410642325c15b400d80960744001806900b2004402084f30032003483d82411d36099a00cc0690096074400180590031001e003806900960744013800300b2015403986050c2a18ac007827920360a3c04e81471eca1d3c3a0807b03f101ce034800300b2012c0e8801100aa1bdc020806f037600dc12790bb00ba12cc085823f070e3b72037c02d0021015602581d1000e01a400180592039001e001907b00060044279806900b2012c0e880410dee00341338f4b056e011c0038609057618ac29682dd00aa128c543406b81d60a72034c01100820c24001806903a2053403583071e96325c16386f7062501ae001806903a241ec149871f0ad200440208309029a0ce4231806b062604ec15e823a80d741ec149806903a2004402080c1058e3a6c11d406980e20c4c033863f0525012e00480028023000c008800903a100460018011061a133402583390611012e008830d009641ec14983f122260c5c939831280970a54008c0111c920872008c1530022012c0348c971e96086437b81a880d3466c28c82550c5e054c2668f5913e209bc2a381fd062206bc874404b9c9208d2008c2e51c92012c2ea87b122260042031d07b000501861b8822d064d016609781531fee0742003c883000e0c2202bc2670c7e076a025c36b043900860a28020808741ec175402185ce05f40ee401986ba423a00ac07903b60bac351812680230a1417d8218801f003c1b3862f03b9003e318862b05cd00360d480410391002e28c9076800b07743ca82488007000c0f8800500060744006832b002a0c6414780430436165c00882d9001606ac02c895e80170034001800b00420cac00a83190a660064304800e80330034001801105b20cac0028ab503a1004600680030656005418c80110356165c00281d1051e010c10d8f910ff61e3436e4011801a000c195800503a2005418c828f0086086c148800d0016000c00880190656005418c900d00620b2200cc0430006086c266800d004214cc195800503a200544e5802b15461204007c329011e077a005c003000a00540e883190086086c3b787472032077c02b8328800701f400a800b0006018c0088005001a003c0b082b311c1003e00580030162004400c914901be0c74007401980fa0054005800322e60064010814d00c60034002804a801f000c008800b22e6003c0cf819b00fa005400c8021029a02c40318075001a001478f80511df21a7c025c03d04e1003e05880a1014a4644007804f063e10448a480a6803301fc956818d02b20dd44f64003a2e6010c03e89cb00c6000c5f58bb500322fa42ff80210a3600345f7800b00fa018c0258bf30d6246b2025c1670a6622d200cc00d00062fbc0218beb228601f403186b90032008428f804a8033000c03e89cb001a2fbc1cf806b17e2005400282b314c6010c5f5800b00c60b5c4f680a30ace0d3400c806117e618e405e868b05c62f5c2a391b280c300345f7806b17e2005400282b300862fac03e80630c3214cc28d89e48033002c080800d17de00545f3807d00c600443068bed17e61a1c29984c4800701f44e5806300860054006800500320acc0308bfb181a2efc452838b00061ebc60c8c1b0c321bf446e4061803201f44e5806b00d2165c0058063002200540068005005602043a78747067e1d04760806f0d7202440a880cb14a22ecc0108061177901be4148c0280d701f4031806b005601bc0404019808601f44e5800b002200540398167012600f419a80df01b6006419180888127002c0b3807d00c6001400a800d04e102260808fc91df227b4115407380fa272c01080cb00e6010c00a8bf700fa47f43b74073804201f403185fe80c308c401e807305ae27b41598f01049a0ccc872400b80fa)) (q (ReplayFast.packedGroup 6 0x1e347cb80190a9e19344da800b0d42225440b40158b4e010400a854f00620a247d487bb1d820064024805702ee000c013800b1ab1009e7d38a2b1895005602080151b3a006602480bc802b0104024805702ee00546a5802f027a3e9c84b80ad08461da200ac041161a0044007c00f07560d1c024809500ae00cc01a801905a224b400a8fb3097a229a007c00f002b01041688026801f0d54191831d0756003c1a8804900ae00548418017035900560699266801f00d406f4003801e000a003c0cd0209000e0018007030601a400b806a800f075401d80030092027402b80b1000e000407b80cd01ba005a003c47d000604242ee8f110076012402b8089013a075423e801501aa122c2808007145100560248057013a11f400a8123000d01ae23e80490066015c05890b7011602248e14003800600cc23e806a800711f4001406b8116217c03540038076110c24581d9000501a6035806881bb089c03e805c8197040407f805c818301c4082401f88fa176c13680490066015c85b885f02c6005c1ab80d5003e0302042c26f009601a60198eb88097012c0658085051e0a0c0068068810b012c065800d010a09d4731404f806e040c001404b8196012c0068ca08097032c0278277001a012a027c04f04ee032c0068c7c81130d3407680e70182017410180ea800f028c00385ed011100161a785dd009200d4080805700ba0014037837701ba04841db410f806e0412086d26100c9042e01a8049012a203c0084107820a0e0c001cfab000504167af800280bb0174001406580ca000a081c10500050406081800281ff092c00140fd84ae000a07dc243000503be07f8002806700cc0014035806a000a01bc037000500f601e805481bb0d24171402181de05d200ac015004102ae05580dc81f31c4434d40cf8082033a050c00305720282079c40f018f0df403940ab81e6031a052c4ff0a0e029402c409fa19a1b6c02c40118156000a003c0b701ed001600380108003001c0008005013d031e063800081ef001c0d9800081eb00144a240f3800a05ca077c0fb0001033e00380ce81d70014003825a81d3001c36b40dd800a174a06cc9ed00010356329800081a3001c49140cd800e2182065c0070679032600282c4818b1c7400040c1800a3e9205fc0050b0902f684a80008177001406840b7886a0002012c007004902d6003836681633f2400040af834a0002055c3fb000102a680a8000814f3f0400040a5800a17e2051c00508f1028689d8000813b1c4c0004099800e458204ac005097d024e002869c81232094000408f91320002046c36d000102260038632810f001c6d94085800e3a02040c0071bf501fe0038df880fb0014062407b800e359203bc00705b501d6003845080e7001c2294071800a082a037c007056501b600382ac80d7001c1574069800e3942033c0071bcd01860038e2880b7001c6ec4023800a008a02cc0a50001015e050800080ab3be4000405383260002028c0071909013e0038c76809b001c62c404b800e321a024c053000100f600080071f92218401e4045800201441108ef88087001400085ef03ee029201ec03d0b1900fe00382b0807b3f2438b40298002001486c8fff0e26209424d85f6804f4364000402180023acc29a888480370004027819b01410066020800902d9005e0008017000600cc1e14017808200240b68096802b06840004011847a170c24f400995f20002003c0010596000a002c07500030024000807103a20014003814d0016076a003c0090002001c00882eb08520874038808d03a10046000807100da0742004c001000e166c02484b7002e124a003c005001600040089077002a000c00090ed00e2074464b82dd0032001c13382b70452090437480aa800f1c7c2b78575000a01341e8800121da42ec168880f20ee1464310807103a211ec0a690af0e9e1d343a087770f1a00240f481f30e0e093c39e872f0e361c9400380f50c3e17240e3826f0b2605dc20e838904d63e5c10f4009a176098c0268001000a00d403881d108f611dc00482c10b91006638f8575009a0014000807103a2151c2ac843113ea026423540118022000a00ac00100e2074428c85350006325c85d850509fa004454c80150ac20cb417882f90f2a0bd200ac0010c4242ec256804d00e2074400289f51eaa006c09787070e7a406c34180f510421d2a008c00100e2074400280cd0029001e01a886c800300040e88007026a003e8688002800f001400081d122ae019c02b800103a2019c00280af000e0b9c31f827e800f003c00081d1000a02ec144800716520d147fb8002800f00040e882890c7e019c001800716520bf2007c00103a200148ab847d001e076c04185270efa099412486af010e0baa007c067001e18fc139400f80ce00148ab80bb0c7e000c13380071fee149c17e86af06a50006000800f007e0044000400f800200440078f4b00050046002813516be000a007c001000a000c01a800f029a1bdc1818082801f001401a830303b50006000800f0022000c0028f4121e20722008c001001e0dc400882b70006013400c834304be406c55081db0c1212dc1334019800642ec0268005007a0cd400c809920361d3c0ed84b7048203741334019800a0cd401e81611466136c24a401180160012007c001000a0a1c190400b9e82) (ReplayFast.packedGroup 6 0x1202740488001006e203c00740018216012400e809d002a00fc042800b000203dc066810c8003000404886190922128c009872f01ca0b7a000c0010006003400840038016006c0008003000a00c400c40018216002c00b80070a6a148c01d8000803300648898010803b0124058401180160042007c00f020d001e003820e8037001c05a40018002247a00cc0071c2d004e00089ce8023001c7094005800e37ca001c0071bc900060858005036a012400b80110002000a008c01101e2004c2518085007e2382009c005036a005c0068013010a006446a89e08033128c0248057023e238401b80490181004e01b804900ae05b438a80d5011202144564011800a0344008801f002e001c55b8c3f0092015c04e800f041e472c3ee87bd020e00dc6528c7522263ea46544011800e004401581bd0009004600b820e800b002c003801d000e001400980470092015c04e800f0032385c57f8107002200dc6a28a2b02a63d9c11c874d005a1e347cb8e0a8033001400980470092015c04e800f0032006c01b800d15f6041a00dc007001e379457480111a7628ac0a98f6704721d34016878d1f2e377200cc0050026011c04e82b90a9e006c51580188037165c13d4019801e2bc40088d3c800b001400f804900ae02740078013152e00640838c61006e31540188c5680270014009801f0099004e009808121e2006a009c00701e202d2002c007000a02d407880130037016c006807e8027020401286b9014247dc0334005883e004c010802302ae01e402480b100ae0274109806f000a03dc06682272352012401a80290176070c03e81130749001620f80130042008c03c806f004e055c04e82b9001e084c80d874f0e8200bc4818007006a177402480b10036070c00281e906c2269481a889b165900be00386190c2a384a013c0130042008c0ab8079042646a2002c01b0092177401a81c3000a032c42581f28047008c001800f152e00446184023800631845958c55001a317a010c007003b11ec889848d0c4a384a00cc0070092003c04e847b00ae12343128b0718ca00cc0834001a2260002009c007169a004c32491111149004e0048c5b0092015c04e8af715ea0044083879b006e1bdc6ed40098186000a003c007002a0212003c00b007a1bcc00c8009009e11f4009802f000e171c04986cb0cc607ba003c013002e1bcc23e802f0072012404e805100ae0164003401388fa013c37985350086004c0224009803200f4379801d001214d400986f30a6a01040138051074d004e2e390750c710026004817100a6012404e803500ae008c0598021009202c404e800f00de01b403b80cd08f603d41af805d2232004a011c04900ae008c010c05f00dd007600c803d00420074007804b0cfa0042025c6f300a2012402b809d015e003c02a80590096017e0678368809700d4025803f019602a202cc3a7040a140424385ed0145015601a800680a3003c33d8010800f012405880070139012e31b86410d8d007601080410de614d412980450cc6007407081bf07d20f641a680db01ae035409584a08047012401a8023044e03da010c04b00a20084020c04101390146028804b0de6014c021826108f60fbc01f820d040e082419780bf00b9014602586f307d20144029c08f012d01468bb8a6900b1012e379804b002e14d2025c4a31272246c382892e804f1bcc0138535008b011449589290df2247a022c04512a61c2c49f40458df61c1449e40278042023c38a88bb11621bec45c4019807a1bcc04c8075004e00641f0837f008a00a4025404f8556000a025c4a30de614d41bc4045802e1bcc00c802706fe00a2020c6f30a6a027c2f98490807b00f4476804111be1c0c37d87050e02239c47588e311d20e1456b80648083002c379803b804e006401d403d8de600f40178042807b002c3798041007a237a020c04111ce121c471847b0e1e1c2c022404188f6010446f870d0e12011647480f911d5010600586f3007b03cc013803b86fe0192017c0ab014a1b9c24780c90be6143402c402180820082014c03500b9000602a8057006642dc75c8001011202dc09180d4804f03140394019818a031a005c00b002b11ec88980288017000c00a80410032326c024851b00ae02f40bb8c4f212e002c61d4019801e009c2a3804900ae203c00c800d005e002c1f880650946040c0e681d301b2021401f803d003a139a00cc049017a00540208085007637147ac8018807700ac4f5851b1d3d009e04280e28033002c69a40158b4e005402480bd003200ec02280270fda3ea401287bf0f1a1b747cb80b5025e14cc22281e701de000c07440458092015c0bb80bd00820144043806108fa05942a7876500f500ee00c8015009202f4020803b010e026c030403b80f2006400a8049017a009c37b800b01d100662d38003009600dc02780490032027200ac015009202c4027800f0076011440780a68077043c00a40198016128c082805700a602f4058800f008a110405386450cf602e403889db0976277a00ac0150032009e013803b0106012404e82b9017a133400583f10d42017c3f088090272018c40b403b8092015c28d800f0106203c00584a3005e01940e98ad8805f03f407d808c804f169c00140198b4e000c00a8fa90f7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27854 : (runProg 6 (evenMask 217) (s27854,get4 s27854 0) p27854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R Z5555 u42 42),Z908,Z908⟩,⟨(R u27 Z1565 27),(R Z6834 u4 4),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2856 u103 103),Z7439,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z272 u38 38),Z4250,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1104,(R Z6018 u4 4),Z1104,Z1104⟩,⟨(R u37 Z1972 37),(R Z6969 u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7682 u52 52),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z603,(R (R Z4824 u8 8) u72 72),Z603,Z603⟩,⟨Z1234,Z6341,Z1234,Z1234⟩,⟨Z2412,(R Z7104 u85 85),Z2412,Z2412⟩,Z3271⟩,⟨⟨Z733,Z5102,Z733,Z733⟩,⟨(R u91 Z1427 91),(R Z6730 u4 4),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2680,(R Z7287 u52 52),Z2680,Z2680⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z5750,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z6886,Z1614,Z1614⟩,⟨(R u104 Z2897 104),(R Z7498 u85 85),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4670,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1136,Z6054,Z1136,Z1136⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z7031 u52 52),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3138 121),(R Z7844 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z647,(R (R Z4853 u8 8) u72 72),Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6408 u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2441 44),Z7166,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3300⟩,⟨⟨Z765,(R Z5159 u42 42),Z765,Z765⟩,⟨Z1501,(R (R Z6751 u4 4) u85 85),Z1501,Z1501⟩,⟨(R u101 Z2738 101),Z7317,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3577⟩⟩,⟨⟨⟨Z88,(R (R Z3978 u8 8) u72 72),Z88,Z88⟩,⟨Z1022,Z5871,Z1022,Z1022⟩,⟨Z1646,Z6917,Z1646,Z1646⟩,⟨(R u121 Z2935 121),Z7559,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4772 u8 8) u72 72),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1157,Z6126,Z1157,Z1157⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7052,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3197⟩,⟨⟨(R u46 Z680 46),(R (R Z4890 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1356,Z6513,Z1356,Z1356⟩,⟨(R u121 Z2525 121),Z7191,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3326⟩,⟨⟨Z789,Z5428,Z789,Z789⟩,⟨Z1517,(R Z6777 u4 4),Z1517,Z1517⟩,⟨Z2783,Z7351,Z2783,Z2783⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4054,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1044,(R (R Z5977 u4 4) u85 85),Z1044,Z1044⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6943,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u57 Z2955 57),(R Z7625 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z511,(R (R (R Z4804 u8 8) u42 42) u72 72),Z511,Z511⟩,⟨Z1199,(R Z6278 u52 52),Z1199,Z1199⟩,⟨(R Z2325 u110 110),(R Z7078 u52 52),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3245⟩,⟨⟨Z703,(R Z4970 u42 42),Z703,Z703⟩,⟨(R u91 Z1393 91),Z6701,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2589,(R Z7226 u85 85),Z2589,Z2589⟩,Z3417⟩,⟨⟨Z826,(R Z5479 u42 42),Z826,Z826⟩,⟨Z1541,(R Z6803 u4 4),Z1541,Z1541⟩,⟨Z2828,Z7408,Z2828,Z2828⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,Z5574,Z920,Z920⟩,⟨(R u91 Z1580 91),(R Z6838 u4 4),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2863,(R Z7479 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R Z295 u72 72),Z4394,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1108,(R Z6022 u4 4),Z1108,Z1108⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z6979,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R Z3099 u108 108),Z7686,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4834 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1242,(R Z6350 u85 85),Z1242,Z1242⟩,⟨Z2420,(R Z7114 u52 52),Z2420,Z2420⟩,Z3279⟩,⟨⟨Z747,Z5111,Z747,Z747⟩,⟨Z1447,(R Z6734 u4 4),Z1447,Z1447⟩,⟨(R Z2694 u100 100),Z7292,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),(R Z5800 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1622,(R Z6897 u52 52),Z1622,Z1622⟩,⟨(R u104 Z2901 104),Z7507,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z406,(R (R Z4749 u8 8) u72 72),Z406,Z406⟩,⟨Z1140,(R Z6086 u52 52),Z1140,Z1140⟩,⟨(R (R Z2168 u98 98) u110 110),Z7035,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z3149 121),(R Z7849 u52 52),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z668,(R (R Z4857 u8 8) u72 72),Z668,Z668⟩,⟨Z1329,(R Z6442 u85 85),Z1329,Z1329⟩,⟨(R u46 Z2451 46),Z7170,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3306⟩,⟨⟨Z771,(R Z5163 u42 42),Z771,Z771⟩,⟨Z1505,(R (R Z6760 u4 4) u52 52),Z1505,Z1505⟩,⟨Z2758,(R Z7327 u85 85),Z2758,Z2758⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3994 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1028,(R Z5958 u4 4),Z1028,Z1028⟩,⟨Z1650,Z6921,Z1650,Z1650⟩,⟨(R u121 Z2939 121),(R Z7563 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z489,(R (R Z4782 u8 8) u72 72),Z489,Z489⟩,⟨Z1164,Z6162,Z1164,Z1164⟩,⟨(R u44 (R Z2246 u42 42) 44),Z7056,(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,Z3206⟩,⟨⟨(R u46 Z684 46),(R (R Z4898 u8 8) u72 72),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1379 91),Z6524,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u34 Z2547 34),Z7203,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z5441,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1521,(R Z6781 u4 4),Z1521,Z1521⟩,⟨Z2800,Z7391,Z2800,Z2800⟩,Z3665⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,⟨Z1066,(R Z5982 u4 4),Z1066,Z1066⟩,⟨(R u37 Z1885 37),Z6947,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2976 121),(R Z7630 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4810 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,Z6296,Z1206,Z1206⟩,⟨(R u46 (R (R Z2350 u38 38) u42 42) 46),(R Z7082 u85 85),(R u46 (R (R Z2350 u38 38) u42 42) 46),(R u46 (R (R Z2350 u38 38) u42 42) 46)⟩,Z3258⟩,⟨⟨Z711,(R Z5025 u42 42),Z711,Z711⟩,⟨(R u27 Z1398 27),(R Z6713 u4 4),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2594,Z7235,Z2594,Z2594⟩,Z3445⟩,⟨⟨Z830,Z5496,Z830,Z830⟩,⟨Z1546,(R (R Z6807 u4 4) u85 85),Z1546,Z1546⟩,⟨Z2833,(R Z7412 u85 85),Z2833,Z2833⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z5606,Z931,Z931⟩,⟨(R u91 Z1590 91),(R Z6877 u4 4),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7484 u52 52),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z300,Z4526,Z300,Z300⟩,⟨Z1112,Z6030,Z1112,Z1112⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R Z6988 u52 52),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨(R Z3103 u108 108),Z7725,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z618,(R (R Z4842 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1253 u72 72),(R Z6386 u52 52),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2429 u103 103),Z7123,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3291⟩,⟨⟨Z754,Z5127,Z754,Z754⟩,⟨Z1470,(R Z6743 u4 4),Z1470,Z1470⟩,⟨(R Z2699 u100 100),Z7296,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3545⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3875,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z985,(R Z5811 u42 42),Z985,Z985⟩,⟨Z1631,Z6902,Z1631,Z1631⟩,⟨(R u104 Z2905 104),Z7511,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1144 u85 85),Z6094,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u99 Z2211 99),Z7039,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u46 Z3172 46)⟩,⟨⟨Z672,(R (R (R Z4870 u8 8) u42 42) u72 72),Z672,Z672⟩,⟨Z1345,(R Z6478 u52 52),Z1345,Z1345⟩,⟨Z2471,Z7176,Z2471,Z2471⟩,Z3310⟩,⟨⟨Z775,(R Z5213 u42 42),Z775,Z775⟩,⟨Z1509,(R Z6764 u4 4),Z1509,Z1509⟩,⟨Z2771,(R Z7331 u85 85),Z2771,Z2771⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4014 u8 8) u42 42) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R Z5966 u4 4),Z1032,Z1032⟩,⟨Z1656,Z6930,Z1656,Z1656⟩,⟨(R u121 Z2943 121),(R (R Z7574 u52 52) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z499,(R (R Z4788 u8 8) u72 72),Z499,Z499⟩,⟨Z1183,Z6177,Z1183,Z1183⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7065,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R Z3210 u110 110)⟩,⟨⟨Z688,(R (R Z4902 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1383 91),Z6686,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u34 Z2561 34),Z7213,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3380⟩,⟨⟨Z809,Z5458,Z809,Z809⟩,⟨Z1528,(R Z6790 u4 4),Z1528,Z1528⟩,⟨Z2804,Z7395,Z2804,Z2804⟩,Z3697⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4178,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1096,(R Z5987 u4 4),Z1096,Z1096⟩,⟨(R u101 Z1893 101),Z6956,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2980 121),(R Z7639 u52 52),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4814 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1222 u8 8),(R Z6300 u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R (R Z2355 u38 38) u42 42) 46),(R Z7091 u52 52),(R u46 (R (R Z2355 u38 38) u42 42) 46),(R u46 (R (R Z2355 u38 38) u42 42) 46)⟩,Z3263⟩,⟨⟨(R Z721 u110 110),(R Z5079 u42 42),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1402 27),(R Z6717 u4 4),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u99 Z2626 99),(R Z7244 u52 52),(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3465⟩,⟨⟨(R u65 Z866 65),Z5506,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,(R (R Z6816 u4 4) u85 85),Z1550,Z1550⟩,⟨Z2839,(R Z7421 u85 85),Z2839,Z2839⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z5723 u42 42),Z935,Z935⟩,⟨(R u91 Z1597 91),(R Z6881 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2893 104),Z7488,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4610 u42 42),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1132,Z6046,Z1132,Z1132⟩,⟨(R u121 Z2100 121),(R Z7027 u52 52),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3118 57),Z7730,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z640,(R (R Z4847 u8 8) u72 72),Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6393,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2435,Z7127,Z2435,Z2435⟩,Z3295⟩,⟨⟨Z760,Z5146,Z760,Z760⟩,⟨(R Z1495 u85 85),(R Z6747 u4 4),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2716 37),(R Z7307 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1015 u4 4) u52 52),(R Z5816 u42 42),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1640,(R Z6913 u52 52),Z1640,Z1640⟩,⟨(R u121 Z2931 121),Z7520,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z455,(R (R Z4766 u8 8) u72 72),Z455,Z455⟩,⟨Z1148,Z6110,Z1148,Z1148⟩,⟨(R u44 Z2230 44),Z7048,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u46 Z3178 46)⟩,⟨⟨Z676,(R (R (R Z4875 u8 8) u42 42) u72 72),Z676,Z676⟩,⟨Z1352,Z6489,Z1352,Z1352⟩,⟨(R u57 Z2493 57),Z7187,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3315⟩,⟨⟨Z780,Z5420,Z780,Z780⟩,⟨Z1513,(R Z6768 u4 4),Z1513,Z1513⟩,⟨(R Z2778 u38 38),Z7341,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨Z175,(R (R Z4034 u8 8) u72 72),Z175,Z175⟩,⟨Z1036,(R Z5971 u4 4),Z1036,Z1036⟩,⟨(R u99 Z1811 99),Z6934,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u57 Z2947 57),(R (R Z7584 u52 52) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z507,(R (R Z4799 u8 8) u72 72),Z507,Z507⟩,⟨(R Z1195 u85 85),Z6226,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2316 101),(R Z7069 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3233⟩,⟨⟨Z698,(R Z4912 u42 42),Z698,Z698⟩,⟨(R u91 Z1388 91),(R Z6691 u52 52),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2580,(R Z7222 u85 85),Z2580,Z2580⟩,Z3388⟩,⟨⟨Z816,Z5463,Z816,Z816⟩,⟨Z1535,(R Z6794 u4 4),Z1535,Z1535⟩,⟨Z2815,Z7399,Z2815,Z2815⟩,Z3742⟩⟩,⟨⟨⟨Z247,Z4222,Z247,Z247⟩,⟨Z1100,(R (R Z6014 u4 4) u52 52),Z1100,Z1100⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),(R Z6960 u85 85),(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7678 u52 52),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z592,(R (R Z4820 u8 8) u72 72),Z592,Z592⟩,⟨(R Z1227 u8 8),(R Z6334 u52 52),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2404,(R Z7095 u85 85),Z2404,Z2404⟩,Z3267⟩,⟨⟨Z725,Z5090,Z725,Z725⟩,⟨(R u91 Z1423 91),(R Z6726 u4 4),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u99 Z2639 99),(R Z7283 u52 52),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3475⟩,⟨⟨Z898,Z5536,Z898,Z898⟩,⟨(R u27 Z1554 27),(R (R Z6825 u4 4) u52 52),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2847,(R Z7430 u52 52),Z2847,Z2847⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R Z5556 u42 42),Z910,Z910⟩,⟨(R u27 Z1566 27),(R (R Z6835 u4 4) u52 52),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2857 u103 103),Z7441,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z290,Z4286,Z290,Z290⟩,⟨Z1105,(R Z6019 u4 4),Z1105,Z1105⟩,⟨(R u37 Z1973 37),Z6971,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3052,(R Z7683 u52 52),Z3052,Z3052⟩⟩,⟨⟨Z605,(R (R Z4825 u8 8) u72 72),Z605,Z605⟩,⟨Z1236,Z6342,Z1236,Z1236⟩,⟨Z2414,(R Z7105 u85 85),Z2414,Z2414⟩,Z3273⟩,⟨⟨Z735,Z5104,Z735,Z735⟩,⟨(R u91 Z1428 91),(R Z6731 u4 4),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2682,(R Z7288 u52 52),Z2682,Z2682⟩,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3860,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z970 91),(R Z5796 u42 42),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1617,Z6887,Z1617,Z1617⟩,⟨Z2898,(R Z7499 u85 85),Z2898,Z2898⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4726,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1137,Z6058,Z1137,Z1137⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z7032 u52 52),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3142 121),(R Z7845 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z648,(R (R Z4854 u8 8) u72 72),Z648,Z648⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6434 u52 52) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2442 44),(R Z7167 u52 52),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3301⟩,⟨⟨Z766,(R Z5160 u42 42),Z766,Z766⟩,⟨Z1502,(R Z6752 u4 4),Z1502,Z1502⟩,⟨(R u101 Z2740 101),Z7318,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3982 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z5946,Z1025,Z1025⟩,⟨Z1647,Z6918,Z1647,Z1647⟩,⟨(R u121 Z2936 121),Z7560,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4773 u8 8) u72 72),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1158,(R Z6154 u52 52),Z1158,Z1158⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7053,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3199⟩,⟨⟨(R u46 Z681 46),(R (R Z4891 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1357,Z6515,Z1357,Z1357⟩,⟨(R u121 Z2529 121),(R Z7198 u52 52),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨Z793,Z5429,Z793,Z793⟩,⟨Z1518,(R Z6778 u4 4),Z1518,Z1518⟩,⟨Z2784,(R Z7388 u52 52),Z2784,Z2784⟩,Z3641⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4078,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1057,(R (R Z5978 u4 4) u85 85),Z1057,Z1057⟩,⟨(R u37 Z1879 37),Z6944,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2973 121),(R (R Z7627 u52 52) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4806 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1200 u85 85),Z6285,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u46 Z2332 46),Z7079,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3246⟩,⟨⟨Z705,(R Z5003 u42 42),Z705,Z705⟩,⟨(R u27 Z1395 27),Z6702,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2590 u98 98),Z7227,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3420⟩,⟨⟨(R Z827 u72 72),(R Z5480 u42 42),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1542,(R Z6804 u4 4),Z1542,Z1542⟩,⟨Z2829,Z7409,Z2829,Z2829⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z5576,Z921,Z921⟩,⟨(R u91 Z1584 91),(R (R Z6874 u4 4) u52 52),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2868,Z7480,Z2868,Z2868⟩⟩,⟨⟨(R Z296 u72 72),Z4442,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1109,(R Z6023 u4 4),Z1109,Z1109⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z6980,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨Z3100,Z7687,Z3100,Z3100⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4835 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1250 u72 72),Z6354,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2421,Z7115,Z2421,Z2421⟩,Z3280⟩,⟨⟨Z751,Z5115,Z751,Z751⟩,⟨Z1455,(R (R Z6735 u4 4) u85 85),Z1455,Z1455⟩,⟨(R Z2696 u100 100),Z7293,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3522⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3868,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z979 91),(R Z5804 u42 42),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1623,Z6898,Z1623,Z1623⟩,⟨(R u104 Z2902 104),(R Z7508 u52 52),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4751 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1141,(R Z6088 u52 52),Z1141,Z1141⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z7036,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3150 121),(R Z7850 u52 52),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z669,(R (R Z4858 u8 8) u72 72),Z669,Z669⟩,⟨Z1330,(R Z6446 u85 85),Z1330,Z1330⟩,⟨(R u44 Z2454 44),Z7171,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3307⟩,⟨⟨Z772,Z5174,Z772,Z772⟩,⟨Z1506,(R Z6761 u4 4),Z1506,Z1506⟩,⟨Z2760,(R (R Z7328 u52 52) u85 85),Z2760,Z2760⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3998 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R Z5960 u4 4),Z1029,Z1029⟩,⟨Z1652,Z6927,Z1652,Z1652⟩,⟨(R u121 Z2940 121),Z7565,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z496,(R (R Z4783 u8 8) u72 72),Z496,Z496⟩,⟨Z1180,Z6165,Z1180,Z1180⟩,⟨Z2276,Z7057,Z2276,Z2276⟩,(R Z3207 u110 110)⟩,⟨⟨Z685,(R (R Z4899 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1380 91),Z6525,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u34 Z2551 34),Z7210,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3375⟩,⟨⟨(R Z803 u8 8),Z5443,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,(R Z6782 u4 4),Z1524,Z1524⟩,⟨Z2801,(R Z7392 u52 52),Z2801,Z2801⟩,Z3666⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4110,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1067,(R Z5984 u4 4),Z1067,Z1067⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6948,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7631 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4811 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1208,(R Z6297 u85 85),Z1208,Z1208⟩,⟨(R u46 (R (R Z2351 u38 38) u42 42) 46),Z7083,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R u46 (R (R Z2351 u38 38) u42 42) 46)⟩,Z3259⟩,⟨⟨Z714,(R Z5027 u42 42),Z714,Z714⟩,⟨(R u27 Z1399 27),(R Z6714 u4 4),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2618 u35 35) u52 52),Z7236,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3446⟩,⟨⟨(R u1 Z836 1),Z5498,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1547,(R (R Z6813 u4 4) u85 85),Z1547,Z1547⟩,⟨Z2834,(R Z7418 u85 85),Z2834,Z2834⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5661,Z932,Z932⟩,⟨(R u91 Z1591 91),(R (R Z6878 u4 4) u52 52),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u104 Z2888 104),(R Z7485 u52 52),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z320,Z4542,Z320,Z320⟩,⟨Z1113,Z6038,Z1113,Z1113⟩,⟨(R (R Z2086 u33 33) u42 42),Z6989,(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,⟨(R u57 Z3106 57),(R Z7727 u52 52),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z621,(R (R Z4843 u8 8) u72 72),Z621,Z621⟩,⟨Z1254,(R Z6387 u52 52),Z1254,Z1254⟩,⟨(R Z2430 u103 103),(R Z7124 u52 52),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3292⟩,⟨⟨Z755,(R Z5139 u42 42),Z755,Z755⟩,⟨Z1476,(R (R Z6744 u4 4) u52 52),Z1476,Z1476⟩,⟨Z2700,(R Z7303 u52 52),Z2700,Z2700⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5812 u42 42),Z989,Z989⟩,⟨Z1634,Z6903,Z1634,Z1634⟩,⟨Z2907,Z7517,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1145 u85 85),Z6096,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u99 Z2214 99),(R Z7040 u85 85),(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3173⟩,⟨⟨Z673,(R (R (R Z4872 u8 8) u42 42) u72 72),Z673,Z673⟩,⟨Z1347,Z6482,Z1347,Z1347⟩,⟨(R u104 Z2481 104),Z7177,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3312⟩,⟨⟨Z776,Z5218,Z776,Z776⟩,⟨Z1510,(R Z6765 u4 4),Z1510,Z1510⟩,⟨(R Z2774 u38 38),Z7338,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4018 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1033,(R Z5967 u4 4),Z1033,Z1033⟩,⟨Z1657,Z6931,Z1657,Z1657⟩,⟨(R u121 Z2944 121),(R Z7575 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z501,(R (R (R Z4790 u8 8) u42 42) u72 72),Z501,Z501⟩,⟨Z1184,Z6179,Z1184,Z1184⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7066,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3211⟩,⟨⟨(R u46 Z689 46),(R (R Z4903 u8 8) u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1384 91),Z6688,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2568,Z7214,Z2568,Z2568⟩,Z3382⟩,⟨⟨Z810,Z5460,Z810,Z810⟩,⟨Z1529,(R Z6791 u4 4),Z1529,Z1529⟩,⟨Z2805,Z7396,Z2805,Z2805⟩,Z3706⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4186,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1097,(R Z6009 u4 4),Z1097,Z1097⟩,⟨(R u101 Z1901 101),Z6957,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2982 121),Z7640,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4815 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1223,Z6304,Z1223,Z1223⟩,⟨Z2382,Z7092,Z2382,Z2382⟩,Z3264⟩,⟨⟨(R Z722 u110 110),Z5084,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1404 27),(R (R Z6718 u4 4) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2627,Z7245,Z2627,Z2627⟩,Z3469⟩,⟨⟨(R Z878 u85 85),Z5507,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,(R (R Z6817 u4 4) u85 85),Z1551,Z1551⟩,⟨Z2841,(R Z7422 u85 85),Z2841,Z2841⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z5724 u42 42),Z936,Z936⟩,⟨(R u91 Z1598 91),(R Z6882 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2894,(R Z7489 u85 85),Z2894,Z2894⟩⟩,⟨⟨(R Z324 u8 8),Z4622,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1133,Z6048,Z1133,Z1133⟩,⟨(R u121 Z2102 121),Z7028,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3132 121),Z7731,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z642,(R (R (R Z4850 u8 8) u42 42) u72 72),Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6394,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R Z7163 u52 52),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3296⟩,⟨⟨Z761,Z5147,Z761,Z761⟩,⟨(R Z1498 u85 85),(R Z6748 u4 4),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2729 101),Z7308,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z5849,Z1018,Z1018⟩,⟨Z1641,Z6914,Z1641,Z1641⟩,⟨(R u121 Z2932 121),Z7521,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z459,(R (R Z4767 u8 8) u72 72),Z459,Z459⟩,⟨Z1151,Z6114,Z1151,Z1151⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7049 u52 52),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3180⟩,⟨⟨Z677,(R (R Z4886 u8 8) u72 72),Z677,Z677⟩,⟨Z1353,Z6490,Z1353,Z1353⟩,⟨(R u121 Z2516 121),Z7188,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3316⟩,⟨⟨Z783,(R Z5422 u42 42),Z783,Z783⟩,⟨Z1514,(R Z6774 u4 4),Z1514,Z1514⟩,⟨(R Z2779 u38 38),Z7342,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨Z181,(R (R Z4038 u8 8) u72 72),Z181,Z181⟩,⟨Z1037,(R Z5972 u4 4),Z1037,Z1037⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),Z6935,(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨(R u57 Z2950 57),(R Z7585 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,(R (R Z4800 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1196 u85 85),Z6230,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2317 101),Z7070,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3234⟩,⟨⟨Z699,Z4914,Z699,Z699⟩,⟨(R u91 Z1389 91),(R Z6694 u52 52),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2582,(R (R Z7223 u52 52) u85 85),Z2582,Z2582⟩,Z3390⟩,⟨⟨Z819,(R Z5473 u42 42),Z819,Z819⟩,⟨Z1536,(R Z6795 u4 4),Z1536,Z1536⟩,⟨Z2823,Z7400,Z2823,Z2823⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4226,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1101,(R (R Z6015 u4 4) u52 52),Z1101,Z1101⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z6966 u85 85),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7679,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z593,(R (R Z4821 u8 8) u72 72),Z593,Z593⟩,⟨Z1228,(R Z6336 u52 52),Z1228,Z1228⟩,⟨Z2406,(R Z7096 u85 85),Z2406,Z2406⟩,Z3268⟩,⟨⟨Z726,Z5091,Z726,Z726⟩,⟨(R u91 Z1424 91),(R (R Z6727 u4 4) u52 52),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2642,Z7284,Z2642,Z2642⟩,Z3491⟩,⟨⟨Z901,Z5538,Z901,Z901⟩,⟨(R u27 Z1559 27),(R Z6826 u4 4),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2850,Z7431,Z2850,Z2850⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3822,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,(R Z5557 u42 42),Z911,Z911⟩,⟨(R u27 Z1571 27),(R Z6836 u4 4),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2859,Z7442,Z2859,Z2859⟩⟩,⟨⟨Z293,Z4342,Z293,Z293⟩,⟨Z1106,(R Z6020 u4 4),Z1106,Z1106⟩,⟨(R u37 Z1974 37),Z6977,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z3074 u52 52),(R Z7684 u52 52),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z608,(R (R Z4827 u8 8) u72 72),Z608,Z608⟩,⟨Z1238,Z6344,Z1238,Z1238⟩,⟨Z2415,(R Z7106 u85 85),Z2415,Z2415⟩,Z3274⟩,⟨⟨Z738,(R Z5106 u42 42),Z738,Z738⟩,⟨(R u91 Z1429 91),(R Z6732 u4 4),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2686,(R Z7289 u52 52),Z2686,Z2686⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u91 Z971 91),(R Z5798 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,(R Z6888 u85 85),Z1620,Z1620⟩,⟨(R u104 Z2899 104),(R Z7500 u85 85),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4736 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,Z6082,Z1138,Z1138⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z7033 u52 52),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z3143 121),Z7846,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z665,(R (R Z4855 u8 8) u72 72),Z665,Z665⟩,⟨Z1307,(R Z6438 u85 85),Z1307,Z1307⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z7168 u52 52),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3302⟩,⟨⟨Z768,(R Z5161 u42 42),Z768,Z768⟩,⟨Z1503,(R Z6753 u4 4),Z1503,Z1503⟩,⟨(R Z2748 u85 85),(R Z7320 u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3986 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,(R Z5954 u4 4),Z1026,Z1026⟩,⟨Z1648,(R Z6919 u85 85),Z1648,Z1648⟩,⟨(R u121 Z2937 121),(R Z7561 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z486,(R (R (R Z4775 u8 8) u42 42) u72 72),Z486,Z486⟩,⟨Z1160,Z6158,Z1160,Z1160⟩,⟨(R u44 Z2242 44),Z7054,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3202⟩,⟨⟨Z682,(R (R Z4892 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1377 27),(R Z6520 u52 52),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2532 121),Z7199,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3341⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,⟨Z1519,(R Z6779 u4 4),Z1519,Z1519⟩,⟨Z2786,Z7389,Z2786,Z2786⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R Z4086 u42 42),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1063,(R (R Z5979 u4 4) u85 85),Z1063,Z1063⟩,⟨(R u37 Z1880 37),Z6945,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2974 121),(R (R Z7628 u52 52) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4807 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z6293,Z1201,Z1201⟩,⟨(R u46 Z2339 46),Z7080,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3247⟩,⟨⟨Z708,(R Z5022 u42 42),Z708,Z708⟩,⟨(R u27 Z1396 27),Z6704,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2592 u98 98),Z7233,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3441⟩,⟨⟨(R Z828 u72 72),Z5490,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1543,(R Z6805 u4 4),Z1543,Z1543⟩,⟨Z2830,Z7410,Z2830,Z2830⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3827,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z926,Z5587,Z926,Z926⟩,⟨(R u91 Z1585 91),(R Z6875 u4 4),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2874,Z7481,Z2874,Z2874⟩⟩,⟨⟨(R Z297 u72 72),Z4486,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1110,(R Z6026 u4 4),Z1110,Z1110⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z6981,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨(R Z3101 u108 108),(R Z7723 u52 52),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4836 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1251 u72 72),Z6384,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2424,Z7116,Z2424,Z2424⟩,Z3282⟩,⟨⟨Z752,Z5116,Z752,Z752⟩,⟨Z1467,(R Z6736 u4 4),Z1467,Z1467⟩,⟨(R Z2697 u100 100),(R Z7294 u85 85),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),(R Z5805 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1626,Z6899,Z1626,Z1626⟩,⟨Z2903,Z7509,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4753 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1142 u85 85),Z6090,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2170,Z7037,Z2170,Z2170⟩,⟨Z3158,(R Z7851 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z670,(R (R (R Z4868 u8 8) u42 42) u72 72),Z670,Z670⟩,⟨Z1331,(R Z6448 u85 85),Z1331,Z1331⟩,⟨(R u104 Z2469 104),Z7172,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3308⟩,⟨⟨Z773,Z5189,Z773,Z773⟩,⟨Z1507,(R Z6762 u4 4),Z1507,Z1507⟩,⟨Z2764,(R Z7329 u85 85),Z2764,Z2764⟩,Z3603⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4002 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1030,(R Z5962 u4 4),Z1030,Z1030⟩,⟨Z1653,(R Z6928 u52 52),Z1653,Z1653⟩,⟨(R u121 Z2941 121),(R Z7567 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z497,(R (R Z4784 u8 8) u72 72),Z497,Z497⟩,⟨Z1181,Z6166,Z1181,Z1181⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7063,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u46 Z686 46),(R (R Z4900 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1381 91),Z6530,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u34 Z2558 34),(R Z7211 u52 52),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3376⟩,⟨⟨Z804,Z5452,Z804,Z804⟩,⟨Z1525,(R Z6788 u4 4),Z1525,Z1525⟩,⟨Z2802,(R Z7393 u52 52),Z2802,Z2802⟩,Z3668⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4162,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1068,(R Z5985 u4 4),Z1068,Z1068⟩,⟨(R u101 Z1891 101),Z6954,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2978 121),(R Z7632 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4812 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1210,(R Z6298 u85 85),Z1210,Z1210⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7084,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3260⟩,⟨⟨(R Z719 u110 110),Z5074,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u27 Z1400 27),(R Z6715 u4 4),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2619 u35 35) u52 52),Z7237,(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,Z3447⟩,⟨⟨(R u1 Z842 1),Z5504,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1548,(R (R (R Z6814 u4 4) u52 52) u85 85),Z1548,Z1548⟩,⟨Z2836,(R (R Z7419 u52 52) u85 85),Z2836,Z2836⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z5721 u42 42),Z933,Z933⟩,⟨(R u91 Z1592 91),(R (R Z6879 u4 4) u52 52),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u104 Z2891 104),Z7486,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z321 u8 8),Z4550,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1114,Z6042,Z1114,Z1114⟩,⟨(R u121 Z2093 121),Z6990,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3110 57),(R Z7728 u52 52),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z634,(R (R Z4845 u8 8) u72 72),Z634,Z634⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6388 u52 52),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2432 u103 103),Z7125,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3293⟩,⟨⟨Z758,Z5144,Z758,Z758⟩,⟨Z1483,(R Z6745 u4 4),Z1483,Z1483⟩,⟨(R u37 Z2703 37),Z7304,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R Z5813 u42 42),Z1000,Z1000⟩,⟨Z1635,Z6905,Z1635,Z1635⟩,⟨(R u57 Z2929 57),(R Z7518 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4761 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),Z6098,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2219 u108 108),Z7041,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z674,(R (R (R Z4873 u8 8) u42 42) u72 72),Z674,Z674⟩,⟨Z1350,Z6485,Z1350,Z1350⟩,⟨(R (R Z2484 u108 108) u110 110),Z7185,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3313⟩,⟨⟨Z777,Z5221,Z777,Z777⟩,⟨Z1511,(R (R Z6766 u4 4) u85 85),Z1511,Z1511⟩,⟨(R Z2776 u38 38),(R Z7339 u52 52),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4022 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1034,(R Z5969 u4 4),Z1034,Z1034⟩,⟨Z1658,Z6932,Z1658,Z1658⟩,⟨(R u121 Z2945 121),(R Z7577 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z504,(R (R Z4795 u8 8) u72 72),Z504,Z504⟩,⟨Z1193,(R Z6218 u52 52),Z1193,Z1193⟩,⟨(R u37 Z2291 37),Z7067,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3219⟩,⟨⟨(R u46 Z690 46),Z4907,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1385 91),(R Z6689 u52 52),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2574,(R Z7215 u85 85),Z2574,Z2574⟩,Z3384⟩,⟨⟨Z813,Z5461,Z813,Z813⟩,⟨Z1531,(R Z6792 u4 4),Z1531,Z1531⟩,⟨Z2806,Z7397,Z2806,Z2806⟩,Z3727⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4198,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1098,(R Z6011 u4 4),Z1098,Z1098⟩,⟨(R u101 Z1902 101),Z6958,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7641,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z565,(R (R (R Z4817 u8 8) u42 42) u72 72),Z565,Z565⟩,⟨(R Z1224 u8 8),Z6306,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2401,Z7093,Z2401,Z2401⟩,Z3265⟩,⟨⟨(R Z723 u110 110),Z5088,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1421 91),(R Z6719 u4 4),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u99 Z2630 99),Z7246,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3470⟩,⟨⟨Z883,Z5508,Z883,Z883⟩,⟨Z1552,(R Z6818 u4 4),Z1552,Z1552⟩,⟨Z2843,Z7423,Z2843,Z2843⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z5747,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1603,(R Z6883 u4 4),Z1603,Z1603⟩,⟨(R u104 Z2895 104),(R Z7496 u85 85),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z326,Z4638,Z326,Z326⟩,⟨Z1134,(R Z6050 u85 85),Z1134,Z1134⟩,⟨(R u121 Z2106 121),Z7029,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3136 121),Z7732,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z643,(R (R Z4851 u8 8) u72 72),Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6402 u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2438 46),Z7164,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3297⟩,⟨⟨Z763,(R Z5157 u42 42),Z763,Z763⟩,⟨(R Z1499 u85 85),(R Z6749 u4 4),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2732 101),Z7315,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z5869,Z1019,Z1019⟩,⟨Z1643,Z6915,Z1643,Z1643⟩,⟨(R u121 Z2933 121),(R Z7557 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4769 u8 8) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1152,(R Z6118 u85 85),Z1152,Z1152⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7050,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3188⟩,⟨⟨(R u46 Z678 46),(R (R Z4887 u8 8) u72 72),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1354,Z6491,Z1354,Z1354⟩,⟨(R u121 Z2519 121),(R Z7189 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3317⟩,⟨⟨Z784,Z5424,Z784,Z784⟩,⟨Z1515,(R (R Z6775 u4 4) u52 52),Z1515,Z1515⟩,⟨Z2780,Z7348,Z2780,Z2780⟩,Z3635⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4042 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1039,(R Z5974 u4 4),Z1039,Z1039⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),Z6941,(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨(R u57 Z2951 57),(R Z7587 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,(R (R Z4801 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1197 u85 85),(R Z6241 u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2320 101),Z7071,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3236⟩,⟨⟨Z700,Z4952,Z700,Z700⟩,⟨(R u91 Z1390 91),(R Z6696 u52 52),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2585,(R Z7224 u85 85),Z2585,Z2585⟩,Z3413⟩,⟨⟨Z822,(R Z5474 u42 42),Z822,Z822⟩,⟨Z1538,(R Z6801 u4 4),Z1538,Z1538⟩,⟨Z2824,Z7406,Z2824,Z2824⟩,Z3745⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4242,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1102,(R (R Z6016 u4 4) u52 52),Z1102,Z1102⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6967 u52 52) u85 85),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7680,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z596,(R (R Z4822 u8 8) u72 72),Z596,Z596⟩,⟨Z1231,Z6338,Z1231,Z1231⟩,⟨Z2409,(R Z7102 u85 85),Z2409,Z2409⟩,Z3269⟩,⟨⟨Z728,(R Z5093 u42 42),Z728,Z728⟩,⟨(R u91 Z1425 91),(R Z6728 u4 4),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2674,Z7285,Z2674,Z2674⟩,Z3495⟩,⟨⟨Z904,Z5540,Z904,Z904⟩,⟨(R u27 Z1560 27),(R Z6827 u4 4),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2853 u103 103),Z7432,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5568,Z914,Z914⟩,⟨(R u27 Z1572 27),(R Z6837 u4 4),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2861,Z7443,Z2861,Z2861⟩⟩,⟨⟨(R Z294 u72 72),(R Z4386 u42 42),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1107,(R Z6021 u4 4),Z1107,Z1107⟩,⟨(R u104 Z2051 104),(R Z6978 u52 52),(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨Z3096,Z7685,Z3096,Z3096⟩⟩,⟨⟨Z612,(R (R Z4832 u8 8) u72 72),Z612,Z612⟩,⟨Z1240,Z6348,Z1240,Z1240⟩,⟨Z2418,Z7113,Z2418,Z2418⟩,Z3277⟩,⟨⟨Z739,Z5108,Z739,Z739⟩,⟨(R u91 Z1430 91),(R Z6733 u4 4),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2691,Z7290,Z2691,Z2691⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),(R Z5799 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1621,Z6889,Z1621,Z1621⟩,⟨Z2900,Z7501,Z2900,Z2900⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4742 u8 8) u42 42) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1139,Z6084,Z1139,Z1139⟩,⟨(R (R Z2167 u98 98) u108 108),Z7034,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3144 121),Z7847,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z666,(R (R Z4856 u8 8) u72 72),Z666,Z666⟩,⟨Z1324,(R Z6441 u85 85),Z1324,Z1324⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z7169 u52 52),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3304⟩,⟨⟨Z770,(R Z5162 u42 42),Z770,Z770⟩,⟨Z1504,(R Z6759 u4 4),Z1504,Z1504⟩,⟨Z2753,(R Z7321 u85 85),Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3990 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R Z5956 u4 4),Z1027,Z1027⟩,⟨Z1649,Z6920,Z1649,Z1649⟩,⟨(R u121 Z2938 121),(R Z7562 u52 52),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z488,(R (R Z4777 u8 8) u72 72),Z488,Z488⟩,⟨Z1162,Z6160,Z1162,Z1162⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7055 u85 85),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R Z3205 u110 110)⟩,⟨⟨Z683,(R (R Z4893 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1378 91),Z6522,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2541,Z7200,Z2541,Z2541⟩,Z3372⟩,⟨⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1520,(R (R Z6780 u4 4) u85 85),Z1520,Z1520⟩,⟨Z2794,Z7390,Z2794,Z2794⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4090,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1065,(R (R Z5980 u4 4) u85 85),Z1065,Z1065⟩,⟨(R u37 Z1881 37),(R Z6946 u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2975 121),(R (R Z7629 u52 52) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4809 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,Z6295,Z1203,Z1203⟩,⟨(R u46 Z2345 46),Z7081,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3257⟩,⟨⟨Z709,(R Z5023 u42 42),Z709,Z709⟩,⟨(R u27 Z1397 27),Z6709,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2593 u98 98),(R Z7234 u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3443⟩,⟨⟨(R Z829 u72 72),Z5494,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1545,(R (R Z6806 u4 4) u85 85),Z1545,Z1545⟩,⟨Z2831,(R Z7411 u85 85),Z2831,Z2831⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z5596,Z930,Z930⟩,⟨(R u91 Z1586 91),(R Z6876 u4 4),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z7483 u52 52),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z298,Z4522,Z298,Z298⟩,⟨Z1111,(R Z6028 u4 4),Z1111,Z1111⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z6987,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R Z3102 u108 108),Z7724,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4838 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1252 u72 72),(R Z6385 u52 52),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2427,Z7117,Z2427,Z2427⟩,Z3283⟩,⟨⟨Z753,(R Z5118 u42 42),Z753,Z753⟩,⟨Z1469,(R Z6737 u4 4),Z1469,Z1469⟩,⟨(R Z2698 u100 100),Z7295,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3525⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3874,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z982 91),(R Z5806 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,Z6901,Z1628,Z1628⟩,⟨(R u104 Z2904 104),Z7510,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4754 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1143 u85 85),Z6093,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u99 Z2207 99),Z7038,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u46 Z3166 46),Z7852,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z671,(R (R (R Z4869 u8 8) u42 42) u72 72),Z671,Z671⟩,⟨Z1344,Z6450,Z1344,Z1344⟩,⟨(R u104 Z2470 104),Z7173,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3309⟩,⟨⟨Z774,Z5211,Z774,Z774⟩,⟨Z1508,(R Z6763 u4 4),Z1508,Z1508⟩,⟨Z2768,(R Z7330 u85 85),Z2768,Z2768⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4006 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R Z5965 u4 4),Z1031,Z1031⟩,⟨Z1654,Z6929,Z1654,Z1654⟩,⟨(R u121 Z2942 121),(R Z7573 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z498,(R (R Z4785 u8 8) u72 72),Z498,Z498⟩,⟨Z1182,Z6167,Z1182,Z1182⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z7064 u52 52),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u46 Z687 46),(R (R Z4901 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1382 91),Z6532,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u34 Z2560 34),Z7212,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3378⟩,⟨⟨Z807,(R Z5455 u42 42),Z807,Z807⟩,⟨Z1526,(R (R Z6789 u4 4) u52 52),Z1526,Z1526⟩,⟨Z2803,(R Z7394 u52 52),Z2803,Z2803⟩,Z3670⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4174,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1095,(R Z5986 u4 4),Z1095,Z1095⟩,⟨(R u101 Z1892 101),(R Z6955 u52 52),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2979 121),Z7638,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4813 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1219,(R Z6299 u85 85),Z1219,Z1219⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),Z7090,(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩,Z3262⟩,⟨⟨(R Z720 u110 110),Z5077,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u27 Z1401 27),(R Z6716 u4 4),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u99 Z2623 99),Z7243,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3449⟩,⟨⟨(R u65 Z859 65),Z5505,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,(R (R Z6815 u4 4) u85 85),Z1549,Z1549⟩,⟨Z2837,(R Z7420 u85 85),Z2837,Z2837⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z5722 u42 42),Z934,Z934⟩,⟨(R u91 Z1596 91),(R (R Z6880 u4 4) u52 52),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2892,Z7487,Z2892,Z2892⟩⟩,⟨⟨(R Z322 u8 8),(R Z4594 u42 42),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1115,Z6044,Z1115,Z1115⟩,⟨(R u121 Z2096 121),Z6991,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3112 57),(R Z7729 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z639,(R (R Z4846 u8 8) u72 72),Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6390,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2434 u103 103),Z7126,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3294⟩,⟨⟨Z759,Z5145,Z759,Z759⟩,⟨(R Z1494 u85 85),(R Z6746 u4 4),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2710 37),Z7305,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z5815 u42 42),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1636,Z6906,Z1636,Z1636⟩,⟨(R u121 Z2930 121),Z7519,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4765 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z6100,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7042,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z675 46),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1351,Z6486,Z1351,Z1351⟩,⟨(R u57 Z2490 57),Z7186,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3314⟩,⟨⟨Z778,(R Z5383 u42 42),Z778,Z778⟩,⟨Z1512,(R Z6767 u4 4),Z1512,Z1512⟩,⟨(R Z2777 u38 38),Z7340,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4026 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1035,(R Z5970 u4 4),Z1035,Z1035⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R Z6933 u85 85),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2946,(R Z7583 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z506,(R (R Z4797 u8 8) u72 72),Z506,Z506⟩,⟨Z1194,Z6225,Z1194,Z1194⟩,⟨(R u101 Z2313 101),Z7068,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3232⟩,⟨⟨(R u46 Z691 46),Z4910,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1387 91),(R Z6690 u52 52),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2578,(R Z7216 u85 85),Z2578,Z2578⟩,Z3386⟩,⟨⟨Z815,Z5462,Z815,Z815⟩,⟨Z1534,(R (R Z6793 u4 4) u85 85),Z1534,Z1534⟩,⟨Z2811,(R Z7398 u85 85),Z2811,Z2811⟩,Z3732⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4210,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1099,(R (R Z6013 u4 4) u52 52),Z1099,Z1099⟩,⟨(R u101 Z1903 101),(R Z6959 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7642,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4819 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1225 u8 8),Z6308,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2403,Z7094,Z2403,Z2403⟩,Z3266⟩,⟨⟨Z724,Z5089,Z724,Z724⟩,⟨(R u91 Z1422 91),(R Z6720 u4 4),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u99 Z2632 99),Z7247,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3472⟩,⟨⟨Z894,(R Z5533 u42 42),Z894,Z894⟩,⟨Z1553,(R Z6824 u4 4),Z1553,Z1553⟩,⟨Z2845,Z7429,Z2845,Z2845⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),Z5748,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1606,Z6885,Z1606,Z1606⟩,⟨Z2896,(R (R Z7497 u52 52) u85 85),Z2896,Z2896⟩⟩,⟨⟨Z343,Z4662,Z343,Z343⟩,⟨Z1135,(R Z6052 u85 85),Z1135,Z1135⟩,⟨(R Z2112 u97 97),Z7030,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z3137 121),(R Z7843 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z645,(R (R Z4852 u8 8) u72 72),Z645,Z645⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6406 u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2439 46),Z7165,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3299⟩,⟨⟨Z764,(R Z5158 u42 42),Z764,Z764⟩,⟨Z1500,(R Z6750 u4 4),Z1500,Z1500⟩,⟨(R u101 Z2734 101),(R Z7316 u52 52),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3575⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3974 u8 8) u72 72),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1021,Z5870,Z1021,Z1021⟩,⟨Z1644,Z6916,Z1644,Z1644⟩,⟨(R u121 Z2934 121),Z7558,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4770 u8 8) u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1156,Z6122,Z1156,Z1156⟩,⟨(R u44 Z2233 44),Z7051,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3193⟩,⟨⟨Z679,(R (R Z4888 u8 8) u72 72),Z679,Z679⟩,⟨Z1355,Z6492,Z1355,Z1355⟩,⟨(R u121 Z2523 121),Z7190,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3321⟩,⟨⟨Z787,Z5425,Z787,Z787⟩,⟨Z1516,(R Z6776 u4 4),Z1516,Z1516⟩,⟨Z2781,Z7350,Z2781,Z2781⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4046 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1040,(R Z5976 u4 4),Z1040,Z1040⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R Z6942 u52 52),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨(R u57 Z2953 57),(R (R Z7623 u52 52) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z510,(R (R Z4802 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1198 u85 85),(R Z6242 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2322 101),Z7077,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3237⟩,⟨⟨Z702,(R Z4957 u42 42),Z702,Z702⟩,⟨(R u91 Z1391 91),(R Z6698 u52 52),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2588 u98 98),(R Z7225 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3415⟩,⟨⟨(R Z824 u72 72),(R Z5478 u42 42),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1540,(R (R Z6802 u4 4) u52 52),Z1540,Z1540⟩,⟨Z2827,(R Z7407 u52 52),Z2827,Z2827⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4246,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1103,(R Z6017 u4 4),Z1103,Z1103⟩,⟨(R u101 Z1941 101),(R Z6968 u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7681,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z602,(R (R Z4823 u8 8) u72 72),Z602,Z602⟩,⟨Z1232,Z6340,Z1232,Z1232⟩,⟨Z2411,(R (R Z7103 u52 52) u85 85),Z2411,Z2411⟩,Z3270⟩,⟨⟨Z732,Z5100,Z732,Z732⟩,⟨(R u91 Z1426 91),(R Z6729 u4 4),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2678,Z7286,Z2678,Z2678⟩,Z3508⟩,⟨⟨Z906,(R Z5552 u42 42),Z906,Z906⟩,⟨(R u27 Z1564 27),(R Z6828 u4 4),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2855 u103 103),Z7433,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27854 ok27854)
