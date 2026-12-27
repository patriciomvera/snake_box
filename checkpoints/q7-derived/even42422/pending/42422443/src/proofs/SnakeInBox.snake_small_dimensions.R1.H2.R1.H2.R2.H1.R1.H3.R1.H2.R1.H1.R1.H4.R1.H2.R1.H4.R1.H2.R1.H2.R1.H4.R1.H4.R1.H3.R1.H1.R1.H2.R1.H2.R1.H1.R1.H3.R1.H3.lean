import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s43794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 7969732111551181389844) (lf 57349)) (node (lf 11476983971) (lf 92368305192988) (lf 11476983971) (lf 11476983971)) (node (lf 8523358271) (lf 711652306021744664) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441441) (lf 9371972920119112007752) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 13490266249) (lf 3277077) (lf 8191120068630932701216) (lf 13490266249)) (node (lf 8560118005452542083208) (lf 900812293779554344) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 123151745122332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757233557544) (lf 120958896013363) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 954862087250813060) (lf 3506491) (lf 15839133744) (lf 954862087250813060)) (node (lf 12953460905) (lf 864790093830291508) (lf 12953460905) (lf 12953460905)) (node (lf 52232775721031) (lf 9371756724247253647390) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 15838806024) (lf 958515) (lf 958515))) (node (node (lf 33537051025429) (lf 3309935) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622761) (lf 1026930679290298440) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843240088) (lf 963872580610506796) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 141303956054201) (lf 15973056622) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1204363) (lf 141304359002361) (lf 8560181044298291658772) (lf 1204363)) (node (lf 125906229436579) (lf 117657073008668) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325151) (lf 810731499300421656) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 12013600776) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892968591) (lf 3408159) (lf 8781623044573571514400) (lf 13892968591)) (node (lf 26941055131685) (lf 1144021519011135528) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 954862082686615580) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 17181892736) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143619751945) (lf 3342661) (lf 1062977068025577532) (lf 18143619751945)) (node (lf 103916265447589) (lf 1135006071473012788) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 900812289283031080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056403) (lf 9933258772) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326811) (lf 3375485) (lf 122606352326811) (lf 122606352326811)) (node (lf 105016045559979) (lf 1035944475614822484) (lf 105016045559979) (lf 105016045559979)) (node (lf 139103322218709) (lf 1008923970718318636) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 8559955861018387841038) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074084997) (lf 17249018081) (lf 6493974574551758274586) (lf 11074084997)) (node (lf 15503532199) (lf 86870747086878) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 8265105198911463276568) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798918) (lf 806229005626982420) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96767761825928) (lf 3506473) (lf 118758262374436) (lf 96767761825928)) (node (lf 97318524510351) (lf 125357412614188) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053962173398139018) (lf 1035937872303685660) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 201219084509286) (lf 6051198663690790535176) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 88520954912905) (lf 3539287) (lf 127557845188696) (lf 88520954912905)) (node (lf 516135) (lf 1035930178205564986) (lf 516135) (lf 516135)) (node (lf 66526426865737) (lf 9371810772940340330536) (lf 66526426865737) (lf 66526426865737)) (node (lf 7852433461) (lf 999887087602483232) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 878288798956634136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311931) (lf 1144031962425442390) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 9371846805035894243374) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180221) (lf 8560181040999756775438) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 108861986488346) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 1026927928028200990) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1728707) (lf 810740295393411100) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 12013797408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 3375413) (lf 8560181056392919564330) (lf 46732801187861)) (node (lf 26941189365801) (lf 954870335063883822) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1144050653250650140) (lf 1744981) (lf 1744981)) (node (lf 17248936169) (lf 7969732104954111623176) (lf 17248936169) (lf 17248936169))) (node (node (lf 1269787) (lf 3539297) (lf 1044956074325377112) (lf 1269787)) (node (lf 1368215) (lf 1026927930309902400) (lf 1368215) (lf 1368215)) (node (lf 123709622509721) (lf 9371954888128416448552) (lf 123709622509721) (lf 123709622509721)) (node (lf 2040055) (lf 11812306992) (lf 2040055) (lf 2040055))) (node (node (lf 10805829785) (lf 954870333587488792) (lf 10805829785) (lf 10805829785)) (node (lf 68723570745373) (lf 1135032459752079460) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018337) (lf 8486403099391829803072) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872510601273245884) (lf 8191048004439824875540) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 286727) (lf 2105473) (lf 1062939681945321492) (lf 286727)) (node (lf 1351717) (lf 95666840125468) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 900803493189877784) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909216) (lf 9372081006510169096264) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1171595) (lf 3408153) (lf 7969786161343779700768) (lf 1171595)) (node (lf 32438747504683) (lf 963862688562855976) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047028807) (lf 139646432804892) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 16577511494) (lf 15638257865) (lf 15638257865))) (node (node (lf 5838725143) (lf 3375425) (lf 8560289146082511536176) (lf 5838725143)) (node (lf 434227) (lf 954862086377865268) (lf 434227) (lf 434227)) (node (lf 103367511405016791359471638) (lf 7896107270340352737310) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 1062968268442763272) (lf 679987) (lf 679987))) (node (node (lf 1279055281669775380) (lf 3391859) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 12953526425) (lf 1117002671837872200) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 1144016568389681196) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302812229816) (lf 122060555780190) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597587) (lf 17249067257) (lf 122055723565076) (lf 1597587)) (node (lf 1026919682362613922) (lf 125353654517788) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862567473) (lf 6641611576436974796824) (lf 70922862567473) (lf 70922862567473)) (node (lf 130307497681061) (lf 135799619289108) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11879440525) (lf 3211553) (lf 6936741473815424745508) (lf 11879440525)) (node (lf 1433647) (lf 107214463729708) (lf 1433647) (lf 1433647)) (node (lf 127556839325832) (lf 900822184887795740) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943843) (lf 127558113624115) (lf 16040943843) (lf 16040943843))) (node (node (lf 84626873552489231146975240) (lf 3260743) (lf 127556637229126) (lf 84626873552489231146975240)) (node (lf 103915996881045) (lf 864793392365174842) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 1144006672784916520) (lf 48934106603593) (lf 48934106603593)) (node (lf 1728691) (lf 129752305336340) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326799) (lf 3506557) (lf 122606352326799) (lf 122606352326799)) (node (lf 138001394393243) (lf 1135023667417153620) (lf 138001394393243) (lf 138001394393243)) (node (lf 138553297944788) (lf 1035953265466703916) (lf 138553297944788) (lf 138553297944788)) (node (lf 9372081034554964132026) (lf 87970459942926) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 738671712145571973) (lf 9482770506747171569856) (lf 8560009910810986151962) (lf 738671712145571973)) (node (lf 15503581351) (lf 878304192522305566) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 756691601501437980) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407277777123) (lf 846758101792555028) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3244331) (lf 15839035428) (lf 10134659219)) (node (lf 105015105904783) (lf 136352529055788) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845519) (lf 1135023662652096540) (lf 16040845519) (lf 16040845519)) (node (lf 16040943847) (lf 990873291008933896) (lf 16040943847) (lf 16040943847))) (node (node (lf 119307280490633) (lf 3342681) (lf 14899970142) (lf 119307280490633)) (node (lf 93696104730989123072213014) (lf 1135014320964337722) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287234073) (lf 8412616109902717845544) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114357) (lf 846766899294863396) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793629) (lf 107212584615960) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 1035951068926492768) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 8412553066105004310580) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 127552879132686) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9740061028098481635332) (lf 3260681) (lf 127553684439066) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 1134993976845107230) (lf 92919941079177) (lf 92919941079177)) (node (lf 6778691657) (lf 1008898681950502940) (lf 6778691657) (lf 6778691657)) (node (lf 57731273498665) (lf 12013830180) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371454885892) (lf 3506485) (lf 127554758180906) (lf 83418980840616371454885892)) (node (lf 11215908654132681343016) (lf 1026916381881040942) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311307530389) (lf 7379454321087469649950) (lf 119311307530389) (lf 119311307530389)) (node (lf 15906709681) (lf 96766150443016) (lf 15906709681) (lf 15906709681))) (node (node (lf 1270046982769180699) (lf 3408231) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515577) (lf 1116999922857476160) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 9371981909726180720680) (lf 123709622493385) (lf 123709622493385)) (node (lf 2039929) (lf 1153018271026380848) (lf 2039929) (lf 2039929))) (node (node (lf 15100813471) (lf 1008913529116033048) (lf 15100813471) (lf 15100813471)) (node (lf 139100906021045) (lf 1117019160754192486) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450662432) (lf 9298167925027583557696) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70927023595583) (lf 6493974571253223391252) (lf 70927023595583) (lf 70927023595583))))) (node (node (node (node (lf 1138821) (lf 70927023808609) (lf 8560054943508725055508) (lf 1138821)) (node (lf 55528894308389) (lf 102263909990428) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 756688303235072024) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779))) (node (node (lf 1171471) (lf 3522841) (lf 14765260832) (lf 1171471)) (node (lf 1342104577880981547) (lf 1026913083346157608) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57729259986953) (lf 963865983540641820) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 14899634270) (lf 15638241481) (lf 15638241481))) (node (node (lf 14429659287) (lf 3506497) (lf 14765490236) (lf 14429659287)) (node (lf 1466531) (lf 1008905281906409524) (lf 1466531) (lf 1466531)) (node (lf 122610110881991) (lf 9150593953745941037086) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 765690011374141454) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165839) (lf 3408249) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 1144024269602144328) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 963880277192015916) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 1044957168736731230) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409359877) (lf 17249067201) (lf 990910675210141716) (lf 1409359877)) (node (lf 1026919682362613892) (lf 136348770959388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 96718788228421268288241712) (lf 7822320290746845429784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008067021611234) (lf 2023564) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 10805682313) (lf 3195173) (lf 96768029491236) (lf 10805682313)) (node (lf 61026184060943) (lf 107215269134380) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 1116994970222805020) (lf 1794255) (lf 1794255)) (node (lf 16846250155) (lf 738667313829806088) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054252200188107210760) (lf 3391829) (lf 990910678565584966) (lf 84628054252200188107210760)) (node (lf 6936804533563976614036) (lf 954865384912748602) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 9150368779262130241576) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131109) (lf 846761401736724506) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 3408255) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029098) (lf 1008923977362178134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 1144052852273938476) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020102025499227619388) (lf 9445471634152094990350) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 9597689991) (lf 3260675) (lf 93468823470106) (lf 9597689991)) (node (lf 57727112241189) (lf 900827138461597726) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197630113) (lf 837756396002066460) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608413863) (lf 806234503587856410) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161207443) (lf 3359023) (lf 1153051257985826852) (lf 14161207443)) (node (lf 131404458745999) (lf 139651063988268) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1117015860944044060) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 5903651732698609958920) (lf 16040714415) (lf 16040714415))) (node (node (lf 119309428072601) (lf 3277151) (lf 17181671552) (lf 119309428072601)) (node (lf 1515671) (lf 900827140743299136) (lf 1515671) (lf 1515671)) (node (lf 103971162662587912732344344) (lf 9371846801737359360040) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547861) (lf 129753379078180) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 878300893584719896) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 1135030260728823904) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194702) (lf 9298059832039456702516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527069) (lf 8191327224318187470862) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152083657170948) (lf 3211535) (lf 1062977065743876122) (lf 9740205152083657170948)) (node (lf 128104984289445) (lf 92368305225768) (lf 128104984289445) (lf 128104984289445)) (node (lf 56630687899719) (lf 1134999473395925020) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 12013879338) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190661) (lf 3424567) (lf 103365904662576) (lf 99516071190661)) (node (lf 1369129474381414440) (lf 1116988374428614702) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134704738771093) (lf 954849988058644510) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153052362330144944) (lf 108860778528776) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 120409073901723) (lf 3178857) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639541) (lf 1144021520621748288) (lf 8120639541) (lf 8120639541)) (node (lf 119311307448473) (lf 837768490630152236) (lf 119311307448473) (lf 119311307448473)) (node (lf 113643749955258445950812216) (lf 13288702022) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 123708011454617) (lf 1116976279800709144) (lf 123708011454617) (lf 123708011454617)) (node (lf 1135012671898730676) (lf 1144040758518464614) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 141302345490653) (lf 8265105225299742343240) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457101795695841518534718) (lf 8191075026037589147668) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 70926889590849) (lf 990895282047123476) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 109960491499548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 8486258962213521129496) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 1112470480947937288) (lf 15772442787) (lf 15772442787))) (node (node (lf 1215997190170861574) (lf 3277083) (lf 140748226822176) (lf 1215997190170861574)) (node (lf 1053937981793255562) (lf 1116999921246863400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 57730333745161) (lf 1144009971319816220) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016041) (lf 1933491) (lf 16712016041) (lf 16712016041))) (node (node (lf 14429708439) (lf 3195205) (lf 130854501072956) (lf 14429708439)) (node (lf 93089501971846011145191444) (lf 1035926879670681652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 783718697226567720) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 720657313635237908) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550765582) (lf 3506553) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 67623924883483) (lf 1008922877850550356) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846119067) (lf 963886874261880876) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 5682263785514463297550) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 172037) (lf 141304224751809) (lf 1044956069761974292) (lf 172037)) (node (lf 6912598055) (lf 139647305891868) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228420168508112928) (lf 9150485864056349065240) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1099008066820260004) (lf 720654009127665678) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 792721504878035080) (lf 3375401) (lf 8560136017098110894116) (lf 792721504878035080)) (node (lf 91276186993368266130636814) (lf 116561319460908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925315) (lf 1008911876090232860) (lf 1925315) (lf 1925315)) (node (lf 16980484325) (lf 5460875831733246869512) (lf 16980484325) (lf 16980484325))) (node (node (lf 119307280507029) (lf 3408215) (lf 8560289158177139441734) (lf 119307280507029)) (node (lf 9002857884217955877012) (lf 1008908580441292858) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882073) (lf 7379535391378320605224) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566549) (lf 792721504743063584) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 3178881) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 1117010364661170262) (lf 1548349) (lf 1548349)) (node (lf 1576312652513853470) (lf 7896107279136445759534) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304224768237) (lf 96766553096206) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 96767358402586) (lf 10134610055)) (node (lf 57727112224777) (lf 963877533244899358) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595480224) (lf 1134993975837704220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 135805524983834) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 29138736029715) (lf 3178801) (lf 990888686453653546) (lf 29138736029715)) (node (lf 8781505959783715651726) (lf 878307492130979886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1117018059967332380) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 7969714090555602108424) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 15839592552) (lf 7969822190145161576596)) (node (lf 1466519) (lf 963877535526600768) (lf 1466519) (lf 1466519)) (node (lf 136903762043093) (lf 8265105207707556298792) (lf 136903762043093) (lf 136903762043093)) (node (lf 991351) (lf 120957688709162) (lf 991351) (lf 991351))) (node (node (lf 10625612834976808796184) (lf 878307490654584856) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 1035953267949748324) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 9298059835337991585850) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445872513900345131228) (lf 6272586620770541846548) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10268778629) (lf 3326223) (lf 6494019613846566944800) (lf 10268778629)) (node (lf 128105521160329) (lf 878300894658461736) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 102258474057756) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196222757368004680) (lf 16577331248) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 954846693886673028) (lf 3359035) (lf 118759067680816) (lf 954846693886673028)) (node (lf 12953460911) (lf 1144009972192886830) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109332) (lf 1134993975837818910) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753327947952) (lf 118756383326216) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 981886983751221386) (lf 3162479) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 3825541145) (lf 963880284506996808) (lf 3825541145) (lf 3825541145)) (node (lf 136904298930329) (lf 1144013269854748716) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956283609) (lf 1802380) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 2885984291) (lf 1143997877564981272) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 1144050654123114616) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 9150593976835685220424) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 6272631656766815633428) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099733975230) (lf 990882087907393556) (lf 155653)) (node (lf 15235080355) (lf 107213658325020) (lf 15235080355) (lf 15235080355)) (node (lf 4228341807) (lf 756688302966538264) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 9150620998433449492552) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110512261243017) (lf 3293461) (lf 1062942981285560352) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 900827139132686376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466157489704943750) (lf 125351036813340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257893) (lf 120958896496700) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 3522875) (lf 130853695766576) (lf 1237015)) (node (lf 1450153) (lf 878307492533633076) (lf 1450153) (lf 1450153)) (node (lf 52232641470535) (lf 7084387480700872769566) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007715) (lf 130851011411976) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477269) (lf 3342703) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 1035937874786959432) (lf 12416622745) (lf 12416622745)) (node (lf 9150562459341049888920) (lf 1035930175722176556) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136904835801273) (lf 17181016192) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335435) (lf 17249067261) (lf 8781541973183208931348) (lf 1335435)) (node (lf 125906229469349) (lf 117660831105052) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 864774695634173976) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 16577003528) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 7600842271574514024582) (lf 3440927) (lf 999920074293493792) (lf 7600842271574514024582)) (node (lf 33538393350187) (lf 95666840125484) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107668906121) (lf 1026919677798285340) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726115) (lf 135804451749976) (lf 15906726115) (lf 15906726115))) (node (node (lf 48930482233365) (lf 3162439) (lf 118760544075846) (lf 48930482233365)) (node (lf 103916265447573) (lf 1135014320561684532) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 954855485616783400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 972858892768444436) (lf 2056371) (lf 2056371))) (node (node (lf 88521357582479) (lf 3391869) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 1117009265149542484) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520916) (lf 1117010363385823276) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114816699) (lf 84671925010446) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 17249018049) (lf 6936696432321592819738) (lf 10000375941)) (node (lf 11745419427) (lf 783713205909569566) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 9150548914451132366872) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 806234503185203220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96767761809544) (lf 3522857) (lf 14765293604) (lf 96767761809544)) (node (lf 131403519221931) (lf 126453166161964) (lf 131403519221931) (lf 131403519221931)) (node (lf 14966972615) (lf 1117002666804314140) (lf 14966972615) (lf 14966972615)) (node (lf 201218077802542) (lf 7305577260705321746440) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 101715631349909) (lf 3178841) (lf 15839461464) (lf 101715631349909)) (node (lf 516119) (lf 1116994971498381370) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 7822320299542938452008) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980582645) (lf 1044923083876270112) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 756688309610414104) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 1144031966183538774) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 9371981913024715604014) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 118756785979406) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122313) (lf 3178761) (lf 118757591285786) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 1035914785042776094) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1859779) (lf 837761893560287260) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 16577200160) (lf 1908841) (lf 1908841))) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 118758665027626) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 963865987097739310) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973385237) (lf 1144052852273938460) (lf 5973385237) (lf 5973385237)) (node (lf 16040927409) (lf 990882087102087176) (lf 16040927409) (lf 16040927409))) (node (node (lf 32437673631771) (lf 3391845) (lf 1153042465382465624) (lf 32437673631771)) (node (lf 2023591) (lf 1035933476740448320) (lf 2023591) (lf 2023591)) (node (lf 136903762043081) (lf 8486529186987256873000) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089207) (lf 120958091362352) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910169) (lf 963853892469833752) (lf 106113677910169) (lf 106113677910169)) (node (lf 95507501207548606221221916) (lf 1135032463510175844) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329633) (lf 9150485886046581620800) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 8559982885914686996500) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 70927023841401) (lf 6936741465019331723284) (lf 286739)) (node (lf 24741763391523) (lf 107214061027356) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341871) (lf 954846689523630104) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214430691488) (lf 9150593984532266614870) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1269899) (lf 3424537) (lf 103364830920736) (lf 1269899)) (node (lf 32438613270563) (lf 963877533915988008) (lf 32438613270563) (lf 32438613270563)) (node (lf 4899528713) (lf 837765192095219740) (lf 4899528713) (lf 4899528713)) (node (lf 15638257833) (lf 14496981080) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268893331) (lf 3408193) (lf 108864268189756) (lf 10268893331)) (node (lf 483379) (lf 954870335466537012) (lf 483379) (lf 483379)) (node (lf 103367511432038939215052822) (lf 8265042151815214858270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 111830139851395718072385586) (lf 1044956068956667912) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 1135017066589290568) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 963875879145439276) (lf 14832853203) (lf 14832853203)) (node (lf 9187586568371679461560) (lf 127558113919080) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597603) (lf 141304358969569) (lf 127553281785876) (lf 1597603)) (node (lf 1026913085091496068) (lf 125357412614172) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 70922862567457) (lf 7379481339386699038744) (lf 70922862567457) (lf 70922862567457)) (node (lf 134706081112293) (lf 135800693030948) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10805698697) (lf 3244321) (lf 7305676355290286866468) (lf 10805698697)) (node (lf 26941189349391) (lf 102263909990444) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874296258696) (lf 954865381221548060) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846282987) (lf 135805525622888) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054144109948558278664) (lf 3293511) (lf 15839313990) (lf 84628054144109948558278664)) (node (lf 134702859460773) (lf 878307492936286266) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882133) (lf 6862972514117985091624) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056518695862450) (lf 720660612170121242) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365609119) (lf 3539325) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015911211163) (lf 1144030862913814612) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553499295956) (lf 1117018059967332396) (lf 138553499295956) (lf 138553499295956)) (node (lf 2072701) (lf 7969714093854136991758) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3162371) (lf 90170288537626) (lf 1006706695)) (node (lf 15503515783) (lf 864777999202385950) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 86864371630108) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608643271) (lf 12013699092) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403094675) (lf 3260715) (lf 130852890460196) (lf 10403094675)) (node (lf 131404458746027) (lf 138547794247724) (lf 131404458746027) (lf 131404458746027)) (node (lf 14966972559) (lf 1144030862041055260) (lf 14966972559) (lf 14966972559)) (node (lf 17114718439) (lf 8191020976244990836744) (lf 17114718439) (lf 17114718439))) (node (node (lf 119309428007061) (lf 3162463) (lf 15571058792) (lf 119309428007061)) (node (lf 1515699) (lf 1144016569262653498) (lf 1515699) (lf 1515699)) (node (lf 66526963769369) (lf 8486403086197690269736) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549861) (lf 11007000612) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749209) (lf 783709907374686232) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 1035951072684589152) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 9297996781644673400884) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 15838855182) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9740205143286557491204) (lf 3293449) (lf 15838953498) (lf 9740205143286557491204)) (node (lf 128104447402149) (lf 1135014319085289502) (lf 128104447402149) (lf 128104447402149)) (node (lf 827477) (lf 1026913080728420380) (lf 827477) (lf 827477)) (node (lf 66527500755017) (lf 16577232932) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371656237060) (lf 3522869) (lf 15839084586) (lf 83418980840616371656237060)) (node (lf 1369121227842879528) (lf 1026927929101942830) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 121510330785941) (lf 9371702681051725103134) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248919729) (lf 7969786148149640167432) (lf 17248919729) (lf 17248919729))) (node (node (lf 1270046982634954770) (lf 3424615) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362543157) (lf 1135012668542779456) (lf 4362543157) (lf 4362543157)) (node (lf 136904298930389) (lf 9298275998224501112872) (lf 136904298930389) (lf 136904298930389)) (node (lf 70926621024345) (lf 12617613372) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 123708011454623) (lf 1026904287253135384) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 1117019164512288870) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450662432) (lf 9371954901322555981888) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 115457138711704186634747998) (lf 6936696429023057936404) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204357) (lf 70927023808577) (lf 6936768486617095995412) (lf 1204357)) (node (lf 55528894341157) (lf 107214866432028) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 6420223625954293252120) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 9372081019704308629600) (lf 15369789603) (lf 15369789603))) (node (node (lf 148436083138566) (lf 3162395) (lf 127554087092256) (lf 148436083138566)) (node (lf 1342104577746755618) (lf 1026927928699289640) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7047159881) (lf 1035923578652311580) (lf 7047159881) (lf 7047159881)) (node (lf 15638241449) (lf 16577708126) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671546515) (lf 3522881) (lf 122058407919676) (lf 10671546515)) (node (lf 1466515) (lf 1008913530995081268) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 9371954882630858309662) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 792711609138413582) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 3424633) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 963886877818667092) (lf 1531963) (lf 1531963)) (node (lf 16846151899) (lf 1117002666804314156) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 129757271392350) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 141304358772929) (lf 1062968269248069652) (lf 2483101701)) (node (lf 1368103) (lf 136352529055772) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 7896107267041817853976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041039229092) (lf 135804182691928) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879424137) (lf 3227941) (lf 990888686051000356) (lf 11879424137)) (node (lf 25841409253391) (lf 109960491499564) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925327) (lf 1135009369000722460) (lf 1925327) (lf 1925327)) (node (lf 15906726117) (lf 9396355080) (lf 15906726117) (lf 15906726117))) (node (node (lf 84628054252200188107194376) (lf 3490133) (lf 8560262136579375169606) (lf 84628054252200188107194376)) (node (lf 9002857885867424759972) (lf 954870335869190202) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 7379508369780556333096) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121131093) (lf 10335911962) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 3441023) (lf 122606218043535) (lf 122606218043535)) (node (lf 9224227824150620029082) (lf 1026938372113596502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 7379562416274619760686) (lf 69825498701855) (lf 69825498701855)) (node (lf 1711438235534573628) (lf 93468018163726) (lf 1711438235534573628) (lf 1711438235534573628)))) (node (node (node (lf 10134560903) (lf 3293443) (lf 990885386844979226) (lf 10134560903)) (node (lf 57727112241161) (lf 954849991749959710) (lf 57727112241161) (lf 57727112241161)) (node (lf 7121298999747529801888) (lf 963857187447488540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 12013748250) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3408175) (lf 9445804912619148918820) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 810743599766863918) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1135030259721961500) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 84671522357256) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 119309428007049) (lf 3293535) (lf 127558247841886) (lf 119309428007049)) (node (lf 2023609) (lf 954868683447631936) (lf 2023609) (lf 2023609)) (node (lf 103972048137830297449857048) (lf 7896161319033439420456) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443547829) (lf 1153011673956614180) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528777241) (lf 837753102903230488) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 1135030264486920288) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265145767599913156766) (lf 9371846808334429126708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527037) (lf 1062977064938569742) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10268778631) (lf 3244303) (lf 90170691190816) (lf 10268778631)) (node (lf 101716168319113) (lf 107213658357800) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762355195910) (lf 1144006672784883740) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500738601) (lf 1112511165160472618) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136316053) (lf 3473719) (lf 8191201142220318539824) (lf 117110136316053)) (node (lf 106114751783081) (lf 1116999921649516590) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206549) (lf 963857187447603230) (lf 134705007206549) (lf 134705007206549)) (node (lf 130857723297968) (lf 990900778800037896) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 837756402512576650) (lf 3211625) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543145) (lf 954873081494143048) (lf 4362543145) (lf 4362543145)) (node (lf 136903762026649) (lf 864790088797028396) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643491687329514818043960) (lf 120959567757382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15101075617) (lf 1116999920173121560) (lf 15101075617) (lf 15101075617)) (node (lf 138551351550138) (lf 1144040762276560998) (lf 138551351550138) (lf 138551351550138)) (node (lf 123710025212065) (lf 8412679177889687191624) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358985951) (lf 8560009907512451268628) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1204359) (lf 70926889394241) (lf 8560136008302017871892) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 109964249595932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 9150341748868272947224) (lf 17114325179) (lf 17114325179)) (node (lf 8634112179769926238370) (lf 806234502379896840) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10671480967) (lf 3293467) (lf 990910676015448096) (lf 10671480967)) (node (lf 1053944579064422538) (lf 1134999474403246120) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12101532535098123534344) (lf 837768490630152220) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638012073) (lf 2023660) (lf 15638012073) (lf 15638012073))) (node (node (lf 14429642887) (lf 3227973) (lf 140750105870396) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 1035935128759353396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 810740295393443880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023635) (lf 738671712144752660) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615255) (lf 3539321) (lf 88521357615255) (lf 88521357615255)) (node (lf 94902964506261946789871642) (lf 1026937272601968724) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675162) (lf 1117009263874179116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 5903624714399380570126) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 303109) (lf 17249050849) (lf 8560289130689348747284) (lf 303109)) (node (lf 11342766243) (lf 139651063988252) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421873) (lf 9371846792941266337816) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008067021611172) (lf 12013649934) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 87970460827784) (lf 3408169) (lf 8781496945983028166692) (lf 87970460827784)) (node (lf 91277957943850287122169894) (lf 123154631229484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925339) (lf 1144019866924613660) (lf 1925339) (lf 1925339)) (node (lf 138554371817700) (lf 78074452492296) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954929289) (lf 3424599) (lf 8781695123058330501190) (lf 88520954929289)) (node (lf 516153) (lf 1008913531397734458) (lf 516153) (lf 516153)) (node (lf 53332287332425) (lf 7379562412976084877352) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566517) (lf 891800696545394720) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 83572212072472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 1117010368419266646) (lf 35738222026805) (lf 35738222026805)) (node (lf 1576329145255452702) (lf 8265042160611307880494) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304224768221) (lf 8560081961807954444302) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8560081968405024210970) (lf 11208351879)) (node (lf 57727649128457) (lf 1008893187278503966) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 1144001175226662940) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394278) (lf 765699901006102560) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 29139004497941) (lf 3211569) (lf 103365502009386) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 900815592314437678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1135032458745249820) (lf 14430134419) (lf 14430134419)) (node (lf 16040960233) (lf 990879888078798856) (lf 16040960233) (lf 16040960233))) (node (node (lf 7969822186296669536392) (lf 3440993) (lf 130857453863016) (lf 7969822186296669536392)) (node (lf 1564839) (lf 1008911878976176192) (lf 1564839) (lf 1564839)) (node (lf 119311441764505) (lf 9150548923247225389096) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040503) (lf 129753781731370) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 900803497686532120) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33538661785629) (lf 1035953271707844708) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371950412022486253726) (lf 9371846811632964010042) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445872513900345131196) (lf 6936669407425293664276) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92919001325701) (lf 3178773) (lf 93469226123296) (lf 92919001325701)) (node (lf 6789194545579406164104) (lf 837761898996252712) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489772093634) (lf 105557411594268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282128667113555558440) (lf 1112507867028193328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 954862087250813074) (lf 3391803) (lf 14765391920) (lf 954862087250813074)) (node (lf 12953460911) (lf 1144021519413788718) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364884) (lf 1144001175226777630) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007733) (lf 14765064200) (lf 1007733) (lf 1007733))) (node (node (lf 8043618172539877081226) (lf 3211631) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 1008916277022687304) (lf 8120639529) (lf 8120639529)) (node (lf 136903761928345) (lf 864793387331960876) (lf 136903761928345) (lf 136903761928345)) (node (lf 136905641238745) (lf 14899314782) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11208532131) (lf 1144021517937393688) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 1144050657881211000) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474265) (lf 9371954905720602493000) (lf 141302345474265) (lf 141302345474265)) (node (lf 140204578824415) (lf 6493992585651732906004) (lf 140204578824415) (lf 140204578824415)))))) (node (node (node (node (node (lf 286725) (lf 9445881518900173848766) (lf 8191093040436098662420) (lf 286725)) (node (lf 15235113123) (lf 9328492572) (lf 15235113123) (lf 15235113123)) (node (lf 4228341791) (lf 83565836730392) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976714764448) (lf 9298194951023394340936) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7379454317793297612932) (lf 3326229) (lf 8781415878990712094752) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 954855489308098600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 136347495268380) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 1112511166368432188) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2080579607) (lf 3178813) (lf 140749300564016) (lf 2080579607)) (node (lf 1581233) (lf 900818890849321012) (lf 1581233) (lf 1581233)) (node (lf 103367511432038939215151174) (lf 8412553054010376405022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007699) (lf 140746616209416) (lf 1007699) (lf 1007699))) (node (node (lf 10478020867438799962132) (lf 3482023) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 16711622837) (lf 1035937878545055816) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 1116994970222805036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9445854497302812360920) (lf 120960775716952) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597579) (lf 141304359002337) (lf 118757188632596) (lf 1597579)) (node (lf 125906229436549) (lf 123154631229468) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862583841) (lf 900803493190008856) (lf 70922862583841) (lf 70922862583841)) (node (lf 130307766132963) (lf 1044933528968298504) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9597722761) (lf 3490079) (lf 1062977066146529312) (lf 9597722761)) (node (lf 33538124898341) (lf 107214061027372) (lf 33538124898341) (lf 33538124898341)) (node (lf 127557845983430) (lf 1144013269854748700) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846266603) (lf 1044953867785797683) (lf 16846266603) (lf 16846266603))) (node (node (lf 48929945329673) (lf 3211591) (lf 14765572166) (lf 48929945329673)) (node (lf 101716973625493) (lf 1144013270727770164) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1026913080728453160) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 120956212314132) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326807) (lf 3416479) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399583387) (lf 1117009268907638868) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155924) (lf 1144031961552699436) (lf 123160135155924) (lf 123160135155924)) (node (lf 16846250171) (lf 7969687072256372719630) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 141303956119745) (lf 87971265249306) (lf 11074117765)) (node (lf 15503515811) (lf 810734803673841694) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 9150593950447406153752) (lf 141300197728441) (lf 141300197728441)) (node (lf 108203214755541699262988326) (lf 738671710735466516) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1204243) (lf 3162411) (lf 122056797306916) (lf 1204243)) (node (lf 96218744414351) (lf 126456924258348) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714439) (lf 1135017065582231580) (lf 16040714439) (lf 16040714439)) (node (lf 201219084509230) (lf 81372987424776) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 119307817394325) (lf 3227993) (lf 130856380121176) (lf 119307817394325)) (node (lf 319511) (lf 1116999922454822970) (lf 319511) (lf 319511)) (node (lf 66526426865689) (lf 7896107275837910876200) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114405) (lf 129753110642720) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022470681) (lf 878294296514854936) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504349) (lf 1026943869671735392) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 7084387492795500675124) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 14765113358) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541666164743) (lf 3211529) (lf 14765211674) (lf 22541666164743)) (node (lf 89464347826477860678582280) (lf 1116979578335592478) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 696393) (lf 900812289282998300) (lf 696393) (lf 696393)) (node (lf 66527500755045) (lf 1112511164489383968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 14765342762) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 1008901983371526190) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 756691601769955358) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248936113) (lf 8560027915313891016712) (lf 17248936113) (lf 17248936113))) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 1062977069904625752) (lf 10404224882845128286226)) (node (lf 2023575) (lf 1035935129564659776) (lf 2023575) (lf 2023575)) (node (lf 119311441666201) (lf 9150611973642008690728) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023655) (lf 999895883695505456) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954585) (lf 963877532842246168) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 1144039659006836836) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010280481) (lf 9371846814931498893376) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023726687) (lf 6051252713483388846100) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1161947396767268868) (lf 70927023841377) (lf 93468420816916) (lf 1161947396767268868)) (node (lf 29140078370853) (lf 98965375057948) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 1026904284635299864) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 9150621006130030886998) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3473689) (lf 108862389141536) (lf 1400971)) (node (lf 10994520702001000833058) (lf 1008898684836642856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 57730333745223) (lf 900815587817930780) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 1802419) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671562903) (lf 3440961) (lf 990900782289698876) (lf 10671562903)) (node (lf 1482931) (lf 963869285632622644) (lf 1482931) (lf 1482931)) (node (lf 122610110882003) (lf 9150485867354883948574) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 8560289124092278980616) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 3252619) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 1135017070347386952) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 1135012667535654956) (lf 16846135515) (lf 16846135515)) (node (lf 9445854497302006923448) (lf 15839494284) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 7158066364012550996100) (lf 141304358969537) (lf 15838904340) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 126453166161948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862469153) (lf 7822284261949826400280) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307766132901) (lf 135801498337328) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879440521) (lf 3277089) (lf 93469494558756) (lf 11879440521)) (node (lf 61026184060971) (lf 107214866432044) (lf 61026184060971) (lf 61026184060971)) (node (lf 127557845983368) (lf 1008908577555300380) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943787) (lf 666609719791747080) (lf 16040943787) (lf 16040943787))) (node (node (lf 84628054252200188107210772) (lf 3342663) (lf 130855172161606) (lf 84628054252200188107210772)) (node (lf 134702859460757) (lf 900822189384204346) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603545) (lf 7379481348182792060968) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007157) (lf 738675010679635994) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 3359103) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001260044443) (lf 1144030866671910996) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 1135043453861691436) (lf 1826911) (lf 1826911)) (node (lf 1711438235534573684) (lf 90169483231246) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 6494019610548032061466) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 878307491057238046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 783713199668314140) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108608643239) (lf 16577101844) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161191059) (lf 3309867) (lf 140748495257636) (lf 14161191059)) (node (lf 131403384971407) (lf 138551552344108) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040714383) (lf 1008923970718318620) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715631349897) (lf 3211615) (lf 1933532) (lf 101715631349897)) (node (lf 1564857) (lf 1144021520219095098) (lf 1564857) (lf 1564857)) (node (lf 66526426767385) (lf 9150485872852442087464) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549845) (lf 120957286055972) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793625) (lf 878297595049787416) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 1117015862219309152) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 9298023803242437673012) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 130851414065166) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9740205152082650513412) (lf 3326217) (lf 130852219371546) (lf 9740205152082650513412)) (node (lf 128104447402121) (lf 1144001176099864606) (lf 128104447402121) (lf 128104447402121)) (node (lf 1459221260487163908) (lf 1035920280117379100) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66527500754985) (lf 135804451323940) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190675) (lf 3359031) (lf 130853293113386) (lf 99516071190675)) (node (lf 1369129474381430828) (lf 1035923581135798318) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007239381) (lf 810734797835304990) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248886961) (lf 990888684171952136) (lf 17248886961) (lf 17248886961))) (node (node (lf 1270046982769172498) (lf 3457383) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 3825639465) (lf 1135014321366990912) (lf 3825639465) (lf 3825639465)) (node (lf 123709622493337) (lf 9372080988917983051816) (lf 123709622493337) (lf 123709622493337)) (node (lf 113643749955258445950943320) (lf 120958896668732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12953329817) (lf 1026927927625547800) (lf 12953329817) (lf 12953329817)) (node (lf 105565801365684) (lf 1135033559263707238) (lf 105565801365684) (lf 105565801365684)) (node (lf 1585337444088872992) (lf 9298113886230101524552) (lf 1585337444088872992) (lf 1585337444088872992)) (node (lf 115457138711704186634747966) (lf 87970862596116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 96766955749396) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 105562444922908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7084306412609045069848) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 9150621013826612281444) (lf 15772475619) (lf 15772475619))) (node (node (lf 148437156880390) (lf 3195163) (lf 15839002656) (lf 148437156880390)) (node (lf 1342104577880973346) (lf 1035920282600914984) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 5973286921) (lf 1116988373152940060) (lf 5973286921) (lf 5973286921)) (node (lf 136904835899561) (lf 15570722920) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429642899) (lf 3547567) (lf 127555966140476) (lf 14429642899)) (node (lf 1482805) (lf 1026919680415924276) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 9298185920734395400222) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 9530605582) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 3449251) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064422427) (lf 963886881576763476) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070875) (lf 1135017065582231596) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 1153049057351958632) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 73733) (lf 17249050873) (lf 8781623037976501747732) (lf 73733)) (node (lf 3154452519) (lf 138547794247708) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288176160) (lf 8265042148516679974936) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1062977070778040484) (lf 16577691788) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879587981) (lf 3260709) (lf 103365099356196) (lf 11879587981)) (node (lf 61026049810447) (lf 109964249595948) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695883) (lf 1144016568389681180) (lf 1695883) (lf 1695883)) (node (lf 16980484331) (lf 120955675410440) (lf 16980484331) (lf 16980484331))) (node (node (lf 88520954929301) (lf 3539285) (lf 8781623065464292442182) (lf 88520954929301)) (node (lf 9002857885867424759956) (lf 963872584167505978) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 8264952085320225423400) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131061) (lf 120956614967322) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 3506559) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224218816401005428890) (lf 1026938375871692886) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418591) (lf 7822284274044454305838) (lf 69825364418591) (lf 69825364418591)) (node (lf 1711436586065756220) (lf 9445498655749859262478) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8781415875692177211418) (lf 11208302727)) (node (lf 26940786647049) (lf 954870333990141982) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 1008893184392282140) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 16577151002) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3440943) (lf 6936768498711723900970) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 837765197531136046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1144037459110920220) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 8559982879317617229832) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 15839510622) (lf 6789122479188201341064)) (node (lf 1564851) (lf 954870336271843392) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 8265096200508301541416) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443416757) (lf 846770197829746730) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293661) (lf 878304192119652376) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221912093) (lf 1144037459983581280) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194654) (lf 9371972909123995729972) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664395965) (lf 5903651739295679725588) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 92919001325703) (lf 3260687) (lf 8191093047033168429088) (lf 92919001325703)) (node (lf 128104447385737) (lf 783718703467708456) (lf 128104447385737) (lf 128104447385737)) (node (lf 1468229558448218118) (lf 95660598984732) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 57731139051561) (lf 1112492473865175088) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136283269) (lf 3506487) (lf 108863462883376) (lf 117110136283269)) (node (lf 11879702697) (lf 1135002772938129454) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716114) (lf 1008893184392396830) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140753462198448) (lf 8191246156226359771144) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 981871590588432522) (lf 3228009) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362543129) (lf 954873085252239432) (lf 4362543129) (lf 4362543129)) (node (lf 136904298930377) (lf 1008905279020367916) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643749955258445145505848) (lf 1044943974597197894) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1008911880453079192) (lf 1134990678310223896) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 138551150198964) (lf 1135043454868357240) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345490649) (lf 9150548940839411433544) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358985919) (lf 1062937482922033172) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335431) (lf 70926620958785) (lf 108861583835156) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 116557561364508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 9371702677753190219800) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 792708304630841352) (lf 1876069) (lf 1876069))) (node (node (lf 11745353871) (lf 3490077) (lf 8191327234213792120864) (lf 11745353871)) (node (lf 1053944578863022218) (lf 1135014319756378152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906183) (lf 864790088797028380) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 15973376110) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7895918115861830975622) (lf 3260741) (lf 990910677894496316) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 1116991672963498036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 837761893560320040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 792714907673296916) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615247) (lf 3187075) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 1026937276360065108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890978005) (lf 1135023662652096556) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 6272559595874242691086) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 9463472261) (lf 17249050817) (lf 1062977065341222932) (lf 9463472261)) (node (lf 11745435815) (lf 756691608145297438) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 8265096191712208519192) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 16577052686) (lf 1892455) (lf 1892455))) (node (node (lf 96766553849992) (lf 3424553) (lf 108862657576996) (lf 96766553849992)) (node (lf 97318524510375) (lf 123158389325868) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794187) (lf 1008916274136809500) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 8559928836122088685576) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394327) (lf 3473751) (lf 14765719640) (lf 119307817394327)) (node (lf 466967) (lf 1026922978950807610) (lf 466967) (lf 466967)) (node (lf 66526963769429) (lf 8265006128515753967656) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564565) (lf 10738565152) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 107212584484888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026797) (lf 1135024763170685014) (lf 35738222026797) (lf 35738222026797)) (node (lf 12913288357932668993566) (lf 8412616113201252728878) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 141304224768189) (lf 103363622961166) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 103364428267546) (lf 13355835527)) (node (lf 57728185999369) (lf 1008913529518686238) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602263833815416992) (lf 92361929850908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 792721498770374688) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190542357) (lf 3244337) (lf 1062952877561446442) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 900827139535339566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1117019159478976540) (lf 14698569875) (lf 14698569875)) (node (lf 17248936173) (lf 7305649318299359805448) (lf 17248936173) (lf 17248936173))) (node (node (lf 7969822190145161576584) (lf 3490145) (lf 15973843054) (lf 7969822190145161576584)) (node (lf 1564823) (lf 1008913531800387648) (lf 1564823) (lf 1564823)) (node (lf 123709622509769) (lf 9150593959243499175976) (lf 123709622509769) (lf 123709622509769)) (node (lf 974951) (lf 1153014972491497514) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225564) (lf 900827138058944536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 1117018061242564708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 9298185936127558189114) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 84672327663636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11342651529) (lf 3195157) (lf 7969759139746015428640) (lf 11342651529)) (node (lf 8560118009301034123428) (lf 864783496760524840) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7896134315035445444742) (lf 109955994976284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 12617932860) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7822230218758660702340) (lf 3440955) (lf 122057602613296) (lf 7822230218758660702340)) (node (lf 1450159) (lf 837768496066019380) (lf 1450159) (lf 1450159)) (node (lf 1098999269854716052) (lf 7379481342685233922078) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 958563) (lf 122054918258696) (lf 958563) (lf 958563))) (node (node (lf 18143888236565) (lf 3244399) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 1008916280780783688) (lf 8120639513) (lf 8120639513)) (node (lf 9150593986187843240136) (lf 900822184887795756) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 136905641107641) (lf 15570403432) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11476967587) (lf 86870746972188) (lf 11476967587) (lf 11476967587)) (node (lf 4362592303) (lf 1144052853146370172) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961569) (lf 8486529204579442917448) (lf 123709890961569) (lf 123709890961569)) (node (lf 140203773386943) (lf 6936714443421567451156) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 155655) (lf 9408965512754617893054) (lf 8560027921910960783380) (lf 155655)) (node (lf 8338730055520019054755) (lf 13086588956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 810731499300290584) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 9371981927318366765128) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 3375385) (lf 96767761055776) (lf 1155211)) (node (lf 1400875) (lf 954870334661230632) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 138546786959388) (lf 5973286983) (lf 5973286983)) (node (lf 16712016103) (lf 13289021510) (lf 16712016103) (lf 16712016103))) (node (node (lf 5838675991) (lf 3350935) (lf 1044956071641022512) (lf 5838675991)) (node (lf 1466419) (lf 900827139937992756) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8265006123018195828766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 990910674404835336) (lf 811091) (lf 811091))) (node (node (lf 1279055281669775386) (lf 3359091) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12953526441) (lf 1117002668079775816) (lf 12953526441) (lf 12953526441)) (node (lf 9150593986187708924056) (lf 1135009369000722476) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445854497302812360888) (lf 1153040261258936408) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335443) (lf 141304359002305) (lf 14765162516) (lf 1335443)) (node (lf 810740302977712260) (lf 123158389325852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738221944865) (lf 1143997876691894296) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474425509) (lf 1112516660436992008) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10805698701) (lf 3178785) (lf 6494019616045590200356) (lf 10805698701)) (node (lf 33538393350181) (lf 98965375057964) (lf 33538393350181) (lf 33538393350181)) (node (lf 118760746303624) (lf 864793387331960860) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726059) (lf 1112516665805701208) (lf 15906726059) (lf 15906726059))) (node (node (lf 48930482233353) (lf 3227975) (lf 122059079008326) (lf 48930482233353)) (node (lf 134702591025301) (lf 1144021519816441908) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1134999473395957800) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859763) (lf 999880490532716564) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282383) (lf 3441021) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393259) (lf 1135023663659057236) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553499295962) (lf 1144037459110920236) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846119099) (lf 990876589946519566) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 17248821441) (lf 7969714100451206758426) (lf 11074183301)) (node (lf 11745419399) (lf 837756401438113822) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 9371954879332323426328) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118569510) (lf 806237801720135700) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812111379) (lf 3195179) (lf 127554355527716) (lf 1812111379)) (node (lf 131403384971431) (lf 136348770959404) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893165199) (lf 1144024264971190300) (lf 13893165199) (lf 13893165199)) (node (lf 1648386740300070958) (lf 7969660047360073564168) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 101715094446217) (lf 3277145) (lf 140751984918616) (lf 101715094446217)) (node (lf 974871) (lf 1135009370007896122) (lf 974871) (lf 974871)) (node (lf 66526963769417) (lf 8265042157312772997160) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114389) (lf 1071944681640542240) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342749213) (lf 83572212203544) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 1026943873429831776) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 7379535397975390371892) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719069) (lf 122055320911886) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 122056126218266) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 1116999920575774750) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 827465) (lf 954855485616750620) (lf 827465) (lf 827465)) (node (lf 57731273498697) (lf 1071944679626792992) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980840616371656237074) (lf 3473717) (lf 122057199960106) (lf 83418980840616371656237074)) (node (lf 35737416605737) (lf 1008913530592428078) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237843) (lf 6862945487022662680606) (lf 121510599237843) (lf 121510599237843)) (node (lf 17248919785) (lf 93467615510536) (lf 17248919785) (lf 17248919785))) (node (node (lf 1270031589472165906) (lf 3359079) (lf 1062977070307278942) (lf 1270031589472165906)) (node (lf 9076653869361316282518) (lf 1116998270033264704) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136903762043033) (lf 9150620980841263448104) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023639) (lf 129754184384560) (lf 2023639) (lf 2023639))) (node (node (lf 12953329823) (lf 1008889888743620632) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472891) (lf 1144039662764933220) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088922200) (lf 9150593972437638709312) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 70927023726655) (lf 6272613642368306118676) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1106053) (lf 70927023841345) (lf 990885386442326036) (lf 1106053)) (node (lf 55528357437477) (lf 107214463729692) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 1143997876691763224) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 9298276029010826690656) (lf 6913040483) (lf 6913040483))) (node (node (lf 9463480452) (lf 3490073) (lf 118757993938976) (lf 9463480452)) (node (lf 1342097980676988962) (lf 1008913530189774888) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 48933166964745) (lf 954858784151683100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016101) (lf 2023644) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893319) (lf 3473729) (lf 118759872987196) (lf 10268893319)) (node (lf 1532083) (lf 963877534721294388) (lf 1532083) (lf 1532083)) (node (lf 119311441748167) (lf 9371846796239801221150) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 738668413609869326) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165851) (lf 3375481) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 1144024265844047944) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 954873077803057196) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 140752253452416) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 17249067233) (lf 130851816718356) (lf 1089541)) (node (lf 1026919682161262724) (lf 126456924258332) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 96716463925156082222497824) (lf 9371810764144247308312) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134706081079461) (lf 1466508) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11879587983) (lf 3178789) (lf 9445498667844487168036) (lf 11879587983)) (node (lf 26941189316623) (lf 105562444922924) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 1026922976333217820) (lf 1695939) (lf 1695939)) (node (lf 15772442795) (lf 693631317556019208) (lf 15772442795) (lf 15772442795))) (node (node (lf 84628054252196339615170568) (lf 3490121) (lf 140750776959046) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 900827140340645946) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 8412499016312405999656) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389599349) (lf 792718206208180250) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 3383707) (lf 105014032031887) (lf 105014032031887)) (node (lf 7010609527555859234970) (lf 1008923973604081750) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 69825498701911) (lf 1144050653250650156) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020102025499227619388) (lf 1062939681542668302) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4764852231) (lf 3227907) (lf 6936741468317866606618) (lf 4764852231)) (node (lf 1384489) (lf 900806796221415454) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 810734797835190300) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 1044916485397217300) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3326251) (lf 1044956070835716132) (lf 10403111059)) (node (lf 131403384938639) (lf 139647305891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770998018190) (lf 1144031961552699420) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718383) (lf 8781316786604770230280) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307817394313) (lf 3244383) (lf 15973711982) (lf 119307817394313)) (node (lf 1515687) (lf 900825487919087680) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297584173128) (lf 9298059825442386935848) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980549813) (lf 1044925282899525668) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293663) (lf 810731505138958360) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 1117015865977405536) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699514015) (lf 9371810779537410097204) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304224522429) (lf 140747018862606) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9740205152083657170950) (lf 3162383) (lf 8191327230915257237530) (lf 9740205152083657170950)) (node (lf 97318121808009) (lf 1144021518340046878) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 1116985074618007580) (lf 1630279) (lf 1630279)) (node (lf 57731273269289) (lf 1112511164757819428) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117110136283283) (lf 3408183) (lf 140748897910826) (lf 117110136283283)) (node (lf 1369129474381430824) (lf 1035935128356700206) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510599237781) (lf 864777994169057310) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753462198504) (lf 103363220307976) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 102815008776339) (lf 3539303) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639449) (lf 1144019867797536832) (lf 3825639449) (lf 3825639449)) (node (lf 136903762026697) (lf 810743593928343596) (lf 136903762026697) (lf 136903762026697)) (node (lf 113643749955258445950943288) (lf 129754989690940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15100813465) (lf 1035911486507892760) (lf 15100813465) (lf 15100813465)) (node (lf 1135012671898730676) (lf 1135033563021803622) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025212121) (lf 9371900862525073948744) (lf 123710025212121) (lf 123710025212121)) (node (lf 115457138711704186634616894) (lf 990879888884105236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1597573) (lf 70926889590881) (lf 103364025614356) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 107215269134364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 7379454317788934766616) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 666607519627640840) (lf 15504007331) (lf 15504007331))) (node (node (lf 148437157003279) (lf 3244315) (lf 130852622024736) (lf 148437157003279)) (node (lf 837765199679471754) (lf 1116985075893731368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7047028745) (lf 1135002771930857500) (lf 7047028745) (lf 7047028745)) (node (lf 16712016073) (lf 16577790056) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671546503) (lf 3178821) (lf 15839232060) (lf 10671546503)) (node (lf 33538661720085) (lf 1026927929504596020) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 9371981904228622581790) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 129751902683150) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614550798358) (lf 3473785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576050203) (lf 1008922874092453972) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569883) (lf 1144024264971190316) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 140753327194240) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 141304224751841) (lf 999920073488187412) (lf 2483200005)) (node (lf 6912548903) (lf 138551552344092) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 8412616101106624823320) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099005867797004452) (lf 135805256433768) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 11879587977) (lf 3309861) (lf 990895283120865316) (lf 11879587977)) (node (lf 61026049777679) (lf 116557561364524) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794243) (lf 954868679756480540) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 1044912088491556872) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84122774184073) (lf 3359063) (lf 1044956073117417542) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 963877535123947578) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106505241) (lf 9297969753449839362088) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389566565) (lf 129752707989530) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 3539327) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227823600260169882) (lf 1035945571368353878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145255452758) (lf 7822320302841473335342) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1711438235534524476) (lf 6936768483318561112078) (lf 1711438235534524476) (lf 1711438235534524476)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 9445498662346929029146) (lf 13355786375)) (node (lf 57727649128485) (lf 963857191004717086) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545760) (lf 1026907583170199580) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 1112511164086730778) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1220629) (lf 3457327) (lf 96768432144426) (lf 1220629)) (node (lf 8781442908838841073806) (lf 864786795295408174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 1035953265466703900) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 87970057289736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 130856782774366) (lf 7969714099905612644488)) (node (lf 1466535) (lf 963875882702389312) (lf 1466535) (lf 1466535)) (node (lf 119311441764553) (lf 9150539916047970631720) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298276040562678857908) (lf 11409653802) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53330676293657) (lf 864774700667502616) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311917) (lf 1144037463741677664) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 9298023806540972556346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104127525053) (lf 6051225691885624573972) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 110511187370119) (lf 3293455) (lf 1062939682750627872) (lf 110511187370119)) (node (lf 128104984289417) (lf 810740301231980584) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 98959536521244) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 12013928496) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 810731505810817156) (lf 3522871) (lf 8560181059691454447664) (lf 810731505810817156)) (node (lf 11879702697) (lf 1135014320159031342) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217428) (lf 1116979577059901470) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753462165680) (lf 8560181037701221892104) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 981886983952621706) (lf 3309929) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8120705081) (lf 963880280748900424) (lf 8120705081) (lf 8120705081)) (node (lf 123709622395033) (lf 1135006070465789996) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303956283625) (lf 14496661592) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1335331) (lf 1135014318682636312) (lf 1335331) (lf 1335331)) (node (lf 138551351550132) (lf 1135043458626453624) (lf 138551351550132) (lf 138551351550132)) (node (lf 123710025179297) (lf 9371909869724328706120) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358887647) (lf 8781370836397368541204) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597575) (lf 14167680482238152835136) (lf 990900779605344276) (lf 1597575)) (node (lf 99517145063587) (lf 116561319460892) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 783709901133545496) (lf 17114325167) (lf 17114325167)) (node (lf 7047258211) (lf 891787497708085256) (lf 7047258211) (lf 7047258211))) (node (node (lf 13892837519) (lf 3359007) (lf 1062968270053376032) (lf 13892837519)) (node (lf 8633913991695749628042) (lf 1144006673658003496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125705) (lf 900818886352863260) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150634525732254580904) (lf 17181335680) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1253401) (lf 3293509) (lf 8191327249606954909756) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 1116999922052169780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 864783491727196200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056419) (lf 846758103201841172) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 3219847) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 1035944471856726100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 1144030862041055276) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816747) (lf 81373390077966) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000343173) (lf 141304224555201) (lf 6272613645666841002010) (lf 10000343173)) (node (lf 11342766215) (lf 878294296917508126) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 9371900836136794882072) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029942616135) (lf 1112516660839645198) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 96767761825932) (lf 3457321) (lf 8781541981979301953572) (lf 96767761825932)) (node (lf 105015240155307) (lf 125353654517804) (lf 105015240155307) (lf 105015240155307)) (node (lf 1925259) (lf 1026930672914726940) (lf 1925259) (lf 1925259)) (node (lf 69826438291503) (lf 5682263782215928414216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119307280507017) (lf 3490135) (lf 122060286967896) (lf 119307280507017)) (node (lf 417815) (lf 1026927929907249210) (lf 417815) (lf 417815)) (node (lf 53332287332377) (lf 9150449844055423057960) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852564533) (lf 120957017620512) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 711652313336627224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026781) (lf 1135024766928781398) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 9150485876150976970798) (lf 140202833862875) (lf 140202833862875)) (node (lf 139105067180253) (lf 108861181181966) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8191201130125690634266) (lf 13355901063)) (node (lf 89462576903014139050622984) (lf 1026907585788018718) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630403) (lf 783718697226534940) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 846775146974248992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 3309873) (lf 108863060230186) (lf 46732801155093)) (node (lf 1450033) (lf 954858787842981934) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1135043453861691420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040960177) (lf 90169080578056) (lf 16040960177) (lf 16040960177))) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 140753461313646) (lf 7969822190145161560200)) (node (lf 2023615) (lf 1026926277485690944) (lf 2023615) (lf 2023615)) (node (lf 136904298930391) (lf 9298167911833444024360) (lf 136904298930391) (lf 136904298930391)) (node (lf 974935) (lf 846773496364630064) (lf 974935) (lf 974935))) (node (node (lf 10625756967207516209176) (lf 954846693215076376) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810909) (lf 1117018065000661092) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329689) (lf 8412616123096857378880) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445872513899808129212) (lf 990876590349172756) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13490135177) (lf 3227925) (lf 990885387247632416) (lf 13490135177)) (node (lf 8560081976655523119240) (lf 878307491728326696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 116553870049308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 16577429564) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 954862087049461892) (lf 3473723) (lf 127555160834096) (lf 954862087049461892)) (node (lf 12953460905) (lf 878304193998700596) (lf 12953460905) (lf 12953460905)) (node (lf 1761367) (lf 8412526032412612132894) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 127552476479496) (lf 958547) (lf 958547))) (node (node (lf 33537319477275) (lf 3285391) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 1026930675532202056) (lf 12953526453) (lf 12953526453)) (node (lf 8265118743802991411352) (lf 954865381221548076) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141303956185305) (lf 1933452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15235063971) (lf 107212987154460) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 1144052856904466556) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 9150611991234194735176) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106334) (lf 90169885884436) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p43794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afa920c4a3247f053c042523d81b63ff291dc089010e02ea91cc085017548de0448087017d48be08e8366a40309341b351fb8042004407c5023810e3ab2757c17d1d5d23062389022893748048fd88c10dc6126a8fac85d111d3ac60428eb091830b7c3318af114ea1a3c343869715da0c14460837315ad2306574860f14ea08dc3ae8adb00220064551820f04c222e443089670c8a11c45718567010a272c03391f48937480416f8663011a022c044808709362a5c11a88c1170e128c3488bdd060a02ec5638b670386083c1b983fd04c222f442c890d085e0ee41eb83bd245b2fd48f38b42a45717340e052238aca15dc908cbcd097a12d45b384fd10361d8c91548c18dd22a5c33184b500320044242922d0d0611fc5f4922f244602143ae823505be022c1828ac716ce0dcc1fe8265117222f4430885911a223e44b3890d11822ee423886470c8a1afc3818bf9230e2d0c187921091832d9c16f87670ac22f3427e881b102a2fd43cb874b0ffe23042e6842f039e2992917c08d0112122c86f8fbf056a44b2916c485152e008c00c80110d3e2f743b2846917460c141158ac7041e48b404289f11d63019c758522d96ce12f425a855b0ada2f3427e881b24572fd43cb87ff100210842e95225861e1d8c3d1872a893712d400c868f0d0e1a5c23f849b15222a04912857308d22a12912ca81010e006400880852446122c7b8449b8032480434b80112456126c912492f838602ea460c3b9011a022c8f387db0f2e2d2c1de8ace893748ac11a8687004a1a3c3bd82df0cc612f401085250ace15cc2bc84df245a0c14917837304ca230442e892f093548be5af846916a548b601284bf00461a1c347861b0d2e1d8491b522b846a1a5c3438025097e008c347861b0dd21dec3c187610cc612f4010922b245a159c2b9857909be48bc91bcb7b246e0c145a75237903620545c58b8f0f2e200491ac3550e5548be03182df097a0224043802300220c1405d822b038605142d28337246648bc1b68373160148be11a922f04c148ce919820f041a2c52919cabf04222a9a918cb5f041e2aba917c8b9117a218442c8967121a48bc5b18b5f16ae0b663ae860f05b148be1fe842f07720cc43ef922f1596206c55d522f879e0f5c590522d85be276c4f589ef0c1e1d7418289c713ae083c1b98261117221844b3848b0c8948ae031823505be0224043802300220de40338b7f060a02ec1158ab3169e070c10783fd04c222f442c890d085e0ee41e78b0524530c341994337861a0cda913c4bd0b4948960429223811a02247818ebb056a3b9a910ca9b14fa206c546521f93ce27d440d89d68937126c90f847117b211a45cf521f976611a45c9521d8032004490dc149010948660438f66a42f2fd45fc880f16cd4856201921385121e4c1cec30b073948463d19180a41f206c5fa51fba3f64802906c0630179482e04280bca40f0224043920701794806044808700320044900920524130214903c14f017d48160449203810e02f2900c089010e128c05e51ff92ce26bc44351fb8dc647ea8fec20f04c147ee046808905fa0b5a8fcc9af126d47de3cb8800a3eb021c7594eb1810e3ac216cc4710c890b5e16b835b05b147ce35391f1811a07f414c51eba3d603928f7c38d0222056a8f6c1fb049947ae48e888192fe22028f4c4d309f11f862c7817486630c3419847df8fc21c3c3ef51e7861e1e741da51e58ece0444269851c9aab1d843a28d5a9a830c3c1d74d3f87fa10dc1a4863ba332242231ac7611aa911763b282450c2e196a0afc6350e2218ea0abc15f06a2055a22cc45d069a116269ecd411a7a204469f51e3871a05741b08280a3c30d341ad8280a3bf1d4431851dd9066105440151db871a0a0a8ecc51108f925de48f867b10ab21544bb491b931a246a8ebc35b08a947563af850aa3a70e2c3c651d1932a23c223fc45f08fd473e3b091cd871e1e3227ecbf9179a20545b344f789ee1c4c27e51cb8e1e1c8427a48d7930a235a6aec38d02220572142c2410cbd09fe13f834f0509356e1c7878a8217043408585d3097a00b26acc0f309f1355e1c8878c9aab0e443c54d539aa6356c6ae85271aad354e6a98d590a5635526a9c5310a7a354a8e4c249238f184432d51c58e8a1e128e1ca810cda2e0a561cac30cda29c28d4c491235147064ce88c4a37f013c04951bd8066096403648cd90aa23328ddc6a1098146e648f88b792aa22da8dbd18d051d231e4cf88c6a36b012c04a51b3809e46c61588094a35f02548c6d18d118d46b62ca84c0a35700ec12a848b2353013403651a7855a0a3a8d2c7430f11468e01d82570c4208628d0c38908b5467e3858939233b26944c44923933a248a8cdc34911c246664d788eca32f013c04a518388421e5c8c15195933a21ba8c9c13b06cd46464ce8892a31f22548c6c99f10e122ce4c688b2a3170cf41a18432a3131ce43d8495d92be25728c3c3fb06160a241de839ca30b134428351838ec6171c412880287370c2c14483bd073546063b1841b076e200414386bd057545fe20d87a3076545f626680a2a2f70ffc0e78436a2f30e240f6815ca2ef092433051758482196a8b9c56522d945c628d85230222161a8b7c36b0612084c1e7831aa2db044428e4e0d8eba1d7c706516b86d60eec21851698c1e190a3b6c7590ed9) (q (ReplayFast.packedGroup 6 0x3b364868a97932a22f21a3c7610f0e0e141c88351069a022c0448021002203f42bf834716222e5c4f38b7b01be04140338ecd152e296a1a3c7610f0e0e442bf838507160d441a6808b011249e41a38b01139e20540828b25245629121a3c01100421d843c38385072203f41c58351069a022c044834716a6275c5a780df020a019c9408a4a952f499c0e04347802200843b08787070a0e4407e8347068a0d0c1a8834d0116022440a9273020a2a5c529922b175549ce40a839106d20d341a58761011a022c93989db13f219bc3cb83b71002200c4e986bd0d9e14342e689cb0e5626fc1dd82e50c1a073c217864312124a0e4d78966952f022c044810501be2a5c5c78a6d00ce4a060e08ecd24cf14449334a978f2e200440185cd149e2a5c3658a62a4f3008400880fd097a022c044921f0b46041493b927f01be49e45b58a69102a07042e68bfca4f3206c93c8b4ea4ff2e9c40d8b52a4ef2c8440d8b009c8b142c24d84bd003200443a287430e8e1d247228b0d162a158c2af8567010a2c142d189cf00ce19d47854e4580461d240088745045a1d1c3a1850b093612f401080191c8a158c2af8567010a168c07e927724fb277c5cd8b730422019c93dc6751dc949de93b821113d62dfc06f927980ce3b2293bd26113d6276c33a90cea4c3037c801522193f220344fa519f8046006440088030d9e1b2c28992009c8b008c3a480110e8a08b43a387430e1e1d84285849b097a2ecc5de82111c8a2ebc2d1881b101a2d5c5e090cf082a19a440086cb176d39163a28bb304221d1c5c980230e9200441168021003215e42ba80fd13c602145bb80df00ce3b02544c7610a1614941a6836907160e447228a890ade15642b58b7716ae278c9378baf00ce0fec1dd881b102a075c5de8bc102621e5c445880110b21b3c4868e4f9c9e2b8a544c50b1c8a0e441c58369069a0d2c3b0808d0116149454489df17262d4c2b1855f16e62e5c033881b102a075c5d38bab02621e5c44583b71002216459886cf121a0fec1dd8adf1c9f0b942174e45870a0e441c58369069a0d2c3b0808d011614944e78b01161a158c2af8b051622019c40d881503ae2c8459281310f2e221c1db880110c22bf436786cb11da0c2c1fd8ad3163208d470bc75d06912a260108011070a0e4407e838b0a16126c01180190a4a1d04544875d24e6037c727919f0ac6021470b8259044e39128cfc30906d20d441a6808b01122d5c93783bb063a238c42b8889025a070c0e581b714ad2a261c5834f069a142c24d808d011249848cf8b5724de2a2411a927715c5467e24d850b24c2467c93980df004200441c2839101fa1df41c580230032158c0429221169e019c766867516be49ae30882270c6d488600880190722158c042855f0936142c930919f24e6037c3a08021070a03f41b48351069e0d343b084b501160224012852524421c7c32e865b23b2070493586cb24d949ae5bd926b14b549b640d881524ea1e745fe5261a33e00840088385072203f41a8834d0116022493081c124d948861a6834b011a022c1db855f0936142c8cf927301be1d041b4834f01121494910927516722a2411a8ae524ef1b3416e5275861220540eb8b4b025a0eec447831d10ba23a2910c34d0ec24882939c39107160d343b089d713de278c2af927193ce487c40a89f90f2e48863658800a33f00840088385072203f41c5834d069602340458237233e2a24910926f869a0d2c046808b166a0edc3d1879d1782203c5de526d803200444f78bb714c6037c2b18085170649ae0338ecaa4c300840088385072203f400c926113de2edc06f85630a2202145c1926980ce3b34933c4891d8549860108011070a0e4407e838b069a0d2c046808b046e467c54492612443157c91089d3243e1e741db522181be4882930c351069a0d2c25e84b5011a022c0448b35076e1e8c2e885db0bee06da910c391069a0d2c046808b003200442b1855f010a2a5c5bd8b2d102a0edc3d18b8ea33f0e441c5801900222d5c4eb856301be02145a78a9780ce19bc7664a898e820c241c8836907f60eec1a488ed10c2238418e831b01be08344e3450b893602340458525152e1d849308a8d233e29f491088150e862a7c3c3879706960d341b48391070a200c40083b7138629dc2d686cf0d9629ec0eb830914ea2a541fd875d0472142c54485590b9a2a1451e80df020a49960968a8186924664443450b8eba1494083834911ea217449f91850a162a14238856f1501467e9308a8d0ec202340458023003214941c587870e1e1c5439687450e861d1c3a48a9115362a1453b880d06122a7c20a880310020edc2d686cf0d9629ec54a824d0f261d7430783670206144c54484d1233e4612930c019002214942bc856b0abe15d44e18085150a2a240839260a4c70924366865ea4c3022404380bb017a070c0f981e905be29f451e8a0114e20dd41ff925f81ba49761ea812d085e222c4ca890ca4b7022404385f7017549663a18786a4af10543cb9255a48a200a929c08d011628e45368af9159e2d2c928c1630792413e144904ea49f0de41328131249b22fc4c2888ca49745a442f896ea493008400c8513034a0472923cbaf179211c45bd5245897a12d40458089004a008c00c80110ba6042c0f181b6a4871d4c19b4ecb8116022475c8ecb032a) (ReplayFast.packedGroup 6 0x2f9420a8803248a03f44f5923324c12a2625e85a309fe1d842348a890af62e2c4068b8f082a4952544c211062a008400880fd24c2488420a8801219e19a431dc6cb13dd109625e85a300220c540108b97178a08442348b7b0af603f493089e684a700441b6831506121d7c01085250c762a245cb8bc517a208441e9831b11c6215c444846916f615ec07e921f020e037c803812d025e10941294a898c760db4292881b24fe2f841088a89243e15ec2348b8a95130c2408380df03ae0c7c3bececb025918ee25e85a300220c540108b5316be08442348b4f0af603f4930921e8733142c1b68315067e1d7c27f8761093612f425a808b01120084008852506960d341a8838b0efa0e4431d85750ade03f4544839916a62d6c4eb874101be041c5868b2916ee2dbc75e8797100616b42e99185036e24dc0e188611dcb221c0964ebd96a61d0425e808d0116168c81c8fdf201e0e5c1294b778ebe13fc25e84b50fc616bc20385d104a640ea586c08d01160edc3ce87a316d620345b7439989fe009401084bd09be004418a80fd06a20d341a5875f161a041c5bb8b9709a21d0406f83990e3e3af459c879d244a2f444078bd49d7b1d041b683090ebe022c04483fb0776094c18e8fa11fc623844308937230a16b40ca81c114b50e661b68309011a022c1db872b167218341fd83bb04a60c748088fe311c20e644c3c861130e1c2a5bbc107069e0d341a5836d0ebe13fc046808b03ae20545bb8ee5076e3bdc75e8baa9def075c083875f0e82037c0969275110e200c43085ad126e4612772c1070ebe1c7c772865d09a2037c237812d0a123afe8fc888696ef20540128021097a137c1b68b770e3e3b943a080df1d7e48949364ee5a4fe1e5c5d54ebf9036075c1b683090e82037c0969275110e1e5c4308bed168e23b411b8ef696ef023404583b710360c545bb8b4724fe0fec1dd874101be094c1f8901a96ef12f41f685a50fb92c360128021097a137c25f8023243e279c9388b7695130cfc27f8025004212f431d856f09be15d41c8877d07160d2c285836d0ec2126c25f84b5004600642928a8909063b94586921f13ce2dde40a89f90f2e1cac30d86b90b4a1f62586c34d06960db4184875f011a022c0838ebf172e2c345bb927f102a04c45d588870f2e21841db88ed16623bde1fd83489dcb2d4c4eb8ebf89a21d0406f8107025e222442b893109c92a2631d856f0aea0e443be838b06a20d3c1a6834b0a160db418a8309067e1d8424d808d0116008c008852516e608b4544849f0cba1c7c1db8ebf16a6275c5af874101be041c108812f063e3b2e72288889d7f0084008831501fa0db427f84bd096a022c0449271020e3ae42e881c11d7e20545d5874101be49d275fc4bd09fe12d42e88b97178a2f5452d80df042216d48024b73804600449354a8989fe0084008831501fa0d441a68023045a2a249388b731d7b1b2c1a7834d10021c7c32d4b73897a12d404580890ba2070475e8815172e2dcc52d4ebd975629b45b9c0df1d952a260108011062a03f45a989d716be037c1088ec08c770e441c5834f069a0d2c18a833f0ebe13fc3b0850b093612d4012802300320044292808508fa2a242b58b73020e18ec0338e4f1d7a2d8c76a822d1dee2d7a75ec067096a0064012847d06a20d3c1a684bd0116022475f85d103823af476a8bc9102a2fc276ac6110cb93af618a8023002208b475e867517ca20545e24ebd8116022475e8ed51e1a3b940ca821114bd3bde108927a9d7f0d3c1a6834b06da0c24046808b1d722f240eb881b02622fb4443879710c20edc40088ed16821b3c1fd8aed046a0d2275cc6cb0cbd393e33784711ded18ee1b68309011a022c5a78b7b103620540eb8b8b171e1e5c1db8801165a1b2c36783fb07762e0c56d823705ca0d2431d842e96e713fc25a8019004a11f4046808b13ae487c4f389db102a27e43cb83b71002274c36586cf13de272c337847121c20a244e34a89867e13fc00c8011072202141c5850b06da0c543b0849b0112021c01080fd0afe2a244eb89df16e626fc1ff80bb0e820c240448087038602f44dd82df07a20384217831d121639164d288e296e70d441a6808b011206dc2fb81c09513009427f84b5003211f41a6836d06121d7c292810715122dcc5a98067161a2ddc098888710c223b41a4840107f60ffc5d58b3114a6171c5c9c7a310052dde1a8834d011602240e181cb036e294a586c237046a2e7c9318ade9513041c27f84b50032009423e8351069a0db43af808b011214943a080df24d22d3c544925b0382293c1ff825320763e840ca8fe284a70db4184825904a6466c18f4ae390c223b41a44a89820e0d441a6875f011602240978eb91d7e221c4308937230a16b40ca81c1149d0cfe3b0850b093612d4012802100320044722878707220e1419f856b0abe15d407e8b93161a278c23e8b77010a0d1e06f9268867f126c3b08e450f0e2a241a1833f070a0e441c58369069a142c1a3856f0ac62e4c5868b5713c62ebc3a080df24de206c40a81d707762ef45e0831d0f2e238c40088570d9e242c727434789361d84722878715120d141a1838507220e2c1b4834d0a1600640088085068e15645868b5713c62ebc5bb926f103620540eb806707762ef45e0879710021b3c3658ae3176e0b94337842f04ca))) (q (ReplayFast.packedGroup 6 0x2fa75bc08b010e3adc3fd8ebd1def05f479a4ebd810e3c9275bc253084a2e1c19f8ba3061a008c00c8e8513e215dc1c18565027a3adc0f1922309fa1d8c21086cb0d9e480275bcbb9179a12f425a808714ca174c2d88f889d0b021c06e8f248ff7021c79f442584a60cfc285849b097a1fec4f883831d6e053c2128bcd0b4a3af433a8bdd0ea63a145fa881b101a2d9c5fc8ec9860a105422d442584a6126c285833f0ff627c475b813f090a00640a7921d00c60e0c0128ba3096a14942b08bb908fa13449038ec9084a12f42d48ebc884b19bc33a8be917ba1d943088753084a18c2764c2df0ebe0c340458089004600443a78337066a08241dc83eb07d208ac5188b6716863a141b983fb04ce22e445e886110b224dc486842f038e29940dc81b70b5a0d6c1af85051daa11c45f44eb784a6126c285833f0ff627c404480871d6e3b240a280ba9d930e0c00884bd0112021c0118ec10e9e0cdc1158e851d7a16940f780ba9d8312f42d484971d7b021c7c54eb7974611a45ee8753174611a45ee808715123adc742c66f17d21ae4727c6110c612a2625e80870b523ad23fdc011090a006408f8085023e12142c38a8900ce2e8c3fd8a3101ba3b2270bc99511152a2604480870bfa02ea3fdc11f23f50cfe18682530a16126c25a808d0116009400c80110a4a1d5419f856d0ad215544f88b8708fa02145dc810700ce1d7c7278be90ff6385c72b8a89168639ce20783ae9caf021c75b4e1780ce1d54043852507ca2d0c75b8a898eca19d45ee92631daa2bc41ad8a888ff7094c24d850b067e15545dc8569170e12d400c802508fa00442b6808513e2019c7278be90eca1d7c0838755004614945b387fb17f2203c2008bf524c61684578823505ca385c3ec86b9158e2f74115820f24f5385e3b283790e3e1e7432e8b43069e0c2c1a488ed10c2221c45c812f04be035c10483368ff7094c24d850b0aaa2ee42b48b87096a0064012847d002215b404289f100ce393c5f487650ff61b2c400871f0cb11fee3b2835b1d710cfe3aa830d04a6142c2928bcd067e2ee43b385570ab6134c5c389f100ce1fec5b384fd1036075c5fa87970e56385c20f842115e2299411a82e5020a493c337867517d218445ee4e1780ce1d9c5bb880114ca1b2c367810517d22bc411b866f05ca493a3fdc50b04a60cfc5dc855b13e20de42ab8b8700ce1d9c5e68755061a126c292837f07322fd44068bf9082a467c3d18b4316ee299408281cd0262221c43088ed0ff6201436586cf17d22bc43ae8a888ff71e8c5a18b7714ca1014185871f0ece144428987fb0cb20d9c5f482331c2d2dde0458089023248aa1ccc37f0eaa0c34011801116ed0cfe1298bcd061a12f425a808d011613fc19f835f0e2e1d8c1db85d117f213f45a1880d0b5e2fd47398e5707d60e54742433f84a62f343aa830d0a16126c0118011067e0dfc1cc8bf9101a2fd45bbc3eb06660cd42778b058fbe1ae411543998ebe1d5404680890a4a10541cc89f1020e2c1440087a316862a2457882fb05ad2a26185837906fe0c3411a8403069223b4477886110ae221c47d8a8908ae0cd40e180d702592c164f88415179a12f404686cf15e22c141f583e5158e28c42d38b4305c20a240e990d9161b111c83f4b0586fe0c1422a4a8988060ee41f58bf524262b1a1ccc41506fe13fc3aa830d096a0234012801901e615c49228335170e11f440283e50d961b3c5638b4317d22bc414484710cde438219fc4ff179a1d5418684b5011a009400c8b6709fa484440d86cb0d9e2fd45f4848315e21e5c11b82e507fa0cfc1cc89f101e615c419a8b8707d211c43378ac716860a2487043998d9e2bc41fe82e50d962fa411b879709fe12d4012801909060dcc3af8bcd0116149408f810703ae16141cc8131110e218446888ed23020d241858b428733018c254433f86e61d7c5e6830d011a022c1a68383076e27c45a1810703ae0c2c1a488ed10c2242421783bf1461094e285849b096a009400c80110ec20cfc27f8253068e0e642b785730e8e15ac23e8b05139e02143c38b1100ce0d3c1c58e4f16022c6440a865f0d962c921ccc49b068e094c19f87610a160e645888a890e8a1e1c1c58b0124ee205459286b90f2e489c3ec4a89868e2c4458484ff004a008425e84df0ec212fc0118525162a2a242bd89cf020e2c343c3834b069a0e2c5809277102a2c943cb872b10021b2c30d4b0d8ebe1d84387874324ee2c844068b25082a200440186bd0d9616b458c9185046e19a48b4893d12db26144b64a89868e2c54584846916090e661a38b0909fe12d40128019002215e42ba808508fa273c58280671c9e2c641cc846916290e663b087451daa0d3c3c343478ec21d241c2878684a70cfc27f87610a16126c25a80250046008400c8011062a0e643c387110e8a1d1c11682530af215d407e808508fa49f454489eb068e2dfa544c21108d2276c06f90071d8219a412d8b8320123fec212c6df0cb1094e01183150022126c3b083990f0e1d1411687470e861cb438a870f0a160db4184833f0ebe02340458253084a2a245d38b9b101a08445d58415076e200459886bd0d960f1c5cf831b046e19a492588ea9513126c285833f0ec20e643c3872d0e8a1d0c3a38023062a0044116842504a612f42d1870f09fe00845448be1101a) (q (ReplayFast.packedGroup 6 0x3f9440b88111e922a6c53b8a9f22721e5c3ed90f70d72084c5484f498046004411380872302420c89c8f48a303460419f4e73811a022c1878e72a273023404591e7203644e45065181811a022c5908bfd078610546a08b46a2730f2457e5083841a48cc8418b24a1ef021c7a44fe5804600441138fe4a1730234045839723ce07d485c8b5b21ee204c5ea87630f2e10843ed86df100142e6045808d23ce008c0088811103a2dbc53e8b29142a1d8c3cb842107921f6c40086b90db608ac9188b5f0ce642e287bc087151a2d6c59c82e7077a3d7a7f5cfeb15753ff613287731ff722fc4c289969fd712f440890431e3228142d3808b011a479c0118011159e1e5c3ed8a71138e2aac553822701b60f1435c92331ff93c66186837f066922f625e808d011622f42d391e71e323fac7fd80871622279c5128b3901b60f1478f4feb811602348f38089061a0cd41a6835106fe06dc82189e7144a2ce45ad8a5b03a20efc7f55043903a2aba78cc08b011a12f42d391e70112008c0088f19061a0ce419a822b069a0d441bf81b72086204440e8b6f21071e5c83ac6b90fb5410e04589e7144a2ce45ad8a5b07aa07447f5c16320853c66045808d097a169c8f380230022089c78c8fe5951a2c444f38a25041a406c91e4f1980460044113808b011a479c408881d1e323f947f58b0113ae28540e980db20e93f963cb87bf164a406c7f24feb88b2022c04691e70fb63fac10690b520370f6c1e18a109fd72c9436f8763082a200278cc9c3140229dc0e983db01b63faa45ec0871fb61f0c3eb88bd13862a34500881d03a629f41f58f1914ed22f645e8f4315763fee0438a05138e2a9c0e98f1981b63c627a1c3eb155e207455d48bd86f60ee425f802500463fec18683eb07d23d0c4f38b3916b6289440981d107f60b9c5ea842f0ec624343958859117a406c19b9219069a200436586e302be186a80dc37b00460044104822b0c222f24336823704c13d0e186808700460044408881d16de275c5948a150ec6074c395901b066e08ac313861116c619b47a1501b8ec602340458089069a0d4440081b70d9e292c56b900f82c6402e144903e9ff70ee40118011044e401440e8fe516020f9c7fd500596222a24331867302be2f127fdc08d10223f944e78afd141a2c940e98763082a20043678ad30512420a7f2c20d1512198c339815f145227ac0e980db1fc93f6e25e85a69c932a3440b8a9a867f2dcc19f8a8896e72c4440b8b2095130dec3ac83090e6a0834285c7730636126e7228990872f0e5c5e8881916b50e5e40b881d16d50cfe331866d0ce60cfc40b8bc516e62f2219fcbe116e62fb2129c20d1fc909460868421036d06f6544850b04a60cfc58e836d093612f42928a31219e06f40e185fd0b4a169c27690f713e2036c1288ffb11c6215c444812d0266041c03390051771094658e80db06da0c24046808b0a4a479c5a183c5203639248058fdb201e0e5c5c385571772041c09688871112218442b88ed11c60d241288318a1ef2a2425e833f219e06f42fe85a509da094c5e6850b093612d401280190ab615c45dc847d170e403c0f681e1242213f453285d30d9616c45f484712271433e010801117eb13bc07f41bd84a628c4544833f163a142c24d808b01122fd40de90cf179a074c0e481d513e229945b3810d082606da867c4b5004a0064008856d0ad215544f88085170e11f406d9268837b28c425e808b0112021c2d285ef037229940e38f0d16cd06e60dc835d03792fd6129833f09362c745188bf520eb021c78c500f8cde19d45f48b7317b92fd625a8087004a006407080db174627c42ad857108fa2e1c79d84891e852a261298a8917ea28c47f1cebd1d831fec04580871ded2fd62858253067e2a247608fe317ea126c25a8025004200640088a3101ee15b42ad813908fa41d42ad8bb90ada2d9c90884fd0d9e1b2c3cb8af117d20b94807507597722f3458e84bd096a022c044802300222b1c113820d207617445fc81b90b5e29940e49074a0771d8c92b4bf5804200445fa80f70ada156c0a58bcd101a206c5fc8b670ec6105422b924510061e8c1fa4fe39d820cfc01080110ae203da760c253067e3b027d0c8e909a2217449984e49d832e8c58e8021002228c407f80e11d792a26129849b1f42053c7f1855b0aca2e8c5c3903b20fe3b04544507f8e961ae4318871f0fb140ee2348bdc9fc73e840a782530936142c19f8fe3179a12d40128019177207b45b384fd2422206c5fa86cb0d9e1e5c5f4848315e20b948079011895215f2807c5710e9a2e1c3ec84710cde1b7c87b4fa184a6142c19f8fe30a4a3e8451850058aae2e1a7d0c9f103862c741b680db1f423fec4718857111204b40838105177229940f384fd16ef10845bb4ffb87720db41848ffa9fc7070c58e836d061228c40f789f101b63e841dc8fe31112215c4718ffb863208345634fe38a4a04cc0968067020e2e1c2ae8bb89f4328c458e808d01163e841ef83c524593e865188b1d010e008400889f11d6f03dc06d8f1e867f094c19f8a309d6b018c05d442590be244a19fc253084a2e1c19f850b093612f404580870042004475b80f9029205142bb85a51e6a3cfc7c58eb502fe09647b683291e993ade1298425170e0cfc5d184bd010e3adc2d2857713e203747904f0d860a) (ReplayFast.packedGroup 6 0x1c1c2838b35080a295a569c75915a62c6457e8235080619b4185921f86921dcc47691c7935e263a7a7c72d0e621cd43ee87d907d61ae458a4af58eb2270c4df89cb13de274c4f1837b046a100c336830b02120d2447688f510c221744c7893f0ee61bfc2834ac3a43e0cfc0de8525245a471c54d89f515862dac1bd82e7249648bc7a7806717160bf42b48af5174e0ff492f8a34a45f49241bd8ac30ec61d64098924f110e222c331866d0ce6218442c8bed17c223b448686cb245e472457a524b8386072c9068a68a49302340448233046e08d45f68af5244f1b2c20f82dca38f0cfc0de8759011a022429288190e5e29f44eb837b244e1dcc4cc885d111e49148e382df05c23fac56b52458112021c292806300ce2d3c2b4855d01762d4c5ab81c3020e04b4918c0dd1429471e1bd87590ee6265c42d88bf0ec63ff41338233046e48c45b186830d96471a913ca7d0ec6198c58686770cda1c7c5a78b630d96196c32c835b093e489a7fec37b0eb23ff291ec985117d48be04583fd046a10bc1a483b9060e0c2c8bf8b46a45b2abc40c8acaa457116c1a782d2a44f496c402521f867e07cc90ec089010e3c32906c08b0112171c0dc51818ec6008400c88011006467c8c085c7245d401e046808b061e1e8c1db48bd820e041452b433f867e2aec19f81bd102229c456781bd102e0cfc45e8aca9e9f0224043920c9587041c0828bbd16ee29a245ecf4f082a1d8c3cb8801067e22f40de87690046008400886cb243a16043a683990fb21ae436d80f7140a271c5618227154e48cc06d9006a43b3d3c20a87630f2e2004365833f117a06f40448087003200445bb921f243a1d342ab92238fb20214910c6df0179487e20a8763061a0dfc8cf521d8046008400880fd243a1f7c35c86db156e28145618227154e48cc0709006a43b022c1f38ab7140a2aac5208aa7240303847efc1631fbd3d3e0de881d155e0cfe0de833f200a3d3c86ccb6f103a2f527a7c1bd067e0e5c45e85250f2e183454689e716b63d3c331867320fe2f127a7c2e706f61d645b98b110e9e1f743ec83b907d21ae459c8a25178a0fec0e88731085e1dcc724c90d16f726544c94b73879e2a22306c1bd072e1e5c046808b0a4a207453e860d16022c3454483b90786479c5944b0d8ec6198c336867316c62d7c4b5c6cb0c22196c1ad88008c1b0dec3cb87630eb212f425a8525061a1d3c3ec86b924622d7c33987310ee6264442b89630c461834307872b16c61b2c40087ff0c77108428685d2867f22f40de85251e9e25ac5e8833f102e18ec1f2837f161a28d231dc63b14690cfe0de896b17a2392429288bd1e9e0ee43b490d916e62a243398b7b178a16043a8833ea1b32f441f2837f161a28925bdc7630cc619dc336867316f62f245e286cb0c2211dc32c4bd1a1b22f544058bd0a1b3205c4088bfc961b39240469201102e27d45a381d324262bd41448b0d21b1484e046808905f63faa900c415011a022459c90b7088e43647f58ae4a1b30234170828921b1460601180190d961b3c12650b7860a116a31dce491e9e0ee401180210022089c07b8b7307ea460431d840f0ec61e8c400496b8a4a06f445e8f4f0772008c010801107d60f9c11380f7216e46043b184150f2e25ac4008a110c762bf28c0c011004203dc85c92011022279c8c08b10a40327e4592918181b6083480150b9944a204451c496b8022008407b8763082a1e5c400896b151218ec33686cb145925ae35e837b0eb21b2c3678b1915a619b411b82e10512100c15d88d111aa218442c898f12d61dcc37e86428c770834544866d2006036c31d50b7802200840de88bd1e9e0fac07b89c3140229dc06d8ebc9e9f008c0088e732172205c4088f4f153629ec54f87df0f2e1ae43ee822b15221d3c5008a770792084c85b4f4fa172205c4088e7323022d1c5a584151e9d460685c88171022008c0089139082a3d3c51a83c9060a11541bf822716e6083485b4f4f8ec6021c01180110fbe1e5c35c87dd100208ac3a786cb0db648cc7a7866d0ce62f6289cc023002228e45fe83c90fbe1ae41158be5041e42da85cce73167202340458a2507920c1485c837f08aa104c208904f94b62b940b1904ea1732a340118011044e2c4410690f6917b12f445e85a4a10720445674fe5839a292a7edc1311e9347d44cc4339861a0ce2471c3c3151122f60de8769096a022404380250032149427384ef09da22f40e18f491fb61f0c3eb88e303ea40147f290b9103a29f44eb8b6f0ec610845bb88010b0a2d5c36586cf020e2d8c2418ad70cda08dc170924f00c6420c05e50b9837a40140e18769096a009400c8525151a279c5ad8bd505ce1d8c2108b77100216145d786cb020e2f24241866d046e493c031921921071b8c25450059022204c5ad4fe59576410c0de4e478d221be2471c3b9037a1d6401180110a4a0fac1f38447087a110c1138e47140a2a9c4e38abb01b60c241b8873510220c7456788e30ec6215c40089910d962b0c3b94e47837a14947238811200a2a32723d219011a02242928e4705c23f945448b2515a63fae36782d69fcb023404486630cda19cc0af8bd915d22f9436582d69c8f02340118019138629ec53b8a9f14021d8c40180db1002492436586cf049a29d41b382891c8d3d2601180111fd642e478c82271ce6)))) (q (q (ReplayFast.packedGroup 6 0x1d6400c80110a4a2a7c5fe872f14f615a42aa8ac3010a2e3c5e080670cee041c3b9899910ba223c0988a3915a7022c0438eae94f72eac53d84bd0b523af2542c1bd05660c1c4fa833f0042004406b8a85153e2ff439780f915870df43ac85250ad215545c78bc100ce19dc08387731e9204ba54aca89159d2a160de82b3060e27d419f880b0042004407c8a9b01ae0df43ac8019002214942b48555010a2e2c5de80670cee041c72b812f110e223c430885d126e26643b986ff0e6214245f084710d062fb24fac9f5101627e253bc0db148923b61828458860f0c1c476921c93df0c341f5837f0e9e0cd2476c30703e60cfa183c2b3067e06f43ac80190022149418381c30bfa23b44098377153e27e44f78bab0ad215540428b8f178219dc03381070262221c53b88610dfe1cc449b850917ca11c45f886831cad27be1bb85fd0386149439989ef14ee04cc53dc0dd147129de3ac8525111e21744cc87730cc619cc531d07f17c927be0e18089010e14940318067171e07a405e855d14da28e416f88bd07fe037492e8ace91db0cfc18385fd03860acc0de87590a4a2dbc4eb8a7d06fa23b45a9923113de019c9228b4f110e07a42ae886114962d5c45e89370b6a46124f7c73306fa1d644f7813316be223c339885d13321dca4f7c73306fa1d643a586b90fbe1f641dc878f0f3a2ca420392310266221c447886110ba23e44cc839d0ee6198c33686ef16c62abc366828915ad23b61be8759096a009400c85250ad2155423e8b4f16ae19dc03381070262221c447886110ba23b449b89990ee61bfc38087310a0e14245af87e908e20d245b182330eca1a0c76a430785660cfc0de87590a4a27bc18380d723f615a42aa8a6310260ddc54f89f9171e2f0433b8067020e04bc443888f10c2217449b89990ee61bfc398850917ca11c483f868317e1298e5b789d714fa0df43ac808b011214942b48555169e2d5c33b8067020e04bc443888f10c2217449b89990ee61bfc28385ad0b6a06e4525430793de022404380190022291c50a89d71d7a03741838b52948f204c4fc8a3903a21fea4f7c08b0112008400885ef0b4206e407c89ef102627e451c8bab148e29b24f7c021002203e40458089037228545a989d713de292a159c33f037a0acc56149ef838a27ba523c1cb13df037438349e382c63caa4e1ca89155d0c1e2b49238856f2c247428a0c85671e5c3b185250566070c2fe85f723ba200c3ff835507f2106c210841f0d7a1b2c15b89c3060e278c3a78a3d1496298c522866d16e629024e1c7591386275c4e589df13de0dec11a82e50e6619b43b9898f1326218442c8967121a45a421789eb07721ae43ef49e38bfa0adc35e81c30eb20084008852506fa0414183874f0e9603f44f18a75150a2a545488a7701be08e43078665025a47fc32149e380461d3c008874b045a1cb41be8ad306121d2c3a7872d2466278c06d9002860f0adc25f84bd0112021c01280230042006400887d90d721b7c30d872b09be157490542b78112021c00c80110e9a15a491142b38f2e022c00c8011241a0c1c159872d0e621ccc39a82b70fba1f6435c8b5f1522297c4f58b9b162a072c2b483e9010a2dfc5148b3d00ce058c76842b7a41a1e5c3b1808d011617bc2d0880316a6277c5298a1d0836107c0e58b3115be058c8058ab685670c1c90687970ec6022c01080110a4a0acc2f785a110061ffc07c83f90836107c36582b7148e275c4df89cb13a626ec4f782e502c6071c33690410dc64122523ca471496290c5318a5313fa0b9433681d101ba3fa43718ff2948f291c0e581c51429291e3838a47142203745984a47820a0234045830b13c6058c06e903f15be0a2455b49e386f61d645048a2d046a19b490f4707811602247cd8ff1032a3f5215bc021002203e404589c314fa29ec51e8a01150a072c0b180dd1fa90ace183920d0f2e1d8c3ac808d0112021c292870707f2106c20f87fd0ffe16b42e189e3138629f453d8a75147a0df445e830b03962cd444f88ed03320d2415982b72109278e3cb87630e0e1ff43ff85c3083e106c1fc8307241a1d64292837b148e2b543b9898f10c223b457a89bf1396278c11a810906912bd63cb87630ffe170c90688bd15e91ff63fe860695eb0dec20f83f9241a1d6404480870a4a2b543b9898f1332218442e88ed111e0d2411a8ad71486072c58c4ad586b61d8c04480870cc619dc33686730dde1ae45bf8bd90176127c75c4a47811a0224184830b1652274c56a8a4715fa0b940e5874f1cba396c71c87d9056a1b7c7334707860e48343cb87630eb21494803880110061af436586cf0b5a170c57a837d117a2d04383830906162b4c5948ad5148e1d3c17281cb0fb21b7c72e4b418112021c53e8a7b14ea28f454a830b07f6072c11c834911da2cd6430888716333ad40984307a41a1e5c3b187590112021c292841523ba484c80388010b5a17bc2e186bd0d962bd41be88bd1e9e0c1c5388a7b14ea2a54144830b080608e41a488f110b2235415d8aed85be02fa183c76323ba170c2929213082a401c2d688010d962bd445e837d0d7a1c1c183830923020dfc56947078eb214943838aed16822edc11a8403069223b447a886110ba263c49f8773230a19dc5cf856923851c1e3ac866d046e1dcc4c7886111da24dc4b383490c86) (q (ReplayFast.packedGroup 6 0x6f41c0808b011a479c183830108aa104c20884b5097a175c046808b24a6238c19990b910222aec52d925115c9238e5a1881116710cce0458ac7179a299451883c9066518ce27785a484cf06f413382b38ec20e3c3a1863284cf022c04691e7037a008c00882670f2e183415982f710b608bc4c989c3103a2ce45888bc51576238c57249c38022008c117808d16522c0456b8b5f155e0a2410983c32151264e0088023045e02345a18b1d15e22d9c5ee8ac711c70a241dd82132151216e3a59074856706f415982670c1a238c011801110b60d6c1a6828304f61a4c11748e389fa189e25e80210022169407f862690b706f4133860d0f2e1d8c15984bd0046008400888010b4a03fc3ee87df0e961b6c117827f09fa189e7f18a25142a207451844fd829e02042c34267856606f4183808b011a479c25e85a50c4e099c3ef430793ea13f2159c74d011602348f381bd00460044183885b0f2e1f6c4718b43163a28c41e286b917ba0acc56348e38ec6238a42dc1bd10b613f4498c76111c70e3c319485b837a0e1c31387610c671a643c34627870e12f425a808b179a2d0c58e8a3117f20f141808455082629942eb83338b66058c82f4307837a1d341838387011602348f386270f2e42e4199863316720f141808455082610448278aba8c670e1c408830108aa104c20892528c4f1d3418387db0c4e099e85c826706672c444088b2484cf022c04691e700460044199881116961ae41e28acf045e099c5f24333811602348f3802300222ce41e283328c4f06f4306c387082a0bfc22a4307860e0e66588881d16010c1e4fa87970fb6022c04691e7004600441838b3916b60eec199c6b9045e2f141338aba860f022c04691e70046004440e904320361ae45af82b3845e099e10990f6837b02340458525037a099c15983070666207442d839913ea29f43cb860d23ce2ca43138b01142a0f1454490428c4f12f4186874f07060cd43ee80f30b49183618381bd05660e644fa87970ec60ccc40e8a7d10b6099c25e84b5010e00940118019002218cc580830d0e9e0e0c7a1860d0b4a139c277855b0ae21cac19b8b5708fa2d3c11586270c222d8c2388f748c670ee429289c28733216c0de8333102224c418387ab0566099c25e808d011614944718a9f0c660e641f591e70b4a2d2c89c90828c67204454f8633164a0ee454a496b8eb21ccc8c2877311d7471c49b485b837a0ccc40e881112620c1c15982670cc6216c4718a9f0cda19cc5f88be50c221d2c35c863091c70e2425e8763207610543cb855b16ee200422d88eb0b4a22fe36f87d88c67023404591e70c65216e4fa8a7d0f2e2c32319c811011a008c008838908ae10542088a9f164a2d2c8418af907860834144822721510cce18382b3037a008c0088525151a216c19988bf0cc619b43398bc9178a18443a586b9044e18ca199c2b304ce0c1c42d8389097a008c008830d0e9e0e641f583330b4a2c1245fca8d162222fc7398b3911c62aea45fc3b915122aea42dc1bd05662a341bd830704ce1d6429289f516b61d8c3cb8a3912d629ec4c98773132e216c45f826114422c445b98aba9443082425e830d0e9e0e0c51e833301e63d0c2d2820f0fb21ae45e2499386f61d6437e872d0e621ccc39a8bc5172e2c4435c855b0ae20c341c180f3147a1f6410484e704c21cac45c861110c22f2492389670c8924c618382b304ce06f43ac8151028a24c44fa879714422a345ad837b147225ac53d89930e021cb43998735172e2c440f0855b066e296c5d7820907fe04241308349233222e24c9ca7b0f2e25ac1bd81c30eb2023404585250ee6264c42c81e1121a289452d83ff085e0ee41df91e7167129ee1738aba92d71d8c331866d0ce62f244b58bc4947b1d3c19b4a39811a02241198237046a2f249138ae4944306f440e893104ce0acc18389f51442156c25e85a50c1a2aba510ca7d06f61e5c3b181c30eb212f425a8b5703c2285452585d30b62042440183f90836107c5948ad70616058c11a81970692474445149f5a00a4362498c1ed04cd0c1e1598267037a0e5c0f68267037a0acc1cb830717a123ae3b184bd096a1c3c38a8803233e174a42fc41b200d1fee42f88ea863b0c2418e42b384ce07bc159450588e21422159c2b304ce15842bb856d037a1fec282488d8ec61e5c3ff47079756204c5a945058eb2022c04485251d7a17bc0dc8707147a294c5278a5706f61ccc2824707810e1c1c793808b011206440c78f988ff7052491d45058cee13443b984e513220cfe4d289308567099c159833f14010ace13385610aee15b40de87590a4a0dec159833f143a286451087330cee1dcc4c78861126e07bc26887590a0a11c451687650ff627f408491850b5a16d451c87970d961ffa3fdc08b011206e408685c7036e28e420988131429141604580890a12141408485ad037227f219fc08703de0cfc0be8f3c867f022c0438f328567099c2b681bd03de12f42d482b31032202c7608a39142a0c1e1c48ec8856712f42d4808b010e28d477b87fa84cf06f4044808700320044292833f05660c1c4fa837d150a29ec409880b16d62a6c51a8ac30ad215540428b8b177a019c33b81072046036c5698b2102620dfc3aa888d066e216c10488bf04ce0b7c0f980be958728d425e8ba70b523a1253dc9f506fa) (ReplayFast.packedGroup 6 0xb8c217450583861d34292837d0262221c447886110ba24dc4cc8ad50a0a1d94120865d0e3e1c943ee84fb150a0e04194827c8a0b1d642828adf8cd619c45ec4ad58eb2198c34585058ee61bfc3988bd90a0a2eca569c303037922fe3cb88bf11192b3e18180be958706f41819236953f090432e4a398d721a4c3ec86f90dde1c5c3cb82f714721b6254dcecb06392a56485842e951b0084008814501f129ee0f98fe2948303dc27d44fd882213f251ec74d09f528e61208ed494430d740aa49f58c4a1caa4e7c46916bd264e08484d10a11234624d831c8efb1df418e485797ba11a45d1462788d22f9227ec23d05e60b4a1ccc7610d2a1e1a183c76124b1099e0de8399060e0c0437b8267060e0fac0de8301070e0e6425f84bd096a0094011801109fa1f043e986b9045e09f41ab835b06c608f4120845b0db2186c401872b0a1a079c2e944fd860e06f418083990df10c1e0de826709fa0e64044808d05660c1c199885f1326215c1ad842107da3d0c31389cf03ea234418191da939f023404589cf16b62b5c52582890392058c81f49cf811a022c40e8a5b15ca071c80748d1829e07d242bc1bd05660c1c3cb87630732099c25f84bd096a022404380250046008440088030d96215c4e785d3034a288418683810e9e23441b389f509be1f6427486df147a09a405e4a2185660c1c42f83ec939f06f415983070f2e1d8c40086cb1006217c1cc8267097e0094011850d11a20fb242bc023004a12f425f81bd07320acc18387970ec620043658803096a215c2e9850d139e23463cb8763061a1d3c468872b0d72186a4e7c1bd05660c1c42f83ed04cd23561c6807d02a923463cb8763061a1d3c395861b0446057a42bc1bd05660c1c3cb876310021b2c42f839904ce12d40458089004a00645bb81b709060d441b0810d0b0a16043a688570dbe1f6427783ed095209bc19b4857837a0e6427e82670046004413e86f90fae1ae411783291fc6189e512881d142913f60de82b304ce0ee4046808b011214945e684fd060e2d9c3cb833315e2189c42f899311a2299421081b7021a27c40eb8857158d23460de82b3179a13f45b381cf0c4e0224046830706662bc44688ac691a7139c39548d1811a0b8c144830320f1189e0de82b30112023427e830706662bc43cb8b6704ce0ee404585250386189c1f48a31158e264c171828910ae29940b183032099215e1448b6705c60ff4183876316ee10849088bb910061af4365875f0b5a2fa411c82bb11a2234c46a886110ae216448488fb127610bc8c3833d0e0a141a313c1bd056613f418387970732099c3138421200e0fb2313ca65163a0c1c3b181bd097a12d4046808b14622a140fa838d029e0c0c141835706b60edc40189930ba6156c2d29201174513f60de82b304ce0e1c18083e707d62d0c5638a3109fa189c0f68bf9179a12f425a808d08b6104c20885d714ca2bc42d981c905124202313cb1d14620e1c010801113e203dc06d862703ce18ee209845a8c4f2fe45e684bd096a022c2eb8a650b66058c7f044fd85662c745188301070e0234045808906661054578845b05122a140f689f101b63f640b181e714c90e660de82b304ce12d4010801900221a2c34d847f0c761c34389874d0faa1d3c2c3857d22e20e6407f84fd097a12d42eb8a7b03c63f8a27ec301071a105451043998c761d340de82b30d36161c1cc86e3240d0e660de82b30c761d34183870d0e9e099c3ea872d0e1e200431383070d3615f45bb85870cc60ee41818145060e13f420d899306160d6c1c6808b0a4a09ec1048399163a2e8c532920114610e661cc850b8eb20dc4285463b804a12fc01181bd0d261a2c30d82b3139e0d4c1c38381060e28e431d49cf837a1a6c15989cf06be1d8c3b383070b0a0c04510c1ed08b5273e00c84b5037a1a6c345847f0d260acc13384bd0046004451089cf060e0c041178a7b148209ec1ad836108b607b40f385870b0a175c2698522950b00840088a45828a03da520c3010d260044012869b003212d4345847f097e008c30d82b3097a00841368a4108b60d541ae84130bae29144fa8fe309d203fa4fac4bd13e929ee85c8a30948b1cac29187c30b0a15f40a484fa948312fc25a808d01120084008843d029e0b4c07b85870b0a1b6426986f50fae13ea4e7ca21004a12fc01181bd0d261a2c30d86630566099c25e808d011200442928797066618ec37186db14721f641f38415045e433c2d2880308b6139c2d681c30e560d5c13d8063029e079c5208a4514f6273c58e8bdd13e22bc451882130512036c7fc4a7b93a6284457e8a7b167929164df89fd148a297c53dc0db0426390a4e7c08b14f6273c4dd89eb02c6084c7284a7b880a1d641be81050262221c447886110ba227c4cc81970ee6058c39a8a0c9483022c4e38aa71556281452080db02c6390231dc797100218ec91a4a39837a1e5c01284bf00461a4c345861b0d360acc13386e30db61f6451c84e7244a0fb251cd2070b0d288601284bf004606f4349868b0c360acc13384bd061a0fac18387970e5618ec36d87d913eb139c2d2463b8f2e12f425a888d0c762002199c41f0d9e08f416e4267837a099c19989c38d320d1a199c1bd04ce0c341c0874f066a12f419987970c661f724c9cb431652207459c48e3877a0a2486a433384ce))) (q (ReplayFast.packedGroup 6 0x237e4aa88de95a706a42e94ac38042004c0474a8d84f2051c0424a778d4e13022ecc23722d117562ec84b10ba929a625984bb0ba516fe3d08763105e16fc3ff4a4b822a14724dfc76308362e4a401c7631005244e3ce87da875f022c046830f075d1c1e04380110042022453b89bf0e0e0c8c07b8143028e02e2383cac3151a244c5348a651082294c5618707137e021c0448a4a94d32a3456189bf15a6294c383808701122c04525cf3903ea050405e4913951a2b0c5698a530ed229a44898a4b02c62c0456d8b2894d32a345618ad314a629a40b18b01168e2b6e42f884892272a344048a7707721c1c1bb8439122624544d5876915862b4c529872f15b6217c4248b0114da2c163c887ae96031c1c0438f390bf2021c0448f13032a3d9256dca7714a60fca546cac315a6294c45e8a8d15b6058c572885f16522d1c40c8b4295cb485c5728b6b10162dba546cac3137e29dc00880210ec22a343c4832d0e8e03fa546c9bf14a61c1c0438f39028a2a342b581f495fb12f427785a895cb204c40c8bfc95872b945614af981262bd6035886f90de274e4ce8862872f274c1cb920f17992b9625e80870112169c57285f3017d2b9625e85a7011602240f481b8937f2b4c5298707097a021c0448f391c5a3c4c78e8f630b4e16a42fe85f30bfe3d9445e8195137e2b92578c351069a07024dfc08b01121d1c3c48351069a0e140e08391137d2b960f48adb949629a440c8a6495ab17cc2d34a778116021c7978707010e29dc79c43af88320eba53bc0871ec612f42d385f314ee294c04481e915aa3c4c7b2819514960f645344ad5897a169c0f781e90bfe22f42f985fd0b52294c008802101123edc73a90f32026065407b84f3149629a440c8a65070a1e22569c08b010e3cba529ca5303e612f42d38ac3810e3d8a53bc1811ebd26fe53b89be9567023404484fc950b1d842ba896694f715ec3c64867931a219a3c6c76107161a5c3c64a63865209fa508c7610f1928165318a1107962812531c3cd07c22aaa529c0870e0e3ce215bc4bd096a175c15b85d0935b471c4d64a4f8ec24692472c08b011a022447249e7872246924ebc20d214d0ade0458089082604640db4285856e2d6c14289e6856f293c15b89d6949f075c7f24a478e8e24c251cc4151062116a085c0250046004400c84b50222042a50ec08d01121044915439f8616058c1cf4a1586160e7a506c08b011228261a8834d036d26ee0458089137527f603e80b893f310c44f8c913122a26ac3d749df9212276e4d789ac93a70e5c5b349cf8ec20e3c3c349cb832a059a4e3c35d08b524664cf89189377104c22d8351036d259e34e91cc926f0464269851e91f3041c69f48e5883a0b4c1b081b6917f249c4c68872917b021c7b4488f80c604c2445c08d01123faa430c0870112020405e4859932a239242bc0df06391ff64d788f88e0f021c0448641838602fa15bc1cf137d0a160e581d714b5099e0de808d0112021c292826705660a1456181c30bfa17dc0f9830303de02f40318081170e0adc5a789db0c821d644098377020a2dfc5c7813106662234365888715b61af45c18861047219944b391688c4f08f4169834d04f9141620e82d2856f2d3c5c38a4f1026460c5c7428584ce06f40448087050a17f456742858a0a06f4159864110ae06f4282801104ce0084142837d06ee0dc415b8627060211641f580ff1fc62832320c69320fd0ade15b86278c82275a15bc1f111150a162828267037a008400888590ac222f41428387060203e40f989ef011a022c044845b1fc60adc2098411081e287406f89fd1412284450282891fce3f640c68f9c850b099c42c85610ece141414291fb1fc6285452387970b86200c3fe888c850b141424281bd096a00641428b530c4e11fc345907f139d189e25f84b5111e273a142c267117a216428281bd097e12d440982850e0e189c2348be5111f1d2c51c485d8d162a7a313c485096a006423f868b20fe189a142c5f703861d9c24284b5003214943cb9183100622341a6835b06ba1b2c23f8523050a1c4c4cc87d9117e217436d888f0506018c0998131020a27f406e8a52917b099c42c85610ece141424281bd097e12d400c89df1116275c40989f90f2e170c401888d06ba1b2c23f85230e2628e423489ea9117008400880f914f626ea42cc4850a0a06f415986410b051f76046808b07d2479a320c303240d0a163ac86410f2e0a143ee87730e5a1cc439987d90d722e6a3eec66320fe2b7a320c75917561ccc3b986630ce2298a142c7630d161b2c1424505837a0acc13384bf096a02340448025003214943a6856d0b4215a42aa847d158628e40f981e90a0a275c4ed89bf13d627c44dd881306ee0ffc33887310eb227e43b9833310be263c4e589d310c2058c47c839b138d14165698267158602240438525037a0acc2b48555038602f403181e903e6023445e8505169e2e1c5278a1910260ddc1ff8b8f02620ccc42f888715b62cb4430816311f20e6c55945059586099c29281bd05661d342d085690aaa070c25a84bf0032009423e8a3915a607a445e8089010e02f403181f30bee14145dc8b6717ba2994518875f06ea0ffc09888871116218442c893712ce24343ee8be908e2183c333864123aa1af43f2888d17f11f7615987650d16498c5788ac707aa) (q (ReplayFast.packedGroup 6 0x1caa8b9c5970e5545c616691f29c731f443df8e5d1c721caa8b7c61b0c7a11d28b6c62b0c4a45ae72e85a70b4a1efc4695169832a024a89cc8cd110543de2aa84f6a1e7002423a50d98b021a342bf50d588361e8c40349f58c5627d2867c6110cb542e61559196a1530ad48da50a789a61472841c6e90c6d420616091f285170a2c426414d829a464a83fc1fd053941e620b8bcca0eb16e44a88928a0bf0814395467f8cfe083c33c504f9246218a3fbc7f70ba10ece3d383b2a0930d9c821c113022e00b2820d195012540fe0638166833f067c0bc83b112be1c8438785a70b5217f427c503ba36e0262811c75109f5406e0fc828ea027193c23d500f899246b2805cbcd1621401e02b802ca00b0e4c14e5003870648a27fcc863124611ca7f9d1f502613fc602591b09fd70ad41474fe983f600b27f3c903136d3f96063816a9fc718fc23a4fe188ea1b0c7eac95512553ede15482989f3b032c0ba4f9b8096024a7ccc4c508f93dd62c485d309fe122c2394f69898e01740514d59819603e25d1c6ad05352e1e13a808496c7062c0b081951ada444c2f985890992175a59cc64f08fd2a36046805708be3ae24d7c4cd134526963b391708a171cd4285496b8a5625aa4d1c08d170d267e0468a76933b00fc54649938ebe264a2ecc75d0bb126561508f66931b130c8ec498b8eaa35624c4c75d22d119163ae86448c8f1d7432346438eba190a283c75f0a0d26163af91848ee31d643b847758eb21dd23b7c7590edd1dce3ac87728a131d7c28447ef8eb61fba3f5c75b0fd51fc63ad87f08fdb1d6c3f6431986120c6218dc30906350c7e184831e92ff0fec8b5439b88060e6a4afc30f16c524560468ba2920f132459c4903922a240a461c9151185224648a889091df265447748cf920e233a442c907110921e64838878909b267c42648b1933e22c249fc95f127d24ce4af8932913b257c44e4965930a25924bcc9a5131125d64d289a292c726944b148fb934a23ea44fc9af113d251e4bf8946909f2634427494b931a25d24a2c98d1289249e4c689269097267442548f5933a25e2479c99d12951c2e4c5870a869323d41a448f191e60d22477c8f1069121464778348801b2144006484d909a0032429c8530019213e427800c9097212c0064f65811602240dc4a7b908629ea4f3c76113cd1e36421878c92cf1d844b348618606218254fc765153d21763b2885c9497136c5254f4f8ec647da1ccc38f07313b563b28ed48c1b20c43064f438ec647723f0c08b0fc1355e3b08d569e731d848e24f2f8ec2474a6adc7611ab53cae3b291c882ef022c0bb4173811605ca0bcc08b02f105ee045817a853b023414e4297811a0a5a241c45f090511ee22f847a9e4f02248be40a38112028a3ffc7630ffd0ede18783b6876b0c3c1da48078ec6201a400c76310010ec618783b08537023414d429f811a0a7a14cc08d053105d6045817489bf118426f408f810e023a3c5c7610f151e1e3b087868f0b1d843c248058ec6201206ac31301a91e263b08788866b0c3419a465d8eca197278ec76522ed19863b286608cb31d9432c4f138e7e45ba77bc76522e9196e3b2865a8cbf1d9432f448188be120223ec45f08f9186e231861a840f0c441034ed18ece45ca5b7c76722d9146e3b3851a8a471d9c291451d8ece1472290c7670a412c460468b6e8e3b1c7458842b3906a0aca133c80904cd06f640481bc9d83156c8f24d558d2a3552706c7591c1925464bf89509d7b13142604e5d8b1a397275cc04103fa00b2594c0891651260625885a492ab25544c04eb58fca1b12569c4cb0b1217cc5694eaf808e08aa02ac05300aa0d9a592c08d16493a1631f86789ceb00c4092806a90db241c4364e67811a1ab416182989c5b0134716423186921c2c8ce88ee845308c400a8228835b06b41b34e5d8b161caa72dc27906cd21f643e8f3c9caf233444d48f78692245447b4895933e2252728c38708a52dbe3578b6e9c87010413a82309c83096c0374e3988c21302716c127091e01aa590c08b164135b6187917e9ad72d745b8881116d12ca60ce8b289abf1e844014bfd9ad6357c4088d6c97f30b241b34bf187122e9c0aa43b3861e10641d94bed86a206ea5f4c12700d52f4679f817f1e69147e3b384d30aae147a5e6c30f07652f263b3851e9127224c072899d10f52ef6269872a8c6717bc3194bb984b646a24c4c9890e152ede086841d036d2eae00e822a970f0b343568b86914b257c452487d82fe3cca038c99f10f901be038800100dd2e9e1ae8452926f1d9c49b487f931a21fa49dc99512752e8e23186af09812e7e35886af0e552e5e102802c97270764449899d114d2b562c48ad4971f1aac354872a9717109c0ee4b87853e00740514b83818e038a5b9c02909812dbe102829e96d727fc0f38a1696cf021c022808e96c71e741d84b5b89822d5e231872a93a71ab426048c593a623125a9c38908a52d3e0a080f8915b25fc4564b4b918a267446c4b438b12175a59cc5890fee2ce25a0c589167317c42eb4b358d5a47c2598c74d0fb52cb60458b2981961f82592c6ad053d2c86065859502e92c763b387630bb52c663b387630ba12c461ab87270cb5226642a891e8f9325fc44c47bd8f7a1f243954b0d83fa08aa584c441089e0d9a580c313062200b256dc6cf1091) (ReplayFast.packedGroup 6 0x4b3e1588096a59b09d411652cb80ae117c24f898ca587002c1474c0f981e3dac95fc03d011d4ade1b8876ea55f0ad48cb4f7590e222540b34c0f981e3dd294ec615090539fe0638039253939f628892c10cb6120a607d23b002e003c0098f6b22224abc5b1908b202e3bbc09080871cfa39fc24284950916125c887910b222a26342638b39222611fc23e91190c96143c95b905d0b1e1f840bc84c1259206bc3d285fb0ac2201c607911aa56f48ec0078eef0916442c2428017092a443c4c6911316c6422c80b81210072031c93e889710fe11940724f759ed648ec00b801322224abc0438f752216131c95b905d0b1e1f840bc84c1035e4af63d283b1133e445a95bd2af1ed648ec02290b516c6422c80b8eef02424af4889927d112e219c95b52bda02e031c9578f752216131c7b5923b008a42d48888b6321163bbc09092c3257a219495bd2bf00dd4a7692c887b2322059a7bad23b002644449578b632116405c77781210072013490b8869115a3dd482e858f0fc2062c0d881db222617742f185a7256e446a7bac865112a3bbc0268f6b2476011485a80172222405c01c808716c6422c063929d24fa213488981f90b123dd44e990daa58b4b140724c0f8fca303a964c5a70b4a1d343cc872aa58f127459c52c5800e01aa961cf6b010e16249159116a57f095495f52c188be12744c652bf815243c295ec58916c6422c80b8121007201c492c80e5221e138428885ef0ba2168c2e984211e9e4ade3e59116a4fb031c93e4f759dde01342458b632116405c01c921710c6248c23984ff10ca22540389111255e132c2c492b720ba06c47ba81770bb617c495dc7a32573106c40052b7a222162495784cb16c6422c80b8039018e496488785ef0ba6062c0b352af9dde48ec009800f002e44447de92af2216012c5b1908b202e048401c8e7d1cfe4adc82e858f0fc205e40c584191f3621cc43a8867115a2fa403581db221e121424b85dd131a44542d285a7037e139c276879d0a2a1cac3258480a56f405c5b1908b018e06340498f9b090a1254438910f112a26344e59112a55f012c5b1908b202e00e42458093242e41744319195255e1f8293ac5952232012c04a8f9b056a062c86d817b0ba6176c1d69274a56b10640bc52b3856a4ac68d78feaa55f062c7cd52ad856a40ea955c0610cb611ea954c04d006212447f1904f242d4a9e0c58096a54b1b0c951c95510ed024e018804b242e218c8ca8092a54306347cd529f852603141c98178a53b031c5b1908b10ca218c44a919524fa024c88984cb1f794a6e1278226a53317bc2d14e5b82321482136c26d1cb5054e0a9813f06cd4a5e2c485ef0b4a169c27684e716b71efc8e98b5aa52b10b488d529387060cd2948c46916c10b3e16782d106cd4a3e27591d2a51b16242f785a497f30b145fc528b8a5a076a944c1b3036a0d9a943c4db17913fe606581789c5b38b402685011ff14a160bc87a507614a0628b84dea4ff0884016527d831e059a93dc5fb0b45016e02c805b06cd06b60d781aca4f305e40d7895e9273134428384e5067e24e2938d271010949de20d87a3076149d61d592738bea2002938c277017d49be57188b904c949b60a5813906cd49ae8c6809697d312545f4522b88be48aa933c8ad10e9498e431919524b549662719258a43700fc90d52618082021413780bea4bf01841b34093831a024a92ec0c701c9496e0c88092a4b3048c07252578196495601f84ef029203e2929c50d09bd494615a8096a4971f4427985a8a4931a84807c08b201d48c6102861aa45b09648d45217824201aa5b1cf6b16c648c28c0c23d05a92d8e7b5911701622d9c05a9111242e09fc85a90f11dde0954916809116c6012c91d84850916003c00a804322162ce480b918110e221cc458886700d2036486d86a7248f0a6414e823d248b105c16d4b39898a2ce291dc08f1ed548e61558094a46b0a64917c015011d485e7b592311ed602c47779117016a43c45b390b504aa48bc9168e7d1cfe02440258b63090a122c885918110e221cc4588867092a01a488785fd22da023c00780150086405c06c90db0d4e0a6414e86bb0db6105c3df82db179a19442c78481242e15642d240d983f20a8410a80d9109d2d8e7b580b521e202c4777804b16ce42d412a922d16c548be7b59231222a3dac0588eef092e02d4878825b245a012c5b1d22f00da442c431919516c6023a918c0a71f7948be7b580b11dde48b4025918110de01b2916cf6b005e023a8c0c45f222e3dac05a90f101623bbc02580871fe2460488c922b8d423af2913c0b10951488e3288480a43b1f4427c52178d721a7a908c749241f0e143c44b63802a004c02791972172024c8c082a90562436c0c58175223241745b18b24a3ff0e1c13e51fb857a0a628fbc195012d479610f802ca3bb03dc3aa80f8a3b317fc2d351d38d4a1a8c39551d181ee03e48e6c755245147263a98338a38f083463351c5840a18da8e1c227045618bc19a51b783161f828d6c50108e53fae0fc8fea8203040410a51a59cba1cac35284c0a33f19c4637519d859a0a7a8ccc6bb0f961bda8c9c599075a05e28c2cff110de01a28c0c5890b1e444c8b4905ca2ff009c1154eaf9d5e0cd2080c31501f7040400980faa2fb16342c78bcca2ef1a9c14c516b8c5e18a48b551758f7e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c5e6829ca2cf2b6c5d1503d862240f257ac04b15ea0252890c6cd1bf9402607a90090ae620d42d55117858e0b2c1b350718f9e16aa81ec4bb2079402680480f507221b843c5503d861e0a72804c7c70e8e16aa75cc4b7097a3ae27b7cd6d26022122794c257062e0872733c37d01be3d22705c8b3112d37e63128e5c9beb04540164df18622081472e4d1598862c4267fc205053103d661c80f4988b194c2414c43897612c4620c7650ec61b6261cc2cd0b16163c25d82990536007418882051e4e079c1d987cf07ee16ac3aa8e5d244a1d844244b978eaa0cda584cf6f054e3d4207ac0f51612163c2c484bb172e0ecc14e829b0622081416581c106ca39743e385ab0e8e079c56d4b978b1e162425b84bd08961f3c1fb83f30b560c343aa841903820d9408b8113172e397207ac5890b1e2c2457884bb002a399c14e83b308961f3c1fb85ab01ea1d5467f8d15066d30d63e387510b5530ce6208c33188630d42988c38988714e42998df8986731046f88c330a9637d2620cc451c1631042a38c429c1715342a48e0a988b14bc29a8537188937763fd870a9bb316bc4c24dc993b6256268ac041017934161af841d162133fe25d8b67066e0a741fb83b2994712247b84c59809e0262628c3df078a3762584c58d0b1e07d42259301267e16ac58484f30ea21d5436e86e118b240f4628911719fe34146514cff9a0a33fc0b18ddd07be3722682c6211e522d9c8044cff9a2a34141e38cfe9947336c65183c7195d31460fa903d0b1e163498085890da606046288fcb032a455281ec58f20d531660fa858f0b1a4c042c4903d224241c48b38c591fa52c2636e8b08a56f1cd495b534f8e760f7c18e87b7268f1fec4d54e598ffa2682584d33f0b5607d42c7858d08964c04228844f097612c49a388430dc220c436c82c71cb213bc584803f20fe4ca48e84b0988a2113c22584b1017a0a0c2568b67008647440af801b0626032423f8b091d563c5e9a48dfc9cb307d42c7858d26024d3c72c8f171f2602f299dc04b00d93e4e25d808f002a0a7278bc3350b1202c47c98f171ede31647944e598b1e12ec72c933aa69f07d42c7858d260212ec188829ca69b011c07b5343a6864d2e0c086d2a6934d2424684911df14d2689184991de14d1e0fa858f0b1a112c98087650d9a2c42346c68d0ade1e2a62cc1950302314662c8c4f078e31429a2c2ed20ba465a9a1d1f72683463c4e54b11964a2c441888e5ca67f20f40fa533d8d0a3b526f9c0550109351605884a68957198c25582831bea37cc3398d44a6773974102829ca67301744c649d3811a274a99bc17912be05d299ac7e50b754cce2809331809e11ca997c6a70539067e0cf8174a65b15a4252532b82f24ca6013829ca64f01342395325824205f406380e510f646549505323801e023a766c3731d994c861d28178a63f127c042856708f94c7611b866904c54c6e113822b0d1e0d1a98cc7310ed94c5e2458ef8a62b092432d531380ce19dc2a68ffc92c322444b053118b2a05da7a1c5c31e861c845b7530f805a2c041218366a61b134c2ad8bc89d9b099476684368f3704140e681308f331e643cd84c0a617078404e81bea613102c3f650898cca2622775c2ad05213b6677580ad015e3b62775d08901563baa983c4a100ae2ce2982c7350ee54c0e3ca8a14a603103c5e652ff8f221fb297ec73906ea0f4c42b52fb9046107c3678f4e9e931ccc2a2812d1e921dc297cc80f080210ca97bc70f0e26170c28e835d10054bd63658804a5e70ffc21952f18a56261288ac7330a8a204c88a8770a5df14f43b852ed820a15146ffc0df025937f66fe8d4d1a9619946a44dfd9bfe19cc3368dfc9bff380c3348dfea5d70ffc974c81906ee1dc4973ce4908654b962c484c909814b8e33d885512554b863ce829ca5bf17ec86d52dd89664b5653485d10842200295ed23d11cd4ad695a8f9ca50b098490bd2170c45257e20c895e8e131c2428352758b1242d291dc58f0b49485e4b188baa23312ec2d251159c9210c2889c5f10fed44460189216a21f13b48e941518b1e05e209ec151027a0d9a3fbc4c90fed41068208862a21706847ce50f183f2213286dc7cb0b4508660fc8218a16b132c2e9508b85d6025c82ed19511b1405e2f885a69f7b064404b4f6b898611fa777c01b010930a62ca81be8da73dac36992bf1ddd303e356900e8da73dac96986d296c74a1426046d3a02e1b4c5b1908b181e05f482e91112476004c3f081af1ed6163c0bc8017010e027c95e84c08da74b547de804b16c6422c01a8c0f1ed6405c0be812120ba44442c792dd2216117c36988c72476004c0078015008a1f840bc90b50316106493a8485092a125c8879115131a2ce488981bf24b60d441b0810d023221cc198847d10ce12cc034825521e230a417e8298985344647de90db05ba3fac15a820d185149d65b1908b0242012c01a8af88da7117c2c7804b16c6422c01a8f6b010e21944388be900d6496c8878485222617bc4c685110986174400d927508f61b4c26052dd981e2d8c845911102fa41740908fbd009600d4245806b10c646547cd818b0fc2004c91d4b2183622c828cec6ad233938b62478e2ca5b7184439552d98b261ac426052d791ee266a96ad2d31ed5303e7b58c0f25a7010c04746338b1218ca968c87924b5) (q (ReplayFast.packedGroup 6 0x2ede0458089176d4f1e29e8bdca78b152c7b7c7351edd4f0e0b18a289fa3022c0468fd0a7831e4c50a53bf883e20129dec80f27771e443f753b9882e0eda6add1ef17ba1d246ad51ef8a6214f42a58bb3173627ac079808323dd4ede29585b89f0f021c7c353b59c923dba9d9c1c114bd290e0ca8a42a763470414853af936e02fc21282df08614eb62d6939ca757100497453a98ee24e9e3d893a592ea2642935d26b1fd528b63368a2ca747021c7bb52e98e5e4ba29d0c5f303e94e7e3e785a685bb0d8416e539d8f2a1fba837c19120dd4e6e1c0875304460cda9ccc30301794e5e3a49390a72b104c22b428583863d941425393870a0cd29c8c3850f154e3e1c2874924514e361f28e729fa3105c6a04faba71a3eac0c78fd0a71b06540c6909c94af16bc2d98a56a717117c2308d70a713092416d53878ff206ac2eb48bfa366013c45f8fe292af21e44ab5385812e417682e82eca70701041908273044d47b60fc91a68ca314442e8426b84d619448f653218b1e4c829c0c7d50e554dee2c7937aa6ff0d9c5fc83a1052d4dde0929376a6fb0174016537b874a05da9bcc1f905254dde24c806ea6eb3fc41589373a0ba0baa9b8c4b90db14ce622f9338a6df0d8413d503f82fa40fa9b6c38306613b662888ed8a6d7004c0bc536987560a5a9b3c39505254d960278fe2a6c72b0c3f05361897200b26abc5791aad4d7e8ee84f501f12eae0078baaa6bb007422e847ea45b00cc9164d138fca344a9adc6c3119f233c4c1535980ae11fa9abc6110cb14d5614b802702f146a602684912352413c7f1419b819e066c0ba535387020cc29a8c329044d2ce602e8b38a0831a9c82053498c5e18a4395530183d2028a968c44b088e1bda92fc371063d488e185840511ed056e1c180f302b5459e11b86458c1e19128b2c19109554486266805d0ca611fa884c3a505352dce045859907522dca86dc6a125ca357c2605075845608a40ff832b0e55416e999804f25a224b2239c48f009a140483a8472a08307f41d2829ca07b12ec35a85a888eb013423a5013885a17940ef50118aaa1472804d19b25f9400e3418f2a9fa71c9438884fa9f7716242f890da9bff16244cf498586de37fa099c109130904ae099833d02553ebe3c887ea9edf0dc43b84f6b80c2488a02fc05f24bd3d9e3f286c09e2f266c3b94f09862e0a9c63b4ed98b12130c2e84ebd934a15f275cc04d091601aa753c2611c7f3fec3b94e3783fa08ba70ec5470ce21dca6f1c4d109c9377e95e831e9b7b02c47bf4d7b9af6450a6ddc45f1d79301e18b8c068463183c1184db980ba131c23e4db7898a404a6d9c42b0da535ee24a8f009ae304445e44d53898618226a2c04d23592dce5b9817894430e2451084569a7f06340b24d15832a3e6a685c5450e661dc23ecc5a10e9a1f62684c57913cd34162e38c438842201261ccfaf0c423f4a5fac5c3105e1822588c3051613023c05f4af597923dac28e49a38eb20df408288ee8cab0f541ed83c91b89097612e859f18ee0eec63d459f84ba0efc1e28d728957012c820806c85770c341898bf484bb31e46b883d11af5050e5848f66826b04d46c68d770776361a09ac1351af60f1c6b9413587820f4c6b8410f8916448a07ac6e101ea07b457a80f51a161f3c3e38c39028607f437281350b3e40f480482870b1616342c785890962070c40486bd057602f416689a318862c440518bcd1ada397432a86110ca6003c087834d07f2476c29184a9045a36cc2be833501ae3df46dc84ab1a0a0b9412e8d091db134166a48ce91a86354c6a381090e7a16c449c4af581ea342c3e787c71872050c37281350b3e40f48048af49873163c2c483b31a0a34541668f6e95eb162c2c784b1057602f416680a3021e310c242858b0b12397458886530a4615f4487d3490597243c77f42bb828204ec03980d51d71050e68587cf0f8e1b9409a858d0b1e12ec2588143003a37c43b3876506a6120c37082bb19463a5a15dcd0b0f96057c09a87c70f9e402407a858d0b1e12ec61c8143040237c413e8c431c6e448403f80bc82874c0414c41359a161f1c3e780f516ce400c6858b67016a02c43e387cf0b3e1f2c81e900901ea047c2c585890962070c16580d7028a04d40a1804316de029c07f81ed03c2006c01382bb05520b1c88b827b0eca1c6424186390dc2351478b8e271d4e38fc24a8af485770a1c2c6858f0b12202435e8c43164a2c4472e8bcd1ada195437086110ca60fe413d84ad05763bfc9a484ab1b7236cc7848d098ebe354c684823506e60b940848e1d1a7d0aee15d9349121f12548a042bb895a09ec6d98db7095636e412e8d4919d2350c6a98d471aa2042439e85b31271097611a825d04b610dc15d88d7121d36e66f18ddf0ce634ea6dbd1651aa634246db8255218d36de7dd905b032a44226d9cdb31b6e33f46e08dbd1a5a36fc6dd8db906e619cc2d9810912d50b2e0588d0b0f8e1f3c2cf903d201203d42c5858d0b1e162425d84b11f262f346b6835d06be0d3416586d91cba056c37086530a4640427b7c10d03812bd601a8af49a1b112c1fb4b9781e62e5a685c5ab201212ec685844b10922b6c3b18d0d1be20a62686c75507ed342e07a90090b1e16347b781ed22cd34266858d0d0a62342299fc47122652c462c784bb09622c446b686d8a603) (ReplayFast.packedGroup 6 0x151c45e8b7f05ce2184548470783860dc439a8087011207a40f780bd14be27ac5148063020a036c54d81288d3b12fc31386bb157e042c0438089274648445ee869d16be48dc0ad8bc503de02f44f5854d0a7215145bf8bb3173602042d08a910c060b9c2e188bd10262f920adc10b24222f749d1853d0a8e14c42a58b9b16fe2ecc4f5811100fe056a34ec10b24222f749d184bf0c4e1aec1f588e508b1189e04380230022022434e8b5f0e0e2f74313822f04564e8c3c588e50171189e3838bdd0d3a2d7c55f810b0116021c04681430c4e4e8c9c6837f07d62cf45f08a2911ca26ec50e845b14be2ba420a816305122f94405905691cb07cc0f693d91789189e3838bdd0d3a2d7c085801100422c543138ae9143a2acc0f981ed15222f144f580f7145248cc2a580db2001189e0438abf02861a745af862707ce2cf4144923711c728a458a808b0022023401081ed03ce27ac07b8a5f01b6058c7ec46278d3a2d7c90c8abf05c22a441c3870717ba042c471840f08b607cc31348e3957e021c1fa81428e0f1a745af8abf0216021c0118011279a0e2c9088a530f1208bc387814311c62ba4170870691c7022c0468411076e0fd234ecabf02161a745ee921905ce1c1e9eb8a908d3b2afc045808d0d3a20744098bc517ca48dc0f4885f1116297c59e8ae914520a24171816320991a7655f810b003212d40468089117a3e1c17382e315222ba4430823d05ae2dfc16986cd0a6a15042a6835d08fe2ecc5cd930d13d51a364728a5e8c4f2f8425e8087178a169c40b8f8e88a3019c132410b82162cf40458087011a2afc2288e7323ce3f445af8be115d20f5c1718f5f02162cf42288e7316be2afc045808d23ce2f841eb853b02162cf4045808d08a20ed43878d41069a008c0088303045648a2228c62702162cf41dc880910be2f943ee8be10f22238c22882df08922d7c200830315220dcc218890b12ea46245cd87550dda4e445ee872f0f61189e0858b3d11c6114422483b90a770c0c16f8b5f10be2f942008809162a0dac218890d10b22a4491993d506362f7439d883517c1114655f8087011248642288a9105ce14ec5af44518046004455f8451045e486404380890c4e2d7c2258a29279202e403e89eb03a6211c5e24627811a02241718ae905ae1b843134451811a02243ee938d16be28a438382e705c62a44574823d082e0b4a085c0870112042c5af845108961a32228c8e302162d7c2288abf00460044046869d05fe0be41158ae927a20a2486e469d91c6114455f808700460044044814304561e2c05e453b889602fa228c10b16be238c04380230022022455f822f08a214ec346c449017d14ee0118011045e2afc04381431eaa0be45744451810e1144225814282170e4c471808b010e108c55f83bd02161a3429d89eb0d3a07a44bf469d962a0dac55f83bd07f6202404380892792072c52f93af104914ee34680230022042c1178b15157e238c4048087011207bc29d93c914be1a749198a9100fa02ea34ec08b010e0224787468d82162afc1de84230726022c0438bc50d1a1a744bfca5f14520fb40b18f308d3b2c540438011004207844f58a2907da3ada346c10b162a2afc47188092792073c0eb8a5f13d614ee1b583bd07f6022c0448f65141a16b45db93cb021a2ba4031807d02b206dc1718a9101ae10844bf8235152e2f92085cabf077a0fec21183931012022c04493a31ab614ec548837305ce10c448487fd13b61a745e289e314be1a347b285ad273a2f945bb8421176606dc299810b13d51a3618684bf004607844f5854b0a9214fc2998bdd16fe2e6c5d98761070a1d249c7868d09a60fcc30d87bc93c70ef41fd842313c628a40c58bc502c607d49818a1507062f943c98b9717c22e6c41093c693c72f140e7808b010e278c514469d877a0fec404869d104a4f0c52f482583d248347b293ad17c91a769818825142914ee6ad8abf077a0fec21183931012021c044853b178a1a7404080bd01760b7c17a81c303d22ba421a8a2914be24240b187fd07351a7629d8bc527462dfc34e89eb0a9a2f7441b83f3271d1a7629d8bc507024e8c03e8b9703de2e6c6ae8529176514ee1c093a30d3a2dfc29d854917362e5c4f54d5b810e008c008808904561e2c9cc482597ca1e4c4128be08f170e049d18275010201f45bf89eb0a9a1e2c5ee469da3de356c34e8bdc8f171d243c54853916e214a9edc23504c14f662a589eaa23f1cec18e48e3897a021c25a808d01121bac36e80bf05ae2ba49ec8bdd27b64f7459e88e316be07cc0f681e7107a20c45e289eb1452297c2eb8be117ca152c1e685b3223d238e0468abf05c6238a9efc3770e5e0f043c989f108654f765ee81c30116023442f8e73075e35041da91e710922d7c52f835d0e422f840f785f90e5e28a44f5851d07b22ecc29c92eaa7b71bac04680890dba0b5c57481c30dce20241dc87cd25a22f845af872f06ee0ff4219890b12ea1ebc3c98791167a217c5f253d9897e20d435d53d78d32473a9eac37b162a48cc9e9c73506354f461bf93cf8e9e48a29e6c8390716293a9e5ca0d021a05727aacb15010e023455f828907863d5286ecbe107964372796c3d7077a2f843ee8b3c952f24344848859152e276c18e8265273a1cd4331880914222f72787cf0f031a3cb29e4c0871e89))) (q (ReplayFast.packedGroup 6 0x10cc48487fd230e2afa128c25f178a056c42f8b3d07f60f040858525011602243468bdd25d2070c0e7825114bd1a363d58011021612f400c84b50efe15cc2b3857b0b4611f45bf8627a24a12248a544fd92220fbe4ae85ec8737070c0eb81cf13d62edc52f428582b60bf4445425f82b6217c59e83fb07820044404810b0a4a20ac27e83af17ba24343978b7b0ee1056e0ad8b5f07362ba414283b90782097a142c39b15d2056c5af87ab0022042c31388490f021dfc142837306ea2a444f5823d05ee06f2142c62707de2f141cd8ae902b62d7c5f2828525f20b7c0e181cf0d19189e1cd8ae917ca056c5af84010f220044404810b011a022430085f509fa3d9452f83af1212276c3f693bd0d7a16d416b8bb305be15542b0855f173627ac88a8bdc875f042c008860109fa202404380890d390e6e5f2815b16be100400888090216021c04483af0736180427e86270d3b2bb42184627802220240858525121a2dec4208bdd0e5e1dc227ec10b06ee0dd45ee857913d50ebe1eb8abe873700440ad87ab10922f145af8be50f222024085852507360cf41ba89eb0ae6159c5cd8bb3231237648fc89a087370fbc5e2839b02b62d7c5f2828525f20b7c1d743ef8022056c3d58849178a2f945af8401021624241f789db17364ef42ac85af17650ebe04380890386075c05c807d13d50a16008815b0f5621245e28be516be10043c88809050a2e6c1f7843122f60eba1f7cbe502b62d7c200879100222024484890b13b625d49de91890b660ebe1dc83c114be0ebc59e4285978a2f945af84010022202408584bd096a15642b98bb30ba20a142d7843713be1fba1cdc15b16be2f943ad80111012042c25e84b515220b9411a837307361c04397873917ba2e6c2ac85730ad62ecc2e889eb050a23e21cdca911452056c5af82e506e62f94200879100222024199c3d913f1056e5f2875b00222024085852506662ba4205815b06d20e2c1c4837f089e0e1c5068bdd13d62c545488a5f0e5e1dc41848235020a4b5a199cbe50f220044404810b0a4a022c046808915661044548884305f62f7416b82d30e5e0dec35e83610ee2263c4ed87ed0fd610342d693b282b7056c5f2426785122afa0adc40b0f221eac0088809021614940458089108e210c5e28bdd0e5e056c548837b0ee2263c4ed87ef0b5a16cc2d78a5f1766104c120c1190381056e008884317ba211c5e28809021614941808a5302b64c244d98b7b12761dc43b6833d06fa198c4f581bd04822b7c5bf85710aca2e6c6ec8bb2837b01f4141415b810e023404482ad05623c42008c10b097e004400c84b5011a0084044815b037a099c5f0833317ca203c405880d16be2f745e284fd070e270c34c85790aea15ac2af8ae9162a1e1c4f58b7f173603f45d9847d0e22037c42e8bd90db21afc46043338216056c13381bd011a022442f8b3d066613f41c3841515d20e6c529845b097a022c046808903ce07cc5148a5f0b4e058c7d382ab20a50e6e085815b037a0bfc199c85f0666042c0ad826717c206f45af881917ba270c1f743338216056c1338be1037a0234044839b167a189c5f2869d16be20645ee833313863d54574469d8c4e2f94085815b0c1a06f2313c10b02b6099c5f081bd101e20345af8bc5060207cc22c439b8216099c5f0885f1ce62f944078b5e84bf3f4459e415b82b62afa0c9c1070259056e043808d1eba042c29284bf0116021c046815b0d76064c12f88bd0dd20e6c5748289167a1f748f3879d076e2c541dc83e7069a0fe45af830706d62f74218873527690e6e043819304be0bf445e425f85423d4a0c9c4bf02b61aec043802300220234044822f04560e044e187dd17ba2cf41448ae905ee0b5c11e86db0d9a0a0c7ca8adf01022dfa0adc0871f2d042e313810b06062a42085c70724661a7412f8bdd06f6189c16f8abf021612fc18282fd16be2ba41fe8f2d086224344848b7b13b6056c59e885f0fba2f945f086bb0e5e4bfc3b786bd0cc61bba0adc62705be0bf4574830516be0ff434e825f17ba0dec3839233157e3cb4218890913b61ff4486823502b62f143ac810b011a02241858289073620944778fb50326297a383c69d0022008c127822b0c4e042c046808921a242bc7d886df21a60bf415a8ae88d3b0044011824f0456097c5ee837b0eb2189c55f810b097e1c1c36f86bb060a0bf45af8ae9103a204c1fe8235178a2f948c1885f111a3d3c52f8b3d0b860d3418583bd17661a74084860b10a21f5c72293cf27a91c1e12f8bdd06f6189c55f810b011a0c1417e8b5f15d2206440e881307fa08d45f08bc517ca460c42f879714be2cf43ec830b077a0a245cd869d17ea2ecc2958a29038e41f234ec25f17ba189c16f81c303de10bc4f589a31219097e0859211162a189c16f8abf010e0224181830505fa2a445af8ae906e648cc1e783fd046a1a745f0873b0636239c722923d1216097c2178063125d1a76085862724220c0c54892330046004411780190e86279c3c289eb0d2e3ac45bf4627821612fc04380110032022431386bb0d3a2f749eb874313ce1e1434b920a8d3b1a7458a8abf0f162f1491b870707b628a23c5c10b157e1a743c58f87010e022440e881116be2f9442f9213167a2ba414488e3017d1e2e34e8b15157e042c91b88e516be0f3c3838bc5103a) (q (ReplayFast.packedGroup 6 0x4f9e0bf8395231d4f960668d5c9283488c4a053e397f20a629ecd3d909594f860ff861aa7bf0e540b452eb855a4baa9eec50d0fed405e2c49016a7b3144424153d58c9e120a9e9c2ad05460bb24bcc5c50c1125a624e847e8bb325e44b485d8a76713343b18765059a1ab436c4147828e4eca5c3c04109462e1a9e8c35d06c20b5224dc3d309354f2e067802ca7930c34188822ca4ff18fc93f4137807e04dc06480f8a78f051c19180faa7870d6c0dd427384e609a41b353bd8946486a9dac50125dd4ece192934ca75f07f457453ad805a03245fc411d826e032408e416f822605ba5c5c18f17154e7620b82d4a5d70a8c97553998b9a2122982c04104e64c129c8c027044d4e3619480fa971705fc5c55387836a4dae1688f68a6a3107c2088848a64b388c2458e88a463131c9184b399d362ce298fca4b00594c5e74384891d292ce674c8b3924fa4c2a7afc10f1ebe3bc2986c2ad0d894c2e895848b1e0106b60fd81aca533043406787e0a4bf46444bf41dd885a178c0ee41df8306077a59cd25f24fa3dfc94c8b38a60b0c94113529980ba4b046bd4b39898e121402e847f0c962ce46bd929920d63c048aa9095006a11944499303a5a640b2449c12112fe05f40638892a533017424284c708fa143c22f914d01124a6437a52ff854605fc1ca8eeb1cae463a977c18f0b714bb6781849522893e4e1d28f9326d6023a975c427072a0bb49d888d890a323ec42852998b1e4a6296cc0cb26994b5e2c78176a55b17ec92e52998bf64b24260527f855a1b0a93ec0a51efd05be20c816f037549e693c8489092e3bc293cd12909163bfa651cca31ef9497e7bf80a524be4562935c42d05e1498e47a88d8a4bf125c78047d5a4ba16943ea8e5ca4bb169c2d584ed1cb949662c78ff8a4a710ac0ee5237811201440208b00a467089493f517f802645fa918c7650ece01742415219a07a1aea909c5c70b9a16020d9c0590366144c0648139023948363b28482a023134c8084f9d819649e47ce520b860608a28f7c04d1789463e0c78168a2f71a9c160829aa2e70c3418783f4a2cf0c4c1878178a22b044c086934ca21707f483c50dd8b3245ca83cc29d20f20a62869c4bb0d754346287872aa15f005c0158226a0fb132c0514321864208a282bc4b30d75414e3a99228a09b1c3c38f86369fd316a42d384e70c113f9e3b3811906cd3f66353829d1a1247127dac7d715a93ec608681589e5300dc7944701911a1c02142c73705093e9e15a926a8cab20649ef459f8caa167a7cbc057263d3d261be8f489f2b0dbc9764f8f8e5e4baa7c3c03924b139f62618e7c97d300d45f44e7f82fa39fa24dc3710935094639b82509ecb17e49c34e1d8e623872087c495021d3d7e24393169bb3149c6ec4f5580624c9207ac5ff01e93d4e39992ee9e871074985450b8612142a1d7c527075d3cc61b893d29e5b10049de4f11880e4e72787c66922cd3ade39a925e988b13146224eb18bfe41c2757c5611e8539ce1b893049b6f101c9814d5d8b22494a2ecc6690bb1356e26581b5083e028a685c3eb27a13426353907e97eb20dc6844be58d5e48c25cbc383172d2f86088930c94971d9c52543998e8a0e625eed18f02d92f66757822897a3163c6dd4bc589123f8a5dbc10d037d2ece2c785a697371f5c54d4b7f855247ca5bbc8f30b752d7e196872a96af1d4c318498d88be263259ec08d25b12c562f985a495db127c90d4ae9808e4d4256fc87f11550036440800c957f04840714293915e47041494ab38b124a6254dc58f0b512a5e35383a105352a46020827503fa297e316822a94a72dec47e4a298986130250ec8b311912836076802c93f3144424e8db693e3017496349eb8096496a4f3c05d2581245648a872a93c713044efc46116ad26ee025926317d125fe0be927c92230484484c17d24b923e63a3878491df0ab410c82eb11662372472c5c71005238e2ca910a876705c41d948c184aa012c01988bd80da222e4318861a32a48e2415c4d30a3520960fc92ac8fd715845b747dd880e1e541ce8fe70fd9126e9e9849b256d1e2e06581728f03117c0308fe88e0f04442ad81588e0320144df841507e51a764f892f88d1b1e4c3d7415b8e6e056a29dcbd11ed90ebe2d8813285bb1d540799292850b0f5c3d742678e6219cc12fc37b0edd09461ee82130635056e3c983cb0f5d0046045808d02b62f8400883b923ce2cf455f83c91451042e1be8d0a8023056c5f080110216208c5f2410b84be00440ad8be1050a042c59e87dd0a75042e1428b5f080200440ad8be10da61f34404808b011a0224128879512121ff44ed9303273a1fb42d686bd04ce2ba40858a5f083a0b740e0410b8022042c2d9818f178a18049e442678f2a0a145af840104a224243fe82670739097e008828516be2024046808904be2cf41fd825112121ff44ed868d17ca1e541ce87ed0d7a0b5c1d7468d8022056c4118be0875f099c574439b89de0cd2142c01102b620f45f0425187f60ebc5e2815b17c200444048251050a10cc1bb883517b90a161cd8ae905c62afa12fc15b17c20044045808d23ce1e741db8abf0f9a105c90c82e315d10946008880907f60ebc21a8bc503aa28a20adc01102b609444188b5e84a3056c42f8b3d0f26004440483c107f6097c5e2828515d209444f5837503ae) (ReplayFast.packedGroup 6 0xe0c07f52d58c564692961c05d098e117c044942326ba4c7a8f7c47f1da2120a8c7c0cb075205e2840c2fd1ed13e7608c851c9c074b0c07246158c2a196a6fcc7530e55378628792d4984f1f946134b5b81523cf4035c0a900d519e63158df880d701aca474473896216a2035c0a91f3a01ac7bf90811ead01ae054806b28c63e747bc8329006a122c23786bd015a3dfc3eb86e907ee12a42248f7d1f0618fc8f78de112560c0430e88551c0619e43b58f7680d702a47bc86d3050e00d4245804d28c602247bf84731c6238bc799887d072a463c7bd84cb16b63ddc093806b10c6248ca48518f9efe463c44b8927292347bca484b5b8b1213bc2748ab30fa22d6a9b3c1f926cd518e05480ad1e7a3acc79093f325523df2701c0ad1d663df48f7892b12aa249448c84910c7e38bc7188e030c3a3dfc31786291cba11b427092df1f063d9c7bd86b91565380e0568eb31efa124431f846f0d7a12a47bf86eb04523e0c1a38de11c0637f29f9c6e91efd4b560699462a4170e0c9f950b58362028a286c4b30bde143496a4e058b2a06c485a4e038cbe196422e834f0e222f626f0c7d728a61a8c9058659068e380c7028dfd10320c046f0549781a635727cecf9d1e9516ee0c785bb12fd52562658dfea6f306c42ed45b78a0235143f2892912a216da7cec0a91f394d9e0638395109e23249bc52e3854a4d9a7ced48f1efe122c3748f7d0c4218fc12c92e323dd11ce2c78f9d165a2c844af818b0b4e3dec27785dd08e63ddaa49c595036205d2006c00d28bd52463748f7ca91f02b4759548d806609648d4548b80160a52a44c37b04c14d562c79354a90f1d3c19c50f38d8625ec4be88c7124e43cc1474e57a3a6514a4a5ce571fc919fe361867f129625f29add35b2035521655482111581517e01b8183062e038a290c1110a41086e18b821aa5df1784280818f25de05fc4a6894f112a249ca2f8166a907431c24490bca9031224744547fa2b212248954dd58e3218da6d5c3171ba936a616091768b7722544a685ba9293138c310846c910b22144a44d259b5234943368daaa8fb16042c58522a8f71f5c54d856928e951e627792dea8ef04340dd54758fae2ecaa39c5c50a394e063e19380a86f1d843b2870d0e3250daa38c3d3190d51be25889811662169aa36c38902b151ae27580cd01f151a63eb941ea8cf1c9431b4aed80ae2bb2a32c04b222130a66148178a8c7139c26f54278b12509a9b4c2bf26d123d647a8eb4a8c30d841a78158a43b034c90e545f800e46b2a2ec12509c630c2032c215000e01940715355874a4d52a2dc057093e02144e78586a5c34b8483c53df831a4f7a9b3c1f926cd2c562c48b14a8b312ec2d45457894211f2a2ac2bf152d514e3eb86baa66b065499a54518fae4862a27c3910af20562a26d2110f121d14116541186265042a25c2a9012d512630485a6a88f096410c495f965a49644af8a9aa80b0c34a02544585862c92a21c9db0fdd510641b9210a87f04340aa543da25e122c782429f861e0c4414f543b8b361302753c37b1d4d3c1e7838495091644c2a1cd127090e44fa54ace45152945868b08493091244c28b0d161090e44da770cee1090e3b72a1bc6390d3d4a4e3a99292a86b015c2404e278c962f92712ce271c4a0d9aa19c5450ee52be60258af8a863009c00a80fea85f17f42d552a3a5463ad259cc14509de2ce4a0f542da85a124c2449122a85b45042439128a8571d1c2b98634a85321cc4939332a84f144426185d2a84b168c469c4ed11a5508e02e847c9e0f3c1c2438ef2a5b30ca496c4101801204029dac5e127694a2e293928aa84305245c3541f8bfa507627785aaa83705142fe85ab03ea342c07d54198192148aa0bc14509de03e2a0ac25b23515036a06915aa827118c0ff802ca8230c3407e540f859a3c9aa06c4892259502e3a586389b931fbc6e485e8a81305249c65407827a07d2a02c37f06cd0b2e1658493092e3be2775c3951dd5193e3279403814e3dfaa00c7670ec6175233dc63f0cf525a62638968a7ff209c7a753fd833a1f829f9c2dd066a1d3c2d552c58822115284cc7610b0938b63b0858096734f3c07d464f967249f47bf864f22012e0e0bf8121062e2e0a327c64f212927c621490988c9f4fcc78089f1006a45548a18e2d225601742639303006a450c716912b024e1784271889320d64b143698b671f2643248758255054207e4037886510d2231c4a391a70aa2457427f864ea58b049c213818303be22a4455807110ce4b124f8cf0127e627c294fd1a716964f4a4f8d15516ce43249818255006a0484037914d10ca218c03888951162231c4bf906b0b1e27c48758f930da60a9c18b8183042a002c07149f1806a0a840fc91a7234645748ac89f12256013494f884a9727063c5c9897ea7f71d4427a53f9824e048481253f39e0242549f98b67229a4fe483581b126c54fe601a9143024e432412a806f10ca01c49fa9302a7ef134c5e453f589c624229f9cf01006a453484a85ef0c6640b40908b6721920954037886510c601c449193f320d606c493a84ff0a224c9c89553f3a12a18cc816812102fa031c07284e125194fc6423845883bf048c0ef53ef8bf6169a9f2c415100913a627493e4a71b13bc9c653ed8a1a1caa9f5c18f0b75193e23e84830c9e12b29f4c6570905)))) (q (q (ReplayFast.packedGroup 6 0x26947b480bf16ce4db2a8ed20b2622023c6b2534ba6964192a8dc30507061044666551983c6545e20981ba848f1044123940499b70e0c0768cda946b078c51a5515879632029f4c81119c545e603084c527d13e4603f917898a7314c2ea8f90aa2707b40aa551196ce4db4a87c0f1011d54369698154aa171e2c0b9917f26d907ee0fd822aaa1312dc2d25489940a1b4a7a3ced3072a3b9a753c2351d4d38fe11a948906f61ccc71f4f3b90860d1a5adcf4716b63cea6b2cd651ed932ae63f8cab07963322099c5b50265330e663880b1985541e43e86d2aa0b50d423e84c508b9316ea8283cb1962322c62d8c62aa0b317463a8c8518b708d462d4c298982118c26f4b47998a32a41e58c7c946b104c6144a05940a2b2c5a383c914693306660866b0cee31b2660cc650cda3302a47c4b10b52182a26fc4df0f521caa79bc763082a501270ac4110eca0924a024c29985206da66eccc318de19bc66e4dfd83e2523a6b3cf3702fe3d126b2cf2503023cd26b1cc650ce6330a657ccaf1bf9336e19a871301a932be65786670cea19c46b34caf995e19ac3378d64995f358c33b8e14990733743348c6e985330a40b9424b99b632bc1e58c82848b09141254cd5881e333e1c18305199b07b4229424b8496283262dd4890e5e3fec3b64c5398a6316c66685b519a9316e2d985b1199d314e62a8c530b5e316aa81ced108fe148aa80d23320a528360788a0c847708fc11d54dd847a0274a6e536f871a235403e936ea9ff1e543fe89db073a0ab4984485383f2214c10c54fd8d9e0b52a7dc497237953e62778b14a98b064496741938a72064a8ddc7510c6d08ee11d802ca20f184c01650b38f3e1ffa2a7c5010bbe153a837c23d05b5411e04484cd23753eae2ff8fa58f9616aa3fcc7f9083a175a785cfab208e41bc7d2421d8d4e0a6a10bc03300d1001610e8005042d3bb63d390789dc73bb485994c51dc53bb6776910704aa3c2a776c25704b23bb2a7bc613040d536e2e28e5aa88f1c9438f859aa14b00cca235077a0ee4292a1dc70f29b5186601582070e4a1c7c30c943aa9eb0434a79c5c7037541de3109076a9b71c7c31c54b1848a185c10353338cea4ade10890c6a3fb0d6c1a6827aa2170aac91c82a129613c9e0ca84aa93c71efc35a87d113c537161a385869b4f121c9994da589da2aca6c6c6a7221535de013817a85a30b4479344d589ae13540bc43d187a235dc1f083db1b9935de1e88d8d07be35ca1e8c3d507b20f446bb449b8ce6084424d4cf5846a0b848fe47b7847a536a3d9c7b30df61eda1cdd211070a0e6a5eac30d07020d9a21cc41303d606fa21ac439067610d25e0c82929c12ebe1ee83cb1b8929b6077924294b71cd446892b694af295c5ea8baf0b6a296a52bca57178216c45364cf399e6368467a85b51b4d33ce6d28cf30b5e33ea6d2c5b10b6636926e5c3bd07ae0f3c6e554c984aa531612d90c69bd3204c6f4409b8116026aa61c375298901ae0e1806aa83713bca0d4bd181162f42449c031112519561fd8654a3db0a848f641ff8c5207fa9e4c38b29914b362b094c2a56b032c95a4c9b8e82326a1cec40707394a1e02092cc9bc3165c6f0411d80a604724b4c05d12d13d0e0868f42a02304648084115822a4a1a5b1c08b16c523be15088eea0eb4f2483a4b1183e62c42964c4bb259153c63cf84c09a8b123c6a254ef891a22faa76c18d1cfd535e09094d6a9d715842ed54e98b2a062c0ba54e78066095403652d58c4a4b520ffc1ff0ca624daa72c0a90c9d538e0fe92e09c83125c72050038d9a400a808c5c52021363e6c78d930a563642a70c6cf083e2002a6fc2d7082e0a72a6ec41d05b5536e20e8fe69bd3202c4088de8a9b30bcc1c392c4a6e74dcc04a54d783222be2a6ac48f009a35148278e748dab1b541248614a31f16648c751d98f9647629f7c7cb27dd534e287859aa9a3015c308847ea99f193c05e4a298b2a022c22f8a28a31b463414a53b191be0bb283ec1a10fc12416028907c87c70e549d8890507c5533612286170cb94eb604481fd2759532e082854d24463c5aa64c8430d1e1e1a75bc0db1d6d531e2bc92108937206424d54c583964bcaa61c1f1071204440ac4ca786364af41314c9b86de037c18f45d98d1e3ce22cfc75d0c1e176212ec25d0b3e329c64d83bd1939329e1e783c3194d53060238329045d24de351861a920f15642b7847c8fef16243fb8937120d0e763ca839ca97f136c08a80d4a97b17ec9cf54bb8e8e1e22a5cc415081e1ea2a5bc05d098e11faa5ac145296713bc07d54b1a31a406aa57c255117b012c45e54ad8fae16aaa55c311061a011c116404586220c340228226a6fb0224188831308be4df2a54c6a125c94b36188830d0c5a4b32a53c30f061a111c1f640658012019214fc6a7053d2d2e8d382ad05d72d2c175519d86220c3c8ce54a580f601d401654a3809648e2a50c7d70b1216a2721c62d1c85026e187831302e6459c04d84b71601527e2a6850a8d5b0d5c1aa8311061e0a5c14e86ad05b5526e043949aa93b07e410dc0370435526e01e9006a88b0c441879444a65f0c44187932ea93315fc2c1877f0c0d401e188831308be401aa48c45f06220c4c01f9006a82313bca08548f8aee0572a08c03f02925042a31c58f22cd45ce3eb9172a84701cc016531f81f2) (q (ReplayFast.packedGroup 6 0x116a101c38300220fac13481f1145a193403a87670ac24e2c96680f11d5e19242399459047e0c34224843b280a0154122930f0db21bba03ac38300220fac11f826903e228b4324820306be19342d484b70b1214ec3b087190e1a0d8c3b281f10706112430481490aee0cdca1a807526da3aaa101c26903e2080c20a8383106642da101c61704051c1e20886f180f2023c518461780220e0c11f826903e20cb40ac85fb09bf0c1437c420380220fac13481f1145a1934324847328b208fc1f28383061a137c383833701e2080c208843f087601cc231802d0c2e1b64378420388c60c34a028055040600b2383c71f08c61c94020907500ea193625e85a88c9300441f5826903e228b4a2c823f07ca0e0c18681551bfa05740768329065a15e42b085fb0e0e193422d835f082a137c37c869f0c921bd226fce5d09bd19361868383002209a40f883eb145a37f40aa80ed065205742bc85610bf62bf42f783e50e0e0cb4a2c823f0876280434f943725ea5014122864d096e137a500c01107d609a40f88a2d08e60e0c6fe815507ca4b4c0ae85790bde0c3407683290ac217ec57e870708760cb4a2c8a0106c63df4657824525ea12dc6144a01a80a1d946578e968e0f0bfc8fe845a84d300441f583830b5603cca89801107d616ac5cb80410e0e07ee13481fa8e0f07b400883eb0b562e5c02080f3047e0e0c383815909ce15cc2b88a01096212f425b858f0b1a035403a8bab20ea504c23e876526da1a7c7554a0180220fac2d34075808201d48f2468b9756028c786423f80220fac86981ed047e514451685a6847f283495f8a0114c60c341c1801107d60f9411f8f37141a07b486990571ff205e40bb801b08263f9ca0285d10e1a06fc19b80ad1a1245fc22d868b0dba0b52531c30d070600441f5905721a608fc79b8a0d03da28045a38a631e763e2c182807d00fe32bc70a8a30968f104c7f385d10375298e82b83830dd21b9c22d8413082228c605f80730145280600883eb108e08fc79b81ed21a6415c5188413140128c61c183050a7528b61c180f30ada0562500ca010c152866a5f80d509ae15f2506c1ed07060c143644a01a9d6181a4fecb4718d108fe182823f070607b4364807903f62e5c008838303da1b2403c808f28a23de2364d50d01850e7e25c86ba847f0d6c11f807b03da0e7a11fc01107d6415c1ad823d047e1a2c180808f03da27f2345c0a303c601f41cf453b83e2211c22d439f860200441c1845b02aa1b9c531401187060c14008835b1999092e3c885b3081a372210fc405073d06f62d9840d2775020e1e6868c80ef284c50f8a3b144e28cc3998a0c8023092c3318f3b049606f466d853b060a01dc331838304fa476c03d80750106088c10f8479002219c45198a31005900465158011005911e650c8a1b005901de12595110a760c1403b919f0d1601fc364432f865e320c66c432f865e31ac3328c6c865f19b43398cd680ef06f4a888c4b05ba0c14125866319b614ec667835f1e6e33541c18c5308f2280419780770d910cbe1c18753066a414c112822105ba0c34a80832f282612dc25c856509bd28065188a2d1401316e25793708d9307b406144798ea60c3476a8611219e117c23c84770d92540425e84de98a71d4c182824b0cc614ec6608e4f219e1b746b1424b8496312e41e83051ac52d1e63985b3189126b64d889750f59092ea8883050496359c16e85ab1ec5092e66a951b2a220c1436982dd04960a8c6b385ab1359283629e8811197d26b67c6821d1eb1092e12582dd19aa14ec1828f370da632ac39e8ccf08260fe46258a0d2a1e26b46b38c80935b321c644880b0b6614f44d64a0d9086358a125c24b0da528166438c7f191231e463a8c8518ba1ce440594ff131e097a125c53b199e3cdc66a82dd0706092c6558753066a28140f884410b56051465692112a1e14f466e93e922c5281666a838320a61d4c19a8223044214eca888a05199e104c1af8f37060a11645a38845141a1dfc2b38c52941b0b741c18753066a414c1108a0d02b92d1e182845904120b7466a853b19562814667841307f20d7ca8d8f370706545462d852502ba0cbca8780770a822d1aa87ccb119be0f2c6424c5b9012547ca878c5b19be31c47538c8698b7202462d9521189632242d98847190154861e582e118c5547e6458c97079631d2a87c9ad2a1e322c1e58c96aa2b1ccc39c8cdeaa1f26b4a878cb10796337aa87c76d1d4e263c6318c7313b63c424d6cc87191232149dd89ad0ed93fee7fd950b86f608d413153f186f633d2753c2e11d4d33861bd8f5299bb458c40b880d19c1334e32780c0995b32b4a8a8cd29983330466e519fa7e219d48cf53f199b219dc635536d8cc6197465741bd860a359c9b68cd5199e104c0bb84b102e6006c1c1878b066a1d4c0699311060a4fc4a8181bd2a15358e0f68458997f1db44d68f108d17358c65f41bd87061a2c0de53f187060cd43a482dd0afa07b40ac536d99aa333c20983830f1601fca89453b860a14ec6b3c1f127e114ee6678413060a335416e81ed08b24db43c5950f0a7616ac3e58d670da55476a7280c0941b01cc197c32f01da03c41868a0d282612dc25c938b09bd498e93193d2aa1f543c9b6c30503da333c209951b19aa0e0c19a874926da0554020871302b20b7403f857d2a3a) (ReplayFast.packedGroup 6 0x3b41948159056e08841118753061a286406984390e3e18a402a80bf059e1bca21cc1591432034c3958599089228e43d486b3171e1bca15bc62d047d03b695f801102ba112403c88a300ea1d4c1c19243172e41c40a48297056e01cc07642b7811a4e8c4508ab7157614f4563429788c60a5a076c0750706490c07680f1005a184c0ae8753052f18dc373863882bb01d40ae8225011e0e0c008815d0652056403a8079061a38c47bf916b1ef101563a9830d25b6015213bc4610b4e13ea12fca27144a48ca101c22504421d4c1869233040601ec134415d80ea1d4c12f863700220f9403a8383048a490c96980ed01e22e5c03e87190e4a118c308861302ba185c02a841500e600441f580790b5600b425a82b72a06295c7c44055861a501402a824c84bf0e0c12280750ea6004413b8613060a116c1ad825e84ef0e0c03a924301da03c403c8149060a116c2098a3904ee175415b938b284509de186838300220f9403a924301da03c41f58079172e05243488245052e0c1422d835f082628e434185ab0ea601cc03d82030f52277c01684b5010e11fc4508f890a4220b2134c7a913bd01e603a807927364b4c134423b86021a4c22d835b04f901e642381f1145a00441f58383048a08ec03c4083a10618e203cc38303e2211c1228079145a01d400883e507d6490c0aa8159044a023c041827685731bdc31686f484ef19343038b212621097ea7b8a970c7108ee07881f1060a116c209823b029201cca4780a3162108ee0f8820682bb2c843c5408388e617bc21c83050de101e61c181f1108e091403c8c5f010608ec646408380220fac64b83e519161e4c4518c950e5e07c45168c8f108e0ee41c18c29132225d404182df08b6105464c880b0f5d020e0f88a2d0022323c4518c9507d6325c3978c29132225d44c791f90a8219dc1f28c8b0f26211c1dc838301063ff4031815d0ac232442458993189a1ebc57e880b1931020e1f58c97046608dc79b8c9319321d9440594050876441203cc083108e07c451688a300220f941f5838303e20ee411d830508b60fe420a807905c231bc6388c6318ce3194639825f0e5e0a24a7f85410fba263c35e876d0cc61bda03cd10504be337c6588c6f0512485411a88ff11ae0ae404880c1017e01e4047425f84be31c44058c7284bf097c6598cc9198a338c144951504ee30a212fccc30e5e202c6658cb51852294c90a4083908e07c451688a300220f941f583b90706020c18281f1048a31d462e8c79190e321422d84151912202c8828a0529fe19dc4c78c7d14c63e42122c41105f6116a041c84703e228b4451801107ca0fac1dc83830106349c6d68d9d1b0e1ccc0f8830508b628e42098db119f21e5410f88fd16f630a46ca823b8aee3e42041c84703e228b4451801107d60e0c041823b158e2b241228da30ece1584966815d291e03c407686ef00e62c444bc80a2848b228c0088383108e0f946c28793189607c451683b9164213fc6d78cf7043e23f449d81330a4a14a47c88d8e8477020c0f8801107ca0e0c11d8d1d048a28d46c4424586f600441f28aab155a1ce40f88a2d00ea0fac1dc838310161e448c489a716f630a412f8a630ee235f433681590a56360c6c0824508ee4cf211dc0830e7200441f283b907061e4c4818c4b1a52202c11d918913421ff44ed8a00989707c451ac3051471240e3c9873900220ee44818a3498530dec2a086770ee528d642381f1145a00441f583b90706312c51a8c289897211c0f883831d9130a60f88cfb1643104c85b4a358f2607c44059189134e26845bd89db14c63c442d68608810707c451688a300220f946918d9b1afe0dec3c98a351b3e202c0414a3583e228b400883e51afe0c2c4518d9b0eb2211c1dc83831e6e3abc57e82331b3233c4202821f02122142041c1f1145a00441f28d7f0f26228c6cd872f108e0fac1dc83830106269c4d08b7b0ffa298c10f815902ba33c407684390c2e2c8451a423b9a3a08ec6724903843e240c5a3c9ab0f692bf620a81f10b8e10e44019519231e0552531c37b0a4a15dc3b887750e661cbc33b8dec94631e449d34a0d811e2282500cdb71e2205842d6951891ab4e943d948a380ea1d4c9e448a19e9a3d8c1508f5890671d4c31c482d8b5a33cc383c41510051bbe2088247261d02e604780b88d171054416845a8c9b3cd4792817d1e7d192608485b1032e228c450893b11f6141c382821e83f701040fd44bf908e1be21ced3a50d1909de4c787fd073909a60f6807d05fe030a11fc0c324fa02fa11dc793043e3964041407580ea08fc8a64207811e030a101c4bf26c101ee25e84b7005901d6134884704d207c4324807502921bbc2c4860880eb192403c8383002209a40f881590aee01d4a2783e507d628b4a2c86490c9a1bbc25b82030bf601ec95f84730b1e1624a8c869f1c2a1a2c14d94b1284501ee1c1807b04ea08ec13b94a5066e116c38884110536081a377c01107d609a40f88a2d0b51185e2098617036d01d6008864904d207c41f2838300ea004c01380ed02b217ec2f78203087205dc06a8713066e23541154439882610e430bc0ad08b5080e2c7858b01a901d61c1801107d609a40f88a2d0c9a01d43b3856127164b3407883e524b2192423982030c2e5464290860900ae10fc98786f08c2f07c42f885c50e0e))) (q (ReplayFast.packedGroup 6 0x337e3b2824906cd2cf634884a4922b2cf448a4cdd87fa08d41b9926e8ef7161c2bf877b27d9336e21482a3253d336601d821899af00ec64449959eb626547a84a478afe291c2c24cd58ece4262161c2c30531333e3e683291a1933362c685a8999706a40fa4cc98bfe4e7a661c49f0ca64d62660c1ef0109153e3b5854e997f434c2d347d5a4ba1f54273938088f71d9c3b2847a897b1a9c4cf84bd28a532d63eb916d24ba169c32584b1126e007423f4cb39c22384c40c8dea99631c8438787a709f216a2656c351069a06fa655c0e10639244e1dc891304b912f62c584bd09624b5264cc37f070e08b264bcc95073d296e1b88a5a8f8b1ee43e289de992b1f043e989de858b08041629176992747f47284c918d4e021c26682cd22ee0a6c00e802b01460ecc53b4c8f8e9e0cd2609c2a11825323612a8033158d2cc63cc8b309917178c99a4c898c4208622e4c5c91f39321e11c86bf131122960889502832f101450a8197114a2402125c53f0495321620981be8e4f14b43934c83846a0b941304c818ad6510263ec3fd25d131e621482a705d931ce35386ba98e34c8c9604c6f8b2a05d2429c0c710a531b602b84a1010931ae3c9821e97bb06545ee8d1498d34d0468a4c5f9a2a06540638f7498a72bf499d4c4d82360472625c6b1074e41fa60ecf2b22ed306e25d924b251d1b1e15887e50d8d3066030865708fd305631f8c13855a4d6a5fec2a922ed2f6615690f295fb21bc04a42eb85d647b2563c04b267621bc8d84abb895a36e255bc04727592aae18483ff2336240a125c1cd101a092a531c37d0a961cbc9d44a5786ee294e0e392f2945b14e4475c1d125d104ce399852b026623ac3b84a2586ee1ccc0e58f951d96215a4dac81d136928660e880dd0a8a206497483431e9128161c5878694030e2c42286508d3b075434e49b586ee07549738f529267107482449038e760f4c18d48ff870a1d245ec938e91f315bc47c48d78ad623e2451c747072215cc3c448a18e8e15643c4482d99363b2c4c247dd8b2617423cac5370f17041c09847278b6a103409993bb127e26d2094c06702511c161ba88891216462c094421b8722086a378c74927251bbe3a48385066d1ab6398854d0ee5046e08d8df48ca31d1c2b587888c2f14fc08281cd1309184e08384d101be142475f812e8b771cfc1088ddf04c516de2698af4896b1ce418e88e90ff624cc4d584e50e0a1ec223bc01302e90a7e2ef829e85830b047b4443b9d16121c7434311862239da14fc48f0b6d0a062fa865081db1f942dd4045853e01140768e99265e39dc1508e70808b03b4391871506ae0d541a58359008a3a6437486df0dd64cbc38e8e9d10021e1c74f8e711d2a39a41528e2f0da602cca5392d31c420a047308e4b02aa09640908c19183a306c35f881318260bec60a4045841201147174439899617cc0d48b42873b131c02e8db90d12120a078c669256d03b607880ed062302cc71740ed9c5e03c407686e91d3103b6076871d01e21c9c38a835706960c443c3839d0412020c1408e950c4234921cec0f1008b39a41818044862303c43758e98856f34f45fe880f1032206c708421b8af21e22078c21b1cee03b474e80f1049e38ec15893730096013c1418e20843703c41ab834b0436097c13d421b814a38ba078ce7701e2086c7108255053f39a412fcb671c5d086e74680ed01e239dc12f821b1c7649f43738e9f00a2022474e932f1ce20ab4717835706aa0d2c0589173265e00f422d831105aa2b64580421b81da03c473b825f1d3a0adc1ab835501220ac416d8e8d1d3203b474e9287053e39a473881f9234e2324459829f1ce207e4186821b042235ba10dc21b22e61b4a15bce7701e203b4725839d1c420adc746425f84be3a521cec25b04aa3a5473494ab0c5a3a6215bd4111d160adc717803f061e49647298e9d06ae0d541ac830d062602c405280f71cc201fc16d8e3b036e0ac40c68cfc856f121c141ce87293638ba078ce7701e23a620aec2b126e503c60768e9d01e24cbc73840f181da0d5c1aa8287055a0b5468c40ed9d3238bc15b86df01da0d2c1ab828301e23a6471782b70dbe2d9c73480ed1cee057474a86dd1d3e0d2c38a878706ae0a0c710932f087200cc7388e7706ae0d5471d807905a60e7221cc3550696029c22d8e61085a347a1ced4af1a5e19c46984311885210b472f42b786220adc74c43119c5e03b41ce8091293600f4188830d1d0e01e4027843925364dca21cc0911d2a01e4734825726e50e7671780a51c750ade36f8e7684bf0c44186824f04ae39a40208226844b467435642218cd62f7a0aed4c906ae0d541a583591c4a095c70d40f18e4e1c54022863681db1b6c74c407986220c3c1548b251c760aac7384073a32e10a482e40558b9a108408c88030e42148a008c01103da01541c1815501e201ca03ac0a91ef101ce0478f788023015403c801107d60e0c2d580f32a2501560f68079114601d400883e507d60e0c0ae8449257e03b4194815900e6088490380548443088c19488090ea60ee401484b7297a09dc0bc864d04be287c5198a371426280ca8a839d19c10156039801101da0ca403a822504424afc03c83eb005a015438d80d5176638d202ac07501da01cc1108225005a01fc008815d087e0e0c1f583e500ea228c03c8449257e) (q (ReplayFast.packedGroup 6 0x3826336866f1711381e1fa860c9c0307cc1234dfd88be02042544df797122e344058b90887f10fc56c4df59bea2b226edcddb153937d65fb83d716d137ce231802b002e4c6c6f7c7450c6d37b63328b889bbf0d2c38a87869ba7374c5f74ac595922b143368a729bb729fc40c8a989ba72fac40c8b649b9349e46e0cb51171220645c64db7897212dc1c594b908ad36c603389f68a5f36c42a3852f177536c65c4853116f136be4ee854b171136b600b801f24e1368e25b84af0bae368c2ed41cd839a29740eb8a4c9b4715849c54d9f8e9e08b26cecd831f05366e3aa83389b332c0c1e38b2a9b2f4a445aa4d958ada13da6c7cd8f077a0f045664d8f95620f2c5b64d899b122ac41e18b029b130ef41dd8aa8839b07340e58b5c9b0f361c55683dd1691361e1e183c71599360e00b808e94bf00ac00b8a5e9aff1d5427c4d7784b62b1a6b7cb79271627726aecb99174a3556230845f0a9614c44f08d71172934f600b8461005205049af4d31942e2cac1e68b6c9a5f2fe402d49c786a2271a691c05728ad33d62ed85d70aaa2f2263dcc7728e231ea670c08b0b1e48aa4b0c5e912c204aa1d2c6a7074a35dc14e4cdf874a4caa663c7f30bee164c7b287dd0a26158c1398df298770c4c0699348978b013c5e24b059e7e3db40c18f24907320e45024af589c6409a4d4c8d31ab9258e3168f7c9283131c25448bb9b7612a2447c463220d21165049394868716bc4ed91f927760d0c6ec47db8e5e2c1239fc34d069e027465682db0b5a1af47d74703870e0c0451c46858ce64fc2324c3eb107a0dfc17d92c4850b083c39b867304ce265c4c8896512ea188c3818284896b3924691446b83da2d4a224c1fd270510fe57b881915e50d1639792e90ee20d0c7ed40538116014c9e5431f8d0a4d5a094c36f0e7e084433a831f0b7623a41a291f502510fe6399943287931d448f44319820a0ffc57142f986f21cc43398ce085e71cbc40b8770827311ac6c28138848f1044179845a82730e2c17c83c9048e1b4c6cb846b140a198c09c8c3b1aa20de49e482450d0e38046e08e07041e33d418c860f117638244b187370c450cee39d820d06760c6a18cc37907d6331c6e980db041a0c6419dd2bd1a5d091e1fc8649108a37ec41c8e0910120f2417c813918760e2c3b0843f089212d46e983e5198e365c6ed87930f66269c4d089a91c2e1ff44ae8c6b242a343c6e082470bd216b404e87db03720cec0b08a14848f0c34292853f0a6637bc6fb84d30232337c1238af48fb717a42d68c850182040c44744b5827212d461d4649908a37ec09c8c3b03a6331a25ac36f1a790fe636983c99b2e0f2441c83f91c110f261e483b905f204e461d838b272a343c0e28cc687930f2429293cd09690f261e48839096b38246cb83f987c2331a1e4c3b905f204e461d838b08d6281422c939508ae198c16f8d0f082204146e083c91ba61bc49c780d7041209c46a88379046a04b4926826087930e2c1dc82f908ae103c6ed83c31b2d0be61c5846b096a281417c83f907720f246ed840f0f3a115437487da8793331c1e48d9687f30be409c8c3b03ce343c66389410a4a070c369810507d60f9c6e98ddb06de036c096888711121ff47228d5485f304e461d81e71a1e04140f98dfb198e250429281c31c121df46e982f907f20f946ed840502c6061432480dd1bee15646f743f98716331c25a8e0905f204e461d81c3128214940f38d0f020a1df46e9846b0de2035ca0f8e831d0224c41828d5106f20fe477244b5998e20e422584b48efb0dbc06d873b07be1df21fcc455258a0fe46e0823515c52506663838b08d61e2422593cd096b382436982f987c2365a09cc1ed08d6360c6fd82f91ba60044663810d0222343c2ea8df70b62072425a8573027227bc2d590a2896b11ac6c18dfb05f2374c6638011021a343c0e481111bee16c42ea909d0a4e37bc5cb8b671e810be62358d871b1235441b689411afe20e469e8e0916a61cec25a86350cc634c418e88e705f235bc91e8d971a5e370225ac80906da14942b98def1a6212d26bfc9411b1235441b68d8708d60e2c3c488a308ae14942b38def077237dc3a08fa1063925066c48d5106da11ac6c18dfb07161044209840f1b82343c6ed82351b1e1e2445185671afe37bc6fb83af0ebe25026c7c40f1bb60db441c8d3d1c120f1c3694d8988d636126c3c0d71b0e15cc0ab8d8900fa35426c4cd870ae64f3470488a306da34f469886d29b0f37bc0708cc69b0b210c4984d6f85fe35ba6c1c845043511ae3a28e010e8e11ac6f74d81823251ca6bfc105021230ec2b38df69afb027405f4d6f9aa208346cb4d63820e20b26aac31d0df6087a69ec809077220e47048d97198e1cec3d9934f134e036c0708859187637bc128831b0ae638041068d551aa1348e1fe843094af04242d8881d14ae0ddc298890d16f624ec6914d3187ba365a697c2e127b534a63a293c884c708dc33782629a4b16242d34d238a0e1bfc3b84185a782061444e89009a3311c4779405f80be120a686c75f069224fc8ea4187913a061a67ec54b1fb6338202dc05b014509b60338cf2823b13ec27a811d04da4ef267dc36f223d065e0b1819699f3038406e89d099ef29645338539138133ce39f8211194d33c60f691a0832f04140cb4ce3820a488a670c54b0ee5) (ReplayFast.packedGroup 6 0x1be23dace25002e007c3da845f24f23d7c347856b158211a455c47b5810a228c10d8ab90e8a11a4560442f94c211a452a42af88c6117c5c2885d150506266ce8819146506166ce881b1032108c00b802907b21ed406b889d148e3a0c74f9075055e03dc4f980f920fe0dd40e88b4506160fec0c28a6708423a5480885c725ea1b3c5dd8dd31c1a10fc08381891b2a08e42929264855f367440d889d148e3a0c74f90750846035c1ec881908be372453381c7154a0ffc0798be1163e3a045dd830906d6447c5a2875f0212238472287a3137e2b8c44f890b29c216b40cc842f055e10fa552c1c701ae0f6400b802901fe41fc5a283fb030b058c0c24a47802e00a452388a301fe4844a63857b22c62df2523c0d71b3a118c00b8461005203dc8ee80f9242214942b5856f0ab23bcc4f48a4717624894343837503a22a3c3af810716762f2c11b812d06160fec540489d802e00a4552889d068e428a44ecaa501ae0f646ce88190846118c2308e831d3e39dc6e9875d0312365429284f10ada155491289f317762d141ba81d1020e0c2c1fd812d110e1ff45718c6b0472299c21f86cf1d2906263ae8d9d1d063a7c83a842301ae0f6440c846308c213cc9128b4506160fec74080f313e60dd40e8818502c6299c74a90110d9e2eec21f810704720d2444e81889d03035c1ec801700522c7c07b836b223e23843fe8c6b14ce372621081e529e936563ae8d9d1d3e3a0c211881908c213d48e5875525ee538458f8bbb087e0c241b5911f07fa08e44708ae30212299c472c42111c92a966ce8423096e005c014845f0b5203fc07c83471d062a948b084a51b812a9622f81490aee37223dac4b70f6a40647928d9d1d06206487b8d95154a2c7a6cacd9d1d063a7c83a842307b22064231846108be0c241b5911f11c2441c7408be10ada2eec27c875f0e1e1d44a708bdf087e0ff46ca8ddb10ba0e346e98f0704722b8a883c3d906d6447c474889d03a2062287bd0f309ee43dc58f85250ada2eec4f981d1020e1df2792c5a91b063c9280cc7b5220e42741ec842307ee40628b1cb990d1e44c62348bc6a20f427482e8f248f6b1ed4883909d20ba3de2883cd9d1032108c22f8e831d3e41d455290f3174a138c06e8e81220e1d4c5ef84691b8215dc253860b01623e12883c3831d060cdc5b381ef0c9943ce230875509f52a966ce8e831d3e41d421184b708c6118422f85a90eaa489427c8b450bfa17bc2b6856913e637040e890451e7a058c5338d050372539405286db24f11ed61ec8d9d1032108c25b846308c2117c55285a70b52427474f8b1f20ea0c241b5873b01b63a045f0856d177613e43af870f0ea253845ef843f07fa36546ed885d071a374c11c8f0715c623dc47089a112de240c31087b513121e4c35e92b916893c1e081810902b207945334d9587fa1d7c1b58309042208d4172890311c23914571890b020604242178a6703861084a794aa587b2367440d8d9521e62a94653cb1301c22e62552ccf908be389410d85791aae1cb43a293d70cc61a1c65384e301c22a948984ca788be2e745858b75150e2e841b58f07042208dc0318ca69b2b20642118e83163e036c0708e811b2a2e9267cccf91616036c4f050f39f2215ac27b50b79de62dc45b6880d16b9320600b802917ea320407c50a3914603da84ec4b708c2169c2d487470ad613e282ecb670ddd35ae82e8d6aa1331e8c1db94e10531420e2b6898aa0ff118c2308d6d065a489283ac4b7005205e47a881749d3f3a7c40c881317fd2d5e2318b56a0e3118c3a2868f0c61417682e8bd710262f3a82ec81d102a2fea829cf13159941265e3881d17bd389622f86970aea129258dc20f15612c3e230845f1c492a96230845f16262c9c58d8b0708e2389458748e795922aa45398ac106ee204c39a8f0d0ce62b4418d92fb11ce2a9491e8c829fcf12e4015841f0d9e538417b87a3053a46027edcd0514d53e86231820d041e2c8c4198be28d2b118c31886390d2a42ba7cecd9d096e005c23080290b4e28dc2d4881914663e562b588a324221d1c07b84f89f2312dc3a382769f1707cc2d34d9f8056005c3a58d9e9eeb2af45478ae716260cec5e94f6d82c607148224f63802e007c0f680849eb704144164f59946e28cc40b8a269ea3171c4df4f4d802e00a407b856d01fd39de231845f1ced3d0654e8b8d17c64ccc5914f3f9b3a12e40158299053a091436783e707163cee79d8f3f17ae202c5e94f3f9022205c5ff4f3b97ee2fec4068bce832f29745138b3b032e27a278ec46308be1b3478e4f0da90a08341078b169b6336c45c64ef39de62ffc40a8bd29de7206c4078bd69d073a0c5fb881d17a53b9600b801f24813b2e3a684f49d9314ac5d84ebf8056005c316822c9d5f1d84015830d192a4e3c316869911fd3aae1be86ac9d3f2fec4078bf69d3b10847a74e959b3a3a0c40c880f1a0a2fea743cd9d16da2da4405881716e234145ae4e839032206c5e74e8193e620644ec4c978f524d2464b4e778d96196272fc34f23ad3966231845f16ca2a7c53f4e5183e6116a33ac6750cee2f7a727c46308be2f6c54f8a929c4b157c2e1851a9c371d8c3cb89de9c2b2da43328b6092070dac481460da9b2183462d4ded897212bc3818387048a1b62110cded04422e026f6c6671bd938465ba86671739)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22740e5cb8d03132ea42348be2830b108c6ce818517fe072c5fb826517c6062433186651cee374a0c4c18517fe36740e58e8308462fdc1bb826517c6190c6e08645177e1cc4230845f03121b3c29b843f12de4a0c461898f0ee6149429c852b094a27dc5d4869b1316376c5918211190506260c28bff1b3a072c741842317ee0ddc1328be30c8637043228bbf0e621d64230845f1a0a4aec5358b4907fe0c2c084823311ee266c3b985250a7214ac25384a513ee2ea403186890d36262c6e98ddb03122c8a119cd9d08c6117c119856b0cc2376c6e9869b04721bdc17b843e8c8b118422f85c30aba146a321cbf71b3a118422f867108d22ea41fc898f13364a0c8fc85371a0a29ac95d8b490c862efc2e185550a35190e3ac85350212488c6ce846308be08cc3308dd3047211c421f91d50b5a4efa29bc6bd0d9e1b2c21f8dd3047226221fcc6710e62117c356877313ee14d45f08bbe84cb06140e58bf706ee3674741842317fe117c29b8dc107f2376c33b856b0b06374c37d843f0c8a0b9437e86bd0c86099403192788dfb118400f84af08be341405186fd08e22efc2e1852306ba201237ec4b90056117c89d8fc1056a0a6487046fb9b3a108c0e5818517fe160c6e98e8317ee0ddc29b83f91bb615ac6e0841f0d9e53844028d050f4616b42e18a6b16922efc1ff830b0a6a11c40848d0c8c8b367421181cb030a2ffc7418bf706ee14dc1fc8ddb0ad6370421f86451599190e461899b11724a0c32186470dfa121c3b9464585ca19dc1bb845f0c8a0994641848b04123e8437490f48c8b0b9433b83771172230c3fe899b0c8a1dcc98985250a6a27dc9c58bbe8c8b118c23086fb0e5a461c9128b488b071a0c73b456b846e08d46e98f1d087d0fe66ce846308be21746e983f904723f9c21f43f997ee36746e0846308be21746e9866b0d260fe42c18ba917c215ac29a8bbe8b0719ac39985410ee6263c94191f90b0615845df84710c8e264c35e8fda8b07117c9c5913308e22efa1fccbf71b3a3704231845f10ba374c33586930eb227dc2a6856b17520fe44cd8645177e160c99f464588be170c02a89bf14d6338c5a4456b8d26118c2308751244a18dc5a482090446363c2858b228a6f06140e58bf71b3a3a0c2118bff08be1a4459e8e77095214942bb855d0ad2374c03189f7177e2ea408385371bfa376a29bc73306ee19b411b83f91ffa26642168ff2839722740e54451802e11840148f94839706145f1801708c200a40e58bd31c4a2e342348f951751072e0c28bff04622fbc5f1846308c2114434c8697153a2e342348ba911461d1c4fb922503ae072c5a44451830a2ffc1188bef0eba0d1c591830906d60eec5c688f9175203c44b389310a4a158c2bd870f177e27dc5e0810703ae2bdc4c283fd04722a02078cb2317c600ac00b8a9d045a03c21ddc34717c600ac00b848508d22ea43a38931045a3d02118c6871ced086e34b88f8839708dc3ae83fb0616228c4fb837500ce062459192110ab22efc0838a810f2906263348237077633ca0c2cd9d1036061451381cb030a06242b5889d1c4a3c742848b0f083e1b3ca708d05100a1c3c3c787a30b5a086c4988231085e0ffc3228a87174227845ca8b3306e608dc083853708a119162348a9317b627b45da8b3f06e608dc083852d08a311c41858d0c84632a0c5ba8b8113ba2de45978b8506e608dc39c81070ebe134418583fb0461072e0c28189039611442b586450f6a389444e85088f6b2c3c7a88d0511ca1c3c3c7821b1c4a227435e87b515062dd45c08b79165e1b2c39c84d10616167e2cf8b848f6b1b2c416846915d62a4c5ed89ed176a2cfc172875d0cde1ed2416cae1150e2e844f08e11172a2ccc172875d0f6b019c083882c8c8b0e64542850911ca1c3c498450997222f9c2348bac88a3367440d846308be3bcc573805507fa2ec43af84510732270c34c93d7139e21745e38b130e8e2f2c184836b173208e42348b7d0af627a4083900888a336747798a8f0f6a0dcc11a82e50cc61a1c347869717962f1c5be916308e2228c32289e912de230c22841cb830a06246ce881b03963bcc5738a5d0a122a3c49e87b58f6a22745e3493d85ca3674779846308c2198c343869717962df43ae916311461d1c4f49225020a019c59d882d861633723dac61d151e00ac00b83471cee08b458980f1179514261fe8d9d1036118c22f839913861a649eb89cf10ba2f1c589874717960c241b58b990eba08e42348b7d0af614244f441cb830a0624231845f1c4a1ed444e839f0ad6072c4e1869910ba355c416947f15ba29445c28b0713ba1d7411c836b04260414555482d973a2bac5308bdb162e27b41fe875d04720c241b58509a5fa04148cd41cb830a06242b587b5113a0f5c71281cb0cc61a1c4168b9d17ce2bac5308b8115262f6c58782e306e608d45da833b021213442948471162e1424a63893d13da48f4228482d8e6e20b42348a468ad711843a3856b1f3a13d2416ca8315ba20b45c24a4795c22a1c5d0882d85c60dcc11a820f0c1e4a120e5c1850f6a062444e8e25002e007c22f8d57068e235c04281cb24f20f5c5c88a8315ba2c1c73b8373067619a45c241cb973a29845c089ed15262c5c0e581050a860834416489d87321a3c6f947b5830a06247128ab50f6a0e6434c8303073e) (q (ReplayFast.packedGroup 6 0x5c54c822705c2275a0f8c369070e0c6c1068a9883d709840c28d9d01e2202c5b487e31e760dfc0f583f91b3a202c5a28a33060a116c4e384130022299c4f981c503e10fe61bf840f07ca115a0f5c37f1b3a202c25c84b7005600a40e181eb14ce05d451981f1168a103c1f28d4108aa0bec14c41f18f220f340c3c21f02c6061c48040f19b3a09843f18f3b030a2db40f98d9d04c21f8c0c28b6d01e20dfc79d81f107f212dc25785a90c0e182c2ae8b210bb507c61fc8ba9030a2db4078837f1b3a09843f180451e76118c012801f005237dc2348be30ea6099429481f1002214ec22b836501060f941014529946e1d4c5d4837f002e009400f802913ee03e406e8f192736490c1f28a9d010a080c6d88e1887f306145b683050fc636741308045030a2db4078875504ca3cec1bf8e5084cb12e425b835f081e09a2131c461210503c61308bf7030a2db46ce87e31e76118c22f8b2306e21cd40788ba904ca0e1c180885d17de098c33186930d362f8c6fb83f9131e26449418e45190e2bdc20894d90a760ee44fb831d01b628da131cd9d04c21f8c22f80f117523cec2948df7285a09845fb8d9d0fc6118c22f826510ba2fbc79d80f1175214a46fb866b030a2db41c38b230e6a0dc418482630472380457b426581e22ea41308d9d0fc63cec00b801f08be09942948df70a6e15b404292788a6f117ca16452988be4cb2132ca9d01e22ea41308bf716461cd41b88d9d0fc63cec22f866304ca2f8c10885290d1215a45f784a70c1e018c90b931c8a532a745f18bf706e237dc34f83f91e3a265c57b923d0d0a2b32132c66301e22ea41308bf716461cd41b88309030a2db46ce87e31e7612e400b8461095e00a422f86830d221d445f78df7046e098c27c80f7071207c45f08245177e2bdc36c853508e21afc89a42638eb614942b685550ee627dc5df898f020e11c49418ae30fce191a078c26117ee2c8c39a8371030a2db46ce87e31e7603c4292852917de09943318773131e4a0c29b8a9d046e150c3488df704c6122c6d88647071207c412286bf15ed150e54e8bf706e21cd429286630ee626447228be30d3e08442bb8c9b13ed14de6ce82610fc61a4c34d8be308d237da132c0f10a4a2c8c0c28b6d1b3a09843f18f3b04ca0eec29b42658a522fbc591826117ee2a743368265215e431a29bc18516da367413087e3008a3cec25c84b708c20e1c180827d041214dc37c845b08b20d7c2078c968a6f070c0f581f114d63d6c4fb452984c22fdc0c28b6d1b3a1f8c79d846308be14a4341865d07770d6c1a783051ca103c61308bf71b3a1f8c22f80f10a522cf434183ba8a53118c22f885d153a2c8c015801717c608b4234867304222e3434490c681e3117c078852917c611a45c6869b094914a61308d9d0fc6117c59e8693077750b46fb40f197de2c8c6ce82610fc6117c54e80f1167a37dc087826384c22fdc39a8c29132e48f41b8826304cb083456640f197de2a7411b8bf70cda2c8c39a837108be2f8c07882110d3e129c031931d0b76230c2718f1684c309943f184b7002e12bc0148261077629ec3c68e250d2e086c4fb856317a60d1c5d485a3177e174459180fd0b5e037c81b43bb913a09845f1826507161f8c25b8017003e12bc22f8b8d08d20eec5d486430d0e1a6445188a117a62fbc54e80851b622efc2e885af08e23bd2130c89d008a09941c587e31b3a12e4257845f101a09845e384511c4a1ab45ce8b810a6e07c42bc8d57048a4e2c3438aeb0db22ed45ed86bf0a5211c489a4537913a2c5c7128b8108a22e7400b801f0052117c4f680fd0a86037c29b86870d322f6c0428a9300ce3b1c761855f08e22ed229bc451173a27b406f836f1702150c22f8f2f0abe2ed429b8e4f08e2184c24b90208a6f005c00f845f049e021493442618f22367440682650eb612dc00b80290e6e098453d878d1c4a1a5c10d89e90ac60d1c5cc85a317622c4c07e84d101be14dc81c42619b3a2034132838b0fc61d6c25b8017003e12bc22f82610ad6190c5cc88a30e8e22844f48a051b0a2ec42e88687151e02140838bcb00ce0de423882371e1e387c77a896f0fd223da321c04504ca0e2c3f1802b002e117c22886ad1616190c0f885791aae09149eb938b289a1a1c62d8ae1150e2e545d086bf042211c485f464388a22c2c32182131571190e228838b1616187c2af8b95002e2274231802b08be190c543869910ba2e84333822f218d190e4f08b0b0056005c00f845f049e019c11680851dba4ccc23886871741187e4f0802b002e007c22f93d7289a2a1c042821100ce3b822b5cb7d08a22dd2130cd9d101a0114132838b0fc61d6c230845f09c211a45be861f0cc61a1c34c8b85150608dc3568b0706120db4108826116f2157c5e4938b29b6040c4ee8a51193610348cd426184220db411b8d9d101a11a45be87370f22134432187fb118615ac18d826113ba0ee416f8d668d5b1d8425c84b7002e00a4a63874913be1ea41f280f90de1190e307875b12de1c2c643830906162b745838b2f05f60f94962461f88d21cdc7978d57068e14942af89dd160e2de406f856b126a378a2b5c36f08d21fec1288ab48a6f0c24310861f1bba326a132c7e3030a367485b823388a22d5444e8e2516c211a45a841859b3a108c0c287e3101e42dc74f8e2508a2) (ReplayFast.packedGroup 6 0x367425b8017095e00a41188233062a09a45eb813914f61e3410d89fb0ac6168c5d680fd01be17447f785e3206d09a61c58a34846701541c5823301e22c9c1348697068d08c602a838b021e12141188a3504d32274022876100aa043c07884b9096e1424593874707f209a2119c055021e28d2118c48500aa0e2c0878245113a03c411984e108d2142457584150e0608c422b8a9317b60ee4560836d0cde0cea119c48500aa0e2c0878245113a03c411988a30a122e7457084150e0608c422b8a8717420ee455c836d0cd20cea119c0550716043c12280450ec203c41368a051b0a277c11986631b6e27344e283b906da0cec4e4426d862a121444e804507161d84231802b002e117c38787470a122e7438187070c3e08b4543877b1e1a520a119c36f00aa0e2c0878245113a01143b080f1140a36144ef86630d0e36dc1dc826d04662bac19d8ac084db28d4550423386de019c679821f846a08dc577405581e20614231846116e20154581821f113a08c41c88b6116ca27641b7823308d2199c5aa8747244a24c45958a7f078e08dc1364233830a087c119839113b2015458184b7002e00a45a8821b16aa168c07e80df204d08ce10f81850465087e0c280f116e20154581821f137e2cac1e3812886930654822421f830a36745b4881716ba01545818371061203c45b885ad0b86171c5ac8a4d06922cac1e3821e869304240c28b690eb236740788b7108c611843d192252576538435e86cb087e374c204823911e20d244b6893f21124bc45b0875116a9087e1c9805502530fc4369405581e206145b887631b3a118c230830d02522da440b8b5d142e0f2c4ef92250f1e2cac698805516b2100c2d685c7149a101410f8109038a23f44ec893b04c64bc45aa4403830a118423180f116e20f2c9128b2b0616043c0948b690e5e367440b8b5d1a621d8c18689df0f1e41d43ac8537149a3a1c2108dc90d9e1b2c0dd89d9087e374c081837d080608e447b8b468a6f118423180f1030a2dc41e59225021e04a45b48d9d102e2d7450b84b7031610140e289d904c616a4303405588c2118c078818516e20f2c912812916d2367440b8b5d142e117c2e180550fd6293420281c513b114a600b845f011e3dca1e5c185021e04a45b4872f1b3a205c5ae8a1701e22dc425b870f0eaa1d4c4728b550b522d8452684691b821914303860b16b216b42928577021224e406e89d8825306141a3869716a212140c28a17070a043c25b8017003e22741c889c316c2276453f808508d2019c5aa865116ba169c0e98eda821f03c40c284b708be070c08783cb16e214a45ae823116ca0e444ec81f50b4e01540948b59068e48444e186971dca29fc5a880671a310e4644e8b610722228c5aa846916a21a5c2bd8a1082532c0c44e8b61002e00a44ec812916aa03f4234853f01be2d4481886970ac640e45ac86211ac504a644e8b6108c21d1c10d84fb12622d4406b8a7f00ce04a2294c3cb030a043c2288b550e7203c45b88b0f16b2070c25b85a903de285c5aa84d1002e00a422f89d901f20374296901f09ca40c449a857511222d44245812a879707cc1e5841b896e169a1e5c10f1b0622741cf8f8c858711843a384fa83cb3594503410f832e0c1408741e383c6281c1e68aac83c70f841e58a12821f36740f18817030a2d740f4818503c6367440b8b5d03ca276429480f1030a2dc46ce81c30f4626fc95d8f5129c216b42e185f70d96293421f8b59021e374c08284090472150a0f2cd9d03c6205c0c28b5d01e22dc40cb81c3097200ac0f29075080a106c3d192bb05860eda0cbcd9d03c6205c0e180f1030a065c5b88b5d0a6e1e8c4df92bb1ea253842d685c30bee1b2c526843f16b2374c20481090472043c2a181ef13b1150e3ac837d0a7204c444391f90e122b8a087c45f00c6043c2538dc08a6f36740f18817030a065c5ae81e9032e14a60e18405830a29345958793142e34c40c341979b3a078c40b81c3096e00a420881f31e7610540f38cf1157a29740ba89e907c207ac59d830b0f261014635819711fa16b44d193e525ea1b3c5e5823915cd10460f98a2684c3103c1bf83e508a9078e078818516d22fec20a81e306fe098422a8d83146600a425b83e502f22d140f981e70b4e299c0b18f3484c306141828b6883c72c7c0f183df1465078e58f81e304c227cc67d80db146509860c281ed16d107ae20a84b9005642620f1c18516d203c45fd8415097212dc015802911c21ff40f589f303c6299c0ba8a3318d642645a241f185320eda0f5c0f117f6117c0f58105020e299c02a8bba83d7047c47491f5030a2da458f81f3179e070c25b80170052079c5338a330b4e03dc30b877d174a149427b40f1830a36743f182611e7603c44058b6903d607cc6ce880b060a07c42078b1f0056005c014845b070e0e24564808f14662a6411389f301ee083406d8f1a83e336744058b45060a271c58f83c7080e1cec18487910eb612e4015846108be2b2414e852915e6104478e824517d60d3c1b48387071207c416a8a9913e6238435e823713b61fc457185ad020e148c5dd4529897200ac14e8d9d10162b245a28305163e0f1c203873b0f2212dc231802908be485414488fd11f621644d881f108b6104c533817b063621746f68beb0d7e42143f8818f20a90c6e5648b1f0056))) (q (ReplayFast.packedGroup 6 0x154404884716a20a1455a482d88a22e245ba852d170219cc022883b1b3a24c45a888130a124bec70d8add0e9e20b471f4931907601142318461060a07cc73d84592702182a296c52b0a8a35ba228c24f0bba00ac00b84610052117c4208451113a48442b5805517022c1c1168b8d04222fd452780fd13ba0d4406f8bc9200214b45bc4901974a23f65c4846917bd23ee4ee846913d923e635c86910c6123de3a5874f162d23c63318b691c2a2d843398e5891d311c477848e5861a1d3c39548a18b422282470c3cf1559230e3b38e2c8ccb2e945d08665173904ce1bb81328c73118c35c86388a7b149429f8613271614f4764432f960a0cba45ccb590b5e2dc23fdc7fb1541228e00b8029143e03e46b248a188c23b2a448c01708c200a427d8a4509e921663a18e1a90af1d3470d483989163bf2419cca7144d20b61088b0687cf1e7420783e707611fee3fd85b3147d206e5ef866d17b51fee2d685af0efa2a2a298cbd30a4a14c43c68bbe8fef16b42d985af14d61df45df47f1a1fe43d431f91028fd711843aa84f48fd3118c41947e788c611841868df88f6b2ac41e98aa88cc319846cc46ff97be27b429c8bb48b93172415882ad1f6517267dc82b521ad141e0838887112247e44cd85070dfe1dea29fc6130b92151429f8bce8b9314944f485c913e514ce3da85331762152c5dd47b593d227cc29889e48f1b12dc23084af08be146c5e481190bad1df6230845f0232148a3bdc37d0ee11d6e1be837516d114ce29c8533179d1d0602a880916ba2d541a189590bd11c2e16b84171a111c261108e4f170a19c45f54703946628bc3358a1a8dfb1afc98446fb8df62d645dd8655166d1bee3c589d913aa19544f946ad897200ac4ca864f248d1a561bb8437121a2dec3b7872f0e622f8a345c23d23fa0b6a337c18508c2117c08c8bc90a4617d49cc4185830a01545b640f180aa03c45ff46678b622f0a330c3d307822bfa323c3fb078210c2322c4631bdd190e1048fa08603162c180461f89764b7220fc41f29f907ae41881ea84cb105413246178e8a1a52309c5251ab9172629e8d548b8f1a9c66f45c5806a3ae21a1c80d0685170e1518eea8b771d04655436f86de215a2a1c3d9143114ee0438a768a6f0e2429d450d80ae54120c9c37d03250e6e3aa839a887f0f5c5d74139824604e21ddc847077510263388eaa837b20340de43c98aae0f22202c4c51985100e1c5868a87f317bca1343df8086356217ac2f529b909ae030826a87971d0c41c439f89b217221b4c4c518310896a22822481b310549ff40558f560152006c0370019019645980d880030004032433b854a4d9a18dc58b1fd10c06390850c851317c43fb426380622afa129c49528b908ee0198b82827300e49fa410f82fa2e4a06dc2a71e51015602a83051b3a04e406d8f3b00aa043c25c802b08b208ec79f92bb053908ee015801700aa043c6ce813901b63cec3818a3906fe089c22c83b906d20d3c20a94fd04a61b2c11d8a9915922bcc58f82e1041a42c2129cd9d0272036c79d8055082a043c51c834f29fa11641dc837f06d21c0c231845f25761984144823b902e2a3c7ba866d1795036e06d823b048b117c2bb807f094d036e02a810f01e200ac00b8029048a098c4fd830515a20c0420783f908b62c9c51d80f7070e036c0e28aa1044e094a180c0f1021e091413189fb031612dc0148b4d02f63db451d4263803e09140c584af021e0154182826301460c02144cb4515922bcc144831a8603005c5884245848a41d4122823b00aa043c0788a6f060a1164123810f002e2c22123c64f03621824a3d8606848b04e402a810f01e2005c014824517f627ec5378413060a271c22d81bb0b8a2f0c29c837f011e28ec59380f70c9a036c2f78f22848b01540f5810f060a28e422c837f07e908ee09c8055021e03c46ce84b708c6118400f84af0052117c0228245070e0c04381885d048e271c22d8bfb1bee2fcc57d8413081e09943ac872f0cd608e453780a302f62d3411d85090eaa33d4593852306e22f0ca65853513f615b4785423b86020e1c11d86930c5e1be2122c055021e091419d838914690cee00b801f010a0bee182820684c728e41a78415097200aca7086cf0f460a7416a424584c604e402a810f01e236745fd8df7154219dc1cf8b2706762bec17d824508b20e241dc89fb0a9a2a24568433b81e2098c6ce81391bee2a841cf8b2717f619dc1bd872f008a0154087823507960e241ef845707720cec56843df86f61d642308413081e09945378da3169a1d443f58bad178630a4084922313350f2e550823513f64c4c1708ad0873f03c409c8bfb0e5e011402a810f097212dc1bf83f90ea609143d4826515f6277c22d823506ca0b7c008931313f5098e022813900aa043c0788d9d073e2fec2848be71bee2a8439783cb048a2bec11a83df164e1d54131826513f6116c16f931287bf19c422f8211080627ec5f08bc3147614d41ef850a880719c475580671ff50f2e5f38bfb0ce22a84015801707120dfc64c89fb164e3aac03393330422265c34f923d1e3a542c57d439f8796005c00f8055021e28d41c4808501860e7ca8e43cb860a015209cc055021e03c41c5813908a222747128a350a1109b67868a9314f2084c5394233a2622e62118c56f297504e602a810f01e2) (q (ReplayFast.packedGroup 6 0x11413340b9808a02e408481bd0472099e4148859030908e60848b7d01722d440de8b89103a36744118b8d04ce0abc1bb845f17c214bc11c82f2855f2e245a8837716fa207425b802b002e007c0148b750b463d4c4c7899923f225741848b890a7a2dd45be846108be17a42d689a516f215f41d7909b03c22942133cb8916a22df440e8d9d10462e340158017003e00a44ee826716ea150c23c426796a22df45c4881d1b3a208c5c6846308c2099c1e983c1160e2cbc3aa922484cf2df46d78b8916a220746ce8823171a1cbc4ee877b133610944cb923d03ae0ddc23184611f1e31f42198a5115ba0fec56d8b2f05ea48943a88266837b01145a88b7d08c62e4440a84011b3a06f45c4884906ee0cf41de89dd1b5e0abc0eb874d08660ccc4868cd516f61f143ba877b0cc61cc43188b80877b2df45c888151b3a12dc231802b002e118400f84af0052117c1de8b7517c211e42e88b7903aa16bc52b86d314a21ef40f08e64877b10040158017003e00a44da8478867b00ac00b801f005211e41ea8ab486672e445be84610f1a13e45bc80d70b5e041c283812c855f27745c48b9116fa2dd42c3810b0f1a263c5bc91f90b5e041c97841bd902a367441a8b8d105a20546ce8835171a06f44db8425136225d43c8802b002e007c014918916ea0abc97c830983aa11e2157c37306ea2a0c4ee8699285506f679681bd0b5a16bc528877d16f10a1648589750f6502e608480b9060a0a1420a882719e2277401580170052011470d8ab50e9a1d2c3a1874f16ea03f429f8b81045e161c58380df04264002142c305017204245be8463005611845c88045107a36744088b890ec20acc1c583cb1a521d0c343872b0f3a0a141f588fe850b2cbc5c08a83097200ac00b8b07045a08441428c95156a0a740478994850b2e145c8802b002e007c01492c508f22b7462d83c50d7e42ea11ac08f047d02e65c6805510622e3402a880902122df425b8017003e12bc5c88791050a2a0c15785d116f20c245c2884317123824297872f060a1db44c789db0dfa08d456e8a5103ce3d0c04e808501710c261578b8d00aa210c5c88b7d16f216bc5c6879100aa20245c4852f06f63c741798add131e102ca2142af971a2e443c8805510122df43c68525055e2e144218b8906f63c741798add131e102c4ed87ef037a16b43be8a50855f2e3402a88430f1a14945c68b910f2201544048b7d1712382439783050eda263c4c889db12ea1bf40de8add14a24d440f3873f08a60ee43ed4285971a2e443c88055101204245be824f070e011442182af17121cbc142878d0a4a0c244c789db0dfa06f456e87b714a10c267b7877b160e27740888010850b2e243978055101214bc5bc85af050a26cc5bd893b05e61db47b7877b067a088458389dd1bb24e6c0798b74850b1e4402a88090dfa08d47d78add14a21af417a4239932225d455a83d70f6508d620685b527750426084852504722a0c11a8b8906f60a14404883b105e2e345c8872f0ee226444ba879117121cbc40487ac850b08e45418109046a2e241bd852500aa2e342188b810e6219cc3b98997247a099e5c48a83170219cc015801704562ad41078685218e2b7478e869e846b2a0c02285dd08c6005c230801f0ec221042bc889d0abe15ac02a89dd010a2e045bc873d171a0de4083875f09a21d0c70d872b17221e3c3ce8b2f0616101c1038b5104ce0bf456e8ab5046a21448c3426780aa2e343b0804508c611843a1872b0f3a2cbc1338c95156a0ef4369426780aa2e343b0804508c611843a1872b0f3a2cbc185878f113a2e0437a86f90d7a1a1c2cf4207802e0c140f98206847308e45c48841056601545c64239849e0abc231845f10ba0c0c0848525008a1da411c8055171a10c45c0822104ce2d440f9838708b237b422d86f506be3252133c73100aa2e346ce804506ee204c3b98b911322386c722874f160e3c4c55a4239849e0abc2928809108e20ec4178b51171a2e441bb872f0f2210043b8898f1336276c2128f2d0fda1bf435e8add05ea29442da8b790ac2277441694c28213099c54182af0a062e240848809108e20ec4178b51171a2e443c884510dfa0ccc56e410984ce2a0c2818b89055e1d740228d9d00aa2e342188285170208845a8873106ee204c5c8918325f6386c5288add0e9a1d3c97b83ff04722dd45838b790a5a0c24084921e8a0721049eb445180aa202439789ac866710043c880551012118422f8f2d0fda16b435e851b05ea2de42da8a50850b20ec231845f10ba0c0c0f984590c1637b43eb86f484cf005c2288b89050a0b7c1998267171a20ec6ce850316a207cc22c860b0fae193c588450390260b945c892fb15b9099e2288b89170219cc3988759049e118422f80551012211c417826716a22e444c782e50f224a0c4ed8add1e5a3c742d6869f170a146c3078f0f16f2140c2808ea5130d0cce2188b8d00aa211c5a882e715690a162288b8906f600ac00b801f00520a142188b8d00aa211c4178b5117220ccc23c482d87ae2ad2199c4010f220154404872f066510c6022883b0e961ae431c8d9d1c362e444098b51060a07cc5b3823e850b11445c48b81050a10c44508b8c88630dec0158017003e00a402a8809108e20bc1338b511722266c200842508620f6423c428588a22e245c0882d171a) (ReplayFast.packedGroup 6 0x37c1e188d082b72c2c5ce8ab913c2084c1e1949e82a7011405c8153105e061497d8e1b10ae0ebc8c1874f085e24041338d9706ee0ffc0ad816116162e745708a1f038e06f455c42d9890e44aa0dec2e3152a3c4a0b0c0b902b60ddc3a7872d08d2150447b87730a1628944c8820911f639140f7831d01ae09b4181936e82b71d3c0ad846916160f3c55c415b91ee0f3c56041538172054c0ad816107a60f041ec81bc850b1d8c3f387a3155906f63b1846308c2283c50987a3244a1f9c3aa81ce82c3054c05c804502b60b646ce882302c20cf40de8a27050a2c4a1a0c75104ed0a161bb828514a629743378bb10a6a23547b741bd817201140ad82d902a6058419e837711aa06f219ec4b7008a0b646ce88230b4e117c5e78a33163e07541b5828514a610cc53383fd0cde2bcc5dd8f1d17d611c41fb910c86674134373943a84a32ccc2348b3e82c305840a980b9008a056c16c8d9d104612dc2d38251179e28cc1998b4511fa2f7c0ea83fb174a1cdc3468341135627cc212875b0865094625b80b9008a056c16c8d9d1046169c0b081530ec60ddc39782670ede26444cc899b12ea25742128371067a1d5412881ce867b01143b1846308c24894395878f0679094605c8017005214f42c380f904a240c44f480dd17310dc63978377096e169c05c846308c20e0c1a081cf14a610bc29e810d03c219bc3d8857d0f1e44745af815884a3151c0ea85ec839f287c2348a2a82c3054c05c804502b60b646ce88230ec612dc230801f095e160c3f3878f0fe61e8c2d3825106ee1cbc19e88a502c2073a1a0c0f321e5073e5e581cf17610cf619e8b3b13d2289c1fd854d11d50cf6397837702c109465e78a33168a07541fd825113e61d6c142843284a32fac230801f095e22945dd81cf88e214a20b0d3a70379054e05c804502b60b646ce882302a61d8c5fb8bd306ee06f44c7899113361ff4722842504a2160c5f7866b067a0dc45a483fb0866070c0e781d714d627dc210834116461f9c3c787f302c10d0616f8f3114b6082406b936f06810dc61bb8d9d10461d8c23184610f4648943f3875116462ea42dd8a3686832a741738acc867b208c3b18d8f16921e8c3f382af96460f3c56642518172011416c8d9d10462fdc5e98377037a266c21289911c8a263c3fe876308c611845f18469175209445918755244a1cac5a4878f0fe61fd40b083bf146d05861fd8a15086605840e181cf03ae29aca3b89f684a33674411905282b7011405c815b16da215c1d78d9682b72d7405c8b690a8e205c1578b6104ce4c644c88e4512ea056c5b0846916aa118c23092250eaa0942157cb5d102e1cbc3d585470ec6160c5b2866b0679054e02287630172054c5ae8b690a8e0abc2c18b650cd60ebc0c28b6d10121cbc19ec76d132225d419e87a30fce2c0c3d983dd15610cf65b6872f030a20245958d8f0d190abe0a98b5d01722da42a3804516c2099c2348b5510ae06144049319132225d419e8b5d0a8e01142348b5510ae0614404931913223914157433d808a215c0c2880916da118c2308755244a056e595815b15610abe5b6825196060dc41288ab082a7011405c846308c20b646ce882302a62f3c5e983770e5e0abc1338bc70ede11a44c8899b173239142128647167648943aa8b1304a22af2157cbcf1b3a208c5e9872f06ee01143b18583179619ac19e876f1322266c72284250c8e2cec3d187e716260f4c419911e82a7054c15781d51465054e15781d7039e02e402282d91b3a208c0e1876308c611841bb8547037a266c2128341077a0f5421084010fe61cac3aa875104ce054c37686e70c9e030487c802b002e161403e822d04da42c20a9c7631cee011405c802b002e007c22f90ff24f250b418182fd010a09340a94401884202e4231845f0802102c8ef86eb21fe122487a440b802e007c37686e70d26193c06081bf021a0212200c421017212dc230840121aa201c387826708161bb4373864f037e06e47fc810d0b0a13e2205c0b908be43fc93c80b31945099e331867704cd100637086e50d9643fc33b870887ab0ddc6ce8823096e118c23084af14d6174c3238a49244a43543a886e10dca298433890fe877b117c3378be113810d0605c804505b20ddc0de899912ba151c6ce8823096e118422f85a3068215f44d285ad0bcd0d061a086ed21f10d0622f916085b33a0c70d88570e9641242348b99103a2e92157c04501720abc5e7837705b2160c5e5866b067a2e6429e87330ee6266c21283411d060ebe3a58e1a8683367421a882317a60f5c55e433d979e0ddc231846110ae1d447418bd3244a1cbc59d876f1c92191a16ccbcf06ee01145e384690e6219c45cc88571d061a543b7834107fe0ff44c78a5d15ce4a0c3378f1d17620b645e542af808a0abc741881d1c361d343a58900855f367441182af06e60ddc3ad836b15322fdc4f98b1f06662d143c983c1086a242c4ba9189174a2e5c1118ac902b62f7a199c76308c611843d192250fce1d5448042af9b3a208c1578435086e0ff41998af707b2282a199c0b91b3a208c1578435086e0fec6fa81bd133225742a38adb061243545a483d914250c262d685ea855f02e44868b7b037a13f429285490a5e4e2c4f942679cee1c2211cc48b211906f66ce88230a8e3874179877517c619ac2c18bee8213)))) (q (q (ReplayFast.packedGroup 6 0xe1425c813f24521bc40a9869904460d1c3dc86ba82a7005c00f80852436297c31a413f80221d8418680b90972117c64a86bb0d1e328a095ca23144e16c44ff4011802e04ac110813f00221ae410181530469080e0958221027e004435c836e82a70884095813f00221ae4231874b0c621a4c41d81530172005c00f845f010a3b940f0878d1b460f5209fc3030dda1bac0af8b57215d00461e782210256054c05c845f002204fc10183bd0dce4afc651420382a604ac11083cf002209e409fc0170052180442481ed0b0e03dc0de401186660f3c09581530172009400f802908be00445ab87e9027e080c9928ee5257e08fa09fc12b00221fa45ab875306660f3c022822102a6007c09f884904ca0f942358b8706dd04fe00b808f05e900460958333079e088405c84b9096e118c00b801f095e117c37386dd24f20fbc32c8085243604fc3f3814f252600445b9808f297a19343818a03142e281c17390fe8667088409580b908be1a4c1f783fd0fce088c19943fd817204ac349845f04420fbc1e78045096e0ff4200927b08be189a200c46308c21d4495684fa87fb117c93c807d002e00a407b43efa9023a5a1eac37128710f3e11080b908be0f521b5c35504c90bee5b38f7885eb005c00f823f1982533a110c15301e204ac35c874b03ca18e2103ca3b1466204c50b41e596ce3dfa0f1c26d218d04ae05c84670255075600b82fa8257078c1b5874d08c204ac27d85a1178e054c1108bdf040e13e42928a2b0172079417a8b6106ee07543ba83ef13310bd60a9836b03c608845ef8207107a3672095c0b90256054c1b581e304422f7c103845f1b3a1b9c985412b81ae054c1b581e304422f7c1038d9d17ce02e40f284b7095e117c03182f516c20ddc41d8bc70a8e1dd44cc91f5025627b45f081490ba22ed42d794388257075c09542f5907a078a103cbe70e9a12dc230801f095e117c404881310222d845e382070b4207cc303830509f6271c4ce863b19e908861b581e30e9a02e40f2815308c6118400f845f285a49e498b852500c63a5c395878f0f3a088459f8be717be101c1e784fb01ae486c0a4824f13da393c17a881310220ff45b08bc7192a0bfc25f42f586fa1dd44c7899913b647d43f686fd025e1af4575810505ea29821fec45f08c62a7c404881316c20bfc30686f6879f16843dd8bc710223672110c46701710796231845f0cc608820f1c0b908c6117c0f281e3044319d411087091c9e2a7c3388a9883c707940f181530172119c22f942d0a4a03c44048be717be2f8c3978a310ed90db61b68cf286e30dc45eb866714dd0dc61b88a5d0b5e29621b8c5b30b6a2ec216ccbe7176a16d453041e582a603c40f2884903c60b64078844b0da50b660a980f103ca212418286e704f3005c11a41e582a603c442380b906d6054c07886e703ca15b413b41e58172054c078836b06e21bb41de80630dce202413b855508ce1bfc16c41e382a603c41b580b9096e1184257845f077207940f183cf07fa100418183bd0816104c37386e104ea09e432782f508124734837835d082e4fdc67a866128722ffc5df85b514d5104e05c815301e207941e783fd08020c0c231845f10ba093c0f1836b285a1c242aa85fb21fe424c2138e5916b211c489b440b82a603c41e781e507fa1004181846308be217412781e30172316c2058709281a43fc84984271cb22dc435f8ad888171b9c13b84098bf64532200c0b9002e007c22f808524f21bb41de43fd82a603c40f1836b0172117c2b683d5a85a1b9c13b43cf83c6054c11cc84701e1078e05c815301e207944248305077a0ee41b58239079e11ac20781e2879f12dc2d380f110920c14022801708c2007c257802908be02141c3845306ba104c13285d723ba148c2c284f6877b117c93c80c301821b9ca72423982a603c4424830503ca0ee440480b9002e007c22f8bf717c62ffc2988bd3146e1cc433887f70eda263c4ed8f111692103c5a9845313ee0e1c0e9808504723b5a0f2c15301e20dac05c84b706e221242d381e501720c1422f92790dce0dbe6c194ce83cb02e41b5836f03da12dc01481e702ea113c18283b9002e007c7b180b1077a1b9c3708b8723a21ab40f243bd88be328c05c436f88be0dba1b8c45f0c0217fc1b7c4f71a7a3d7a1b5c0b908ce02e42328b9c868311a45ca433d91f6278218ecdad28fd0b665f18b6117be27b4515837707b207441a2427788be0b648a1426788c6118447242618c9a073a128c46127f5084e18a83dd0f6906f625b8340830f1cbc1bb93a70edd056e3978377096a1dba0a9c763017201140a9841510620c14678805502b6160c1d78bef13ee2fdc335854d02c22c8c1bf82610fce28e422a8b490f1e070c0f383b914d6061c51b4161860a20c420a8cf100aa01141d789f70972118c01584610e6a39cc4c88e4502c21e8c91294e10ea20a645d4927707720dba0b0c315106201545668d871c0e2a2454e415b82a620c402a8305082a33c405c84b902b61aec56689f717ee2f8c204846913222ea472281611646084c75b8a3682c320c402a8acd060a105425c84b70056005c1bf82610eaa28e422a829d011e07cc4ca832904ed056e0a98305106210546788045017212e401592fb1c36215c14c872d0e9e24041f3826704a2056c234854111f623dc5608e7306fa) (q (ReplayFast.packedGroup 6 0x1f5c58e86070c0607bc4488f4d19f238a2130c017011e2024033802b005208fc72394cf0fb207bc117808101fe33e41368ffe848f0c3c0e784b90056007c257829901460edc1da80bd06be0ee404089df192a42bc3a5899511ce2ac2110c4b90056005c0f48419076e023c6be8298843f20ec00b808f096e00a40ba81e900ce12e4015821f044202fc123809d05324cda110c70d060642bc31c826d1cd5087e07e80b91b3a12dc8b3802902f21e740e78207002e023c0ba81e900ce118c015846113be1d343a580ff045e087c64a9381047e182c181857704da33e478d421f802e023c25c84b7005600a499b8b0505321f4417e823e839f1d843a189de81fb005c047804501fa073c64a87d71c69073e0f9883f11d903f60f98017011e08fc17f90af01fa09b47a541899b122cac4708afe81fb118ca0540b98ec61e5c133806701721a6c348826d215e03f4864415388c2117c2c081f50232484c29140fd8172019c34d80fc827f117c03f8571094d03f607e8045075d03f607e87630f2e099c13640fd8ec61e5c13380b91d7e12e42318025095e39a471c90c281731d8c3cb826700ce12e401580170052117c2548dfd00fe02e402289df10ae0ebc6cf80fd10464bec73b826d0532431c562813f0fa2325450680b701660cba09fc6f901663d2a05cc7431042377c70d4067839e004409f80b908be088493c8f5f03121e0c03385f70ca207a42af821f0d1e10bc28482d90b6a0d02033c0110e861d8402289df0f3a117c05c822124f20624a1e8f5f027e054c033423599f2409a119cb6b082216cc51d40678172117c10f8189287a49e47af813f00221a64347868700ce079c1b88559085e14242d9823280cf019c0fa856706e1019e0e181e10efa08d44f48bb116762f2c5478bd700ce0de43af81070f2a0c2c2038237150108d622f87fb117220544fd8bc317e6019c4744153802202e425b84af0fba175c2ac81e70d1e054a110c011002e007c11082b30109088609f8011017212dc23084af08be2fd40f0814f0276175c5e483d4839f004408e8743008a386a0a9c23302a6365a095c319110d047608e8185031204fc05c845f025602c4651412b825604740c28189027e004425b8017003e1dfc0e7808504ea4e3c3778cc91a79073e008811d030a1dfc095874908c6118409f8189017212dc257845f028207840f7938b0de2174ca1c8371244a0fca095c13f023a06140c480b1002202e425b846308c212bc014845f039e053c0a081e103de50b49c5909d02ea1ddc2e9943906e248941f88d650255073e08e81850312018c404813f038600443b080b908c6005c230801f095e00a422f80f7213a0b0c042838f044250b498b85250ef218042bf872b03ea1df42d68cc70c8a073c19e823319f22582110c017003e04740c28189010a1a640084189802202e422f8188823b0044421811c831349e43bf8f5e823b12dc014813f03ce05d40f985a703da00443b080b908c6118400f84af08be01540788a3717a629ac20a8189061a1d241a39211244a2d240b182210ab204745df85d30b62087a110c017005203e482e8f34831328dc25b85a70022118c00b8461005203dc5918f9103122ea491292011691062600880b90e861d140c4421f9072449a109c73b12064d1c3d7420384062db41098b0284070abc1eb87b4827f00443b080b9096e118c230802908be080c3a1813f104220dc10f872b0f8a1e740bc8221096e12bc22f8f5f0f1a49f411a421fa62e1dfc21d413f843e3a6410f801104061d0c09f8761096e118c23080290e561e740bc82650f86185c1f680110e8602e400b8029279a023c13480ff04c109964768203043e00443a1813f12261b4a10fc01104061d0c09f876108c61184132872b192a087c3ce825d84ba1b4a132c017011e38ba10fc761192a0f2c37484588407004410f80b908be0994a1686e70405099600887610172118c22f877f262e4ab43134203827e00443b080b908c6005c230802908be080c132942d262e1de4956872b0c6209a407f81cf1b0612e4257864d16e62c12134c01708c200a42b98a4084cb04fc101801101721dfc13b42358ba250e40dc83708407004405c846308c201540788185082a0e2c22b861707ea06243a39224827f004405c845f027e49e47af877f0406087e07882690309080e008845f017204fc7af92790efe0c343b08463002e11840148eaf19a6080c10f93810de20e6c07c421f85be1d84186846308c21d2439587970efe36742928663002e00a43ef83eb046a320407c855913861a1c17e826516ba2d6453f89d9142e041c10f806703a6493a132c017011e09c440a8a3b04ca27ea138c017011e27a4513826583a23d1211ac01700561bbc138931a8407004425b85730af216940088761061a118c23087490e561e5c6ce80b90fbe0fac83883910466054e40a8508827f00443b0830d08c611843a4872b070a02e425c84af1b0604fc93e820316e6054c3de83070f8648446d681490ae6193483881ce82a700443b0830d08c611843a4872b097212bc1018b731b0604fc0a9823504ca052484e864c84cb49f405c845f063908d600880b908be28dc02a82218efe51fa0a9c13f02a5080e6c180110de2007c09f927d0e920e1491492610292054e13b80b8827f360c0088761061a118c23087490e56) (ReplayFast.packedGroup 6 0x3c40978055060a210c418801104e203dc3488751094a18dc254836b0aae089c1bf85a7037a0584574845281ef117c09780551086004407b84a9003e12942ab80f104e220c401284b70b4e05840c9837103c603f48a541e381e212dc0978055106212bc4218011003e117c25285570ba20c14231865d0cb20d8436e864f1909064e07884b7004a169c22f812f00aa210c00880f701e212dc41884af003e12942ab85d12291058625b84af0ba2079c058820681ef007c09780551086004409f8831060a03c401284b7095e1b9c2d380f70aae037c2e881e706e2452207bc4b70b4e005c01481e301ee13da097c025025e2fdc012801f0716210c118811c825f00940788bd3003e1da40088271027e2a744fb837b0a9607ac10f8be305f219cc4cb899912ca47d4097868917de183c0b087eb21e628dc2ab80d703a6064c5df4161804a2a745f186730e622c8c1088622825f04fc4fb84b908be1294254855700c62efc083812f01ae43cc35d8160843f09c418284b708c600ac00b8461095e117c348875104a218dc254836b09f6155c9828ae908aa114c047883103ce1744103c3711f1107ae01280f10835078e25b85a70fd503c600f802508be28040088569094e129403180810cc607cc182884707761a2434889c708b201540788bef17c63cdc1dc8a9d046e0db459141cb97522fdc53589f7146e041406e8f4881bf128c66940778b02484c3be401f81be007c20a802510620c1402a8cf100ee227434b81ca80ef01543318025097200445fb869b0d221aec37a86cf00ed037e00f80df1062137a0b0d0af02be078a06fc01f004a0c140b080de832f117c9134161896e00a40f38175002e07b407c81f30b460c1425c86bb106207ac6948d9d032e3d645d489f7169229ac06e8fde81bf007c01284b908be100c0088dfd0d7620c473b8a39094a01541bf8525153a2fdc5f78b230cda058203bca9d175227dc57b8acd0c861ccc2a28ea6803f007c0128238803f009408e802501e2117c00f807f03da12a437380b8803f009425b85a301e2005c014845f0442007c225844f03ce110407c8175040e12a433180df066a1c3c5e680772696409a03bc423046601da06fc46108be12dc257801f03ce175c01285a3044200a400b80f9040e129c2c08523020603c40e18809046a28cc4de8a1f1cce283a00fc025096e088429f821f049603c41828271008a12e400f80df13be1ea41f2823e8497009425b85a311863a8a11fc025097200ac00b8d83044e08fc14b86ba81bf009425b85a3043e007c78c80de803f009418284b9002e007c3a9808f0d7608fa00fc025096e168c00f80df9b06037a123c351174d037e0128b05137a287c51b8a0f140e037c1ee8f1e803f009425b85a30442117c07887570d2212942c0870d060a09c40228461095e11146c1823f017e1b74317831f003e02742eb852327a20e947a5864d1406283c1068a06803f00ac00f84af01460934944877c8443009442180f0840f03c421184b7005202c422581e702ea3594451841116d6081c4de421f802e00a407c42079476092c51b41d5a13e048481941d188c2117c29e86130a7e2f3c2938d71177503f607e87fb039f206c339866917d503f65e38bcf0ce62a3a012c0251b063dfa05cc45f09521bb46694067944e27a40e88b5c804b005c022808f004a1f2c71a87c4804b00940338271002e00ac35c822b008a073c07e80b91b3a35ac0ea83051a16081c22c826d1cda3252012c017011e011425b8025095e1d844f18f78839f005c04780fd00ce005c23080291ef254243a6813f039e1d842b784f901ee099c3dd9210839f3de407e9509039e02dc033813f0e9a02e425b8045040e3674664821f0f761e344ef85331c65087e03380b901fa081c6ce80812a121d34015801700524954251822106a6087c647822d04da38aa103c2071ad5088625c8463004a12bc71c89df0f761be2103d509027e1d3425c801708c212bc0148809008a081c37c86f509461a2436c84f90c9203da103c4b908c600942578e390fae0d4c1af8454839f1d3407e80b900ce12e425b84630056005c01284af0052117c25394170ade155c2e881cf03ce27bc1b8804504e209a4182822d299e38e41368e6e839f03f405c80671ad636743e5818988be12a437694ce82c72d6c7c0806b1ee103f603380b901fa09840148245002e091c07c89ef011e1d3c18684b708c600ac230883b1c4a09a46ce8207039e09c40c4822b06720cdc1f4835302f24e0432681e90442099440989f3168a2b240b18bde84cb2d344fd8ad117ce058e0b180dd041e3f5a130c0fd0052019c1228017048e03e44f7808f0e9e02e40158a1716e227645aa80dd107609845b4875b0a8a3c8c2ae8b59020e0994134822b04e31a6c6fe426988c623e2132c9ef16d2285c3a7830d096e118c2308029067218e419b83e911e20d4c0bc896b270216d432681e9149909862ba920e848f15a4450418995422a644098a7e81fb06243ce80fc8443299c526881314dd073e5d68ba510262d520c4c1cf01fb03f40c483ed0da5087e3a584630056005c31886370f9a470a0e7c1cf107636720e7c30f043e12e40158017039e0bf40478299076e0ed41af8c951efd073e05c830f039e03f41038809043e019c25b8017095e08840478247082e2f341308c950fa6))) (q (ReplayFast.packedGroup 6 0x46a122c0110a7508fe00895008473004482342378022492211ac011292908ce00894a88463004455b422180224b5210fc0112465084e0089236842300448d24207802237fa101c01121b507d600889d283d7004460741e380222c020ebc0110f31074e00892e483a300445b141cf8022403a0e6c011133d072e00884c0805b004401641bd87420b2414d402580221b7404686a1099a411c1668a97174645dc1d38205299a1cac36c85910049065e008808d0d4201442669047059a503c1d98b25299a1b6436e84210b9600920c9c0512841062615a8fe0830f0a8c5ec4185802201440fe91f3260a2ada0bcc2a51fd5058601380c927c5054e04f8b2c827f4d048b44133855604be1ca819523ee21c444a88c7025e05b2098c01123e607f498282c7222e24cc626412f80160a32095ceed053904763d383b48217170c1ca894a8213060462f4107854a4aca081c2a52939016e944805a81fb162488940f78afe1a5c2c040f188520bc2075c2ad04aa0a8417540e7885237aa06fc75507020cda05cc751177901de2d083f680cf15b40ab400381d6000c07340559736257a015c011257652a44df402985fe324a012c0111abe53c4401401f87a6084a00bc29923e24712008c0250022005c00f856f0239007e05c8054802f037c05c801f002204243b08045005600940c2880908be0474252877913be1e3c0338017175a2e745438ba916aa287c39b83730205005e00f807700ce03dc014811f002e03e40128185002221040228761023a117c05c84a50ef2277c3c784b7021212bc2b185d10b46202407e873901e22d645e18a2306ea040e1ec869c81fb2ffc51b87f701ba40da07bc1d303ae285a078c067008a00443b08025003e061408e845f017212943bc89df0f1e12a403185250ac601dc4208109101203c45b888b90e8103c61ba878b110e22241a1897514760f648c44067804a007c0c280111082117c08e80b90952018c25285250ac601dc08f880916ba2e640338bd31762289c39c84d107b20374272833f0e09037e0128271023901de03b80b98022009434b811c80ef009400f818500222104084880908be0474252857b0ac615bc4fb89e913f627944f0873906861e444d087ac802301140158025003e0614404846308c2117c008827101721294254806300fe037c42487631cee01dc07e80f713c227cc4ec89ed138a19cc24d89d10eaa48944ef89d50f1e03c207bc01104e2117c05c84a50952018c03f80df003e00940c288491cee01dc07e852500561d6c0818b6916c229fc5b280f7132e48f458d931c82070044138845f017212a403f80df003e00940c288491cee040c0eb80668207007c3ad807708be00442548063094a00ac01281030cde155c52a8b9d174a2e6433281050e6233f2081c01f0eb6004422f84a50952018c03f807701fa1494081801100562a640e79093032e3df2081c025003e061440480f7068a26641ec91f50f16288a07ec0110056007c0128b6d17522f4c54e8bf713ee2f8c2ab81d70ce60dcc3988bbf020e33f203bc01108be12a403f84a5003e00940c2884909c201dc2c084b724f6018c292802b101203f43ad81cd020626640858b6915322f3c5338beb039e1e6c3ae82371d5204aa081c95d23ea009400f81851012118422f813102060414291830914b903f6008845f095201fc252801f004a061427084b724f600ac4f989ed138a19cc8a540df8022117c05c84a5004a007c0c285fb005612e435d914c81730044012801f030a12dc230845f0dda1b9c07e80b9025e20bc06f851b026616a4302413380220914012801f030a20240e185ff03d2072c09f815313c227cc4ec89e5026627020a9c025003e061440481c30396054c50f8a230e4e27fa0a9c025003e061440481c30396004422f84a71a7a12dc014817501623e146b28cf7077210340a98b55174a28b45ca415381ba409a09fcb7117f62eb451d854313f5037e012801f030a180406f412f804a007c0c286e1002202e407e86ed0dce193c42490d5025e037c251801f004a061442484b70b46004424281531f8a009425b85a30052047c0bc91491df6419401a819515f104be0e89142817303f4012801f030a1bb400886e7096e005c01485a9025e02e406f807f01f244f4813909109c6048c4f0412f896e00942d48011003e06142fc812f096e1184257845f0ba607d42b28d70825f007c0128185109219bc0f080770a6644f207ec01f004a061400880fd0dce128c6c1818881fb004409f801708c200a407e84f523ba13da07ec025003e061437686e701fa21242ff827881fb009400f8185096e20bc2d3402b80561a3c348801081e30f040c3402b8056118c31b8753004a007c10183f70da500ae02a8025003e061401584b724f60bea02ac02508be0152015c02508be00ac02ac4a5023900ae29284630ea2009400f8185101200ac00b846108be047409f8dfd095215a42b7855700c6212402287630b0648944ef82270f1e0154078828516562cec4ea8b4507ae298a078c025003e06144048d8f0f66269c5bd8e1701e203dc5e78b6903ae27ca07bc025003e0614404872f0ef61dc41bb89d881e31bec3ad89f30caa276202ac025003e06144048b6d17a627dc54e8bf717de2d2456681d70cda08dc1fd82e71d99007e01284b708c600ac00b845f003e) (q (ReplayFast.packedGroup 6 0xb3436c86dd0056080c21089ae832f09dc95f846f1e2a3d2c36d81971eae0a847be8257007602ac79e8c891166237493586dd1f05065e26680890d42065c16686dd05f22a5c16282031daa1b6213bc46f0d42024413b8f61010e074c87e832f257e3ba41de90f929aa0bba1dec0c10db60ef2197c2770d423d8404381d321fa42c4027905922d221c4439889510ce0cbc36d83dc865f02c4843831992fe0bbe969901484ef0cbc177823704ee0c6477e90c5227e3dec0198255091e12ac0c5936286330c640478ac3005e1f840c591bf10e6249c1f18d4507b643021f1cda71df10f6e12a848b09550c667a58eb31eee00cc12a848f1a8a413c99d4277846e0ff413b92bf06310d0e3a8946709f10c667bb8f3d090e416a13bc0b11e963ddc13b80b10b1e47647c1804f06021b4c15386db1efa123412b80f1235a248c46c42ef81220d0c06086a1065e0d0c1ed808703a60bbc77e90c5227e00cc12a848f2676230443183e321cd0bbe350832f06860f6c23782ef011e00bc36d831904d249e40ca83e509563be2177c6a1065e0d0c1ed81c3009e11bc04784a70dba005436d917704fe09a493c82a90d9e100c63280951aa20f8443b887307721f5ca2988df124e353c79c82ef1b4e4eac6a643db9e963acc7bb8f33091e0f944608f7b07e23d5a1a1c32f257e3d2c7bb8f33090e0f947bd84c9040e09de13b8f56865f0244237832f046e1b6c1a180c1077b09a413f858f01161a842fe83ef0b4a51d427688bb24f21b4c19c8d3318ca0f6c2014343a57e495c0278f4b1ef63df47908489007618841a18f3d24b621c4458891901b611b436984e117350d0e310803b0bfa48eca3a84e10da611b48dc80da865f024435083bd065e480c0e9432f877a024406083bd0db6013c23783ef06863bf4862915320ce40a4019922d018e01944328863109a0cbc873434388de0ef436d85fd04d209fc350840124f212a46328d47080e1b74047801507c21f5ca2994ad0b4e413427684b10c6e18441a18d2d0db20b8c3838d3a8687013c15494e1012a35441a1887287c31b4c1d983e125c2353a203c46f095249e4134827f1a41100e93c84a91a4110067a58eb31e663df4916886f1a290ef636d86a1080213240e98207010e3d5c7a58f7d05420ef2200c46f009e1b6c20092bf012202fa200c0910bfa02c47a58f7b1e663df401d91691946188443888b1123211b427094ad0da60ccc06d8f208633013c769904b063241421fed2bf1ef507760ee8f82869306441a443fb809e46b4494892d128e21e485c90e90a9e43ba1c2c6d123e50cf6a0b833d07090f9602783e487e302340e943ef895217f4a0f94b5028a13bc3e58dc4839f18b40e780272981019612a9239111621cc032806887d748bc8bb43e98db6009601286df21f50f96a14916887bb43fc9168ee8804b3de48a58b67004a013c861825707ba439495f8efb245a218c1f1d195011e465c00a8bfc87bb0aac150937287b3072c0ebc1d721a50f3e82683ce87770a8c1dd43d785de1a042118819103a37a470943d58b36186426e802c879f511c2cd87130c6d033606680cb0b350f2e04580cb00590f0631080da877b095c02782ab26e50eee0278345868a48e2012c0251f890e9e7598f7d1eae3d2c12c922d10ca22c466b4225844a1b4a134c3a7077a3bfa112c26913e2421a012c225004a0eec7bc43bd874e3ba412b8ede877711bc05284a924f22d9c13f8ee31a410ece15182a721590ebe9698f78874f532487f825921610e8687282a321f50096012822580ea3f12012c2fb1f8a11bc7bc90fb044a0094a724225a1860a84872402584721a8426682cd044a32449d98267004a442400e94cd0e261c3c2cd940f0b961b621cdcfff054240321c8cfc51df602947bc41cf86524d320c9c193017d043635081cf0219087e3dd927a822f1f5c19483f507ee103c1db410d808e1a84045858f165a032c0e58239256a06fc08b810d0496445496c81fd043e4cdc82b438f847202fa1c5c4eb169d0e162fe941f296a13bc3e587d1064a1e1c2c0413180820234098430b8d4a0c2a1bdc6a327c10de63b48848822b3ed408a437789de48ec19943758bf63e92074c0c7030203a219fc0c7067d0dce82f92e086e3495ca3480ab06650dbe2c585a286db413c99342798b3209e21b5c08f03d211da146c58f28ea0a342d3434590ee0aac9d84343924e16bc9984115a0fa17cc0d09311022a49dc2ea4279875a09e21a0c6a90fa9061e31f8186831318fc0c4433f806e43c209fc04f027d0cf6a359418866753e4a0d8af116710cbe8ca81f717fa465a18fc1fd010e47c409580a103950c7615386d28633222c8d5430789920c1a185c59303950c2626590b4852f132c14b43078b261aac0e5430386ca0d7c0db8b1c8603163c2e342f98d4e514a14bc5ef0b122c640e5829b0dce0a5a17ac18303b90bae031809101810b6615683e284d309a46d991048593021c163c5890587132c0e542b3806e0cea157c2ad23da233c75a429b8fa2369214bc30123a50a365619336850b1f5c6924279a37e465c0c582a902f6009c5924277809e442a138c0cb256a0742136c0131ddd09a6213929484cf0b3414c4189809e0622132c1812089014e1d3829c802300440294261802212f2128c011122909360088b3084970044821411b8022) (ReplayFast.packedGroup 6 0x1b3423f8483095a155ca17421ba45e04aa101c3951a3907763d383b081eb017400b80872456131406d86a1008601ec1e783d901e906ce3e9872a829713c40d98367064e052c07d416980ba52dc2ae848282cf4b4c00b40f5898a05a2066c05d27b252da03dd23100ba165c2ca84c500f643748908c45095a3b442ab83de80f7165c2cc8595019a010c8ee807b296247ba032c04b00c9005e7a580251ee21b6c06d8f790dbe09fc2628eb31efa338479986df1ec2125c12c803b01ea0a8415386dd1eae1b4c7c182071ef6005c7938f14802f1a8417c87d700ba0bbc166940f0d96005c06181e703d2059a07ac6df017a13147598ce11e661b7c12c8e311c5e1a84044805d047207747ab82ef281e030c32981a703ce07a407a8e391cba16ac7c182030e8e0ada0eec49704b2188401d90a503ba22bc45b86d32382247c80d846d055213847b480c303d252b210cc2a503bb00ec0fc8c89072a0a4a0b3c745056d04c62e6848281b7036c0528f79033e036c0448233027e0dc40e1930700a202b43508f4b1efa3d847998f7b031e04c479081dd1eee17840b395070fae086415086dd28a63d5c30482cd068a005a10cc62104ae00ec26686a104ce468c10c821a84cf124c45788b7116223cc48f89730b7211b427f852b090618f433e421b83ee099c7ab41679ef63ddc2f08f7d0926070c0b382a70dba1b4c19e86090fae334465e821b0b550776983849f15da05241b4827d070252ca0b3c18f0c4200ec24985e1070a059c00591a3115e22d445b88f3115a247c0ee43858bc2225c8c888951236229c4a681dd83ba11b2098c13f1e6602241198f7b031e02b40988f6086e33cf405580da868b13cc2d540dba57e036a19ecf7d1eee1dac7c140db81b60bd2199d2d3204d0cb695f8f7885eb1b7c05f4291807e0f2a145ccad272908de99b944883bb4a2c2dc40db8162036a0b4c3d50b3613648bc40db833e4c1c06d92cb1ef233841b880b702d201140e741698da605a47b040db833e3de467080db1f6a1f5c36f86dd260e015c7178f151c623d2c7be8f611eee3e0c7998f7b0076188412b84930ed6177c0ca868112e625c448c88f308da16e427084e309fe16a47908c451cba050419680fa81b7067c98386d3016e1b747a58f7d1ec23ddc7c1803b0c42124c15382570ed61a044b988b11232036c002846d1e420c54270814101f5073e26285fd093e101423d87d4833f00947b841978e1a37520b4cf151e963ccc7be8f7b1e4218840c080c701b6382c4e5413f8b1e08e2086c58f033d009636f802481e3178c9294025832e2d9c0788237004903c6799802509923d840cb86a107d2074c10380891eae3c5485c82ab10e2231c07886d31f6a02fa078c0f105460a42012c3e9004a38bc71881970d420434a298629025f18bc72e838e821b3dec09f8025032e04347998f3d031e3d84369950701e204bc0b4413f804a3cf47bd8f61032e11bc1f48f21027e3ccc2c782391e2a013c92d819110e221cc43a8919124e22b40ee861d0c5a00e46d38ca308da3ddc2708b9b25be073a0eec6a10dba514c0e7cf8305ea1b4a09fcf21004a3cf47bd8f61031e04c64bf817d025f464445386dd03b9009601283e881e30e4c1ca8d091ead00960128eb3006a03c405e40259ef604fc7178f611c62065c098814101563d5c78a90b9055621cc493828b1e660ccc01281cf0da60a8c097433381563c540a080471ef611bc6d38f770db60cf2145c1971c5e38c40558f151ec204fc0988f57217221cc49383e924ae369c7bb413f9ec2065c35083e91e420ccc759803129aa3ddc2fe80f11e2a04fc799808b0b1e51d40e591d90da63e0c1c28429051503c67178f611c62065c35086db047245c436e8f7d0b1616347ab8f8304b62ee49a4886b28a6237c36982a301e10cce1f48f211ec2065c35080ab1e2a04fc799808b0b1e072c8ec86db1f063df419986d306022e6ca3a84e10bfa12241fd8f7686673d84214819701563c547b0838505170eec7ab413f809e031c0ca9169027e21c40c088950da605b43eb839307e634242118f57068a00e41454197832e0fa213bc48725dd065e2378277032e163c11b82391f723eb419983bd07b50cce2c78239065f4afc78a431986721d543e885a8832f09dc35081971ec242c47dc90590db60b2405280a707ba43f48438865112a0c620cbc2770d42065c197808703a60ccc76f8fad218a412c36d90c7014e00d48398bb910ca22544bf92d31ffd0cce237819704ee0cbc1d386a1010e074c19983db014e0e6a1edcebb1f8e3f0c0268d45091e24b443694e686670e9c13b8197065e11bc199839a86770e5413f833a87374b4c36d827f04d249e42548c651a420e6c150905102fa41ea19dd279095234e2199c3a70d4209dc0cb832f014e3aec7d18fb3009a00cc12a82a1066651a4a298f9f0c3a214a199cfa30da60ccc19d8f9e874f1a8413b8197065e021c0e986dd25a60f8475d8fc71f3e0f6ca6a8fc3074e3eb21f0c6a1059a48d21edcebb1f523e8c7e78f9f07af0484216810e874f09dc0cb832f0dba11bc35085fd011e029c36d801524f212a475d8fcf1f9209fc134917718ca34848d5862105521b3c1f0886b0fae237c42a83d6865f3c547a58eb300661b6c7be84911772218c49184750c7a0bbc7ab82a1074d0bbe26680890d42))))) (q (q (q (ReplayFast.packedGroup 6 0x2e63b380b8825712ec0954169898e05a2029c6b100a500ae42f802a826b18a41bd412f893a32d208dc04513c5020638d89a880f3005c8cc4025a65e0982011c24b038100660208bab2411005e00b8b670032067a00fc4db0236148a00cc6db004a079c1418267003e08cc0f38017004613143df87d10042162402b80db03fe1a8439592810b420062011c267003e08cc04486df010e02fc1338ad5003f005c0f3804104ce338436f801f06260d641aa83570622084c8038e911ca638ec03c8a8d03820b4c521401f8dbe13140f3805701b6005c13381ff0d42007c04087d10f961efc3eb8e391cba1cac22c802300ae01040f681f30b4a51ac26989ef044e11f2040c01f0dbe020436e84c503ce015c06d801704ce07fc350845928a62d9c097408184ce007c7c586a104ce005c2c684c503ce015c06d8240803f1b7c15b8089010e02fc26281e700ae036c133801f0fa2005c0ff87bf0e560adc0118021039e010435c822f04560e041c58c8e803f1b7415b808701121a8417a86bb002e18bc15b81cf0dbe079c13381ff098a007c00b862f0f0a1b7c0f3826719c2021c04684c50526088c04093590d962b9409a911b15962abc1e98aa6852752246b68fd115ca0a4c882401f810e023402b80db008208242fe814f0262516c48383970446234c09a8aa70f1e007a15bc4c503ce015c06d801704ce07fc3508e391b761634120c58b26921aea0e7c6df098a079c02b80db002e099c0ff86a128a61f5c5b386dd0c5e39749158239017e1314020824100ae073c1f983f70b5226fc194822323d22b9424191050d9a0a4e14982b714e20b8c53a42b785ce0b945514293955e29f41708ad683cf1b7c0f3801704bf2d9c06141e783ce005c1338ce10d42514c12f86df03fe131435d8045240a38e212fc35f0525079e00b862f04ce07fc0f3835f06aa39749158239010e48820f3c1e7002e18bc1338ce103fe0a4c36f82b704be3972149c4c50d420d8c38b923118822f3436f8d0905a5079e00b82670dbe2d9c8b9829303ce02f2149c01704ce45cc5b387d70dbe18bc67081ff098a0fcc1fb832905de0a4c05e42ef8fae0bbc2fe84ad196211ec1db8e5d03990bbe3eb85a71cba48c405e42d1868e473c11442cf81623de2098c057093e48fa00cc4c50a2e16442e98dbb0ba2006409842cd806a00e475641e7a4620174262843d0886079c7b486cd059e017c23f851509590ade3508dbb0472480a149c41926d5099e17d801684830e647cb85d8803f2abc00f8aca844f0204113421b80264e42101c24728d9059ea5f802c827f04fc6288dc7079a374209fccc519520f1c64f4135a20a04d488d4131898a1b2c098413585463d7208eccb31bd2383c4078de681b71d9c906407b8ad212b2021c043026a10fc6e683c31bad010e2118dcb0269005e01286a101b6005c043804300f6047496986dd0dbe1f5ca29912f0db603d413f826924f212a40158d4f1aa2203c4058d3b1a52353208ec6db0da600940218017010e01ec119912701b63bc485e80332252096408e8fbf092e459484680b521ea09fc1538402823b009402190bd01b63bc489482590da601ec00b813f04720f840549061023a0cec86f407b804a4494021c6db002e010c36f8087245616343508bd1098a036c03d92d3011e1f5ca29800f01ea059c06081d7076e099c91a41d781ea0d34207924307ed059e1f083b708320b4207ac3f507e60dfc921407b81b6005c02186df04d209fc3508bd1010e08cc91586d301ea3b4c77e8ee900f63aec10d81951dce04747a38ce7055634ac282841d048245e207ac0db002e010c36f86a117a2021c119922b00f6086c08e80f504d2431c8588fad215a00d424b88bc81eb1b4c0b392d301ea052c0c084972055052e24b906881eb03d40a581811f3e230480641678da609a413f92d318c6059c83484970295059e1ca8fb3201a317c873414ba0b241444608fa280f71b4c06d801700861b7c134827f0d422f44043922b07c2047403d90b1215a412c1d9820280f7005c043922b0d42010c5e883e1023a1b4c06d86df04d209fc03d8d1d18ba0efc1e283cd1a3e346c6858d2680f70ecc03d40f5a02a060482c40438db6010a032c2a119b1010e06d8efb2186005c06d86df04d201940478015008600cc0b3917705520b32021c01701b6023c0078043010e48ac26284851f32136417783cf03ae166a032c06507c2005a032c0170dbe03d2021c01700864b4c36f8f93029601940b3d0fb1f8a2304872414b8086005c36f8f9301eb4b4c05390e521f60a8414940438086430a03dc2a521ad010e00b8043010e48ac350821b02ce1b7c07a86d301b609a403d40f580ba036c15b80f502961214177c98d05950ade00b80a7002e1b7c64882b70da5052e00b86df1d1a48c406d826904fe021c91584c5014e03d418393870dba1644066822508b2195c3298d3b0e56052c25640f5802e3a3464880f48087010c00b86df0da6036c13484c502ce01ec047800f002a45dc15482ef090a1b3423f42ef80660b367e2809b8096314a03dc07b00cb00cc24b8fc921d243fc032902a80f700cc7e2933b10ca22c48a590e50742335a021c017010e48ac36980db0dbe324405382b70086026c03d42b7a1ca0a9487d829383f2452c8d188b72122409c43581211c8104ce151813284cf) (q (ReplayFast.packedGroup 6 0x18617c8025058a433a00ec6a7003a018414e924522ed0e3e353837b0962415ca7193fd0336004c09d4307810e130c2c481cb0d460c2c2f991d90c3e2c64183437b9a1247cc0e6841722f9040612a94e7020201ba1bbc68312d104ee68491f3161a38dc162841717a9020e5b3858f158605d499b815108320ec409d870f0e3e020c82b42718b1e09c2128c7c704a10af64388895118e522c0b241a185fa45da09ec1bf075641f406980270be60684a0085890336238c91d917717661d3415e84f9027a0d9c22693a086e71efc1b9436b8b1e0daca3a428d851a48ea1a2c4830d1211f2144c58f05c22a6a0f6c58903da0fe4a3c84ef06ed0936265805d0a22279c1a28f688463011c8f98e37064a08c20ffc18301e103f656a8b150e9a17cc2c480870992074c58c824d171e03f40ff828886ef3a74559421984b2086207ec08703a61aa42628b150be62b54964824d0a2e03f2183c51725910a4e04384c3252d06de14981b686070a947d342d797aa0fda167c08703a60c1c2f786a911a648ea15fc23b22724b8a149c58f1bc2130c28885ef14524c8c58c929d259106de04384c30a22162418183f903da31c40e58a090842017c0db83610c2909ce18b8c2084d715546dc421b8fc607b62f78ed883bb0d849e141bf83424b5a089d37b26420afc08981be83ab45dc01387e0829b0ad475a41158f4a04520a0c1d5024e0dda09dc3b10f4a0772099c71f201504c695d817a825f31bc98880d3043645fc1d48df8822b1e9c0e5410b8d761f341ec40cf82ee05d41d180cf077d00460fe8d0900820eb40088c3b04e62c3206dc181021500661e980ab025e0104167838f026609d408a8019260e0dec250813105ae04ec0f7839704d61a0c0a680da8033045409982cf01623c541c78f57055604bc7b883dd1f0236f47da86e71ef63e0c0f680191eed045609982cf01623c541c78f57055604bc36981411ee20f6c7c08dbd0dce3e0c00c8f77090e07b47bd81151e66170c46488cd118e249c43b897b2662316498684ff03161f8c2f985d483db369c7ea8eb482670b3c058838f1eae04bc1ec81330da63dfc00b81ec826717fc0588f1505263dfc00b87cb1f022ecc79985c3119a231c43b897b261a1f8c15580970266062c7bd84c316810a4e7be8f151ee2328c7bf818905250e3e1c780b1025e2a447bf438f859e02c409783db071d05062508275008204c41bd81ef02760e5c3418141241608a21cbc05726b250d42db898083db1f2c2ff80451f6a4b4466483f321aa16342c590d310921d849a4414d8fae32fa06dc04106f607b40f781e104ea050402b80450dea0f341cb8eb101b6348c0a68ec10b123d921e6d20b0452086c12e868f0fc249dc8f38848871f01141ec86f30bfe1a9c8f987cb00f21c2c16d862f0c520d8c72e85a6825f0e3c09780b101563d5c7a58f1503f20a847bf80171f023fac60988c90c7a22cc8d18f7d09421b9c9ac84c307790e3e055838e877b3d5c7a58f7b1f020e661578f82871f04bc0588f571e2a3d2c7b882a1009e3dfc00b83991f0104be055812e800b11a4002414f875a4ca48c9412f87ba0b3c0a78dbd025e02c43738f831e2a3e0415883bd07760f7c7bd86d305020f32097c0b10dce3e0c02280b11e2a3e041588f4b1c620ef4965812f071e3dec3698f33054e10a40ca9384877b3c547c082b11c623dc41de91b30da621dc46f83cc87bf12843eb82f90d2618ac3418141286a4d648f48472871f17f491d8de1176645b427687bf071d0ef67da84cf0049053e1ee82cf01620f64379814f1e2a3e0415880b11e963df412b87cb0bfe2ecc79983bd00ae0eec1ef8f7b0da60654153908a87bf1f2c2ff808d05f23324758844b032e30d42c583f709f237c4077803f0059053e16783dd0de60f6405880451e2a3e043e5941f01623c842ff8bb31e66031c15883bd2596053c9a18f7a877b3df41de8f70829f053c2ff849f19aa1f2c17c839729a249721eec0b107b7005c7bf401990120f6431682750031089e11391f6828300fc0a08c6c87b31be400b86f687ab1c3438d84fb11850f4e0588f60879f138455943cd98f23d2a1e3caf522790f16385938882cf11f49ae8166877f09cc8bf43bd994622fa1ddc4c3040d0e9e0ca8f3287433ee40ca9058873700d44dd43998b924ac21cbc4b119910e3e713872a87174afc7bf438596ce43221c0c5e117150dee13a8c6c863b13149ea415d8096095418e815c86ef04947fa4371869e0b6a1b4c05709ae134c286802c86bf04840874357a1860c5c81343458daa120a12ec3ed04b90cee4378e74864f060c6034101823e0402188c12327f23be20e8c5232931007e013801e835f163c95f8ac301821f840d7809f048a074217dc4ff0c7a120217ac7e1076d0bbe0c889eb24ce03c2172d0b30ffe1e840e542e19836072a169d2bf01810926124939c85a3029c7bc42b785520fac2e4424b849647b2149c0171f010a360f487e08507075c1db80f4850323d446c412f8bfa04ba133c3171e4109862fe83768497233c3624241a1aa4efc10e422f9a2a089e4ab933484470a8c7ab40198946006210fc0db21a2120a0eec1dd1a82022c0e541ff8bea4f720c2c2130309056e40c815a81031ca404041f38542305200fc013003d079e79c82d0839f130c14041c18d4e0a320cfc58d043d) (ReplayFast.packedGroup 6 0x30e4113c1c31f923aec7e184ad04b212640938d4923c630da0a0c0b30282450a0cdd3f909322be20a0c1c325a6066c0478013005e1f840c58d7b1e02050457c41e79dfe0b2c9fc8af883374b4c097d02d29da41aa081ceff205641a4165809280f3048c139407380962bf45f4401180223de202bc2a51049004600e8641003a4fcc0e1892f017e015c78a80731efe004479083e11eae0ad403c87d70652025e18283f680f33d5c0e180790b1e09c406586eb098608da03cc6d303863ccca83818d072a0af404b401184de3df47bb84931c5e38c40e1812309c653b479980111eae0ad403c86d30fae2ecc2ee86eb067a18242a98a2912861a8c8ca92a7025d01e601c8f7709c6048c7be84930306002c236861d0dd608a47c1833d062a179400188850aa5004654681fd26d20042005c18309c6247c48e88cd11023e1c001800b051e0f0c14a40739efa3ddc2498f151ee24d94027892d10f23dfc0c4809516fe3d5a02bcf7d1e2a3ddc7a584930c4200ec49780571ec222fc12b83cd1ee23dfc7ab83bb1ef60644a6285e110e221dc43a891910aa254423693b70d01015e7bf8f4b00763df43108f7709263c547178e31038601e436987d700e6015c0818f57056a07e40cd86eb067a092c31e81e7011651d46a9828883cf3ddc7c185e5067a1f5c7178f151c62070c799818d03ce089a125c67f26b5089e7c186bd1ef618240dc87011a25079e2c484c31a4a16a424188d7183625e453283ec83371f5c7bb8f2109c611b448f891d119a220414a813907263ccc5cd84d51afe0fd2081cf771e2a070c375830105f20eec7c1833d1e663ce430481b90bca063468840739efa3ddc2498f1500e63dc203cc03b1efa18847bb8493038601e47ab810302f23c8446488cb12361f2423684e100aa3ccc43e93de80f33df47bb84930c4201e47b886eb07763e0c19e8f7b0bca10ac0c887e5103e2ddc4dc40799efa01ce9b2892b10aa1bac19e8e84803b0074039913d1f8a424405a90fb00323bec199849503cd01ce7bc801d80f200740398f3c817300e427180c723d611b2039c2d30dd2425200ec07900e60c7405883a1067602c42428f5f16ce02d435e819b044e0ac47f8887110ee231c46f8955092a3a2c86086e7060e47b48a3913f21c61b1c04786a7003a31e431e80150da611fc24094530fae014c2588625017216a2113c49521f1066e5b380b501621af477c8e211dd23b7c373830705623c1477e85df0fca092c773808f0d4e0074561801522ee0a7411384171da60b6c9c4858f03360a342db8f6a874302c46bd433b9d7612547e1431d80e63ddc1ee84951d65041e0838f5683d346bc0bc407380f20f7418e92d300e5039e0fc8cdb1e0901ce0398ebb1f863e7c0928031016a3ee47e58b670dce3eb47e7825500de03ac432886b1f66246446f808f0d4e0054271846d22ee1874154945318f21b4a039c073009607a405a8b6701ce43e480a8e7510c6465415b809483d301cc05a910116ce039a0eacfdd0b864032073cc8d1ffe079c86040738d7a3be40398efd1e0202d45b386e71dd23b7c78282b10fca177c1258ee7011e1a9c561801522ee0a740ea93bf082e3b4c16d836b0fc2397c36981e901cd01ce71086bd1e0202d41838b671f6a1b9c7748ef11dbe1b4c78282b1054e01ca18ec07907ba4fcc05e41e780960cec7f841d58bbe089a03cc079227a3de48a58fc52122075477d8499016a079c87d41d580f20f74848407980f23cf49699093211e3ea47f681d5210e4afc18e8ed683ab3fb4059815716ce423c84980b31dae049424c804b20e600dc12c806d10c6465404a82a9056a41ec047801522ee12b40af9077186d01e603c92d31e2a3ddc7be81d51ec20064759849903cf096c01a8ac683ab3df47bb8f1503aa02dc7598499095a3dfc375833d03ce0bf48f98dbf06f30ad47ab41d59e2a3df47bb8f4b016e3acc02584990066523412c91bd1ee20e9c255407987de02c405a807921fe40ac7e491411dfe3fc4025887310ce0b2c73a407996ce02d4058826900f23aec7e18f9f1f5a1264018937710ca24644a4407981620b2c05880b504d20fe41f8807903aa2b1c64680311ffd075635e8045202a43e41838125006243f457c809b03160e8415481d50b9101e6058826904fe0fe435e8ee91d8a3be47108edf060e00dc1e68ee7011e1a9c256801500f23484271829d054e0f6435c83eb21aa1b4c2ff844b06f10fe64878b6707f23aec7df8fc9291a3eb21fcc26907f243fc77f8c8d218d0fe61fc808f005e46a456390f487f33ba445f8ef087e31af437943ef9e423c547bb8f7d07de0fc405b8eb30096126409280311cea2be41d3c863232a025415482b51eae3dfc0c591770776009c7bd87e1074d0fc67b080191d660c7612d849906390fbe7be8f771e2a3c847b894ef009e12347b08fe3125a21b473a80b71d650fb6261858903950fae12b86210d02226423643e98c42095c4bb846c87cb491c68d43e381120a5a1f0c1fd03410f7e17b917687bb02dc00c41038c42040a1e9c31701d1038e0ec8adf01c50bee36082fb0b79040e0bc8a1d02050f3612b83cc871f0be41c743cd83f20a845a543bf877e049c0928ff6877f40d409090a08457117477b822a875b434c2d1431d80622b1a00dc01b14963e6418e84ac872f0ad492881f92319))) (q (ReplayFast.packedGroup 6 0x45e08b87d719990e163eb941c86ab1a8c30a8ef728c202121a1d2ab08f90d062f180ec867b139ca4b433b8536474a178c49728c90b8676992cb20cd0b0600c8f02824f132c0d4858908722b5458e91d91e9e0d5408cc089099616241708b1480eb3f1403a812680bf48c4263917b1b520b0420c81bb06a2046402f86e908b90b3e1528f4a824f0aac1688f79014a193c1d7815721223bec09384f7078e0cec37382cf0c1630f2037cb6721860a9c12a806f10d6237c178433b859612b461841f3a05e3ffc80e902b03e64032193cc0b040632da095d22f02550c468a9906925de44a2178c25505e10c3ea6a8f7a85d701c44638e0285573f0c13cc23101523dda118c64f02a73ddc5b38f7721f24514860815321c603ac0528ef882a73ddc89e90c1014e423c87c80a50d4e08d4969913f204a055c1138153054e1b4c7c9923520c602740be818f1801054e86090f91df2095489f9145182209fc8fe86e7100a309c8a3413b82a60c7202cc0470462016409d42739dce4a848284271802e450a0e9d14920ca2f7477d40fd802e03f2097c5e3085a341a086cacf15d903f60978017021a40b40e9827122b23dfc24b801101fa450a138d02d1efe00448a189f900c64c2c07ece991d3603f400891431d36024c8a6827320d503f684a80fd2299074e816810d22aa09e40e991591efe125c01a80b52202096c99d809b0956219415482ab032a22c4875906b1f262cd436983c12191074e7bf80112286074c8959323258d074e8a6810d091640b48aa8279016a440401a81d320d6065425582550709074e086902d04f200448a185fd091602d437091011d323a6c0e982eb10c646547cd94a3031643ac9bd827085d704348168279016a440402594e7070909e68aa8035212a535c24b915904f21b8c880427985be0baa138c27928dd074e045923b0d561aa446940fd8bee03f41a081d284cb45244bf906483eb031c0be8d3e821b0e2c780403b8306099200dc10d1766487491d40118036004401d902f25a63e0201dc01100360c3c7818f810a4a4bb4092804b03ea00ec05a910316ce432c73a827110c643b48ca86a7011e025400a8fb6861f006c008803b003202cc7c041f58622006e00b801a82e743741878172803745347bf803b01623c042928d7b016a440400d84c90b122d9c0fa832680373dfc00d9302864f0c9c864401ba2aa3dfc01d80b11e0200d42928d7b024a535457c912b0316065400d87e120d50c9e46090ea83a7021c0e9431380323ba2183cd91184a14e46c9403b802200ec84b803b002e4252045c08b0b1e072a01dc31325a600ea039c4e11ea900ee01d8073002240bca76906c80e70c4c969801100760c9c039831300221494781830725da00d40478af9002653a2193d2bf062700ec189431d8b1e022c0e681cb18360152189c0111f0100ee00b801100764572138c04b04e10bfe28d852128d509c612a888b042d07ae07f931f279d00ee01d812fa5a63dfa01dc38b00760bfc780812f03d6012c138888b21d500ee01d9100862300448ae430780223c0c1cd9156807745347bf92d3025e1494059822716ce432401d8f011af6023c00991b715f10bfe780839b22a909c60258be880e714941df81231d9d0046138807300220a3e95f8efa8023024429282ff002105661a6815880e7018c0398091051e0302089c11326a90b3e2f2915083cf514c60d945080e709c45b3830704e20b3c188812700c60a3c048852503ce430c0198495073601cc57c9149056a063487290650d4e4b4c514815709ee0f1c2538c3086230244292801c860f09c40488525229a0bfe5b381e6859f09c45b3827101660b3a138c09104e10b3e048852503ce3bea15ed0c523da439a147c0910a4a070c00e410180660402146c03b07d10a261e88c7a84e7518c167414f8d62053a040c7210101008610091fa803f008400f41938032064a0b0c31302c1016e265805a84e314940084253a1623fc476f424b803a00440f392bf04a6418c96990c10386055c113902504de023c7c9801321c6092c3f0426f8da6083c19342539df20634950887125a6225481f90248497062c12541e7803a004408192bf03cd092e1cb8393011e004c0a842378066012c12a918483cf08dc96981c30182089c0f3808f1f26004c01787e102a2062c1c9824b072e094c773424b84a63b7a0f3c2270386055c0f3824a841f0ce43a787551535079e369808f002600bc3f0818b04de079c0c1935323923014601820f181909be7628253892a2be2125c6d3044e070c0ab8edf21923ffc1cd84950106060c8628c090776129a11bc1c301824b4c374812e844f4fe41888ec483cf048c193410396ce040a0cdc035092e35da0a0ced31fba012c57e94648207040c0e182d281c7063406380e28207050405992d30206070c0ab8fc91d763f0c7d684ad1f3e18841298343044d040e05981c325a6055c04384ad046e040c8a090251df209641888037059618848d491650956305c0498c37224644fc0c591e105fe418c826939b07760fb496b83b10d6e0fda081d2d3049600cc0818ac30fc2062c0cd81e6820700cc0258103093246f40cd8865031a24644a48fdc849712b40e181571dfe3b1409184e3059618846188343186d08de05990c11dbe01cc04782a9056a00548bb90ac828305040598fad02be) (q (ReplayFast.packedGroup 6 0x424411b81210665020e07e8033229e020c87280b521f600648f683491df5020e05a86a70066006496990270106419406380fd229e43ec77d8c8d090a004489e8091011e005414c829d0336122ca6f83932296449416d81d30a223daa041c03321f6006477d825501224b4c35380fd04123e4c04786d3012600541ab82a707c900ce07e82090022024404180330d4e023c95f801501820a6415494df05b60d8c1a780e3228a440c16080b10096095418086d3054e4dca071c6a7011e005414c809101fa537c16d834f06c64e2495f80c115864cbc12585fd0162464c5d9923b11a61ae449b40b18bfa1a9c047801525a64cbc05882fb25c24972058c7d705f2169c33c924325a20fda019c0830412024407180330da61f5c9698fb506d602c412585fd0b4e163414190d2816303f40089145058240bc8ab906d0bfa0422019c0e3010603f40589103058243b496982a7009600cc12a81f9205e0c5c10a8861115d02c6071808301220adc058831321ae012c0f440b181c64b4c0588083054e0504073825526e9039e0738ee682830244104824b0bfa1f2c1ba9017176613840bc8871028105e603888c723da0754828803707a505067f882b11df9038e04182528137116464e4093a392521c6394083816a020c047801501663b5c01980fd212e0bf43749177212641ec24b8259056a026a041d2d3016a02cc07e82090022024404191451e0640bc3758ac301c61f5c18286e907ee456c0ae8497012641b2071c0fd205e3c0c019812122be08243698317030610ac071906d041e09bc5108c9c81074b4c05981411d8a012c041887310ce1ba4a7d902a829706244388071118e05e40a541418282020a0c4c273056a05e48da88cb1da63d1c3e481f48107023c00a81a10122082412580b3036e1b4c0418273056a062418141b795860244104824b25a602d405987d702260c141c983f702ba09cc15a839703134abc8da8fbd031a0b820a0c0b310e221cc433814105520ad4047801522ee1ba41788ee68283231c44a8071012208240a086d302f202d4059808f002a06240d0808283131b4c1d3814b9dce08ec82841418122092c96980b50166023c3eb801302260e4c0fa83050dd20fdc0ae814102963b4a0aec7d717362ecc3f084ed0bde32b419b41138fae0c141f9403d81fa02548a6915d007a43ac0fc82b5257e057443888c723da0a548808393016a4b4c0479095205a004c0078151022641aa0aed2bf1e0203f48ae803d215243aa01ed14d25a640b407e801122863a6404a820901220624835808f1f26004c01e81510fc23c041d5818b00963e6c439886702ba4254090826f22222edc0db930a82bb03f48ae8095016a05748804189a29a4b4c816801122863a6407e915d1d360254063808f001e005401e8f01022642542fe80b522023234242930b131a45545ee815d07261f54357829c82273c040638011228605f40498c69090a4c2c4c69154812b044c0f280fd002202445b38f791c5e3e047188f77012a1a9c0768189043608f435d896305263d8400c819b1d650a4e1f080948437086c8f94189812a03f48f980910312086e09a82fd078906265b38f3d1ef203f47c080111eee025407691f3055238c4717809104363e0c11e925d0bde3dec9518188847b0dec35387d10f7e538c39588d31bc2525c267421b9a1247cc20b917d27dd06265b38f7b03220254a2591f281db47cc684841703fa38c471787d7208208f402981ff1e663c84469836f017e2acc2ee85fb1e7a3dec0768f82812b2d9c04a8f56817f17f43ea409581fa2d9c7c082b500223ddc04880bd0dd63e0c04a8f3d01761ba47be83a11ee24b2c1498f7a812b2d9c7bc809100223ddc05e86eb1f0603f47c082b5016e3acc025809510ee25543748f7d092e06247b88eb50d8a086c7bd40bd817e006405e42f185e243a21b7c8d306de234c9a483ac85f71c7c357907885274a8c7de41ff8e4a1c443148e568227044c00880fd1e96432c73490c9218239ac8618633052642f40ff907305f602cc76f83bf0dd2431a17dc1ff1e96094e04882d283ff39a473580fd1e960044860809121860a4c85e85ef050a1b4c14d8589219602d40588b1521620adc56a93ef1dbe094c273819b0f7e4334439848b218e1cac214892708ea45b49a2863d17ca0eca089c011012203f47a590cb1cd2432486290c11cd6430c04381130bfa02d405890b11dbe094c43b895525a63ffc084904b0b1e48ec5d981c127de072c27684e70f7e4334267872b0336053486386b91c4e42b2084c109018e1b4c5ee87d70726169c07a90d282273d2c04882d3218a41cc0c880fd2196430c7a5809101663b7c96986eb13d63ffc866887710ea00c4a6b87e50bc608bc4aa88ad12a2121482581ff011e1b4c007811307e20bec0a690aa87e300e424594d681cb048407243ef8c3e17441f5c5930f3e072a1d0c63f07410fa64aa927e843b0aa415a821d1ead0bde7be8f710cbe18fc6e182f71ad10ec61d88ed68693233443b8ff085630ac47f892cf23ee3b4c00c834887a32d9c3538f09078f521c8e486ba87872e7c67f872a878341cc84691ab210d0efe954948d1ffd0ec6839908d291a424a1d3c08f257e00541d342e185c241821d3c1a101810e8615a92a5255d0e6e75992cb1ee10e2e5e28f7c847b4e349d7823d24d9) (ReplayFast.packedGroup 6 0x3e635393c702c101fe0c786a7200a05b203ec0e3257e3d5c95f8e310022025493e803f01f2052403a823500a20224016820103fa0814056823101fe4c7c02a81e3026e00645fc8367152e1b4c11f81eb271e11cc2d585a9014618241cf807d00fe1b9c1a1936d285a0c44849405580220254028803f0522032c07c931f029201d493e858f28622e6c02a924b03fa48a2083d2bf01fb02540568f6081c74afc04a80ad01c63d82073c2bd22ad038e19692bf012a02b400c8e2f1e7a38c47c0927d01c63d2c07380fd25be3eec0cf84bb0b1e162c7bd8f3326924bfca2986d281fb039c95f80e31e960cb404a927d015a006479e809901fa3ccc1ec8095015a006479e8e2f00a202240c98b87052e3c8408f810f1ef503f695f8f811f06025405680191e7a026407382ad24fa38bc196808917361b4c1ec82971ef60a049e940e7a57e038c7a5809524fa3e0405680191e7a0cb411880e701fa0f6205bcf33012a02b411880191e7a3c8405b8139024621fc455901281fb0a1c7dd8f7b01fa3ccc97f818f0da639fc08b8f2081fb1f2c54d40e7812a49f43738095015a08c495f80e31e963e04156927d00323cf41968287013203f4073805517363c8422c812309c630b46da946127a2056416a40fd812a49f431682a328a21b4a073d2bf1e66025405680191e7a026415680e71e4204e49d8888281cf4afc7998095015a006479e927d050e045c97586d281c70cb404a92bf24fa3e0415680ad00323cf415091ed238223640738f7b1f76038a073d2bf054207e48f688c91166468c7be809524fa0abc072c6e71f05038e04c82ec817b0a9c7a540bb9e7a02de799817d1e4102ce26580890b12072c93a85db0be21b5c1f5880081333d842168f82811b0044046409580220cba048c0111e29023600b8fca810311b42438f7080b318b402c40738062039202bc0110721013e1f781ca80970e0c921403d862e35ca019c4bb0d461a9435a942480470d941a9815519a900861e38d1a802302540198f7f0022024405e40119ef200447bb80fd1f02082401e8f3d0bfa1bac7c180210316506c79080231ef606543f28f330dd2163c5d994751efa0c6444686b90da618846d540238042062c3758f7900223ddc01e8f3d0bfa38bc07e8023176648ec0df813d25760f9c2ea855b2741008e0088f770042062c7bc803d1e7a0824a0d8f211f6a1b4c18b804b053600dc7188e2f1e66031c1598f570342009c0fb820510960204395887b0f7e0f3c07440218dd63e0c7bc80111eee00f479e85fd1c6203f47c08e2f0412008c14d8fb529f20ce43698f21006e0c5c02580571eae1a9c1dd8021040e013c09e8f3300e607dc1058299053a0f7c9708d370dd20aa46b68d35101a0bda039c0fd1f02031c0c0884f10e6225c04c816507260872027cced1aea06940d585cf06ce35e422688151ae5012e0088f770096013c1cd40239ef63de40088f77007a3cf42fe8e311c5e3e0c0398f5700462ecc91d814f0fa2139c17e83c280e700f479e80fd1f0205344c180b710f23e6c75940239ef63ccc07e8f811f061f947bc80111eee00f479e8e311c5e0824048824100e62bc401186d304c23c841988181062e3292011c08d28d202fc05b9455040a012401140738d4e00842fe8e311c5e0824a0d8f2100e6111ca2a940680e708243698317078e340201ec0fd1f0202440e1803d1ee201cc799818d0dd63e0c0598f570d4e008405d8f7b0372090437487e51efa197c31f8d16817702cc7ab86a70dd63e0c0398f33031a070c7bc80111eee38c4717829b0b1202ec369842b01c613bc27483731565038ea8386d31ef208240488f2106320c5c64e8845189d02ee7bc80111eee17bc14240b380e63ccc0c6803d1ee2013c07e8f8100223ddc7bc820903f20ad481d8c59059e21c436980b31ef617bc1c2833f1e4102ce07e8f810dd63e0c645894f124e1ba41c54073807a070c7bc80111eee38c471780fd012201cc3eb86eb28ea2e6c2f7831b09da133c8e9808a80e700f47b8804f01fa3e0436981071ef2163c01e80111eee38c407e8e2f01221a9c0e68021099e0a6c19e86e90cbe01cc82b8be522e901ce2f786eb1a4a1efc42d403d83863de40088f771c6203f47178209012200f4369807301663dec0c880e30116039c7ab86eb04823e0c215810924ae02ea084cf7b01fa3e047c187e50da608240488f21062e04248e4948720ad04266e7828b1a01039e07e83031f01038e07e8f810d4e0c0c7ab40b39bc20cec5144073841200f436981c300223ddc07e8f811ef23ccca83807307764b2c0f6814b1e4101ce03980838dd63e0a039cf7b038603f47c080111eee024417783411d660434790403d83863de40088f7701fa3e0404887d70dd63e0c01e8f3300e63c841c281ed0bba04347bd822f1d6500f607e8f811ef20c041bc803c80e703f47c080111eee3de41a08f7b25962acc0398eb2807b38c471780111eee3de43758f8301fa3e046f09475173651ec2f784ed0aaa3dec8e9819125461ba4a298f9b0c6e3acc30894348067025401e8033021221cc43380832122038c0598efb00964b4c8138121042e096407341098066020c84880e301663bec07e914f254246d44f59065056a4524969859521ca409c12284c3224a4aa4073c6e92295038e01990fb051e03f4019914f0106)))) (q (q (ReplayFast.packedGroup 6 0x70c00b80cb001a002c2428f211f02060c01c80551eae0ab407e8275010a047c17588db05d903f67188485002e02540448051018a328c263836902ce52dc045910f06a9015604a837b1522131c651400b8016003695f8095015a0ee402a800c801702541dc805501964afc06284e11e4200e40c180171f0238c40838427012a084c02880ad07723d5c15680fd096612ec35186a511a6054c09182eb001622a446d897b08da040c7be81df202607642ee85e11f06062c7bd890514d21fe416a84d3048603fa081c6c30cd20ba207ec0cb257e031400b8f81020e010404a808900a20ee404d8f7b25fe3ccc04584c71ee203f48d381f7005a135c07f81871ef903fe020862d04ea08b416e8755170e13e207ec0171f020ab4463897b24fe3df43738eb51f05032e95f8e31018a005c08392bf0082025410980511836061404d8f571f023dec97f8f330796032c59681470359038e9188e8880f34afc7a5400d84463d82003c007001a3bec03a807181320252006c00700e2025405280950112014405680c50386003403c803f09e613ac0f1927d002e054c07e84271c62474c04d8f7b0bc2038c43e808b165a131c72d8f710a02368430488471b15038e04a81c3018a49f400b80ad02a613ac2798051011200fc0f18e3123a6026c7bd85e10772038c26381cb011616747998cb9031e091ca8b8c5481c70254062927d09d613cc0288089007e078c71891d301363dec00b80ad02a63dc413b813b1e65026e04482c6812f014404481e3098e48c49ac83ed0422192c9614079877208240628d9b012a02b400683b903863c847b08f77062e01e421382031ae501c6780807100e6001c10483b90386089c0ab826f1d8901c600b8f031da605fc0348ee9054e109c0388ee705b20c5c7628073a5a63aca038c0691da605fc0038ef901f208241dc82351dfa01c47788f5f25dd01c676980f9046a3bf40c784c7039a01c413f826918920e7c55d407181f2131c0e682351dfa3ba40e186e7073a3c143048459073e04ba034c0f901523aca003c057000e13bc0628eb325a6001a01bcf05055e3b9a003c05704120ee40e1803701f201a47748427000e083ca43833106720dfc6cd8ed306a20d343878ab30c9e2f340dd8efd0126063c7a38d02800f00dc0348ee9084e0a9c7628317030603e402b83b90386001c7698071002e3c0c16c8ee7046a35cc77e8247031e545c67640718c9e03e2003c58f000e193a034c069006e02a407c40699d6600de04a80a5006e060c7904037812a02b400683b9041203146cd826718ed00361538f60800f4fbc112809a8007024408680370412052c001818302fa1b4c0a780f1002e0b4c0a480070dd2040a003cac30fae057404b4003821a00dc104809501f2052c090800d00061b4c137820f062e4a640aa8389071a3274630842b084e096407180d10dda04da001c037012a03e40a58121007203c45618b9b28ea1f8427085dd00ce062c0ed8c05115222ac038886700e6000c003820d00d1003608680370412025407c814b024200e40a780c7001a225c8c8887f114e244409c82630476138408783150da64a3407f813d0372063c62b811302be025406081db0dda178c071411385a61f5c04b400d8296031c01b800d0da605ac078839302260b4a07fc621026e03c437482d2801b25fc09e8fe501e20e540a68393018e025407c81210d4e0eec07f829d009a07dc0064037822e2d9c0484009862e060c01b82a704aa04840b68003042a2204004886900d105b609088b5116e2204435945f000e085a0b2cfbb1ef1004600882aa80eb004403a4161802238f20acc0110331053e0088fa2829b00447d9414b80223e7a0a4c0111f9905060088fa8827b00447e3413780223f2208bc0111f59043e0088fc2821b00447e24109802238ea07fc0111f7d03e60088eba81e300447e540e380223f3a068c0111f71031604a80270133005c93e4019812a02b400c8f3c80ff025493e82c51f0202b400c8f3d046a0c0417c8f7b1e6618744bf80c70682226c44b8f8310aa21fc3738f871efa433c118825700fe127ca5b407f9efa3dc4651867a804f038c95f809500a2022403180271c5e38c47ab927d00fe0b1406280f101323d2c02081fd0892312c016937f01a24d2417c805681e3025495f927d015a006405d8b9b1ef1031603f8095257e49f40138f2101c63d5c7188e2f015a006404484e31ef208c411a87d705f211cc1ba831b04420f6204cc20900fe025495f927d01c63d5c35381bd058a38c405680191c5e041c63f80c506ce026465b89c70dce3df48ff825718cd026604a92bf24fa02b400c8f3d01320b9c63386e704f9031663f8095257e49f471880ad00323cf41a880c5196e026417387cd05ae319a062c351280a0e1c8e38ca080ff018c02b80c5012a02b400c92bf1e7a041c369842724fa038c7ab8027046a0dd403f8f4b15220f62062c095015a006495f8f3d020e1b4c21380271e42060c118812309c60c9a03fc6d31e420c5c1048f7b1e7a060c7c08f8308b2178c3f28c9d197232ec2df831880fb08247848319290e47248694055a3e602841bd4027865a025495f80ad00323cf404a927d015a006495f80e300aa01f40628f57046a009c7188f7b1e6601fc8c888a701f21b4ca83818f020e4afc04a80ad070203c411883751f05) (q (ReplayFast.packedGroup 6 0x72a038c01700ea015c0438071098e36e499c94d3039501c600b914f006a015c0548071204e452c954912480e3424c84394152119012e7c98b6704d209fc6328d4b0fe207cc0258d431fa646ea025c0e101ba34cc0258c1680cb015c0528efb006a01947c98b67015209a4085861d002e430c872914f11de43ea034c6110e3a437498a87d301461aec0b880f480cb015c05284a924620174043894103964b4c053801700ea01942c880cd0a221c7403490231e56433c30880a3069e1cac2e0943f0e8a1602034c0570d761f3405483d880cb01742cd94470e261ca410f93150cb6077405140578006005c0a44055a6ba11fc60e8d48803b047c2e24003803a02d49698002803b0434078809501f204240b086bd01a22d9c08b825500aa070c00e85fd25a6052c02b947524762ecc0e086d309ce13b43df82a7062e03ac0a683c30d16008202bc0f101a22d9c02a92d30bfa045c04a80f90212058435e814f00ae023c3eb8033002a1aec07581d7029a45dc1b880b080af052c0688b67022e1b4c0c0807c80ab0254060400380060502028cc110052308a020c01700164b8c15f82191196392c81587c9052e4f9c814402d8da6002c813906521ca2d9c15f90c2801b41b415690508017002c04a80a5001a00b4005809500a202b406280070da6015c02084cb259606c42ca830900ca4f44034927d00aa46040388cf500e651d47bc40738b2a15a42fa826d026101c62ca81b109961c842698e0524e6176a02ac5950362132c02883a31ab605ec26b805480d315b42ad8e0480cb02542ca81b1074a49f2020cf7b001a3e040208f4b001602540568f6100ae00b400386d324fa3de42c7830127de0e647ab405780820034016800b012a02b406280070da6070c02b84ef017601947c08f611e963ccc7908f7b00fe25fc7ab889b119a47b2032c05700160254016927d018a022426585ef0136162418586a3163238bc4694055a59633d2020c00b012a02b47b08e31001a3e040208213005a03142708089000e1b4c0e1927d1ef203b4a0484e709da395c0ff8f571e4218743168963042200e407e84c708da3dc41f4891e805b002c04a80a500160254056800d046201d402a80070da6070c7908f611f02048c93e802d00ca3dc4243806912fa22ac464894f00e23ccc05d93b51ef608d47ab927f202603947be40719c5e02540568f611c6201442c783011eae49fc8f68f7d1e9609d43168041010a0c847d880ce80cb00b4005809524fa38c4056800d046201d402a8051018a001c36984c726b236e403091e909a63d5c3aa80650b1e51d46c080a3049205da032c00b012a131c93e8f81015a3d84790808900a23ccc09c8883119a47b47a580411c86059a016c00b012a070c93e80ad001a08c402a8f21024638bc71880750112014406280070da612140328f4b00e2131c250802d1e6602ec73f80b90316063c30e80a31ef60be40fd841f16820f62016c4a103fe01042c7947501161a94016848309a60f246c080ce805b11741158c3b005901c6005809524fa001c36980651e96121400680750fae3e040568f6100aa3c8411880c51ee212940348a911c861b9c316897d1eae0cac7c1905721a60ab48f48eb5261a3dec3f19379016d0196242800b012a070c93e800d1f0202b47b080551e4208c403a8051018a001c369806509423dc403488c923da3d5c18080bb00fd01a6005809524fa048c06284e100a2001c369887f128a04e4799858f28ea17742a884ff0a023dec0d8830902ee105c0594065890a3c8401c84e11efa1294146862104ae131c31e846d0906247c1e488b705f201947ab40558016025400386d30386026404a8051007e03140568075014a38c493e80690fae13ac279808903c60ca472b805507ee211c15c4069802e01d427584f30112078c8e981e70136015430488470dce01dc31b832314da223a02ac4eb09e602240f191d30136079c3eb94750b4e12c42c68e5d0cf2223c1ec80ef01920fd41fb840f02de111469783b6801b01c4005c06901f2193c71180f91c423bec00386d30fae01a40058a9b1da63acc5b392d328a216a4a2c94a101ea075c762858d0cf23bf40be83b704fe09a40c79235013a3122005c0070da63bec0348ee9002e3c0c00582f91dce015477f83cd001901560e180070da601a40058efb05f23b9c2708ee9002e3c0c07c80891c46388402a8efd01360a5c60d82271d8a00e412f8edf23da232443f89091da6524c56180c280ab015412f8ede80ab3bec17c8ee71dd2005c78182af0dce3c12005c751001612cc0348ee91df6001c36987d701f23acc5b3808f25a600dc07a81d70142027c009871f246a0bd201bc0f909963bf425980171e062d9c76f863701421b9c91a8036801701a477480171e063bec00386d30fae03e47118e21038601cc7628eb316ce023c76f80f503ae004c005817d1da6022ca3a830107521f8435180671dce027446982a1055a089c60f400b9df6023c0098b671dbe3ba400b8f0301f2015477382a1055a002c63a809d0fc1015677d808f002a2d9c00b8e2301f20094122823522ee09fc134859d1dfa435404e89fc8017005c78180f90112388c7108efb050e0f341db8eff0e420882003c0070016003676f8b671d65002e003809500ae49f403c8107084e4afc02080950426031427080510772) (ReplayFast.packedGroup 6 0x9746b693fd01a609441444027899606a4003801b00ea16242fc8b4301b23e2a007c4cb000e006c03a85f903522d0c00780d915a9003e2658007003601d40d480230bf22d0c93b801304ba003c5cb8cca804706a4003801b00ea004c3e7844b1d624e845cb83f68037006c05786e70c9d006e055800f001a14442d681c3035220242fc852517c2144c28f8559002602bc134827f24f235346748c171a8e0df408285eb12b625645bd8e17113e4f14179812d02b234cc6a780d707fe27bc69d4013a806003400780130036134c16881a90bf2500404d80450675006e269800709ea049c8f44013801e003400981a90bf2500400384cb0e2a02bca01801b00ea4fdc103835106ba0d849e8805a803702bc0538f61001e004c0539403053613c405586e71df6001c7c08f711efa0b34a0a4013801e003400380af0a2201d4009804723d21d443aa864f099616247b281a91ed202bc0038207230208a2009c5f90352132c0068511000e02bc03a8b430fe616247b28f690a32003c269940101124df4009872b09e6193c1038fb500360b5406a878080274df40068511000e02bc03a81a9001e17e4a00871123d20464327400f814e02bc0b2864e801b06a42fc927505a1002637393490215001e16880af011208cc3274005808604a2000d2d316ce00240028017001a001c009800f208a41cc83d803b00724b8c18b82a50566232443f88b301d2000427080271dad004e0038fed001f029c02b4007801a0014004800f0046001c85890d720b20afc80a400f810e015c00680050012070c1dc802d0026001c03182df084e0ecc007845917e201443738268801f003400483b3000e109c0438057000a070c1dc802d0026018c00782df00c6070c00b8c2302ae4dbc68f826904aa0a5c01b4013800e018c1138121201a3f740208ffe8013001400683b900ae029405482c50026024c004802f00521a9c00683b900ae021c265812b039500a62138007005200de7ff904b06be4312014c427000e070c1dc8255054e00dc7ee9029031e00a468f8cef23fa2fb413d40298052091ca8b8ce4806f070c1dc8317007a00a468d402f800e42c482c90fb202a08d411d90fd24be21ea009c6a7001a0ee418f80568013015c053800d0772015c0548005210e41147f6907303020f42002c057014e004c84892d30026409c0068007004643ec2138b67006e00bc861835702da00241538004806f008c0098057014e0034848902721f60484037402fa186095487d40238152015a009c057015200341dc8057014e06ba007ce531cd2392c7108e61057e39c2006c00f001a1b4c3e086a50d76005c02b8087002a1c3c03a914f0026131c0e587a706ee3f640548064802b132c185401380ae029477d92d3014e01ac7c98072801b003c352871f0e1e1c8c390871700ae021c2c687bf04220b2411c86d30152029c96980a5011e2d9ca298013005e005403480a1209a169c2d480530d22019c270800d210e405477490fd11264162006c61d00ae029c96984c7006e008c006848b217a437c075912c801b11b448f8917124223348c8886d01ce0f04090897f001a30aa011cfff201a03ac817400f80ae021c01186d325a6023c5b387d70026003c00a80770096081ca50949300e101de25884b320ae028403480f503ae07c2025c0230da6023c00a800f0026015c05380a501521f5c5b3917325a6012c0458a9b28ea05443f083a3013a404435980670d461b4c3eb801700ee0fdc37780df0eaa0cdc1a9834f11a6004430486e704d201ec30a82cb1a5a34ec1838caf1a9e3534171815a80ef211c728860906a6234a025c6d30fae012c17c921900e301c41fa83f30eaa0dfc19b4071a7720edc20c80a280971b4c3eb80170d6603d40eb90d5076e0a6404e9003009601c413483d9101201dc93c84a918ca353c6748d510f661e4420689a113b601e41d887ec80f3071c0e481c51a76351c29b8c1680ef120ca5b83c906ea12b2038c0250dce39547498e791c46398c72683d71d41012e349827e8047008c369804b0d421a9c035c057014a3bec05392d3229e2d9c8489027224a4394861806b009a122c87d9111118a47b2025c05700ba1a8403a86a30d4e12ec02592c11cfa09341ad81b1076e02a41ec87cd039e20c41f9404b8d42453c353804b0dd61b9c032d0e521f6452c1e68b672185012e3508057229e1a9c8a8914921ca2d9c86182af015243ea011c057002e01d4369804b004648c424e8db9296e143c32586830d7601140d940238096015c0528efb25a6029c043802300e20194039d091204e44941328121112e219c2e24071802e1b9c35d87d300e2011426581cb0b2200d484890271d1e419489281210e56031c026848b0b8a2194431884d124607dc8b74071a29e4244813906522920d048a84065858616447468e8f13e9008e0258057014a029c9698087011e004c00a9493015201a42cb80230d22005c03a86e70d76181c02286890fa6186c395836506a61b241ea40238b2e005c03a80650dce1aec30380450fa628f401190dd0c361a1c75e40658b2e005c03a862b0c4a408c032876706ca0d4c364949880d3072c04f817480cb165c86e817320460d641a5943f03a1012e02b80a51df6029c9698017010e01940388b67011e003c054810b032e01a493c9357009501a626394b700d2))) (q (ReplayFast.packedGroup 6 0xdb46b085b119d5000e002804500121b9c00b8e3100064f94015888d0ffe2014387871f069a02fc36983350085001e00b800f000e3dc200acf71061e0072003c01d006a001c2fe8f7b29aa0042007c0050dce3e0c00e80171f0200b40178077001e00d400385fd00ba07bc03e8f7b0022016c3f2812509c6019461f859d0399003e0028077005e1b9c7c1801d002e3e047188035000e01f47bd87e5001e004400a85df004d003e01780450066019c325807924b900167be8019006e01a401680170006014c00e87cb006a17fc5d9800f1eae1a9c0028f4b009e012400d8055007e1b4c00f8317004100fe01780170082011c2d5400f8f9617fc5d98f33003a005c7c08023008a036c1e686d31e9616ac664803f001d001601780510b1616340348045000a0dea01bc0370062007201bc0171f023df401b8f7080b30ef40114057800e00d2005c00b1e79015603184ac8093018c024404f80c6013a006c3dd001900560038014803700bc00d4029a2e600a2020c76500c100fe38c81fe806f00648d4401f817a008a00ec0031e41006612d8022801301bc03d40038012000c9698f7080074b4c0018057003201ac039803e8033000c00984ef018a007a009c01d00d5000e001801700d5000e04380131efe00bc00c8009000600dc03385fd296a507c277864b22320c3403c4037802600641ee800d000e00b40178011008a0d1401b805b0082017c1548065092a016402a405ba14e147481e84d900a1016601780190012000c02c8025039a1b4c33c80bd0852389c1768e5d11b6237427988b110ce04047a54037802600da01fc01700ea00640048003018a00fc25084f309d6306c04240558026039400cc019075d011e016802f00e2155c241401980324b4c01b4019a5a600640e1800b006b018c02b401980aa00d41278019008e2bb4849825b00190066969801900aa00d4006825b04aa12b402d4055a5a600247b84035a5a600d479e804789de01ac7d58052806b4b4c01a8f3d07ba00b401782cb095a3df40358017008e08241508621009e01547ab4035806a4b4c00c92d3095a3dfc023d2d3002e015c003807f008e3d2a02dd093218e001c0358047002e01fa01ac209006a013c16584ad1a4100d69698018804700dc000806a803b00047bc4009803a00240058063003f4b4c02b401d810e00d4035801d01123eaa00ec035003a011c003846f00d6014c01184ef0bfa0514a0f9417057644644c088c300f2007c86c8134806b004c00e804707ba0034003846f0a4a123c17f84a7006a3dfc00b808d0bfe13ac279852500b647643e58ccf0b1a1b4c6c683b5027e0c944c58095186500d60358fab012100761ee800d08de021c009806b0116008c04b8d45124a24b448c886d011e00d4270801d01f500d6237806b002e0f74006803501023d2c04686210dce3df2047c06b08de021c045802300260f742538007012620ac079808f0bfe1b9c9cb8c32812f001c7bd4095a72e1b9c3c4409388de021c035808b1f56008c048c013011f01ac00b808d87ba00340038f7b1f020a7c7c1408b800e13bc2fe8145296a506ca3485a500824e3ca3e408989de008a043c0131ef100269698f3c800b0014004400381c6000a042c0970005016602c800281070e3c001406180c2000a03fd2c30005006e00d816680fb006c172407b87c6000a03cc01b1c7101de1ce800280e7006ca484071a96e000a037c01b046501ae00180050c9d01a6918800280cf25a40014065800a4f4202fcf6900050176980800280b72ca40014057800a030a029c00507b1014600d81ca809f001413f404b833a000a020c1a3000500f60d38002807702740014039813e000a01bc0051ec100be2638002805b0174001402983fe02fa002c00301520012009c0a7000500167bf8003015e00040418003002e000401d8f3d00523ccc7c08045015a00147bd85e30fca0d0437493eb1e4225344a9805f112a25547ab93e71ece1b4c31e94b7095a000c0b483851ef10016001801b1012005c000803b098e00142888f790b1217bc02740058dd2006c001802d036a005c40480010076131c03a830b100200a411a80131e7a09e42f280ad0b1238c4182811b000a0d1c08e8979157500b600180170002420401d4029800600a4017803d002e00ec8408003005e00a401e80170076131c7c080390da600b47c18f3d085602b400680371efa125c718804503623dec2f18c43060a1f946f58de50c0e18242bb831d185e0484790403d80523dfa01cc00301520f6c00180a9000601040d8803d005e00b47bf8f7928ea2e6c01c86088083000c840803d800600bc054803b82c6000a01cc0030ad209aa01bc02927e500be0578002805b00a43758f7e805302a40014027824a311a011c2710021006e0448002802b2dbc760858b0b49000e046814900060242009c115076d003e72e875121a5003675980011e01001e0038091000e015c078400785a2003c3f180070156029c5698f811d6613fc0068f71015e122c7b0864f264e08d44958f5712aa4c32006c00f001a001c044805d015e356c32780151001003e21c82d0801b00340538e2e801b06a42fc9401000e132c006801b00ea16247b2800f004e004c6658111070634ba009c0270026132c0d48007003601d405380af0046003c10381430da616242fc8b432802) (q (ReplayFast.packedGroup 2 0x3e0c02280091ef61f947188007006600740188023006a000c00d80591e9609548d5886312464c9c00c84ff007600f401c81e10096014401280f70b1a04cc469401980321a6c68785b11bf5006e0028035002e3e043738f83008a00247bd87e51c62008c316802901061b4c7ab842924c64c3200cc04d00da) (ReplayFast.packedGroup 1 0x2601ac0008003001a002a001c017001e000c00880570029000e002800f1ee2122c00b8f810dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43794 : (runProg 6 (evenMask 217) (s43794,get4 s43794 0) p43794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h86 h98 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,Z7208,(R u1 Z3 1)⟩,⟨(R u65 Z868 65),(R Z4126 u78 78),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1560 27),(R Z4904 u78 78),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2480,Z5778,Z2480,Z2480⟩⟩,⟨⟨(R u72 Z186 72),Z3417,Z7418,(R u72 Z186 72)⟩,⟨Z1039,Z4274,Z1039,Z1039⟩,⟨Z1815,(R (R Z5095 u78 78) u86 86),Z1815,Z1815⟩,⟨(R Z2673 u56 56),(R Z6509 u46 46),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),Z3595,(R (R (R Z7664 u40 40) u54 54) u104 104),(R Z511 u78 78)⟩,⟨(R u120 Z1245 120),Z4426,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2175,Z5246,Z2175,Z2175⟩,⟨(R u57 Z2918 57),(R (R (R Z6860 u40 40) u54 54) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z677,Z3824,Z677,Z677⟩,⟨(R u91 Z1422 91),Z4568,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2272,(R Z5446 u86 86),Z2272,Z2272⟩,⟨Z3097,(R (R (R Z7014 u6 6) u40 40) u104 104),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3291,Z7261,(R u65 Z28 65)⟩,⟨Z918,(R Z4158 u78 78),Z918,Z918⟩,⟨(R u91 Z1598 91),(R Z4953 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2557 34),(R (R Z5998 u40 40) u104 104),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R u72 Z336 72),Z3462,Z7472,(R u72 Z336 72)⟩,⟨Z1096,Z4312,Z1096,Z1096⟩,⟨Z1854,(R Z5118 u78 78),Z1854,Z1854⟩,⟨(R u101 Z2729 101),(R (R Z6628 u40 40) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z576,Z3641,(R Z7727 u54 54),Z576⟩,⟨Z1344,Z4462,Z1344,Z1344⟩,⟨Z2221,(R Z5317 u86 86),Z2221,Z2221⟩,⟨(R u121 Z2940 121),(R (R (R Z6909 u6 6) u40 40) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,Z3873,Z754,Z754⟩,⟨Z1475,Z4604,Z1475,Z1475⟩,⟨Z2367,(R Z5481 u86 86),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7049,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z3307 120),Z7295,(R u65 Z64 65)⟩,⟨(R u91 Z971 91),(R Z4194 u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z5029,Z1642,Z1642⟩,⟨Z2615,Z6170,Z2615,Z2615⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3514,(R (R Z7539 u40 40) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1177,(R Z4348 u86 86),Z1177,Z1177⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5152 u78 78),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z6750,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z602,Z3724,(R (R Z7799 u40 40) u104 104),Z602⟩,⟨(R u27 Z1371 27),Z4494,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2237,Z5372,Z2237,Z2237⟩,⟨(R u57 Z2956 57),(R Z6941 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,⟨Z1504,Z4646,Z1504,Z1504⟩,⟨Z2412,Z5550,Z2412,Z2412⟩,⟨Z3193,Z7141,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3341,(R (R Z7362 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1011,Z4232,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5075 u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R (R Z6318 u40 40) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z478,Z3563,Z7601,Z478⟩,⟨Z1202,Z4388,Z1202,Z1202⟩,⟨Z2117,(R Z5191 u78 78),Z2117,Z2117⟩,⟨(R u120 Z2890 120),Z6799,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z618,Z3764,(R Z7819 u46 46),Z618⟩,⟨(R u91 Z1390 91),Z4532,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2256,Z5402,Z2256,Z2256⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z6974 u6 6) u40 40) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4088,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1520,Z4686,Z1520,Z1520⟩,⟨Z2442,Z5712,Z2442,Z2442⟩,⟨Z3210,Z7183,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3264,(R Z7212 u54 54),(R u1 Z10 1)⟩,⟨Z883,(R Z4134 u78 78),Z883,Z883⟩,⟨(R u27 Z1570 27),(R Z4911 u78 78),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2486 u104 104),Z5788,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3433,Z7427,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1044,Z4282,Z1044,Z1044⟩,⟨(R u34 Z1821 34),(R (R Z5101 u78 78) u86 86),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u120 Z2679 120),(R (R Z6572 u40 40) u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3614,Z7678,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4434,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2194,Z5269,Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z6866 u54 54),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z3835,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u91 Z1426 91),Z4580,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),(R Z5453 u86 86),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3101,(R (R Z7022 u6 6) u46 46),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3295 120),(R (R Z7267 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z931 u86 86),(R Z4166 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1621,Z4966,Z1621,Z1621⟩,⟨Z2574,(R Z6036 u6 6),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z382 72),Z3470,Z7490,(R u72 Z382 72)⟩,⟨Z1148,(R Z4320 u86 86),Z1148,Z1148⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5128 u78 78),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u101 Z2738 101),(R Z6657 u46 46),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z586,Z3647,(R (R Z7772 u40 40) u104 104),Z586⟩,⟨Z1350,Z4470,Z1350,Z1350⟩,⟨Z2225,(R Z5326 u86 86),Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R (R Z6914 u6 6) u54 54),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z759,Z3878,Z759,Z759⟩,⟨Z1483,Z4616,Z1483,Z1483⟩,⟨(R (R Z2380 u78 78) u102 102),(R Z5494 u86 86),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3155,(R (R Z7074 u40 40) u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3313,Z7303,(R Z87 u98 98)⟩,⟨(R u91 Z980 91),Z4208,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R Z5057 u78 78),Z1647,Z1647⟩,⟨Z2621,Z6191,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z434 65),Z3521,(R (R (R Z7543 u40 40) u54 54) u104 104),(R u65 Z434 65)⟩,⟨Z1188,(R Z4360 u86 86),Z1188,Z1188⟩,⟨(R u101 Z1998 101),(R Z5163 u78 78),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2833 120),(R Z6758 u46 46),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z606,Z3732,(R (R (R Z7803 u40 40) u46 46) u104 104),Z606⟩,⟨(R u27 Z1377 27),Z4508,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2241,Z5376,Z2241,Z2241⟩,⟨(R u121 Z2976 121),(R Z6948 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z781,(R Z4064 u86 86),Z781,Z781⟩,⟨Z1508,Z4654,Z1508,Z1508⟩,⟨Z2421,Z5592,Z2421,Z2421⟩,⟨Z3197,(R (R Z7148 u40 40) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3355,(R (R Z7373 u40 40) u104 104),(R Z162 u8 8)⟩,⟨Z1018,Z4246,Z1018,Z1018⟩,⟨(R u34 Z1726 34),(R Z5081 u78 78),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2651,(R (R Z6370 u40 40) u104 104),Z2651,Z2651⟩⟩,⟨⟨Z484,Z3569,(R (R Z7608 u40 40) u104 104),Z484⟩,⟨(R Z1223 u56 56),Z4398,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2147,Z5198,Z2147,Z2147⟩,⟨(R u120 Z2898 120),(R (R Z6821 u40 40) u104 104),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3786,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1394,Z4544,Z1394,Z1394⟩,⟨Z2260,Z5411,Z2260,Z2260⟩,⟨Z3052,(R Z6981 u6 6),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z812 72),Z4096,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1533,Z4698,Z1533,Z1533⟩,⟨(R Z2458 u46 46),Z5736,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3221,Z7190,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3270,Z7223,(R u65 Z20 65)⟩,⟨Z898,(R Z4142 u78 78),Z898,Z898⟩,⟨(R u91 Z1584 91),(R Z4937 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),Z5851,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z300,Z3439,(R (R (R Z7462 u40 40) u46 46) u104 104),Z300⟩,⟨(R (R Z1066 u5 5) u53 53),Z4290,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1828,(R Z5107 u78 78),Z1828,Z1828⟩,⟨(R u120 Z2685 120),(R (R Z6610 u40 40) u104 104),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3618,(R (R (R Z7706 u40 40) u46 46) u104 104),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4442,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2201,Z5295,Z2201,Z2201⟩,⟨(R u121 Z2932 121),(R Z6888 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z733,Z3859,Z733,Z733⟩,⟨(R u91 Z1430 91),Z4588,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),(R Z5465 u86 86),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R Z7027 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z3299 120),(R Z7272 u46 46),(R u1 Z37 1)⟩,⟨(R Z935 u86 86),(R Z4178 u78 78),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1628,Z5012,Z1628,Z1628⟩,⟨(R Z2588 u98 98),(R (R (R Z6072 u6 6) u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u72 Z390 72),Z3489,(R (R Z7504 u40 40) u104 104),(R u72 Z390 72)⟩,⟨Z1158,(R Z4328 u86 86),Z1158,Z1158⟩,⟨(R u101 Z1895 101),(R Z5135 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2746 101),(R Z6717 u6 6),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z590,Z3708,(R Z7776 u46 46),Z590⟩,⟨Z1354,Z4478,Z1354,Z1354⟩,⟨Z2229,Z5337,Z2229,Z2229⟩,⟨(R u57 Z2948 57),(R Z6921 u6 6),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z3882,Z765,Z765⟩,⟨Z1495,Z4624,Z1495,Z1495⟩,⟨Z2389,(R Z5508 u86 86),Z2389,Z2389⟩,⟨(R Z3181 u46 46),Z7094,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3323,(R (R Z7324 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z993,Z4216,Z993,Z993⟩,⟨Z1652,(R Z5061 u78 78),Z1652,Z1652⟩,⟨Z2630,Z6238,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z447 65),Z3536,(R Z7565 u54 54),(R u65 Z447 65)⟩,⟨Z1194,(R Z4368 u86 86),Z1194,Z1194⟩,⟨(R u57 Z2067 57),(R Z5175 u78 78),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2842 120),Z6764,(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z610,Z3754,(R (R (R Z7807 u40 40) u46 46) u104 104),Z610⟩,⟨(R u91 Z1381 91),Z4516,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2245,Z5381,Z2245,Z2245⟩,⟨(R u121 Z2980 121),(R (R Z6956 u6 6) u54 54),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,⟨Z1512,Z4666,Z1512,Z1512⟩,⟨Z2429,Z5615,Z2429,Z2429⟩,⟨Z3201,Z7153,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3384,(R Z7392 u54 54),(R Z167 u8 8)⟩,⟨Z1028,(R Z4254 u86 86),Z1028,Z1028⟩,⟨Z1773,(R Z5086 u78 78),Z1773,Z1773⟩,⟨Z2661,(R (R Z6418 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z499,Z3575,(R (R Z7635 u40 40) u104 104),Z499⟩,⟨(R (R Z1227 u8 8) u56 56),Z4410,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2159,(R Z5213 u86 86),Z2159,Z2159⟩,⟨(R u120 Z2907 120),(R (R Z6848 u40 40) u104 104),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z660,Z3793,Z660,Z660⟩,⟨(R u27 Z1398 27),Z4552,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2264,(R Z5431 u86 86),Z2264,Z2264⟩,⟨Z3075,(R (R (R Z7001 u6 6) u40 40) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z822,Z4110,Z822,Z822⟩,⟨(R Z1549 u78 78),Z4706,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2464,Z5761,Z2464,Z2464⟩,⟨Z3237,Z7197,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3277,(R Z7242 u46 46),(R u65 Z24 65)⟩,⟨Z906,(R Z4150 u78 78),Z906,Z906⟩,⟨(R u91 Z1591 91),Z4947,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2532 121),Z5964,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3446,(R (R Z7467 u40 40) u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1091 u86 86),Z4304,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1838,(R Z5114 u78 78),Z1838,Z1838⟩,⟨(R u120 Z2691 120),(R (R (R Z6618 u40 40) u54 54) u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3633,(R (R Z7710 u40 40) u104 104),(R u91 Z557 91)⟩,⟨Z1328,Z4450,Z1328,Z1328⟩,⟨Z2214,(R Z5313 u86 86),Z2214,Z2214⟩,⟨(R u121 Z2936 121),(R Z6902 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,⟨Z1467,Z4596,Z1467,Z1467⟩,⟨(R u101 Z2322 101),(R Z5473 u86 86),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),Z7037,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3303,(R Z7279 u46 46),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u27 Z954 27),(R Z4186 u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1632,Z5018,Z1632,Z1632⟩,⟨(R Z2592 u98 98),Z6109,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z400 72),Z3508,Z7518,(R u72 Z400 72)⟩,⟨Z1169,(R Z4336 u86 86),Z1169,Z1169⟩,⟨(R u101 Z1899 101),(R Z5141 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2790 120),Z6731,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z595,Z3718,Z7787,Z595⟩,⟨Z1358,Z4486,Z1358,Z1358⟩,⟨Z2233,Z5353,Z2233,Z2233⟩,⟨(R u57 Z2952 57),(R Z6934 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,Z3887,Z772,Z772⟩,⟨Z1500,Z4638,Z1500,Z1500⟩,⟨(R (R Z2404 u39 39) u45 45),Z5543,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3186,(R (R Z7110 u40 40) u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3333,(R (R Z7335 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z1005,Z4224,Z1005,Z1005⟩,⟨Z1656,(R Z5071 u78 78),Z1656,Z1656⟩,⟨Z2641,(R Z6284 u54 54),Z2641,Z2641⟩⟩,⟨⟨Z462,Z3545,(R Z7572 u46 46),Z462⟩,⟨Z1198,Z4380,Z1198,Z1198⟩,⟨(R u121 Z2102 121),(R Z5180 u78 78),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,Z6786,Z2858,Z2858⟩⟩,⟨⟨Z614,Z3758,(R (R (R Z7812 u40 40) u54 54) u104 104),Z614⟩,⟨(R u91 Z1385 91),Z4524,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2252,Z5390,Z2252,Z2252⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6965 u6 6) u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4080,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1516,Z4674,Z1516,Z1516⟩,⟨Z2433,Z5670,Z2433,Z2433⟩,⟨Z3205,Z7175,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3390,Z7411,(R u72 Z178 72)⟩,⟨Z1035,Z4264,Z1035,Z1035⟩,⟨Z1801,(R (R Z5090 u78 78) u86 86),Z1801,Z1801⟩,⟨(R Z2668 u56 56),(R (R Z6464 u40 40) u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R Z507 u78 78),Z3589,(R (R Z7660 u40 40) u104 104),(R Z507 u78 78)⟩,⟨(R u72 Z1235 72),Z4418,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2167 u98 98),(R Z5220 u86 86),(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z6856 u40 40) u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R Z669 u78 78),Z3818,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1402 27),Z4560,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2268,(R Z5442 u86 86),Z2268,Z2268⟩,⟨Z3090,(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),Z3090,Z3090⟩⟩,⟨⟨(R u1 Z836 1),Z4118,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1553,Z4726,Z1553,Z1553⟩,⟨Z2471,Z5771,Z2471,Z2471⟩,⟨Z3247,Z7202,Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3260,(R Z7209 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z872 65),(R Z4128 u78 78),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1564 27),(R Z4905 u78 78),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2482 u104 104),Z5780,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z187,Z3418,(R Z7420 u54 54),Z187⟩,⟨Z1040,Z4276,Z1040,Z1040⟩,⟨Z1817,(R (R Z5096 u78 78) u86 86),Z1817,Z1817⟩,⟨(R u120 Z2674 120),(R Z6511 u46 46),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z512,Z3596,(R (R Z7665 u40 40) u104 104),Z512⟩,⟨(R u120 (R u72 Z1246 72) 120),Z4428,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2181,Z5247,Z2181,Z2181⟩,⟨(R u57 Z2923 57),(R (R Z6861 u40 40) u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z683,Z3825,Z683,Z683⟩,⟨(R u91 Z1423 91),Z4570,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2273,(R Z5449 u86 86),Z2273,Z2273⟩,⟨Z3098,(R (R (R Z7015 u6 6) u40 40) u104 104),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3292 120),Z7263,(R u65 Z29 65)⟩,⟨Z924,(R Z4160 u78 78),Z924,Z924⟩,⟨Z1606,(R Z4955 u86 86),Z1606,Z1606⟩,⟨(R Z2563 u54 54),(R (R Z6000 u40 40) u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨Z352,Z3463,(R Z7474 u46 46),Z352⟩,⟨Z1097,(R Z4314 u86 86),Z1097,Z1097⟩,⟨Z1864,(R Z5121 u78 78),Z1864,Z1864⟩,⟨(R u101 Z2732 101),(R Z6632 u46 46),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z578,Z3642,(R (R Z7769 u40 40) u104 104),Z578⟩,⟨Z1345,Z4464,Z1345,Z1345⟩,⟨Z2222,(R Z5318 u86 86),Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R Z6910 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z755,Z3874,Z755,Z755⟩,⟨Z1476,Z4610,Z1476,Z1476⟩,⟨(R Z2376 u102 102),(R Z5485 u86 86),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3144 121),(R (R Z7060 u40 40) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u120 Z3308 120),Z7296,(R u65 Z66 65)⟩,⟨(R u91 Z973 91),Z4198,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z5033,Z1644,Z1644⟩,⟨Z2616,Z6178,Z2616,Z2616⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3515,(R (R (R Z7540 u40 40) u46 46) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1178,(R Z4350 u86 86),Z1178,Z1178⟩,⟨(R u101 Z1995 101),(R Z5154 u78 78),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),Z6755,(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z603,Z3725,(R (R (R Z7800 u40 40) u54 54) u104 104),Z603⟩,⟨(R u27 Z1372 27),Z4502,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,Z5373,Z2238,Z2238⟩,⟨(R u121 Z2973 121),(R Z6942 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z777,Z4058,Z777,Z777⟩,⟨Z1505,Z4648,Z1505,Z1505⟩,⟨Z2414,Z5580,Z2414,Z2414⟩,⟨Z3194,(R (R Z7145 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R (R Z7370 u40 40) u104 104),Z141⟩,⟨Z1013,Z4234,Z1013,Z1013⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5076 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R (R Z6320 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z480,Z3564,(R (R Z7605 u40 40) u104 104),Z480⟩,⟨Z1203,Z4390,Z1203,Z1203⟩,⟨(R u34 Z2132 34),(R Z5192 u78 78),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u120 Z2892 120),(R Z6800 u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z621,Z3776,(R Z7822 u46 46),Z621⟩,⟨(R u91 Z1391 91),Z4534,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2257,Z5403,Z2257,Z2257⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6976 u6 6) u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z809,Z4090,Z809,Z809⟩,⟨Z1521,Z4688,Z1521,Z1521⟩,⟨Z2445,Z5714,Z2445,Z2445⟩,⟨Z3211,Z7184,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3265,Z7216,(R u1 Z15 1)⟩,⟨Z884,(R Z4136 u78 78),Z884,Z884⟩,⟨(R u27 Z1571 27),(R Z4912 u78 78),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2487 u104 104),Z5820,(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3434,(R (R Z7436 u40 40) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1047,Z4284,Z1047,Z1047⟩,⟨(R u34 Z1822 34),(R Z5103 u78 78),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u120 Z2680 120),(R (R Z6602 u40 40) u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3615,(R (R Z7697 u40 40) u104 104),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4436,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2195,Z5270,Z2195,Z2195⟩,⟨(R u57 Z2929 57),(R Z6870 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,Z3841,Z724,Z724⟩,⟨(R u91 Z1427 91),Z4582,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),(R Z5456 u86 86),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3102,(R (R Z7023 u6 6) u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3296,(R (R Z7268 u40 40) u104 104),(R u65 Z33 65)⟩,⟨(R Z932 u86 86),(R Z4168 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1622,Z4969,Z1622,Z1622⟩,⟨Z2578,(R Z6048 u6 6),Z2578,Z2578⟩⟩,⟨⟨(R u72 Z384 72),Z3471,Z7492,(R u72 Z384 72)⟩,⟨Z1151,(R Z4322 u86 86),Z1151,Z1151⟩,⟨(R Z1868 u98 98),(R Z5129 u78 78),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u101 Z2740 101),(R Z6692 u54 54),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z587,Z3649,(R (R (R Z7773 u40 40) u54 54) u104 104),Z587⟩,⟨Z1351,Z4472,Z1351,Z1351⟩,⟨Z2226,Z5328,Z2226,Z2226⟩,⟨(R u121 Z2945 121),(R Z6917 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z760,Z3879,Z760,Z760⟩,⟨Z1487,Z4618,Z1487,Z1487⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5496 u86 86),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3158,Z7075,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3317,(R (R Z7312 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z4210,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,(R (R Z5058 u78 78) u86 86),Z1648,Z1648⟩,⟨Z2623,(R (R Z6202 u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z437 65),Z3522,(R (R Z7544 u40 40) u104 104),(R u65 Z437 65)⟩,⟨Z1189,(R Z4362 u86 86),Z1189,Z1189⟩,⟨(R u101 Z1999 101),(R Z5164 u78 78),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2837 120),Z6759,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z607,Z3750,(R (R (R Z7804 u40 40) u46 46) u104 104),Z607⟩,⟨(R u91 Z1378 91),Z4510,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2242,Z5377,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R (R (R Z6951 u6 6) u40 40) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z783,Z4066,Z783,Z783⟩,⟨Z1509,Z4656,Z1509,Z1509⟩,⟨Z2424,Z5596,Z2424,Z2424⟩,⟨Z3198,(R (R (R Z7149 u40 40) u54 54) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3357,(R (R (R Z7374 u40 40) u54 54) u104 104),(R Z163 u8 8)⟩,⟨Z1019,Z4248,Z1019,Z1019⟩,⟨(R u38 (R u34 Z1729 34) 38),(R Z5082 u78 78),(R u38 (R u34 Z1729 34) 38),(R u38 (R u34 Z1729 34) 38)⟩,⟨Z2655,(R (R Z6372 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z485,Z3570,(R (R (R Z7609 u40 40) u54 54) u104 104),Z485⟩,⟨(R (R Z1224 u8 8) u56 56),Z4400,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2150,Z5207,Z2150,Z2150⟩,⟨(R u120 Z2900 120),Z6822,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3787,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1395 27),Z4546,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2261,Z5415,Z2261,Z2261⟩,⟨Z3069,(R (R (R Z6984 u6 6) u40 40) u104 104),Z3069,Z3069⟩⟩,⟨⟨Z813,Z4098,Z813,Z813⟩,⟨Z1539,Z4700,Z1539,Z1539⟩,⟨(R Z2460 u40 40),Z5737,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3232,Z7191,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3271,Z7227,(R u65 Z21 65)⟩,⟨Z901,(R Z4144 u78 78),Z901,Z901⟩,⟨(R u91 Z1585 91),Z4938,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),Z5852,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3441,(R (R Z7464 u40 40) u104 104),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4292,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u34 Z1832 34),(R Z5110 u78 78),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u120 Z2686 120),(R (R Z6612 u40 40) u104 104),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3619,(R (R Z7707 u40 40) u104 104),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4444,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2203,Z5297,Z2203,Z2203⟩,⟨(R u121 Z2933 121),(R Z6889 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,⟨Z1447,Z4590,Z1447,Z1447⟩,⟨(R u101 Z2316 101),(R Z5470 u86 86),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R Z7028 u6 6) u54 54),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3300,(R Z7275 u54 54),(R u1 Z38 1)⟩,⟨Z936,(R Z4180 u78 78),Z936,Z936⟩,⟨Z1629,Z5013,Z1629,Z1629⟩,⟨Z2589,(R Z6076 u6 6),Z2589,Z2589⟩⟩,⟨⟨(R u72 Z391 72),Z3491,(R Z7506 u46 46),(R u72 Z391 72)⟩,⟨Z1160,(R Z4330 u86 86),Z1160,Z1160⟩,⟨(R u101 Z1896 101),(R Z5136 u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2780 120),(R (R (R Z6723 u6 6) u40 40) u104 104),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z591,Z3713,Z7778,Z591⟩,⟨Z1355,Z4480,Z1355,Z1355⟩,⟨Z2230,Z5342,Z2230,Z2230⟩,⟨(R u57 Z2949 57),(R (R (R Z6924 u6 6) u40 40) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,Z3883,Z768,Z768⟩,⟨Z1496,Z4626,Z1496,Z1496⟩,⟨Z2392,Z5532,Z2392,Z2392⟩,⟨(R (R Z3182 u46 46) u54 54),(R (R Z7099 u40 40) u104 104),(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3325,(R Z7326 u46 46),(R u65 Z116 65)⟩,⟨Z999,Z4218,Z999,Z999⟩,⟨Z1653,(R Z5065 u78 78),Z1653,Z1653⟩,⟨Z2632,(R (R Z6262 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z450 65),Z3538,Z7566,(R u65 Z450 65)⟩,⟨Z1195,Z4370,Z1195,Z1195⟩,⟨(R u121 Z2093 121),(R Z5176 u78 78),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2843,(R (R Z6771 u40 40) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z611,Z3755,(R (R Z7808 u40 40) u104 104),Z611⟩,⟨(R u91 Z1382 91),Z4518,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2249,Z5382,Z2249,Z2249⟩,⟨(R u121 Z2981 121),(R Z6958 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z790,Z4074,Z790,Z790⟩,⟨Z1513,Z4668,Z1513,Z1513⟩,⟨Z2430,Z5616,Z2430,Z2430⟩,⟨Z3202,(R Z7167 u54 54),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3385,(R (R Z7403 u40 40) u104 104),(R u72 Z172 72)⟩,⟨Z1029,(R Z4256 u86 86),Z1029,Z1029⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5087 u78 78),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2662,Z6432,Z2662,Z2662⟩⟩,⟨⟨Z501,Z3577,Z7638,Z501⟩,⟨Z1232,Z4412,Z1232,Z1232⟩,⟨Z2162,(R Z5214 u86 86),Z2162,Z2162⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z6850 u46 46),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R Z665 u78 78),Z3794,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1399 27),Z4554,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2265,(R Z5432 u86 86),Z2265,Z2265⟩,⟨Z3076,(R (R Z7003 u6 6) u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u72 Z823 72),Z4112,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1550 u78 78) u86 86),Z4708,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2465,Z5762,Z2465,Z2465⟩,⟨Z3240,Z7198,Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3280,Z7244,(R u65 Z25 65)⟩,⟨Z908,(R Z4152 u78 78),Z908,Z908⟩,⟨(R u91 Z1592 91),Z4949,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2537,Z5974,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z331 72),Z3447,(R Z7468 u46 46),(R u72 Z331 72)⟩,⟨(R Z1092 u86 86),Z4306,(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨(R Z1843 u40 40),(R Z5115 u78 78),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 Z2692 120),(R (R (R Z6620 u40 40) u54 54) u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3635,(R (R Z7711 u40 40) u104 104),(R u91 Z558 91)⟩,⟨Z1329,Z4452,Z1329,Z1329⟩,⟨Z2217,(R Z5314 u86 86),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R Z6903 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z751,Z3864,Z751,Z751⟩,⟨Z1468,Z4598,Z1468,Z1468⟩,⟨Z2325,(R Z5478 u86 86),Z2325,Z2325⟩,⟨(R u121 Z3137 121),Z7038,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u120 Z3304 120),Z7283,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z964 91),(R Z4188 u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1634,Z5020,Z1634,Z1634⟩,⟨(R Z2593 u98 98),(R (R Z6138 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3509,Z7520,(R (R u72 Z401 72) u104 104)⟩,⟨Z1170,(R Z4342 u86 86),Z1170,Z1170⟩,⟨(R u101 Z1901 101),(R Z5147 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6740 u40 40) u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z596,Z3719,Z7792,Z596⟩,⟨(R u27 Z1363 27),Z4488,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2234,Z5363,Z2234,Z2234⟩,⟨(R u57 Z2953 57),(R Z6937 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,(R Z4050 u78 78),Z773,Z773⟩,⟨Z1501,Z4640,Z1501,Z1501⟩,⟨(R (R Z2406 u39 39) u45 45),Z5544,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3187,Z7114,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3335,Z7339,(R u65 Z126 65)⟩,⟨Z1008,Z4226,Z1008,Z1008⟩,⟨Z1657,(R Z5072 u78 78),Z1657,Z1657⟩,⟨Z2642,Z6297,Z2642,Z2642⟩⟩,⟨⟨Z471,Z3546,(R (R Z7580 u40 40) u104 104),Z471⟩,⟨Z1199,Z4382,Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R Z5181 u78 78),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2886 120),(R Z6787 u46 46),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z615,Z3760,(R (R Z7813 u40 40) u104 104),Z615⟩,⟨(R u91 Z1387 91),Z4526,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2253,Z5394,Z2253,Z2253⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6968 u6 6) u54 54),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4082,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1517,Z4676,Z1517,Z1517⟩,⟨Z2434,Z5671,Z2434,Z2434⟩,⟨Z3206,Z7177,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z181,Z3412,(R (R Z7415 u40 40) u104 104),Z181⟩,⟨Z1036,Z4266,Z1036,Z1036⟩,⟨Z1812,(R (R Z5091 u78 78) u86 86),Z1812,Z1812⟩,⟨(R Z2670 u56 56),Z6468,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),Z3591,(R (R (R Z7661 u40 40) u46 46) u104 104),(R Z508 u78 78)⟩,⟨(R u120 Z1236 120),Z4420,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2168 u98 98),(R Z5221 u86 86),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2915 57),(R (R (R Z6857 u40 40) u46 46) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z670,Z3820,Z670,Z670⟩,⟨(R u27 Z1403 27),Z4562,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2269,(R Z5443 u86 86),Z2269,Z2269⟩,⟨Z3092,(R (R (R Z7011 u6 6) u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z859 65),Z4120,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z4728,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2473,Z5773,Z2473,Z2473⟩,⟨Z3251,Z7203,Z3251,Z3251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3262,Z7210,(R u1 Z6 1)⟩,⟨(R u65 Z875 65),(R (R Z4130 u78 78) u86 86),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u27 Z1565 27),(R (R Z4906 u78 78) u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2483 u104 104),Z5781,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z191,Z3420,Z7421,Z191⟩,⟨Z1041,Z4278,Z1041,Z1041⟩,⟨Z1818,(R (R Z5099 u78 78) u86 86),Z1818,Z1818⟩,⟨Z2676,Z6516,Z2676,Z2676⟩⟩,⟨⟨(R u27 Z518 27),Z3598,(R (R Z7666 u40 40) u104 104),(R u27 Z518 27)⟩,⟨(R u120 (R u72 Z1247 72) 120),Z4430,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2191,Z5252,Z2191,Z2191⟩,⟨(R u57 Z2924 57),(R (R Z6862 u40 40) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z694 u46 46),Z3830,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u91 Z1424 91),Z4572,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2274,(R Z5451 u86 86),Z2274,Z2274⟩,⟨Z3099,(R (R Z7016 u6 6) u46 46),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3293,(R (R Z7265 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z929,(R Z4162 u78 78),Z929,Z929⟩,⟨Z1616,(R Z4956 u86 86),Z1616,Z1616⟩,⟨Z2568,Z6014,Z2568,Z2568⟩⟩,⟨⟨(R u72 Z380 72),Z3465,(R Z7483 u54 54),(R u72 Z380 72)⟩,⟨Z1100,(R Z4316 u86 86),Z1100,Z1100⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5126 u78 78),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u101 Z2734 101),Z6637,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z580,Z3644,(R (R (R Z7770 u40 40) u46 46) u104 104),Z580⟩,⟨Z1347,Z4466,Z1347,Z1347⟩,⟨Z2223,(R Z5321 u86 86),Z2223,Z2223⟩,⟨(R u121 Z2942 121),(R (R Z6911 u6 6) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z757,Z3875,Z757,Z757⟩,⟨Z1481,Z4612,Z1481,Z1481⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z5487 u86 86),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u121 Z3149 121),Z7061,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3309,(R (R Z7299 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z4202,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,Z5039,Z1645,Z1645⟩,⟨Z2618,Z6179,Z2618,Z2618⟩⟩,⟨⟨Z406,Z3517,(R (R Z7541 u40 40) u104 104),Z406⟩,⟨Z1186,(R Z4352 u86 86),Z1186,Z1186⟩,⟨(R u101 Z1996 101),(R Z5155 u78 78),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R Z6756 u40 40) u104 104),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z604,Z3727,(R (R Z7801 u40 40) u104 104),Z604⟩,⟨(R u27 Z1374 27),Z4504,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2239,Z5374,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R (R Z6943 u6 6) u54 54),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,⟨Z1506,Z4650,Z1506,Z1506⟩,⟨Z2415,Z5587,Z2415,Z2415⟩,⟨Z3195,(R (R (R Z7146 u40 40) u46 46) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z149,Z3352,(R (R (R Z7371 u40 40) u46 46) u104 104),Z149⟩,⟨Z1014,Z4242,Z1014,Z1014⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5078 u78 78),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2649,Z6332,Z2649,Z2649⟩⟩,⟨⟨Z481,Z3566,(R (R (R Z7606 u40 40) u46 46) u104 104),Z481⟩,⟨Z1206,Z4394,Z1206,Z1206⟩,⟨(R Z2140 u46 46),(R Z5193 u86 86),(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u120 Z2894 120),Z6802,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z639 u5 5),Z3780,(R Z7827 u54 54),(R Z639 u5 5)⟩,⟨(R u91 Z1392 91),Z4536,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2258,Z5405,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6977 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z810,Z4092,Z810,Z810⟩,⟨Z1527,Z4690,Z1527,Z1527⟩,⟨Z2454,Z5716,Z2454,Z2454⟩,⟨Z3219,Z7188,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3267,(R (R Z7219 u40 40) u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z894,(R Z4138 u78 78),Z894,Z894⟩,⟨(R u27 Z1572 27),(R Z4915 u78 78),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2488,Z5829,Z2488,Z2488⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3436,(R (R Z7453 u40 40) u104 104),(R u101 (R u65 Z239 65) 101)⟩,⟨(R Z1063 u5 5),Z4286,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1826,(R Z5105 u78 78),Z1826,Z1826⟩,⟨Z2681,(R (R (R Z6606 u40 40) u46 46) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u91 Z544 91),Z3616,(R Z7699 u46 46),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4438,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2197,Z5274,Z2197,Z2197⟩,⟨(R u121 Z2930 121),Z6874,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z726,Z3854,Z726,Z726⟩,⟨(R u91 Z1428 91),Z4584,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),(R Z5462 u86 86),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3103,(R (R (R Z7024 u6 6) u46 46) u54 54),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3297,(R (R (R Z7269 u40 40) u54 54) u104 104),(R u65 Z34 65)⟩,⟨Z933,(R Z4170 u78 78),Z933,Z933⟩,⟨Z1626,Z5003,Z1626,Z1626⟩,⟨Z2580,(R Z6056 u6 6),Z2580,Z2580⟩⟩,⟨⟨(R u72 Z385 72),Z3472,(R (R Z7493 u40 40) u104 104),(R u72 Z385 72)⟩,⟨Z1152,(R Z4324 u86 86),Z1152,Z1152⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5131 u78 78),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u101 Z2742 101),(R Z6714 u6 6),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z588,Z3651,(R (R Z7774 u40 40) u104 104),Z588⟩,⟨Z1352,Z4474,Z1352,Z1352⟩,⟨Z2227,Z5330,Z2227,Z2227⟩,⟨Z2946,(R Z6918 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,⟨Z1493,Z4620,Z1493,Z1493⟩,⟨Z2382,(R Z5506 u86 86),Z2382,Z2382⟩,⟨(R (R Z3179 u46 46) u54 54),(R (R Z7087 u40 40) u104 104),(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z7320,(R u1 Z92 1)⟩,⟨Z985,Z4212,Z985,Z985⟩,⟨Z1649,(R Z5059 u78 78),Z1649,Z1649⟩,⟨Z2624,(R (R Z6204 u40 40) u104 104),Z2624,Z2624⟩⟩,⟨⟨(R u65 Z441 65),Z3524,(R (R Z7545 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1190,(R Z4364 u86 86),Z1190,Z1190⟩,⟨(R u101 Z2000 101),(R Z5165 u78 78),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2839 120),Z6760,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z608,Z3752,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u104 104),Z608⟩,⟨(R u91 Z1379 91),Z4512,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2243,Z5379,Z2243,Z2243⟩,⟨(R u121 Z2978 121),(R (R Z6953 u6 6) u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z784,Z4068,Z784,Z784⟩,⟨Z1510,Z4662,Z1510,Z1510⟩,⟨Z2427,Z5606,Z2427,Z2427⟩,⟨Z3199,(R (R Z7150 u40 40) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3359,(R (R Z7375 u40 40) u104 104),(R Z164 u8 8)⟩,⟨Z1025,Z4250,Z1025,Z1025⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5083 u78 78),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2656,(R Z6380 u46 46),Z2656,Z2656⟩⟩,⟨⟨Z488,Z3572,(R (R Z7610 u40 40) u104 104),Z488⟩,⟨(R (R Z1225 u8 8) u56 56),Z4402,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2155,(R Z5209 u86 86),Z2155,Z2155⟩,⟨(R u120 Z2903 120),(R Z6823 u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3789,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u27 Z1396 27),Z4548,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2262,Z5417,Z2262,Z2262⟩,⟨Z3073,(R (R Z6986 u6 6) u46 46),Z3073,Z3073⟩⟩,⟨⟨(R u72 Z820 72),Z4100,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1547 u78 78) u86 86),Z4702,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5759,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩,⟨Z3233,(R (R Z7194 u40 40) u104 104),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,(R (R Z7230 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z904,(R Z4146 u78 78),Z904,Z904⟩,⟨(R u91 Z1586 91),Z4941,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),Z5854,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3443,(R (R (R Z7465 u40 40) u54 54) u104 104),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4294,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u34 Z1833 34),(R Z5112 u78 78),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2688,(R (R Z6614 u40 40) u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u91 Z554 91),Z3620,(R (R Z7708 u40 40) u104 104),(R u91 Z554 91)⟩,⟨Z1307,Z4446,Z1307,Z1307⟩,⟨Z2205,Z5301,Z2205,Z2205⟩,⟨(R u121 Z2934 121),(R (R (R Z6893 u6 6) u40 40) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,⟨Z1455,Z4592,Z1455,Z1455⟩,⟨(R u101 Z2317 101),(R Z5471 u86 86),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z7033 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u120 Z3301 120),Z7276,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u27 Z941 27),(R Z4182 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1630,Z5014,Z1630,Z1630⟩,⟨(R Z2590 u98 98),(R (R Z6080 u6 6) u46 46),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u72 Z393 72),Z3493,(R (R Z7514 u40 40) u104 104),(R u72 Z393 72)⟩,⟨Z1164,(R Z4332 u86 86),Z1164,Z1164⟩,⟨(R u101 Z1897 101),(R Z5137 u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2781 120),(R (R Z6725 u6 6) u46 46),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z592,Z3715,Z7780,Z592⟩,⟨Z1356,Z4482,Z1356,Z1356⟩,⟨Z2231,Z5345,Z2231,Z2231⟩,⟨(R u57 Z2950 57),(R (R Z6926 u6 6) u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z3885,Z770,Z770⟩,⟨Z1498,Z4628,Z1498,Z1498⟩,⟨Z2401,Z5533,Z2401,Z2401⟩,⟨(R (R Z3183 u46 46) u54 54),Z7106,(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,Z7330,(R u65 Z117 65)⟩,⟨Z1001,Z4220,Z1001,Z1001⟩,⟨Z1654,(R Z5066 u78 78),Z1654,Z1654⟩,⟨Z2633,(R (R Z6264 u40 40) u104 104),Z2633,Z2633⟩⟩,⟨⟨Z455,Z3539,Z7567,Z455⟩,⟨Z1196,Z4374,Z1196,Z1196⟩,⟨(R u121 Z2096 121),(R Z5177 u78 78),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2845,Z6775,Z2845,Z2845⟩⟩,⟨⟨Z612,Z3756,(R (R (R Z7809 u40 40) u54 54) u104 104),Z612⟩,⟨(R u91 Z1383 91),Z4520,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2250,Z5383,Z2250,Z2250⟩,⟨(R u121 Z2982 121),(R Z6960 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z793,Z4076,Z793,Z793⟩,⟨Z1514,Z4670,Z1514,Z1514⟩,⟨Z2431,Z5642,Z2431,Z2431⟩,⟨Z3203,Z7173,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z175,Z3386,Z7406,Z175⟩,⟨Z1031,Z4258,Z1031,Z1031⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5088 u78 78) u86 86),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2663,Z6452,Z2663,Z2663⟩⟩,⟨⟨Z505,Z3578,(R (R Z7652 u40 40) u104 104),Z505⟩,⟨(R u72 Z1233 72),Z4414,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2164 u98 98),(R Z5215 u86 86),(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z6851,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R Z666 u78 78),Z3795,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1400 27),Z4556,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2266,(R Z5436 u86 86),Z2266,Z2266⟩,⟨Z3077,(R Z7005 u6 6),Z3077,Z3077⟩⟩,⟨⟨(R Z826 u78 78),Z4114,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1551 u78 78) u86 86),Z4722,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2467,Z5765,Z2467,Z2467⟩,⟨Z3241,(R Z7199 u54 54),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3283,(R (R Z7257 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z909,(R Z4154 u78 78),Z909,Z909⟩,⟨(R u91 Z1596 91),Z4951,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z5981,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z334 72),Z3456,Z7469,(R u72 Z334 72)⟩,⟨(R Z1093 u86 86),Z4308,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1852,(R Z5116 u78 78),Z1852,Z1852⟩,⟨Z2693,(R (R Z6622 u40 40) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z560,Z3637,(R Z7712 u46 46),Z560⟩,⟨Z1330,Z4458,Z1330,Z1330⟩,⟨Z2219,(R Z5315 u86 86),Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z6905 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z752,Z3866,Z752,Z752⟩,⟨Z1469,Z4600,Z1469,Z1469⟩,⟨Z2356,(R Z5479 u86 86),Z2356,Z2356⟩,⟨(R u121 Z3138 121),Z7040,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3305 120),(R Z7287 u54 54),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),Z4190,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,Z5022,Z1635,Z1635⟩,⟨Z2594,(R (R Z6140 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3510,(R (R Z7531 u40 40) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1175,(R Z4344 u86 86),Z1175,Z1175⟩,⟨(R u101 Z1902 101),(R Z5150 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,Z6744,Z2806,Z2806⟩⟩,⟨⟨Z598,Z3721,(R (R (R Z7797 u40 40) u46 46) u104 104),Z598⟩,⟨(R u27 Z1365 27),Z4490,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2235,Z5366,Z2235,Z2235⟩,⟨(R u57 Z2954 57),(R (R (R Z6938 u6 6) u40 40) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,(R Z4052 u78 78),Z774,Z774⟩,⟨Z1502,Z4642,Z1502,Z1502⟩,⟨(R Z2407 u39 39),Z5545,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3188,(R (R Z7120 u40 40) u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R (R Z7345 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1009,Z4228,Z1009,Z1009⟩,⟨Z1658,(R (R Z5073 u78 78) u86 86),Z1658,Z1658⟩,⟨Z2644,Z6301,Z2644,Z2644⟩⟩,⟨⟨Z472,Z3547,(R Z7585 u54 54),Z472⟩,⟨Z1200,Z4384,Z1200,Z1200⟩,⟨(R u121 Z2109 121),(R Z5184 u78 78),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2887 120),Z6797,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z616,Z3762,(R (R (R Z7815 u40 40) u54 54) u104 104),Z616⟩,⟨(R u91 Z1388 91),Z4528,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2254,Z5400,Z2254,Z2254⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6970 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4084,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1518,Z4682,Z1518,Z1518⟩,⟨Z2435,Z5696,Z2435,Z2435⟩,⟨Z3207,(R (R Z7180 u40 40) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3413,Z7416,(R u72 Z184 72)⟩,⟨Z1037,Z4270,Z1037,Z1037⟩,⟨Z1813,(R (R Z5092 u78 78) u86 86),Z1813,Z1813⟩,⟨Z2671,(R (R Z6502 u40 40) u104 104),Z2671,Z2671⟩⟩,⟨⟨Z509,Z3593,(R (R Z7662 u40 40) u104 104),Z509⟩,⟨(R u120 (R u72 Z1237 72) 120),Z4422,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨(R Z2169 u98 98),Z5225,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 Z2916 57),(R (R Z6858 u40 40) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z672,Z3821,Z672,Z672⟩,⟨(R u27 Z1404 27),Z4564,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2270,(R Z5444 u86 86),Z2270,Z2270⟩,⟨Z3094,(R (R (R Z7012 u6 6) u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z862 65),(R Z4122 u78 78),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1558 27),Z4730,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2474,Z5774,Z2474,Z2474⟩,⟨Z3257,Z7204,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3263,Z7211,(R u1 Z9 1)⟩,⟨Z878,(R (R Z4132 u78 78) u86 86),Z878,Z878⟩,⟨(R u27 Z1566 27),(R Z4908 u78 78),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u104 104),Z5782,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3432,(R (R Z7426 u40 40) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1042,Z4280,Z1042,Z1042⟩,⟨(R u34 Z1820 34),(R (R Z5100 u78 78) u86 86),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u120 Z2678 120),(R (R Z6570 u40 40) u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3613,(R Z7674 u46 46),(R u27 Z522 27)⟩,⟨Z1254,Z4432,Z1254,Z1254⟩,⟨Z2193,Z5261,Z2193,Z2193⟩,⟨(R u57 Z2926 57),(R Z6863 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z3833,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u91 Z1425 91),Z4578,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2275,(R Z5452 u86 86),Z2275,Z2275⟩,⟨Z3100,(R Z7021 u6 6),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3294,(R (R (R Z7266 u40 40) u46 46) u104 104),(R u65 Z31 65)⟩,⟨(R Z930 u86 86),(R Z4164 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1620,(R Z4965 u86 86),Z1620,Z1620⟩,⟨Z2571,Z6016,Z2571,Z2571⟩⟩,⟨⟨(R u72 Z381 72),Z3469,Z7489,(R u72 Z381 72)⟩,⟨Z1106,(R Z4318 u86 86),Z1106,Z1106⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5127 u78 78),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u101 Z2736 101),Z6640,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z583,Z3645,(R (R Z7771 u40 40) u104 104),Z583⟩,⟨Z1349,Z4468,Z1349,Z1349⟩,⟨Z2224,(R Z5325 u86 86),Z2224,Z2224⟩,⟨(R u121 Z2943 121),(R Z6912 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,⟨Z1482,Z4614,Z1482,Z1482⟩,⟨(R (R Z2379 u78 78) u102 102),(R Z5493 u86 86),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨(R u121 Z3150 121),(R Z7062 u46 46),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z3310 120),Z7300,(R u65 Z69 65)⟩,⟨(R u91 Z979 91),Z4206,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,Z5041,Z1646,Z1646⟩,⟨Z2619,Z6182,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z411 1),Z3519,(R (R Z7542 u40 40) u104 104),(R u1 Z411 1)⟩,⟨Z1187,(R Z4358 u86 86),Z1187,Z1187⟩,⟨(R u101 Z1997 101),(R Z5156 u78 78),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2831 u39 39) u56 56),Z6757,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z605,Z3729,(R (R Z7802 u40 40) u104 104),Z605⟩,⟨(R u27 Z1376 27),Z4506,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2240,Z5375,Z2240,Z2240⟩,⟨(R u121 Z2975 121),(R Z6944 u6 6),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z780,(R Z4062 u86 86),Z780,Z780⟩,⟨Z1507,Z4652,Z1507,Z1507⟩,⟨Z2418,Z5588,Z2418,Z2418⟩,⟨Z3196,(R (R Z7147 u40 40) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z161,Z3353,(R (R Z7372 u40 40) u104 104),Z161⟩,⟨Z1015,Z4244,Z1015,Z1015⟩,⟨(R u38 (R u34 Z1724 34) 38),(R Z5079 u78 78),(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨Z2650,Z6341,Z2650,Z2650⟩⟩,⟨⟨Z482,Z3568,(R (R Z7607 u40 40) u104 104),Z482⟩,⟨Z1212,Z4396,Z1212,Z1212⟩,⟨Z2144,Z5196,Z2144,Z2144⟩,⟨(R u120 Z2896 120),(R (R Z6810 u40 40) u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3784,(R Z7843 u54 54),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1393 91),Z4542,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2259,Z5409,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6979 u6 6) u54 54),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z811 72),Z4094,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1530,Z4692,Z1530,Z1530⟩,⟨(R (R Z2456 u40 40) u46 46),Z5735,(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3220,Z7189,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3268,(R Z7221 u46 46),(R u65 Z19 65)⟩,⟨Z896,(R Z4140 u78 78),Z896,Z896⟩,⟨(R u91 Z1580 91),(R Z4920 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z5850,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3437,(R (R Z7461 u40 40) u104 104),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4288,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1827,(R Z5106 u78 78),Z1827,Z1827⟩,⟨(R u120 Z2684 120),(R (R (R Z6608 u40 40) u46 46) u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3617,(R (R Z7705 u40 40) u104 104),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4440,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2198,Z5276,Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6887 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z728,Z3858,Z728,Z728⟩,⟨(R u91 Z1429 91),Z4586,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),(R Z5464 u86 86),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R (R Z7026 u6 6) u46 46),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3298 120),(R (R Z7270 u40 40) u104 104),Z35⟩,⟨(R Z934 u86 86),(R Z4172 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1627,Z5011,Z1627,Z1627⟩,⟨Z2585,(R (R (R Z6070 u6 6) u40 40) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u72 Z387 72),Z3488,Z7500,(R u72 Z387 72)⟩,⟨Z1154,(R Z4326 u86 86),Z1154,Z1154⟩,⟨(R u101 Z1894 101),(R Z5132 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2745 101),(R Z6715 u6 6),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z589,Z3658,(R (R Z7775 u40 40) u104 104),Z589⟩,⟨Z1353,Z4476,Z1353,Z1353⟩,⟨Z2228,Z5334,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R Z6920 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z3881,Z764,Z764⟩,⟨Z1494,Z4622,Z1494,Z1494⟩,⟨Z2388,(R Z5507 u86 86),Z2388,Z2388⟩,⟨(R Z3180 u54 54),(R Z7092 u54 54),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3321,Z7321,(R u1 Z101 1)⟩,⟨Z989,Z4214,Z989,Z989⟩,⟨Z1651,(R Z5060 u78 78),Z1651,Z1651⟩,⟨Z2626,Z6219,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z443 65),Z3525,(R Z7553 u46 46),(R u65 Z443 65)⟩,⟨Z1193,(R Z4366 u86 86),Z1193,Z1193⟩,⟨(R Z2009 u104 104),(R Z5171 u78 78),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2841 120),Z6762,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z609,Z3753,(R (R (R Z7806 u40 40) u46 46) u104 104),Z609⟩,⟨(R u91 Z1380 91),Z4514,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2244,Z5380,Z2244,Z2244⟩,⟨(R u121 Z2979 121),(R Z6955 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z787,Z4070,Z787,Z787⟩,⟨Z1511,Z4664,Z1511,Z1511⟩,⟨Z2428,Z5607,Z2428,Z2428⟩,⟨Z3200,(R (R Z7151 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3382,Z7378,(R Z166 u8 8)⟩,⟨Z1027,Z4252,Z1027,Z1027⟩,⟨Z1765,(R Z5085 u78 78),Z1765,Z1765⟩,⟨Z2657,Z6384,Z2657,Z2657⟩⟩,⟨⟨Z495,Z3574,(R (R Z7611 u40 40) u104 104),Z495⟩,⟨(R (R Z1226 u8 8) u56 56),Z4404,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2156,(R Z5211 u86 86),Z2156,Z2156⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z6831 u40 40) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z656,Z3792,Z656,Z656⟩,⟨(R u27 Z1397 27),Z4550,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2263,(R Z5418 u86 86),Z2263,Z2263⟩,⟨Z3074,(R (R Z6989 u6 6) u54 54),Z3074,Z3074⟩⟩,⟨⟨(R u72 Z821 72),Z4102,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1548 u86 86),Z4704,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2462,Z5760,Z2462,Z2462⟩,⟨Z3234,(R Z7196 u46 46),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3276,(R (R Z7240 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z905,(R Z4148 u78 78),Z905,Z905⟩,⟨(R u91 Z1590 91),Z4942,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z5963,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3445,(R (R Z7466 u40 40) u104 104),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1089 u86 86),Z4302,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u34 Z1834 34),(R Z5113 u78 78),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u120 Z2690 120),(R (R Z6616 u40 40) u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3632,(R (R (R Z7709 u40 40) u54 54) u104 104),(R u91 Z555 91)⟩,⟨Z1324,Z4448,Z1324,Z1324⟩,⟨Z2207,Z5306,Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R (R Z6898 u6 6) u54 54),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z747,Z3862,Z747,Z747⟩,⟨Z1461,Z4594,Z1461,Z1461⟩,⟨(R u101 Z2320 101),(R Z5472 u86 86),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R (R Z7035 u6 6) u54 54),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3302,(R Z7278 u46 46),(R u1 Z43 1)⟩,⟨(R u27 Z945 27),(R Z4184 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,Z5015,Z1631,Z1631⟩,⟨(R Z2591 u98 98),(R Z6088 u6 6),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u72 Z396 72),Z3495,(R Z7516 u46 46),(R u72 Z396 72)⟩,⟨Z1167,(R Z4334 u86 86),Z1167,Z1167⟩,⟨(R u101 Z1898 101),(R Z5139 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,(R Z6727 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z593,Z3716,(R Z7783 u46 46),Z593⟩,⟨Z1357,Z4484,Z1357,Z1357⟩,⟨Z2232,Z5350,Z2232,Z2232⟩,⟨(R u57 Z2951 57),(R (R Z6929 u6 6) u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,Z3886,Z771,Z771⟩,⟨Z1499,Z4630,Z1499,Z1499⟩,⟨(R (R Z2403 u39 39) u45 45),Z5542,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R (R Z3184 u46 46) u54 54),Z7107,(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3331,Z7331,(R u65 Z118 65)⟩,⟨Z1002,Z4222,Z1002,Z1002⟩,⟨Z1655,(R Z5067 u78 78),Z1655,Z1655⟩,⟨Z2639,Z6276,Z2639,Z2639⟩⟩,⟨⟨Z459,Z3540,(R (R Z7570 u40 40) u104 104),Z459⟩,⟨Z1197,Z4378,Z1197,Z1197⟩,⟨(R u121 Z2100 121),(R Z5178 u78 78),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2847,(R (R Z6785 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z613,Z3757,(R (R Z7810 u40 40) u104 104),Z613⟩,⟨(R u91 Z1384 91),Z4522,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2251,Z5387,Z2251,Z2251⟩,⟨Z2998,(R (R (R Z6963 u6 6) u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z796,Z4078,Z796,Z796⟩,⟨Z1515,Z4672,Z1515,Z1515⟩,⟨Z2432,Z5661,Z2432,Z2432⟩,⟨Z3204,Z7174,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z176,Z3388,(R Z7408 u54 54),Z176⟩,⟨Z1034,Z4262,Z1034,Z1034⟩,⟨Z1799,(R (R Z5089 u78 78) u86 86),Z1799,Z1799⟩,⟨Z2667,(R (R Z6462 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R Z506 u78 78),Z3579,Z7656,(R Z506 u78 78)⟩,⟨(R u120 Z1234 120),Z4416,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2165 u98 98),(R Z5219 u86 86),(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u120 (R Z2910 u104 104) 120),Z6852,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R Z668 u78 78),Z3799,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1401 27),Z4558,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2267,(R Z5441 u86 86),Z2267,Z2267⟩,⟨Z3089,(R (R (R Z7009 u6 6) u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z830,Z4116,Z830,Z830⟩,⟨(R (R Z1552 u78 78) u86 86),Z4724,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2468,Z5767,Z2468,Z2468⟩,⟨Z3245,Z7200,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3289 u56 56),(R Z7259 u46 46),(R u65 Z27 65)⟩,⟨Z911,(R Z4156 u78 78),Z911,Z911⟩,⟨(R u91 Z1597 91),(R Z4952 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2544 34),Z5993,(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R u72 Z335 72),Z3460,(R Z7471 u54 54),(R u72 Z335 72)⟩,⟨Z1094,Z4310,Z1094,Z1094⟩,⟨Z1853,(R Z5117 u78 78),Z1853,Z1853⟩,⟨Z2697,(R (R Z6626 u40 40) u104 104),Z2697,Z2697⟩⟩,⟨⟨Z565,Z3639,Z7713,Z565⟩,⟨Z1331,Z4460,Z1331,Z1331⟩,⟨Z2220,(R Z5316 u86 86),Z2220,Z2220⟩,⟨(R u121 Z2939 121),(R Z6906 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,Z3868,Z753,Z753⟩,⟨Z1470,Z4602,Z1470,Z1470⟩,⟨Z2361,(R Z5480 u86 86),Z2361,Z2361⟩,⟨(R u121 Z3142 121),(R (R Z7045 u40 40) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3306,Z7294,(R u65 Z63 65)⟩,⟨(R u91 Z970 91),Z4192,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,Z5028,Z1636,Z1636⟩,⟨Z2600,Z6156,Z2600,Z2600⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3512,Z7537,(R (R u72 Z403 72) u104 104)⟩,⟨Z1176,(R Z4346 u86 86),Z1176,Z1176⟩,⟨(R u101 Z1903 101),(R Z5151 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2824,Z6748,Z2824,Z2824⟩⟩,⟨⟨Z600,Z3722,(R (R Z7798 u40 40) u104 104),Z600⟩,⟨(R u27 Z1369 27),Z4492,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2236,Z5370,Z2236,Z2236⟩,⟨(R u57 Z2955 57),(R (R Z6940 u6 6) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,⟨Z1503,Z4644,Z1503,Z1503⟩,⟨Z2411,Z5548,Z2411,Z2411⟩,⟨Z3192,(R (R Z7137 u40 40) u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,Z7348,(R u65 Z129 65)⟩,⟨Z1010,Z4230,Z1010,Z1010⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5074 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,Z6306,Z2645,Z2645⟩⟩,⟨⟨Z475,Z3550,(R (R Z7597 u40 40) u104 104),Z475⟩,⟨Z1201,Z4386,Z1201,Z1201⟩,⟨Z2112,(R Z5190 u78 78),Z2112,Z2112⟩,⟨(R u120 Z2889 120),(R (R Z6798 u40 40) u104 104),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z617,Z3763,(R (R Z7817 u40 40) u104 104),Z617⟩,⟨(R u91 Z1389 91),Z4530,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2255,Z5401,Z2255,Z2255⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6971 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4086,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1519,Z4684,Z1519,Z1519⟩,⟨Z2441,Z5711,Z2441,Z2441⟩,⟨Z3208,(R Z7182 u46 46),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3415,(R Z7417 u46 46),(R u72 Z185 72)⟩,⟨Z1038,Z4272,Z1038,Z1038⟩,⟨Z1814,(R (R Z5093 u78 78) u86 86),Z1814,Z1814⟩,⟨(R Z2672 u56 56),(R (R Z6504 u40 40) u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),Z3594,(R (R Z7663 u40 40) u104 104),(R Z510 u78 78)⟩,⟨(R u72 Z1244 72),Z4424,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2170,Z5241,Z2170,Z2170⟩,⟨(R u57 Z2917 57),(R (R Z6859 u40 40) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z674,Z3823,Z674,Z674⟩,⟨(R u91 Z1421 91),Z4566,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2271,(R Z5445 u86 86),Z2271,Z2271⟩,⟨Z3095,(R (R (R (R Z7013 u6 6) u40 40) u54 54) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z866 65),(R Z4124 u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z4732,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,Z5776,Z2477,Z2477⟩,⟨Z3258,(R (R Z7207 u40 40) u104 104),Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43794 ok43794)
