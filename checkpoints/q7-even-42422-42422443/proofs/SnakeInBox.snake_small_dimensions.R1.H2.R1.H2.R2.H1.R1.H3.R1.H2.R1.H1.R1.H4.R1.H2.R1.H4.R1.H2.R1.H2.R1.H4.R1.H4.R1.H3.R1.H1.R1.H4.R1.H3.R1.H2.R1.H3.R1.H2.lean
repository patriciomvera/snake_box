import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s34802 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523817073) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 1116999921649516590) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 1008922871206674476) (lf 7047094345) (lf 7047094345)) (node (lf 57731273482311) (lf 999887084514967564) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 270351) (lf 3424553) (lf 270351) (lf 270351)) (node (lf 16040452263) (lf 1117015865977405536) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 9371900862525073948744) (lf 14430134419) (lf 14430134419)) (node (lf 136905372803241) (lf 738668409583337486) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268893333) (lf 3490135) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 9371729701549977747484) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 107764152565772) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8855513644349823500462) (lf 8117288053041151606810) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122606218076303) (lf 900827138058944536) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 783718697226567720) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 107764152664132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980549845) (lf 1062946276331094064) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 14167666970339759226976) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 1008913531397734458) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 1117024657037197356) (lf 1695939) (lf 1695939)) (node (lf 131407143297191) (lf 990888681219162124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3506487) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1144046255204073539) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 9371981927318366765128) (lf 121510330785941) (lf 121510330785941)) (node (lf 1941739) (lf 1062927584633421838) (lf 1941739) (lf 1941739))) (node (node (lf 981886983952629915) (lf 3457381) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 8265096193911231774748) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 135805524606988) (lf 14698569883) (lf 14698569883)) (node (lf 62129722695761) (lf 8707854079378573721626) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4362346527) (lf 954870333855924252) (lf 4362346527) (lf 4362346527)) (node (lf 12953575601) (lf 9297996775047603634216) (lf 12953575601) (lf 12953575601)) (node (lf 15101304993) (lf 135805256138832) (lf 15101304993) (lf 15101304993)) (node (lf 13872496543863466164280) (lf 8560280149878373056580) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 122887) (lf 3260685) (lf 122887) (lf 122887)) (node (lf 128105521225897) (lf 954873085252239432) (lf 128105521225897) (lf 128105521225897)) (node (lf 7315496973) (lf 8265042167208377647162) (lf 7315496973) (lf 7315496973)) (node (lf 57731273269289) (lf 1062958370958917644) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840614172431630340) (lf 3195205) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131954281685166) (lf 6420178592157042720796) (lf 131954281685166) (lf 131954281685166)) (node (lf 12618104419007622332438) (lf 9298276023513268551766) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 110016824868412175078228012) (lf 7305631310497920057364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10478164982626875817996) (lf 3309935) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1414164371814629402) (lf 8855473069064303984668) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709890928797) (lf 135799618797588) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007733) (lf 1044923081460154400) (lf 1007733) (lf 1007733))) (node (node (lf 123708011454621) (lf 1135014319085289502) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 9298122875837170237480) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 990869989521211404) (lf 59930430971941) (lf 59930430971941)) (node (lf 17114816699) (lf 1044956066809086032) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 122891) (lf 3244315) (lf 122891) (lf 122891)) (node (lf 1351139265060642852) (lf 1035944475614822484) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 16040714439) (lf 9298167925027583557696) (lf 16040714439) (lf 16040714439)) (node (lf 136904835916005) (lf 1071986461069115404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5838725143) (lf 3342667) (lf 5838725143) (lf 5838725143)) (node (lf 12416622741) (lf 9150341751067296202780) (lf 12416622741) (lf 12416622741)) (node (lf 14430052505) (lf 9372063014101892137072) (lf 14430052505) (lf 14430052505)) (node (lf 69826438291503) (lf 8560172037099036901396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52228882915343) (lf 3187075) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953493661) (lf 1116979577059901470) (lf 12953493661) (lf 12953493661)) (node (lf 69825498701855) (lf 1062947929088426016) (lf 69825498701855) (lf 69825498701855)) (node (lf 2007157) (lf 990882084149657636) (lf 2007157) (lf 2007157))) (node (node (lf 29140078338083) (lf 107214463729708) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 9372080988917983051816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 720660604922314764) (lf 130307766132901) (lf 130307766132901)) (lf 1139548161054703836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523751489) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 900827139937992756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 1008923970718318636) (lf 15638012101) (lf 15638012101)) (node (lf 57731273252903) (lf 792723697592205324) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219407) (lf 3440943) (lf 5436219407) (lf 5436219407)) (node (lf 131403384938639) (lf 1080989267981631588) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 8486511190180933402696) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150666052579048063144) (lf 7305703364793423233038) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12416393365) (lf 3244381) (lf 12416393365) (lf 12416393365)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 5369126924) (lf 6241869851) (lf 6241869851)) (node (lf 1974385) (lf 792718202181648410) (lf 1974385) (lf 1974385))) (node (node (lf 8191075032088930599054) (lf 1080971123154092056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 1008898681950535720) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 1112516664463523908) (lf 53332690051153) (lf 53332690051153)) (node (lf 16443416757) (lf 8707863098672456384560) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 565253) (lf 3195139) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 1144052852273938476) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266164902) (lf 1071953475719790604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 1144052856904466556) (lf 7583703085) (lf 7583703085)) (node (lf 14832803989) (lf 9298276015816687157320) (lf 14832803989) (lf 14832803989)) (node (lf 1925347) (lf 8707908115977032499214) (lf 1925347) (lf 1925347))) (node (node (lf 18143888236565) (lf 3457383) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 9298113862040845713436) (lf 12953526453) (lf 12953526453)) (node (lf 68725718605853) (lf 806241099852414990) (lf 68725718605853) (lf 68725718605853)) (node (lf 7584161873) (lf 8117306070738196004896) (lf 7584161873) (lf 7584161873))) (node (node (lf 6509830173) (lf 1080971123422527516) (lf 6509830173) (lf 6509830173)) (node (lf 12953526433) (lf 8265042157312772997160) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 135805658841168) (lf 7181475939) (lf 7181475939)) (node (lf 1121531563521933496) (lf 8707908145663846449220) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 1026930679290298440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 66527500738633) (lf 127550328799244) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516071190661) (lf 3342661) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 9150296715071022415900) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 9372026976508780085344) (lf 14967038151) (lf 14967038151)) (node (lf 139104127590605) (lf 6493992585651732906004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 121506840682651) (lf 3424627) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 9372026939125384740892) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976811344076) (lf 882803943590625306) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023669) (lf 8560280130087163756576) (lf 2023669) (lf 2023669))) (node (node (lf 8265006124671624773784) (lf 878304193193394216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 97926681079912863791333380) (lf 9371954888128416448552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 64328208785445) (lf 1071934784021839884) (lf 64328208785445) (lf 64328208785445)) (node (lf 8389615725) (lf 1062971565098647632) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1171471) (lf 3490077) (lf 1171471) (lf 1171471)) (node (lf 11142112670088899641358) (lf 1144030866671910996) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040714383) (lf 9150666030031676768320) (lf 16040714383) (lf 16040714383)) (node (lf 132506789404873) (lf 8781316789903305113614) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14429659287) (lf 3260753) (lf 14429659287) (lf 14429659287)) (node (lf 16443154581) (lf 900805692213264412) (lf 16443154581) (lf 16443154581)) (node (lf 15101239449) (lf 98415820259340) (lf 15101239449) (lf 15101239449)) (node (lf 110621361578709332299202606) (lf 990873288056635412) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 86441664369572614550798358) (lf 3441021) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105565599989916) (lf 9297996769550045495326) (lf 105565599989916) (lf 105565599989916)) (node (lf 105785658228184424664186958) (lf 98417297195044) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131061) (lf 1071946878650286116) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 123158389325868) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 954865381221548076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134706081079493) (lf 891797393312530444) (lf 134706081079493) (lf 134706081079493)) (lf 8523604031)))) (node (node (node (node (lf 1597573) (lf 8389599297) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 1026927929504596020) (lf 6912548903) (lf 6912548903)) (node (lf 876623) (lf 1026943867054456876) (lf 876623) (lf 876623)) (node (lf 108203214755541699262988326) (lf 990882084149297164) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604685) (lf 3424565) (lf 3288604685) (lf 3288604685)) (node (lf 26941189365801) (lf 1080990367493259366) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 9371954905720602493000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150666052578913616040) (lf 8117450176030667472910) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 32437673631771) (lf 3162463) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 7822320292945868685340) (lf 2023575) (lf 2023575)) (node (lf 8255135771) (lf 135804450734092) (lf 8255135771) (lf 8255135771)) (node (lf 62129856946225) (lf 891797393983979546) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8191210140077751713934) (lf 878288799225069596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 1144006672784916520) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 108863664291910) (lf 6510338081) (lf 6510338081)) (node (lf 974951) (lf 8117459212916736180292) (lf 974951) (lf 974951)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 963877535526600768) (lf 7046832169) (lf 7046832169)) (node (lf 6241787981) (lf 8265096203806836424750) (lf 6241787981) (lf 6241787981)) (node (lf 66527500755045) (lf 999906875724562444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 7583834161) (lf 9297915701458217795608) (lf 7583834161) (lf 7583834161)) (node (lf 134705007206597) (lf 9298185950421209350228) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722662957) (lf 7231817312605183361044) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129237069845) (lf 3244397) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 8412724189696705167388) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556749) (lf 135799216144398) (lf 68725718556749) (lf 68725718556749)) (node (lf 132507192107185) (lf 882793493264105504) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88521357631641) (lf 878294296917508126) (lf 88521357631641) (lf 88521357631641)) (node (lf 1597507) (lf 9150485872852442087464) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 666610811518697484) (lf 15504007331) (lf 15504007331)) (node (lf 8389615675) (lf 999907975236288582) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 891803995751956615) (lf 3277077) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 15704899746) (lf 1117002671837872200) (lf 15704899746) (lf 15704899746)) (node (lf 5436465167) (lf 9298276008120105762874) (lf 5436465167) (lf 5436465167)) (node (lf 66528037642281) (lf 1044956066809085964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822122132367603810436) (lf 3260743) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532083) (lf 6420223628153316507676) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 8855473108646722584676) (lf 15101255893) (lf 15101255893)) (node (lf 1135039063399416012) (lf 8707601874500905631764) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10805813397) (lf 3252619) (lf 10805813397) (lf 10805813397)) (node (lf 12819325083) (lf 756691601769955358) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 1112485875721568288) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2007219) (lf 8117360116132747804708) (lf 2007219) (lf 2007219))) (node (node (lf 1335331) (lf 963877533915988008) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 9371972902526925963304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132963) (lf 792714901499052044) (lf 130307766132963) (lf 130307766132963)) (node (lf 14020088513050675347548) (lf 1071986461069115472) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 113260302033030) (lf 3490079) (lf 113260302033030) (lf 113260302033030)) (node (lf 11879702671) (lf 1117010368419266646) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 9372062987713613070400) (lf 7583965257) (lf 7583965257)) (node (lf 128108608430249) (lf 8781343811501069385742) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429708439) (lf 3424597) (lf 14429708439) (lf 14429708439)) (node (lf 466967) (lf 1116978477548273692) (lf 466967) (lf 466967)) (node (lf 16711950537) (lf 98416625664012) (lf 16711950537) (lf 16711950537)) (node (lf 132507192058031) (lf 1071938082557263892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 105014166282395) (lf 3309953) (lf 105014166282395) (lf 105014166282395)) (node (lf 138550948823196) (lf 9298122870339612098590) (lf 138550948823196) (lf 138550948823196)) (node (lf 123710025195735) (lf 96762392371248) (lf 123710025195735) (lf 123710025195735)) (node (lf 7852564565) (lf 8117450194722365145136) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414894044227608580) (lf 138551552344108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729259987013) (lf 1080969471201902636) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229124) (lf 1062934181702746124) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1148555360443678910)))) (node (node (node (node (lf 1335443) (lf 8121098337) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 1144037459110920236) (lf 1695949) (lf 1695949)) (node (lf 128108608643239) (lf 1071946878649925644) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 663585) (lf 3359031) (lf 663585) (lf 663585)) (node (lf 35737416622121) (lf 1117024662070427760) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804051) (lf 9298185943824139583560) (lf 14832804051) (lf 14832804051)) (node (lf 8255299691) (lf 8191246159524894654478) (lf 8255299691) (lf 8255299691))) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 8855337961075482624028) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 135805256138764) (lf 14832853147) (lf 14832853147)) (node (lf 7584211025) (lf 1044919782925271066) (lf 7584211025) (lf 7584211025))) (node (node (lf 35736342749213) (lf 878300893853155356) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 8855220874082240544808) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 135804450734160) (lf 6510223393) (lf 6510223393)) (node (lf 2023655) (lf 999906875724660804) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 1080971125838446656) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315497029) (lf 9371981913024715604014) (lf 7315497029) (lf 7315497029)) (node (lf 62129454243913) (lf 108857020432396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607913) (lf 9371846792941266337816) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 9298185951520720978006) (lf 1761367) (lf 1761367)) (node (lf 110016824881924623630630988) (lf 8707556838504631844884) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 51129505521677) (lf 3162479) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622825) (lf 9371954881531346681884) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726917660) (lf 1112473780288176148) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1085498367919587504) (lf 891800692518862880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123705863954585) (lf 1008913529518686238) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 9371900844932887904296) (lf 1614019) (lf 1614019)) (node (lf 59930162520133) (lf 792711602964119564) (lf 59930162520133) (lf 59930162520133)) (node (lf 16980599003) (lf 8781650087062056714310) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 598057) (lf 3490073) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1144024269602144328) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8855337980866691924032) (lf 7449862223) (lf 7449862223)) (node (lf 108807456308923179341512744) (lf 1062971565098647564) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716797751741530148) (lf 8264898035527627112476) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101255881) (lf 9150666050922397696102) (lf 15101255881) (lf 15101255881)) (node (lf 62129856929895) (lf 8560081965106489327636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (node (lf 16980123835) (lf 900806791724892190) (lf 16980123835) (lf 16980123835)) (node (lf 69825498701915) (lf 135800424103968) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056371) (lf 8117450188125295378468) (lf 2056371) (lf 2056371))) (node (node (lf 1368227) (lf 1080971124227833896) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 9150666016837537234984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 990873288056143884) (lf 130307497681061) (lf 130307497681061)) (lf 139104664527069))) (node (node (node (lf 122893) (lf 3309861) (lf 122893) (lf 122893)) (node (lf 105015240155279) (lf 1035951072684589152) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 8486457146985404858440) (lf 14430150867) (lf 14430150867)) (node (lf 136904835899593) (lf 8117288046444081840142) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214797333) (lf 3359063) (lf 2214797333) (lf 2214797333)) (node (lf 1564857) (lf 7822203199355556839452) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 98417296834572) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140203773452463) (lf 8781641052375011262484) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 105014166282383) (lf 107212584615960) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 9298185920734395400222) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 1112510066051481648) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114405) (lf 891809488611885104) (lf 16712114405) (lf 16712114405))) (node (node (lf 99517145063557) (lf 954870335063883822) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047028807) (lf 1117002666804314156) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 882793492458504204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 8523849849))))) (node (node (node (node (node (lf 548869) (lf 8523817057) (lf 548869) (lf 548869)) (node (lf 1026919682362613922) (lf 1135014320159031342) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13490512069) (lf 1117009263874179116) (lf 13490512069) (lf 13490512069)) (node (lf 57731273482279) (lf 1044923081459761164) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 401423) (lf 3457321) (lf 401423) (lf 401423)) (node (lf 12819226767) (lf 1135030264486920288) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 9298122893429356281928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789159081) (lf 8560027918612425900046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10805780631) (lf 3539287) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 8855247889082935050268) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 135802839924748) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372026984762365821102) (lf 8560009910810986151962) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 122606218043535) (lf 954870333587488792) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 837761893560320040) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 135802840023108) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980549813) (lf 1071953475720052784) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106501) (lf 14167666970339222224960) (lf 106501) (lf 106501)) (node (lf 15503581351) (lf 1026927929907249210) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 1144046255204073516) (lf 1794255) (lf 1794255)) (node (lf 9076870068535266394310) (lf 999895880608120844) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10134659219) (lf 3522871) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 1144046259834699888) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 9150666034429723279432) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040943843) (lf 1071934784022380558) (lf 16040943843) (lf 16040943843))) (node (node (lf 981886983818403986) (lf 3539301) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 8412670146501176623132) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 130853897093132) (lf 16846119067) (lf 16846119067)) (node (lf 7584194641) (lf 6493992592248802672672) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214830105) (lf 1008913529384468508) (lf 2214830105) (lf 2214830105)) (node (lf 12953575585) (lf 7379562412976084877352) (lf 12953575585) (lf 12953575585)) (node (lf 123709958095008) (lf 129754385449040) (lf 123709958095008) (lf 123709958095008)) (node (lf 16712114409) (lf 8707854102468317904964) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 581639) (lf 3293453) (lf 581639) (lf 581639)) (node (lf 828759099802173604) (lf 963880284506996808) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832738501) (lf 9150485882748046737466) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642341) (lf 1071965570347876364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83418980840616371454885892) (lf 3227973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080969475564880040) (lf 7379409283991684235292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248573974) (lf 9298185957018279116896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 110016824881924623227781164) (lf 720657309608706068) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10478164982626875768844) (lf 3482023) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1414197357364863026) (lf 9150620974244193681436) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 139103322218701) (lf 990873288056397844) (lf 139103322218701) (lf 139103322218701)) (node (lf 958547) (lf 1062937480238071840) (lf 958547) (lf 958547))) (node (node (lf 123708011454617) (lf 1144021518340046878) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 8855446054063609479208) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 999877188910170124) (lf 57731139018789) (lf 57731139018789)) (node (lf 16846250171) (lf 1062970465587003472) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 221195) (lf 3277083) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 1080980471888609364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893165199) (lf 9371954901322555981888) (lf 13893165199) (lf 13893165199)) (node (lf 128108608659657) (lf 7231790287708884205582) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 16443187381) (lf 9297915703657241051164) (lf 16443187381) (lf 16443187381)) (node (lf 16711868569) (lf 9372081028500401651824) (lf 16711868569) (lf 16711868569)) (node (lf 110621361578709332567834702) (lf 891794095449096212) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 52231030431771) (lf 3219847) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980123829) (lf 1134993975837818910) (lf 16980123829) (lf 16980123829)) (node (lf 52232909938719) (lf 1112518861070893088) (lf 52232909938719) (lf 52232909938719)) (node (lf 8389599349) (lf 999889283538616356) (lf 8389599349) (lf 8389599349))) (node (node (lf 29140078370853) (lf 107215269134380) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 1008901980485435436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705812644037) (lf 738675003700232204) (lf 134705812644037) (lf 134705812644037)) (lf 2089087)))) (node (node (node (node (lf 1106053) (lf 8523620417) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613892) (lf 954870335466537012) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127556839325892) (lf 1117010363385823276) (lf 127556839325892) (lf 127556839325892)) (node (lf 61029808365639) (lf 882795691481792524) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 270349) (lf 3457327) (lf 270349) (lf 270349)) (node (lf 131404458745999) (lf 1117018065000661092) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327672045637) (lf 8855446071655795523656) (lf 64327672045637) (lf 64327672045637)) (node (lf 8855486620552901755048) (lf 792711605111881742) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12416458905) (lf 3277149) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 8255168603) (lf 12013142028) (lf 8255168603) (lf 8255168603)) (node (lf 62129856946281) (lf 882790194729222170) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140627843104918) (lf 1116999920173121560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 1080956277062205480) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 1062957276212330564) (lf 6510338141) (lf 6510338141)) (node (lf 9298276040562678857908) (lf 8781695110963702595632) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 1144021520219095098) (lf 3288670245) (lf 3288670245)) (node (lf 1925339) (lf 9150422825756193669166) (lf 1925339) (lf 1925339)) (node (lf 9076870067985174806694) (lf 891820483057057804) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3473723) (lf 14161207443) (lf 14161207443)) (node (lf 4362477609) (lf 8855139800492854706200) (lf 4362477609) (lf 4362477609)) (node (lf 16443416773) (lf 9372081006510169096264) (lf 16443416773) (lf 16443416773)) (node (lf 2056427) (lf 8781695092272004923406) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 3309929) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 8265105201110486532124) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 78070694699022) (lf 68725987057749) (lf 68725987057749)) (node (lf 7584161841) (lf 8707601881097975398432) (lf 7584161841) (lf 7584161841))) (node (node (lf 4362346521) (lf 1116999920441557020) (lf 4362346521) (lf 4362346521)) (node (lf 12953460897) (lf 8412616109902717845544) (lf 12953460897) (lf 12953460897)) (node (lf 6778806307) (lf 1044956071842349148) (lf 6778806307) (lf 6778806307)) (node (lf 2056315) (lf 8781695121958818873412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432255142) (lf 1035937878545055816) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465223) (lf 9298185936127558189114) (lf 5436465223) (lf 5436465223)) (node (lf 66527500738601) (lf 129749620490252) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136316053) (lf 3162439) (lf 117110136316053) (lf 117110136316053)) (node (lf 417827) (lf 9297870667660967264284) (lf 417827) (lf 417827)) (node (lf 14967038103) (lf 9298276029010826690656) (lf 14967038103) (lf 14967038103)) (node (lf 9298240007368016167116) (lf 7231862348601457147924) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537361557) (lf 3473779) (lf 10537361557) (lf 10537361557)) (node (lf 1532059) (lf 9298275991627431346204) (lf 1532059) (lf 1532059)) (node (lf 8265136760400524181660) (lf 98416626106394) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056437) (lf 8707854082677108604960) (lf 2056437) (lf 2056437))) (node (node (lf 1008911880453079196) (lf 878307491728326696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943859833552900) (lf 8486529186987256873000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304280644) (lf 693635708220506124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8389615709) (lf 1071978764487606352) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 3154370575) (lf 3359007) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 1008923977362178134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770998018190) (lf 9298239982621621616704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132506789404841) (lf 5903651735997144842254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671546515) (lf 3293521) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 954848888547016732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 78073311641612) (lf 16711852233) (lf 16711852233)) (node (lf 110621361574202983892762670) (lf 999880487445594132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 86441664369572614550765582) (lf 3539325) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138551351525556) (lf 8412616104405159706654) (lf 138551351525556) (lf 138551351525556)) (node (lf 105784551419033653416149022) (lf 135800692539428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566565) (lf 8707854084876131860516) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414894044227608610) (lf 125357412614188) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489704943750) (lf 1008908577555300396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079461) (lf 84667764260876) (lf 134706081079461) (lf 134706081079461)) (lf 140204578824415)))) (node (node (node (node (lf 1204359) (lf 8389533793) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 1080971125033140276) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 1080987063388209196) (lf 876611) (lf 876611)) (node (lf 108203214782563847118569510) (lf 999889283538255884) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5436088333) (lf 3473717) (lf 5436088333) (lf 5436088333)) (node (lf 35737416622125) (lf 1117019164512288870) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 8486529204579442917448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1925227) (lf 8560172033800502018062) (lf 1925227) (lf 1925227))) (node (node (lf 85232590831888008332066826) (lf 3211615) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361316282518) (lf 7896107269240841109532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 122057803939852) (lf 14967087323) (lf 14967087323)) (node (lf 7584211049) (lf 8117459189826991996954) (lf 7584211049) (lf 7584211049))) (node (node (lf 1318945) (lf 878294296783290396) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 7084333443002902364200) (lf 12819325087) (lf 12819325087)) (node (lf 6510321745) (lf 135802974240838) (lf 6510321745) (lf 6510321745)) (node (lf 974935) (lf 8560181070686570725444) (lf 974935) (lf 974935)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678582308) (lf 1008913531800387648) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7315529805) (lf 9298113871936450363438) (lf 7315529805) (lf 7315529805)) (node (lf 57731273498697) (lf 1044942872669356044) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 15944596496403) (lf 3375425) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783081) (lf 9371702677753190219800) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330671253) (lf 9298239993616737894484) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727060930605) (lf 7305604288900155785236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51129237069837) (lf 3260781) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 1112511163281424398) (lf 68725718556701) (lf 68725718556701)) (node (lf 132507192074417) (lf 8117450185926272122912) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 106113677910173) (lf 878307491057238046) (lf 106113677910173) (lf 106113677910173)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (node (lf 8634112179769926238370) (lf 693632409685573644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8523833403) (lf 1044943972181082182) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 204807) (lf 3375385) (lf 204807) (lf 204807)) (node (lf 15704998062) (lf 1135017070347386952) (lf 15704998062) (lf 15704998062)) (node (lf 6375989319) (lf 9372080998813587701818) (lf 6375989319) (lf 6375989319)) (node (lf 62129453998121) (lf 1062970465587003404) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957885309074) (lf 3293511) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466531) (lf 6862945485923151052828) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 9150621013826612281444) (lf 14430150857) (lf 14430150857)) (node (lf 1135037413930598604) (lf 7231916391796985692180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 121506840682645) (lf 3375481) (lf 121506840682645) (lf 121506840682645)) (node (lf 16845856923) (lf 8264898036627138740254) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 1112496870838009888) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023651) (lf 8707655926492527198244) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 1008913530189774888) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8855473075661373751336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425541) (lf 882786895388639244) (lf 128108474425541) (lf 128108474425541)) (lf 139105067180253))) (node (node (node (lf 113261375774854) (lf 3178789) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040468655) (lf 1135024766928781398) (lf 16040468655) (lf 16040468655)) (node (lf 7584096337) (lf 9372081002112122585152) (lf 7584096337) (lf 7584096337)) (node (lf 136905372803301) (lf 6051252710184853962766) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14429642887) (lf 3473749) (lf 14429642887) (lf 14429642887)) (node (lf 516135) (lf 1134992876326191132) (lf 516135) (lf 516135)) (node (lf 15101141145) (lf 135800021008396) (lf 15101141145) (lf 15101141145)) (node (lf 140203907735759) (lf 8191345242015231868948) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 122606352326811) (lf 136352529055755) (lf 122606352326811) (lf 122606352326811)) (node (lf 138551351476380) (lf 8855446048566051340318) (lf 138551351476380) (lf 138551351476380)) (node (lf 140202833862871) (lf 98418102501424) (lf 140202833862871) (lf 140202833862871)) (node (lf 7852564533) (lf 8560172052492199690288) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517145063587) (lf 139651063988268) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 1144019866924613676) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 1071941381091704844) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 1148555360443547838)))) (node (node (node (node (lf 1597587) (lf 8121098305) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 1117018059967332396) (lf 1679555) (lf 1679555)) (node (lf 131407277777095) (lf 882802288551657484) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 663601) (lf 3408183) (lf 663601) (lf 663601)) (node (lf 3288719401) (lf 1135039055815114819) (lf 3288719401) (lf 3288719401)) (node (lf 14295916741) (lf 9371972920119112007752) (lf 14295916741) (lf 14295916741)) (node (lf 16040960235) (lf 990869989521752078) (lf 16040960235) (lf 16040960235))) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825639449) (lf 9150485866255372320796) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 129749620252684) (lf 14967070931) (lf 14967070931)) (node (lf 7584210993) (lf 1062934181703188506) (lf 7584210993) (lf 7584210993))) (node (node (lf 53328528793629) (lf 878304192388087836) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 9297942731852075089960) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 122057803939920) (lf 15101321437) (lf 15101321437)) (node (lf 2023639) (lf 1044942872669454404) (lf 2023639) (lf 2023639)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 1116999922857476160) (lf 101716705222821) (lf 101716705222821)) (node (lf 5167947789) (lf 9371846808334429126708) (lf 5167947789) (lf 5167947789)) (node (lf 62129454243881) (lf 990900775847247884) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801187861) (lf 3522881) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961000) (lf 8855446045267516456984) (lf 105564995961000) (lf 105564995961000)) (node (lf 52232641470535) (lf 9150621006130030886998) (lf 52232641470535) (lf 52232641470535)) (node (lf 110016824881924623630630956) (lf 8781343814799604269076) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 51129237020685) (lf 3211631) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622809) (lf 8486529180390187106332) (lf 16711622809) (lf 16711622809)) (node (lf 105181121517887267174711324) (lf 882803943187972116) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 132507124990128) (lf 8117459193125526880288) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 123708011454623) (lf 1026927928028200990) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 8265105207707556298792) (lf 1630403) (lf 1630403)) (node (lf 59930162520101) (lf 882783596853706764) (lf 59930162520101) (lf 59930162520101)) (node (lf 16980598971) (lf 8707908146763358076998) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4899282969) (lf 3522841) (lf 4899282969) (lf 4899282969)) (node (lf 59926672416805) (lf 963886881576763476) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 9371846814931498893376) (lf 6375989263) (lf 6375989263)) (node (lf 108807751488355205487591464) (lf 1071978764487606284) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741530132) (lf 8412471988117571960860) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711950551) (lf 9298240003512342544486) (lf 16711950551) (lf 16711950551)) (node (lf 69826572574823) (lf 7305793440084505690132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18144022454287) (lf 3473785) (lf 18144022454287) (lf 18144022454287)) (node (lf 12550840477) (lf 954849988058644510) (lf 12550840477) (lf 12550840477)) (node (lf 53332690034719) (lf 1112510064977739808) (lf 53332690034719) (lf 53332690034719)) (node (lf 1859795) (lf 8707745998485074772004) (lf 1859795) (lf 1859795))) (node (node (lf 1859747) (lf 1116999921246863400) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 1044916484389896204) (lf 125909316706469) (lf 125909316706469)) (lf 16980549869))) (node (node (node (lf 2214715405) (lf 3326245) (lf 2214715405) (lf 2214715405)) (node (lf 131404458762415) (lf 1080987063388209163) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 8855392028460266979400) (lf 14698586323) (lf 14698586323)) (node (lf 136904835899561) (lf 8707583856803861233678) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825410069) (lf 3408215) (lf 3825410069) (lf 3825410069)) (node (lf 1515687) (lf 7895990175650529263644) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 135800692178956) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140203773255855) (lf 8707908119275567382548) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122606352326799) (lf 878297595049787416) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 9298194927933650157598) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 1112511165563125808) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16712114389) (lf 990888681219424304) (lf 16712114389) (lf 16712114389))) (node (node (lf 125906229469349) (lf 1008913530592428078) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 1135017065582231596) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 891800691847462924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 8523849841))))) (node (node (node (node (node (lf 548883) (lf 8523817025) (lf 548883) (lf 548883)) (node (lf 1026913085091496068) (lf 1144021519413788718) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147973) (lf 1135023662652096556) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616135) (lf 1062937480237678604) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 663567) (lf 3522857) (lf 663567) (lf 663567)) (node (lf 16040583343) (lf 1144037463741677664) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9371909869724328706120) (lf 1744981) (lf 1744981)) (node (lf 136904835670185) (lf 8707601871202370748430) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101715631349909) (lf 3178845) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466519) (lf 7379535384781250838556) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 108863664209932) (lf 1794139) (lf 1794139)) (node (lf 9372026984762097385646) (lf 7231862351899992031258) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122608365592719) (lf 1008913529116033048) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 954855485616783400) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 1112511166905303108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16443547861) (lf 8191345257408394657840) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 172037) (lf 14167666968140198969408) (lf 172037) (lf 172037)) (node (lf 15503515783) (lf 1080971125435793466) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 1135043453861691436) (lf 1925327) (lf 1925327)) (node (lf 9076870068535266394278) (lf 1044931877552914444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 1135043458626453624) (lf 4362477613) (lf 4362477613)) (node (lf 14832804037) (lf 9298239987019668127816) (lf 14832804037) (lf 14832804037)) (node (lf 16846282987) (lf 8560280120191559106574) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952621714) (lf 3359079) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 8855392004271011168284) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 135805658841100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584194609) (lf 7231862355198526914592) (lf 7584194609) (lf 7584194609))) (node (node (lf 35736342732825) (lf 1026927927893983260) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 8855301938875533361192) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 135805524607056) (lf 1859683) (lf 1859683)) (node (lf 16712114361) (lf 8781641078763290329156) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 4764852231) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 1008916280780783688) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 9298059835337991585850) (lf 15906480325) (lf 15906480325)) (node (lf 62129454227529) (lf 120952453726220) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980840616371656237060) (lf 3260741) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131954281685160) (lf 7895918118056491204636) (lf 131954281685160) (lf 131954281685160)) (node (lf 14967038163) (lf 9150666047623862812768) (lf 14967038163) (lf 14967038163)) (node (lf 139104127639781) (lf 8117288049742616723476) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88521223397525) (lf 3359091) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909018) (lf 9150666010240467468316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 990873289868673044) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007699) (lf 1071944679627030560) (lf 1007699) (lf 1007699))) (node (node (lf 864779649745649816) (lf 107213658357800) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681115943860034904130) (lf 9150593959243499175976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 64328745918533) (lf 1044913185854963724) (lf 64328745918533) (lf 64328745918533)) (node (lf 9372081034554964132026) (lf 1071977664975962192) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 3020136461) (lf 3326235) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 1117009268907638868) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 9371972915721065496640) (lf 16040845519) (lf 16040845519)) (node (lf 128108608659625) (lf 666610815545278478) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 9371702679952213475356) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239497) (lf 9372081032898448162936) (lf 15101239497) (lf 15101239497)) (node (lf 110620845065368920025317422) (lf 8117459186528457113620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52228882882575) (lf 3375485) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980123805) (lf 1144001175226777630) (lf 16980123805) (lf 16980123805)) (node (lf 69825364451359) (lf 882803944261713956) (lf 69825364451359) (lf 69825364451359)) (node (lf 8121131109) (lf 1044925280483409956) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528357437477) (lf 109964249595948) (lf 55528357437477) (lf 55528357437477)) (node (lf 7896134315035445444742) (lf 1135002771930857516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 792718200033984524) (lf 134705812644005) (lf 134705812644005)) (lf 8523735135)))) (node (node (node (node (lf 1204357) (lf 8389599345) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 963877534721294388) (lf 1368103) (lf 1368103)) (node (lf 630851) (lf 1135024762163740716) (lf 630851) (lf 630851)) (node (lf 61029808136231) (lf 891802890870751244) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 401421) (lf 3375413) (lf 401421) (lf 401421)) (node (lf 8781505959783715618958) (lf 1135032463510175844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 9150593976835685220424) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150634525732254580904) (lf 8560081961807954444302) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 828750302635278484) (lf 3293533) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1368215) (lf 9371783744745506291740) (lf 1368215) (lf 1368215)) (node (lf 6376087579) (lf 7986610188) (lf 6376087579) (lf 6376087579)) (node (lf 7584211053) (lf 8117450182627737239578) (lf 7584211053) (lf 7584211053))) (node (node (lf 8191210140627843104910) (lf 1135014318682636312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 1116985074618040360) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 1112518863486812228) (lf 53332690051105) (lf 53332690051105)) (node (lf 991351) (lf 8781713125362212110384) (lf 991351) (lf 991351)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398220994) (lf 9297996778346138517550) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1908841) (lf 107757508788236) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3506491) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 9371648634557661675544) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295802005) (lf 8412724220483030745172) (lf 14295802005) (lf 14295802005)) (node (lf 1941613) (lf 5903651739295679725588) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521691) (lf 3178861) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 9298122869240100470812) (lf 12416622745) (lf 12416622745)) (node (lf 53332555767837) (lf 98415820800014) (lf 53332555767837) (lf 53332555767837)) (node (lf 7583965233) (lf 792721500716531744) (lf 7583965233) (lf 7583965233))) (node (node (lf 6509830169) (lf 1135014318951071772) (lf 6509830169) (lf 6509830169)) (node (lf 106115288670369) (lf 8486403086197690269736) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1112516666074136668) (lf 15504023779) (lf 15504023779)) (node (lf 8523849851) (lf 8781713136357328388164) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432255140) (lf 1080973869248479243) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 6376005711) (lf 9298194943326812946490) (lf 6376005711) (lf 6376005711)) (node (lf 57731139051561) (lf 130849266335756) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (node (lf 417811) (lf 9371657643955939688476) (lf 417811) (lf 417811)) (node (lf 14430036119) (lf 9372063005305799114848) (lf 14430036119) (lf 14430036119)) (node (lf 1135039063399416036) (lf 738671708118220820) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 121506572230805) (lf 3506547) (lf 121506572230805) (lf 121506572230805)) (node (lf 2056379) (lf 9372062967922403770396) (lf 2056379) (lf 2056379)) (node (lf 9298167940976811344028) (lf 135800021450778) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2007267) (lf 7231916400593078714404) (lf 2007267) (lf 2007267))) (node (node (lf 1008911880453079192) (lf 900827139132686376) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 8855464068462118993960) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 720657306387382284) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8389566573) (lf 1062977062656868432) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 81605370723245044522893318) (lf 3408159) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 1026938375871692886) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 9372026958916594040896) (lf 62128917192781) (lf 62128917192781)) (node (lf 136904835915977) (lf 7231817309306648477710) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429642899) (lf 3375445) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 1008892084880769052) (lf 516153) (lf 516153)) (node (lf 14295834777) (lf 135799215603724) (lf 14295834777) (lf 14295834777)) (node (lf 140203907735787) (lf 1044916484390387732) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88521357615255) (lf 3383707) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671697354908) (lf 9298059819944828796958) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 105785658228184424664121374) (lf 882803945067020336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389566549) (lf 7305793455477668479024) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274378863047984037892) (lf 131954482479148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1116994970222805036) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 990876586591076364) (lf 130307497435301) (lf 130307497435301)) (lf 140203773386943)))) (node (node (node (node (lf 1335431) (lf 8389533761) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 1117015860944044076) (lf 876635) (lf 876635)) (node (lf 131407277777123) (lf 1044925280483049484) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219405) (lf 3506485) (lf 5436219405) (lf 5436219405)) (node (lf 3288719405) (lf 1135033563021803622) (lf 3288719405) (lf 3288719405)) (node (lf 12544308434414017740820) (lf 8855464086054305038408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449976939) (lf 8707745986390446866446) (lf 7449976939) (lf 7449976939))) (node (node (lf 85232590957989897477251082) (lf 3277151) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 135804584968204) (lf 14832853203) (lf 14832853203)) (node (lf 62129856913489) (lf 990876586591518746) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18144022470681) (lf 107212853051420) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 7895990182247599030312) (lf 17114325179) (lf 17114325179)) (node (lf 53332555735073) (lf 1112516664597741638) (lf 53332555735073) (lf 53332555735073)) (node (lf 2040055) (lf 8707755023276515573828) (lf 2040055) (lf 2040055)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 1026927930309902400) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448781) (lf 9298167915131978907694) (lf 5436448781) (lf 5436448781)) (node (lf 57731273498665) (lf 1062957271447273484) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 1143997876691894296) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206549) (lf 9372026969911710318676) (lf 134705007206549) (lf 134705007206549)) (node (lf 68726792429645) (lf 693635711844433940) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 18143888187405) (lf 3309933) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 9150593952646429409308) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983244) (lf 1044933529370951694) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 132507057856689) (lf 8560172043696106668064) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123705863954589) (lf 900827138461597726) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 720654007852449804) (lf 1876069) (lf 1876069)) (node (lf 17114833147) (lf 1062958370958999622) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 335897) (lf 3408153) (lf 335897) (lf 335897)) (node (lf 15704998050) (lf 1144024264971190283) (lf 15704998050) (lf 15704998050)) (node (lf 7449731143) (lf 8265042170506912530496) (lf 7449731143) (lf 7449731143)) (node (lf 66527500509225) (lf 1071977664975962124) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466515) (lf 7379454319987958022172) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 9150666049822886068324) (lf 16711868629) (lf 16711868629)) (node (lf 1135039063399366860) (lf 792714903646765076) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14832378013) (lf 3408249) (lf 14832378013) (lf 14832378013)) (node (lf 12953542837) (lf 9150341752166807830558) (lf 12953542837) (lf 12953542837)) (node (lf 1826911) (lf 1112497970349654048) (lf 1826911) (lf 1826911)) (node (lf 2056419) (lf 7305793448880598712356) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 9150620980841263448104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425509) (lf 891794094777597964) (lf 128108474425509) (lf 128108474425509)) (lf 16980599021))) (node (node (node (lf 113261375897743) (lf 3195173) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318524477583) (lf 1144031966183538774) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298487368) (lf 8265096218100487585864) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506789388489) (lf 7231844330904412749838) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7895918115861830975622) (lf 3490133) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 1144000075715149852) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 98417028366348) (lf 16711950489) (lf 16711950489)) (node (lf 140203907735727) (lf 8560280123490093989908) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357582479) (lf 878287699444989976) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 9298167906335885885470) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 96765009854512) (lf 123710025162911) (lf 123710025162911)) (node (lf 7852433461) (lf 8707746005082144538672) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905424130211) (lf 878307492130979886) (lf 125905424130211) (lf 125905424130211)) (node (lf 57729796874311) (lf 963880277192015916) (lf 57729796874311) (lf 57729796874311)) (node (lf 8707908163813707907236) (lf 738678302235164684) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 1148553160883421374)))) (node (node (node (node (lf 1597603) (lf 8120967233) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 900827140340645946) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 1135032458745249836) (lf 1794253) (lf 1794253)) (node (lf 128108608413863) (lf 891809487940616204) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219425) (lf 3424567) (lf 5436219425) (lf 5436219425)) (node (lf 4362477615) (lf 1135039060579942512) (lf 4362477615) (lf 4362477615)) (node (lf 14295916693) (lf 8855473093253559795784) (lf 14295916693) (lf 14295916693)) (node (lf 15906726115) (lf 999877188910710798) (lf 15906726115) (lf 15906726115))) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639541) (lf 9298059818845317169180) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 129754385448972) (lf 16846151899) (lf 16846151899)) (node (lf 62129856716849) (lf 1071941381092147226) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 35736342749209) (lf 878307490923020316) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 8264979106917989695528) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 135804584968272) (lf 123710025212065) (lf 123710025212065)) (node (lf 2039929) (lf 1062957271447371844) (lf 2039929) (lf 2039929)))) (node (node (node (lf 107763146588293) (lf 3178765) (lf 107763146588293) (lf 107763146588293)) (node (lf 128104984289445) (lf 1135014321366990912) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315628109) (lf 8855446060660679245876) (lf 7315628109) (lf 7315628109)) (node (lf 66527500755017) (lf 999907975236206604) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080969475564880040) (lf 9372026936926361485336) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (node (lf 110016382146554406048989228) (lf 6051252713483388846100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10477894764999764770828) (lf 3260783) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9150449853405299277976) (lf 9150611967044938924060) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715324264476) (lf 1112496870032703508) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 132507124957360) (lf 990879885126402080) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 106113677893785) (lf 1080971123556745246) (lf 106113677893785) (lf 106113677893785)) (node (lf 1728707) (lf 8855401018067335692328) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 891790796242665484) (lf 55531981545509) (lf 55531981545509)) (node (lf 17114816747) (lf 8781713137456840015942) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152083657146372) (lf 3162395) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 8855446067257749012544) (lf 7449731087) (lf 7449731087)) (node (lf 108807751488355205353373736) (lf 1062977062656868364) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2080579607) (lf 3260747) (lf 2080579607) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 8486258964412544385052) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255833) (lf 9372026979807314968678) (lf 15101255833) (lf 15101255833)) (node (lf 62129856897071) (lf 882786896194338836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52229017165851) (lf 3506553) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980074677) (lf 963857187447603230) (lf 16980074677) (lf 16980074677)) (node (lf 69825498701911) (lf 1112511164489383968) (lf 69825498701911) (lf 69825498701911)) (node (lf 1728691) (lf 891802891542118436) (lf 1728691) (lf 1728691))) (node (node (lf 1351717) (lf 1135014319756378152) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 9372026945722454507560) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081112293) (lf 1062930883167813644) (lf 134706081112293) (lf 134706081112293)) (lf 16980549853))) (node (node (node (lf 3288457229) (lf 3375401) (lf 3288457229) (lf 3288457229)) (node (lf 131403519221903) (lf 1080987063388209219) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 9150539933640156676168) (lf 14295916691) (lf 14295916691)) (node (lf 128108474212521) (lf 6493992582353198022670) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10330428900450345598996) (lf 3424599) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 9150368772665060474908) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 98418102239244) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372026984762366017742) (lf 7305631313796454940698) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 122608365609119) (lf 878300893584719896) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 9372026940224896368670) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 1071955129416925232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16712114357) (lf 999895880608383024) (lf 16712114357) (lf 16712114357))) (node (node (lf 125905424130181) (lf 1026927929101942830) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416069) (lf 1144024264971190316) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 87966299193356) (lf 1892455) (lf 1892455)) (lf 8523849825))))) (node (node (node (node (node (lf 548899) (lf 8523751521) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1144030862041055276) (lf 15638012103) (lf 15638012103)) (node (lf 61029942616103) (lf 1071944679626637324) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088335) (lf 3440941) (lf 5436088335) (lf 5436088335)) (node (lf 16040452239) (lf 1035953271707844708) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 8412724213885960978504) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150666052579048063176) (lf 7231916388498450808846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10805780629) (lf 3195229) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 8264979100320919928860) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 135802974158860) (lf 6376104027) (lf 6376104027)) (node (lf 9372022478413690945710) (lf 738675006653104154) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7010483411371519295630) (lf 1026927927625547800) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 963862685005742120) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1044942877702815812) (lf 1843297) (lf 1843297)) (node (lf 16443547829) (lf 8707854091473201627184) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 1144050653250650156) (lf 1794243) (lf 1794243)) (node (lf 9076843046387410583718) (lf 1062946276330831884) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 1144050657881211000) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482325) (lf 9372026963314640552008) (lf 16443482325) (lf 16443482325)) (node (lf 1958123) (lf 8707854072781503954958) (lf 1958123) (lf 1958123))) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 9150539909450900865052) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 1112477078420455438) (lf 1810525) (lf 1810525)) (node (lf 62129722499121) (lf 738678305187987488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 4362346525) (lf 1080949679992627228) (lf 4362346525) (lf 4362346525)) (node (lf 12953526449) (lf 7822320299542938452008) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 130853897093200) (lf 6913040483) (lf 6913040483)) (node (lf 16712016057) (lf 8560289157077627813956) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915957412) (lf 1026930672914726923) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15906611405) (lf 9371846811632964010042) (lf 15906611405) (lf 15906611405)) (node (lf 62129454227497) (lf 122052099571724) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190675) (lf 3293509) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 8264852999531353325596) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 9298240000213807661152) (lf 14430134471) (lf 14430134471)) (node (lf 139104396091621) (lf 8560009907512451268628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805813403) (lf 3391859) (lf 10805813403) (lf 10805813403)) (node (lf 1564859) (lf 9298239962830412316700) (lf 1564859) (lf 1564859)) (node (lf 139103053717661) (lf 1112510064172433428) (lf 139103053717661) (lf 139103053717661)) (node (lf 111830139851395718072385586) (lf 8191345248612301635616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1008894837821505688) (lf 878300894658461736) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926090784102505085681668) (lf 9298167911833444024360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 1062927584632881164) (lf 59930162274341) (lf 59930162274341)) (node (lf 2072701) (lf 1044957166320730192) (lf 2072701) (lf 2072701)))) (node (node (node (lf 81000834017453136196747268) (lf 3391773) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 1135023667417153620) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 8855473088855513284672) (lf 14966972559) (lf 14966972559)) (node (lf 136905372803303) (lf 8117234003248553295886) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268893319) (lf 3244369) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 864776894657429532) (lf 12148056213) (lf 12148056213)) (node (lf 16711950549) (lf 78068748238860) (lf 16711950549) (lf 16711950549)) (node (lf 110621361578709332567638062) (lf 8560181044298291658772) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86440483642843358226989070) (lf 3416479) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980025501) (lf 9297942726354516951070) (lf 16980025501) (lf 16980025501)) (node (lf 69825364418591) (lf 1112496871106445348) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131093) (lf 1062939679261327396) (lf 8121131093) (lf 8121131093))) (node (node (lf 55528894308389) (lf 116561319460908) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 900822184887795756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 882790193923571724) (lf 128108474179749) (lf 128108474179749)) (lf 8523735103)))) (node (node (node (node (lf 1335429) (lf 8389599329) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 1008913530995081268) (lf 3154452519) (lf 3154452519)) (node (lf 876621) (lf 1144031961552699436) (lf 876621) (lf 876621)) (node (lf 108203214782563847118798886) (lf 90165322481676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 663565) (lf 3391797) (lf 663565) (lf 663565)) (node (lf 1450033) (lf 1144039662764933220) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 9298167929425630068808) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150666052579047833768) (lf 882783597659455502) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 8855301932278463594524) (lf 2023591) (lf 2023591)) (node (lf 6107586587) (lf 16576544780) (lf 6107586587) (lf 6107586587)) (node (lf 62129856946257) (lf 8560172040397571784730) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140627843072142) (lf 1144021517937393688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 1134999473395957800) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 1112519962998456388) (lf 6510338129) (lf 6510338129)) (node (lf 1040503) (lf 891820483728162884) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 954870336271843392) (lf 7046766629) (lf 7046766629)) (node (lf 5436448837) (lf 9371846805035894243374) (lf 5436448837) (lf 5436448837)) (node (lf 62129454243941) (lf 990899676335603724) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3522875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 7822176175558769311768) (lf 7583703081) (lf 7583703081)) (node (lf 16443416725) (lf 9298167936022699835476) (lf 16443416725) (lf 16443416725)) (node (lf 68727060930661) (lf 6493947549655459119124) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944730714125) (lf 3195245) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9371909845535072895004) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 78073312182286) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507192107241) (lf 8117360113933724549152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53330676293657) (lf 1144021518205829148) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194036617376) (lf 8855337967672552390696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 1112518865097424988) (lf 15772475619) (lf 15772475619)) (node (lf 8389615723) (lf 990900775847329862) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 13356032135) (lf 13356032135)) (node (lf 12483674274) (lf 1080973874818842696) (lf 12483674274) (lf 12483674274)) (node (lf 7449747535) (lf 9372026955618059157562) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642313) (lf 999920069864292364) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 756690502258327580) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 9372081019704308629600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1080994218402152652) (lf 8117306064141126238228) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14832345243) (lf 3539315) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976811278492) (lf 1112479278651703328) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2007251) (lf 792723699739787300) (lf 2007251) (lf 2007251))) (node (node (lf 1008911880453062808) (lf 954870334661230632) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125908377182341) (lf 9150611973642008690728) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678058756990325784612) (lf 738671705165299724) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 8389501021) (lf 1071984262045827152) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 95668115988614) (lf 3440927) (lf 95668115988614) (lf 95668115988614)) (node (lf 12819243183) (lf 1080981571400237142) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 9298276011418640646208) (lf 6510223433) (lf 6510223433)) (node (lf 136904835915945) (lf 693632413309550606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671546503) (lf 3391829) (lf 10671546503) (lf 10671546503)) (node (lf 466983) (lf 1080949679992438812) (lf 466983) (lf 466983)) (node (lf 16711852185) (lf 135799618306060) (lf 16711852185) (lf 16711852185)) (node (lf 140203907735783) (lf 1062930883168305172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88521357615247) (lf 3277185) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551351525532) (lf 9371846796239801221150) (lf 138551351525532) (lf 138551351525532)) (node (lf 105785658228184424395685918) (lf 1112496871911751728) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389566517) (lf 882802289357127728) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414891845003001860) (lf 136352529055788) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 1026926274868150316) (lf 44535120453701) (lf 44535120453701)) (node (lf 134705543946405) (lf 1044919782924828684) (lf 134705543946405) (lf 134705543946405)) (lf 1148555360443678942)))) (node (node (node (node (lf 1597575) (lf 8389402689) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 1135014320561684532) (lf 11745435815) (lf 11745435815)) (node (lf 99740291233317385855844362) (lf 1135030259721961516) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608643271) (lf 1062939679260966924) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 401441) (lf 3522869) (lf 401441) (lf 401441)) (node (lf 62125695688749) (lf 1144040762276560998) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 9150611991234194735176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449960547) (lf 891790796914212878) (lf 7449960547) (lf 7449960547))) (node (node (lf 85232590957988797898440714) (lf 3318163) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543157) (lf 8412616103305648078876) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 127555362160652) (lf 16846135515) (lf 16846135515)) (node (lf 62129856913457) (lf 999883785980477466) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214846493) (lf 878297595318222876) (lf 2214846493) (lf 2214846493)) (node (lf 12819226783) (lf 8264925063722461151272) (lf 12819226783) (lf 12819226783)) (node (lf 6510321697) (lf 120958292295760) (lf 6510321697) (lf 6510321697)) (node (lf 2089207) (lf 990899676335702084) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1035935129564659776) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241755205) (lf 9371972905825460846638) (lf 6241755205) (lf 6241755205)) (node (lf 66528037642343) (lf 1071964470836232204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 3440961) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 9371756720948718764056) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 9298167937122211463254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792429613) (lf 8117261028144852451348) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51129505521685) (lf 3342701) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 9298167905236374257692) (lf 12416524441) (lf 12416524441)) (node (lf 105180088500219139439820828) (lf 1112516660839645198) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 132507124990184) (lf 8707745996286051516448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 106113677910169) (lf 954870333990141982) (lf 106113677910169) (lf 106113677910169)) (node (lf 680003) (lf 9298113868637915480104) (lf 680003) (lf 680003)) (node (lf 57731139264581) (lf 738668406630367244) (lf 57731139264581) (lf 57731139264581)) (node (lf 16980599019) (lf 1071965570347958342) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 598041) (lf 3424537) (lf 598041) (lf 598041)) (node (lf 128655344124066) (lf 1144024264971190339) (lf 128655344124066) (lf 128655344124066)) (node (lf 5302181903) (lf 8486403099391829803072) (lf 5302181903) (lf 5302181903)) (node (lf 108807751488355205487820872) (lf 1044957166320730124) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 7822176177757792567324) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 9372026978707803340900) (lf 14430150809) (lf 14430150809)) (node (lf 1957999) (lf 8117360107336654782484) (lf 1957999) (lf 1957999))) (node (node (lf 14832345237) (lf 3424633) (lf 14832345237) (lf 14832345237)) (node (lf 12953542813) (lf 9297915704756752678942) (lf 12953542813) (lf 12953542813)) (node (lf 53332690034775) (lf 98417028759584) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056403) (lf 882795692287361060) (lf 2056403) (lf 2056403))) (node (node (lf 1351843) (lf 1035935127954047016) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 9371981909726180720680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497681093) (lf 81369229328396) (lf 130307497681093) (lf 130307497681093)) (lf 16980599005))) (node (node (node (lf 927837191354310790) (lf 3227941) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221927) (lf 1026943873429831776) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 8412670170690432434248) (lf 5839167571) (lf 5839167571)) (node (lf 132506789388457) (lf 720654011073822734) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 7379481341585722294300) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 135800423710732) (lf 16711753881) (lf 16711753881)) (node (lf 140203773485231) (lf 8707854076080038838292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122606352326807) (lf 878288798956634136) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 9371954882630858309662) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 135801497845808) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980582645) (lf 8781532981377116962864) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229436579) (lf 900827139535339566) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1008916274136809516) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 792721498568917004) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 9408965512754617893054)))) (node (node (node (node (lf 873787397950718084) (lf 7584096321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 1135033558256893996) (lf 1925325) (lf 1925325)) (node (lf 131407143526599) (lf 96762392346636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3473719) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 1144046255204073483) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 9150620998433449492552) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846266603) (lf 1044913185855504398) (lf 16846266603) (lf 16846266603))) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543145) (lf 9371846795140289593372) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 129750358917132) (lf 14967070875) (lf 14967070875)) (node (lf 7584194665) (lf 8560280126788628873242) (lf 7584194665) (lf 7584194665))) (node (node (lf 53328528793625) (lf 900827138327379996) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238511067168) (lf 9150422822457658785832) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101321377) (lf 127555362160720) (lf 15101321377) (lf 15101321377)) (node (lf 8121032761) (lf 1071964470836330564) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241755149) (lf 9372026952319524274228) (lf 6241755149) (lf 6241755149)) (node (lf 66527500754985) (lf 1044943972181000204) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980732527781374738436) (lf 3178821) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131953275027624) (lf 6198817663272125448220) (lf 131953275027624) (lf 131953275027624)) (node (lf 12618104422856248672278) (lf 9372026971011221946454) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 110016824881924623630434348) (lf 7231844334202947633172) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10478164982626875818004) (lf 3285391) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1531963) (lf 9298185919634883772444) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 98416223453204) (lf 139103322218709) (lf 139103322218709)) (node (lf 132506990739632) (lf 999887084515360800) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 123705863938201) (lf 1116999920575774750) (lf 123705863938201) (lf 123705863938201)) (node (lf 1859779) (lf 9150548923247225389096) (lf 1859779) (lf 1859779)) (node (lf 59930430971973) (lf 78070694395916) (lf 59930430971973) (lf 59930430971973)) (node (lf 17114816731) (lf 999920069864292432) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 106507) (lf 3195163) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 1026937276360065108) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 9150593972437638709312) (lf 14966972615) (lf 14966972615)) (node (lf 132506789404901) (lf 1071984262045827084) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5838675991) (lf 3293515) (lf 5838675991) (lf 5838675991)) (node (lf 12416622757) (lf 8855193845887406506012) (lf 12416622757) (lf 12416622757)) (node (lf 16711868617) (lf 9298276037806919712880) (lf 16711868617) (lf 16711868617)) (node (lf 69826572574767) (lf 8117450179329202356244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 52229017165839) (lf 3539321) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980074653) (lf 1008893184392396830) (lf 16980074653) (lf 16980074653)) (node (lf 53332690001951) (lf 1112516662047604768) (lf 53332690001951) (lf 53332690001951)) (node (lf 9224480056518695862450) (lf 8560181053094384680996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528088969251) (lf 1144021519011135528) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 9372062974519473537064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 1071938082556772364) (lf 130307766132933) (lf 130307766132933)) (lf 16980484317))) (node (node (node (lf 5435940877) (lf 3408169) (lf 5435940877) (lf 5435940877)) (node (lf 11745419407) (lf 1080987068958376032) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 9298113886230101524552) (lf 14698602707) (lf 14698602707)) (node (lf 136905372803273) (lf 7231862345302922264590) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 88520954929301) (lf 3473751) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 9297942725255005323292) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 135801497583628) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372026984762366017710) (lf 720660608143589402) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87421577519247) (lf 878307490654584856) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 9298275992726942973982) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 1112497972765573188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980549861) (lf 1044931877553176624) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229436549) (lf 1080971124630487086) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047028805) (lf 963886874261880876) (lf 7047028805) (lf 7047028805)) (node (lf 61029942616163) (lf 990879885126008844) (lf 61029942616163) (lf 61029942616163)) (lf 8523849793))))))
set_option maxRecDepth 524288 in
private def p34802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c441d51578d4e455613982509ff70bd43a38ffb1135082e11f83128407082c0078202851301241448072a2a714543af511da23a114c22a8fca91470bd445e88a290bf258c42f5151850e44ca88ac6a92229452628f81812291453e1de842ca29b0ee401d83d4a29728cc51f88031475242e485893f11894526896811ea1ef05bc87b51478f7e1fca77dcefb091a3ea28a2c31302161e9c281514385060c4a8a0c2871fc544fe2cb8538a27b0124039513b8d4e094289cc6ab0ebd44de0eb8254a26b11e43af4947928e1d1a899c6a70e0544c600a8204a25f0494896c01300e1447e14386a7223d44ae143807490e3246c438409181223932894c537120e2392879c18121e521364b1884ca24f03dc0e6484f92a2213a42ec85d12c222fa47ec95911f9449635591238d521d7a865c5132195448635286a30ebd447e12b801500ed44767dc8fb708b23ec27dcc44f089a3ee288dce3900fa3a5a88cc01b0859445e28f8120a22b076c12b51138fda1602888c3bf0ebd443e353842ca21b162c29c510b85ae07c2884c2e501a9441e0eb8200908b22c44225105894a152a881c01500e544061438072920f258c48350ff801601c287ec5130b0143ee14390f98d4e40ea87bc0a5206943d63538256a1e7029428f811ea1e31e6c3cb8584a1df1e6c3cb857aa1db00a42e1822f125724ac1e450eb82aa073a874c27d00e5218e49f8862a1cf12a40ab854ca1cb075c10250e3820e12b406850e1926a243286fc2d505a6007a7f5cfeb0d7d437630d840507cd436e0bd857ca1b300e422184b307a5435e22386a1085943560ba81790625434e1088fd2a1a3110401580671fd61af249ac9171269160e01d83d68aff160c211857e8de71094215857c8ddb1bcc376842ca0cf1e5c1ca90668fe71e5c3f950cf8b42153a866c2fd05f20642865c59d0a9d23864708416a1932304472483992a220e2497c963125d431e3bd90c58d0242fa861c38f075d0d161648111068943061648344a17f1e5419c87a8a17b0c241d748c192c6230285dc11321733fb441e50b7908a22c446450b592222584471489192b22242859c0b905b522964b688a49d6304cc75850718cee41c2858ce9300fe3e6a857c66b215b086c31350ab916a0e7a854c10701a1429e2c285a2a14b3afc6e9812b1d61428e2e8875ea143038423b84c0a0bf1e5419c905ea13f1e5c2b987f30612133a84ec0b5128b251416d509b8f2a19ec3d450998e5a1c9438d8fd0a12f1e5482f509589321d7a849c77f0d8e1f8283ac78d063a41d2848c107019d423e3ca83390eee1a043d4508d8d0241b2845c3990e01422633b8208a1031e343b38fe90f4223e684088f89feb0bd47fa887c912f1e0c17548339066225a16dc2c705b5421e3cb87b50fdd23be4b388eea10b37ec6fc83ef1bf9420e0428dc091330bd43d08899210325b44a948839286220a83fc329040d41f645b895792b2255a83dc06b04d541e6418895c92b7220c4a1895aa0ef0c943c682c70ed2078c83ac7a105b2223c4aa418d83c63af20c4c18906120632839c1311bc141c63bf86c70be21d543f048bb906622ea78fcf1f1ca204ac7a4485792b2215a47fc8ff1253250c494506f8f2a1de483482fb0f5141b63ca877d065e1ea24a2d06b01f920d641a89450e8d41ae4478854a0d316b4313488f92ce223a833c7c10fe5419641a889905e922064ac8880924b25b4492506381fa418617a8ff510a5417e3bb87a89d5b04e4756505d9a16416e03c8d2ca0b31ed43af50578f0e0baa459c8b3073d41563cb83990fe61fd43ac82770625414e07a83129d8b04cc0958ec490b31e4c36e83dd0c2520c64188858a0a30b443cb87c10ebd41063c885a720810bae16782eaa09f0dfc826c7b10685406e80d904b80f2412604280831c3d40b6816904780f20214707504592da23e2821c7b50fe141061ee8610a07f1a8481d503d8b42041c0a981cea077075c1285039a06e02fa0eac1d5044d40de4628851927e214281ac519023d40ce6da9031811602646df4db59b6a40be0478e76a05b36dc815c08f1d0117ee3cc821f0b6218922fac5f50e9a17ea7f8c41700ce3fc446b502998c6332440d8ccc99bf31a466f87ff19c1409e052811ea04b1e142f85023871e1fca810c3370495407e2248459089e3a5c74e83bb203b13241f2492b918e1964416c82d1255406e80d809b011e36e280dce8b011a36fa80cc9311187254446144c38f26130a135c26b11130bd4444895911390f9e1dd83e6a02f0cc419b81cc9117250c445424d843618a2123c24705f6093280ac2230b5a1892809c2730e0140461d984390b7e00a41e4500f8a724036420900b927e242a804c3b30872171c01a83c8a00f1dfc3af50058d3610b2801c8c710f3245c43c50018a361d7a7ffc333075d3ff625f874711f63fee4b38946919725844654ff98e221af27fbc2f5111a3fd64b688989fe7007400a861b07cd3fc64b0883c9fdf0e6c3da8fe6908f25844234fed92c221727f5c935122e210a43bc95110ed0d0e16483429fd311dc25f4fe78f2e15dc3f94fe58f32086c1894fe388d201da0fac1f503fa007a7f0c7970df23f7e111862a9fbb18bc3198ca29fb718bc2d385cc9fb30c5c7ebc2c703d20b627eac24104720c4a65dc7910f2632ea615c37706f230aa7e9c5a70c1d) (ReplayFast.packedGroup 6 0x17bc1ec511f88aa447a916c50f0a22124c46fc8f511bd48ae23b84bf092623bc47d52298072489e22284ad07a5489600a8206820304240808312a4370eec90d5223809e0c4a910c4c50905487e0ed85b2a03f118480f521d8b1614d290dc69b22d5486630e83e8a42f43540e5521584da0942909c0cf0f120342908c4a901a5483e85b83c8a41b1a7c34e875ea3fb111c8fe520b8da210b43e385050a7548260ed85f6a21712141e1910b01a5481e3248ae0a40b0a1c12b52038b6a0f22900c8d7122547fe1dc8445085947f639e86cea36711548d951fb8a460d4c09140d9888a03628a6c019040903662f6914c81a7036400680d2a3f31a8412851f78096118c7f4807304ea43541d6810b039d47be22385eb0bb247ba1e6c4450bae17a41e691530aa21b1421651f58a421d7a85dd0bb04fa0a240bc817521aa3f541d682c2a3e70a1c81f51f1924e247c2e6514f8fb21f4c8a9914f0ebd46460b79190a3df454c2a7854b0fa642528f6c12f2351438e01c90e2a35f1a848d751e1886e47828f5c3d507a610b42eb85e908f614743af51e988c601ca8f3c48d017d47961f891e2a20311a488051e38b860f228f0c48d078d477e01d85ed07b147761ca87c10fed428e2ee90a2a3b716b431251d98832109436751d7858a0afc1d281b3075a09d48eac071008e0c4a8e9c4ad07b1474634d87310d9d473639a85f683c300941f991cd078e078446288510185473e4318416a39b0ecc02183f3105e23241e351cb8d361cbc36751c9813e045a8e3c4670b014716138903ea387143447088650225470634f869d237f126c255875ea37b141c29b51bb84de0c4a8dcc3df236e0f1a8d9c5c307e246ca8dbc8cb117d46d62e183ff079146ce1e48605117e232c1f051b1922a234241bc8cb106d46be22287350bbe1b3a8d2d1a5235546b611f833ca3570284098811281df03ac077801ea353028408951a7887a1f3c39286c2a34b21748c051a38c360f8a8d0c8bf0a12227a8cfc4692255467626483e2a337074419f8254a333094412981d1067e20ac4308116a32f074419f8256a32b0fcc1e35193880e0f9a8c8c145204d463e1388074a31b142408a518b8f9e14ea8c4c13b0056019a8c3c03907b1461620a8538a0eb051483a5183801e09422f7c5db0bde1d7a8c0c48d079545ce01b9172a2ff250437240059fda14240028112a2a33fb42848117000b001444f51498a12028408b511f8c0a0f8288ec3e122271b9487bc94111a543b6221803909660f6286ecfd50585434e20290d8a1a3118430d870092df14344b7410581fe041418950bb84fa11a403a50a188c6012c03b5075814a034280fc61b07cd407602588bc9fd3118c02580709fbb0cfc7e9c469223d24ae1d9892a9f730ffc8764ec580be43424b8c45d203d25be01590ba92db1da483a48598c7221624b3c4652225258e3c990a092c31e448694959825e3b124a8c45f2039253e3c88fd28c231e4430846138f22184a307c7910c1d0f1e1d983c687970ecc1e543c587660f121e4c3b307910d061648340897f1e4c25f494d8f263fa23d0c78d0f4113063c984c0822f018c08b411580c604521f0c3b507c1252e3188fdc8227018c08942d9858e0b6216ec2c705b901b6030806c87bf0ed41ef406780be019a4a4c14521ed23c6478911c928711a48a8491b88ce4522478c44b1f7122f623090dc915f22f44574885917a221242dc8bd10b523764ac88dc9137256444d48b192b223c2417c8b1105d21ee458887a90cb22c443248499162212246bc96311ad00264b1800890eb258c43a49019236240247ac91b11e921a648d88689243250c490494792ce251a48fc967123d229e4b388a690cf259c433486b92da21aa48bc91712e124fe49f896e9057254441548cf92a2233a44fc961113d209e4b088269273258449c491192c224423a3c94f0e8d237e4a6874691bb25243a348db92961d1a20bc8dd082d236646d841691af236420b48a191be105a44fc8d7082d0bd645082f4913b227c17a489b913a0bd2414c89b05e900264148008905f20bc004482b90560022413c827001142b63cc90aca15f1e6485750438f2e410a84dc3392135160e1dc8582a0df198483750698f3241a2811c797204540563cc9014849b1e64126501187fe40421f5c3bb07d50f8e1dd83e28fdf1e5c3f747f78f2e1fda3f8c7970fe1120e1de84828f531e543d443d387720f4a3fac7970fe902be16a80ae8c4f1e643134fdf8f323f7a315c7990c55188e3cc86229fb31dcc7ec46258f321892314c7990c510fa61dd83e887cb0eec1f245b3877e16ca1e8c3b907a10f661dc83d887af0ee41eb43d587720f527f9c4611fe5133e3cd84cea2df0ee48b7428988d20a2286cc3b921b132ee3c68cbaa2fb09c40b78075084a40ea8bdc04b08c645e61388072a2ef1b9c2b69175927a245649f8914a177017c09780a12176019a8b9c313020a0b940675171847a08128b7c03b088612c42f783d8a2db1684882516b88c210b28a9c51722a544162219104a2d3168481e810709520eb40e390d5009209d403991678832108c2a5516582de40d40e5801301520e941d6806f22c709d41894941922e25028b0c5d30bc61d7a8afc443077212941ec515d8fca1b9a86dc4670a26167486d50e988d243a28adc6950dcd456680c86bc9077)) (q (ReplayFast.packedGroup 6 0x16b43114e9580f63a5241bc83700b94e6e12793998032048a9cbd0670e0d4e5607b858703994e4e0928019049d43ae1d590ea815302a40b6811ea7230b9c10050f3829643ca9c7c6a126f54e362f585d90ebd45de038807302b209948bb538b88c623ac4718941122215b42b48159097201dc1f582650bfa1ba29c4c1b51fd14a3e20e928ea70f09c403a842504a54e16227842f23c2432494d538385920e044515381842218462d38610a6ff0d2c12951198a460d3c88c52e180520ff4970537d887600bc1e35343881212949a1537b83ae0d2c12a43e180860f829bcc7c70d714dde2eb85e922a615229bac1d7049d4dce1e39371921614d29b7c5e10d994db67fb92baa6d705bc7f4536982f63fa29b3c3bb080625429b2c3a704760b129b1c51321ad4ace18d92b2a6c303844a65219809e4862911c04d24454d7e25c80f709f94d764af87a0a6b7144c22f857aa6b311541ef5357802a093a4adc23312b61e829aac1d704114d4e32487a0a6a311dc249516b877645aa7fdc5a71ff54d3e025846307c9468e23091a2a69b1e8448f8954a23344640915225801648929a5c44307b14d2601b80d50032081a9a3c683048d4d160218826a687110c1e853418fbe1f742f8533f82ae034a99ec53f0f021f8299dc5771d530e6c3fa4e859d5239fc74185bf1d093aa699d85c30b8e3aa299dce950b823a4a99cc78d064e037444d53138bde00ec1ec4bb180f239ba5d6d313176218dc5d65337811e3a8299ac439085e392a85cc0a10056045c85c8066a66705541b753258abe48aa98bc0e503211b0e065932484d7023c7bf40e7842609aa071c0e701c6007a35dc6bb081e1b0a142c401262d0a06140828506254cc63d8838112a622941a1532f9c5a02246dd532d8f361e5427e532b9b6602846d8532981da007a993c2d303b6454a7dcc3b31f714c963c482ea9c2b38542e38e5ca647021404d8e86a6430224712531fa63e39242178e32a63f10ec21a8f9aa63b129c8a9531b90661d1a98cc04508ae01b298bc3ff07f23e3a643cc871752191c64553158aba329a5e6c07d1d1d2eae5e68baa968318fc5a053138ca218ec64f53118c72193c3298bd4a61f10ac211930d8f321e5c37e530b801e0952984c04d07cd4c1e01b80cea60b028c06746638cc641a25e6cbcd260a194c3228bcea60b2f345ec864d19a92f3632786550c922f325d5cbab260a32543258ca2a60b191c3288c9697572ebc5d8864317554c0e006800b01e94c0634a844f113d4bfe0a392dc8adf056425c856e822704cc28481128aa7141c22688d68a9b153420e8552a5fb402c29e52fb8fca15b296ad2d51ec94be619b82489fd711047f58066a5ef09c497ac3ab05814bce0a49034a5e301141ef52ef8a3e05cc2be52ed856a09428d5c50923554bae3508254a5d3242c29d52e790ca243a972c83d00cd4b8e1e3890b0a6d4b8621783c6a5bf0b8406752dd883e107496dc34b02464b6600c8254a5af010c1ef52d5811e3852969c0a511b70d2c09148839106236a968c201040a1b56339906c8d9b1b3420f86d4a59f1bc4966c2230c494b2e06f831b01fa214c42a9045111e12fc3a182daa593007c86f821d06251ede3db87b90859489e01c8403244d4b1e318894ea58b0a2c0bc8074a5870ee4221842ca5831ed43f052bf8ed21e828f4c04b23d14af6070855f09854aee3b6832121654ae61cc86f520854ade37787f48ddb1bb43f852b581ba4ace05c80fca5634ac45d88bad0c622eaa958d2b10c9618fc64952b1993e18d464b50b5889a11d485a8568a55f1a6c36852ad8f6a1fca886c50722194aae28992a988ca10b28b8c03b03ae179c8b8527b807649ea92cc3b524b14a9e2c48474a54b181495052a3814220bc46a52a18cb24a7e41688d2a53b1eec12a529b8b261c6423a52998f8e152294bc6930f8e1b4287fc46702f643fa94ac483241921fe44188928b9b08cc43f85cca52705ec0e650bb8e6642ea8b4c15322d145960a49164a523144c93a528f88561b3a946c1490a32152a43fc91f10fd4a2e215854aa513042c0818312a50f04cc2848536a50b105c8058534a04f05140b99026a5071e5434451cb8bbe472a940c46702f601c293fc69f0d3a12c424f875ea4fb227c471487b90f624da92cd11f0d2a496293dc5ed22bd49e68e086cea4ef233c473527588ce15f2939c50911ad49c62cf857ca38702848e151c782f6471a937c51f031d48163539204a4db45fc4504ff984b63fe2935c4ad08120f4a934c4ad01a93fe634a925d1ff1400e80181eca4cf242c1e35265a2c6060e0c18070a4c7107c00a8250a4c323041e4525f8a3a146c924525d926a228292dc51d08590f2e01a85c70795496646788d8a4af13341f25245895a491292ac437091a478448591bca4a710e41e3518f88ce06048c75251880e407a927c3bb080e2542919c0a1246549363e083950fe1478601991e0a497148c29092498bae17a43af5247894a491620183d29ff3171c7fc52438b361522920c84500cd3fe634a8ff8a47f116444f516380e2458c039523d89061d7a907d20f00cd450e13f9142a2c70e5c8b151bd8b1a46f291dc26500e505360a680a5024548e61e983d50ba646fa91bc27104ad48d60fb801ea4670574884c50d022504260849108a463011c0248312a45f00ec20e85230a42) (ReplayFast.packedGroup 6 0x53960eb82df0411538e41a8952a2ff11a43cb8799050e1a9c383492b8c0a16fc388869508720f248ac892b118e0a448bf54e18a124c02a5fd4bf08e9537e46389350d75470e03191c2a007171c80154dd8b8e533aa6dc0350b8e096c8ac4fbd889e112c7de54d981464c1aa6bc14b024553560728312a9a7075c9c854d1a8fa238a08dc07308421094233801f04ae01bc075811aa99f1a548ac54cd8e421c3c7c5533f85ce4cfaa49c4632925479e096802901f202848f3512f88ce060489754cb87fe3dfa8d4c129235153261f98fb4a98f0fcc7bc54c587e638e2a61cfed24653fe61d98ff8a983075ca5d54bfa602238a105c237041552f611f9130a9770d2c12751cf80c614348e79232a973229c41451bd826e46f2a5bc0a502964c1a8dec48d237952d628c8120a96737f404b8e1ea8f7018ca3d54b186960dbaa57c5f10f0e08021c9c28723d1046e1c9811b031552b61fe94ab87fe0fcc7d954a987fe392298ecf010a961f748a94f018a9e4c742a6414d8a320532756c27900ea0e34160495992b23ab409a813b1e013ab64ac8ead1d6d48d60ff9234a94f080c1b182c4a29b00348a654a5887600bc09994a1201b40340334183808e060aa51c08b1aad528628481330a71527e173949d82a2526e1d58372a933107421586d0a92f01248b1549580963fa40ba9162a9271e643cd804b07d552360b78120a5071cd42f0823d2506080c167948ca923478442e91aaa91b4764a46827504f24754a47c3ad04820b12a46c07300ea0afc02381791fa9522e3ef86cca16f478485b9188a9131a8436754878aee15e427e4f498fbe1532763cf4902763b1aa42c79907d5520e22386cb08561522a1bc419286d5206227871508e951fe22a92d6a8fb1134a3dc50d113d51e61ff8fc6a8ef1cd49b75433808650caa27c23b289d51d629c94738a12141c78b54718a1a057408a546f8d4209c4129546d8d4251ae138937ea8d30b3c1688370a8cf0b541688122a8cb01c40bf9162a8c7119c0c08070a25b05240b7912d206951860aa87df088e1464867545f84120d74369541b8d42506aa2ec01902394d5601b82e726a9516e20e945988561b4aa2bc4c70ebd5156233817b00e9514e008801d040151462338076a89f0b7c101544d88321094369544b8e961d542fb51d5a1aa4752a24c79b01e20c4a941c7992505511e15f82c106620922904c6a104aa50e4904544586b20952a21c4470fbe0554865515d88b24572a20c3f1079150fea0e83c8a87b181438987e519b94f661738202a00700d48015239881248e28d2c033234945460319150800b018c00246fba10e1bea9a9c77527b142e609790b8a60310cc98052b586364ad294dc44f253546ce01a91b292e311544b852f188ae4bc27ebc76b1fad4c463b29352975b4c445d651e5806a47928dac02723694606019918092db0b1c4b64859842621629ebc62f27ad4f2e18e93caa70318d49c0533588764cd2935c03924d50f2e21c83caa57f0c7495f52c588d24b12910c51b2441491601c9244a31310fc8c45149826245224b0c63512c1456621c9159079150ee2338185073201daa1cc6a1226d487e354921e8d870cb4361509b8ef2426aa1bc4250da14efe22393bea86b0eac162543387e2447aa18c5190292153aa17c6a10da105b60b681c48ad7141c2b5541b86964b6408e4145814a506c1d5814525a60d2c21593e504aa0da4129816d002a003c17092c8a85b162c97d542b84e60b024a8c3bb12a150a6139937ea117422c37e542782e20e940e55391806e4e42a12c5e70b05508e28b9248a843112c1fb83e0a487144c921541f8a32053c2a8541da19211d292ac13724a9506e0a3834902e20472a0cc35906be0712a0ac1732829505e1a3826f049d505628f9413828e047aa08c6a1281f0d1c129540d8bc20812a05c605125550264ab88a8a80f0fbc8045405818e007aa01c4c921b55006264840723454ffe0259250a7fb141c29c53fb8096493a888c3bd222148ce0949232a7f3061482153f78d4e094a9fac04b26cd4fce353873320254fc61da850708a6227a9f7c3f924b1474e01c91d2a04f147c81353ed8bbe4d0a9f5c519029245b28efc44523bd491e2219246a007400c1e452f187e64bc29f4c4c909f548fe283923ea7cf0fe488f470588be119431146ff8e0a109437f53e5814a04729f1c5f7088a17ca9f0c4cb0af91bee3fa9067071e0dba37bc6f70df610b287cc27321f14f7e3b982daa7bb1dcc7eb53db825e04c472953618abe4d829ecc0bb0a5a4d429ebc2130dba253a9eac4ef019d4f4e06f80fca7a34a248754eaf9d5e04cc6e853cf841e08ca9e6c76f05b54f2e3b482d8a7933c540978ee8a78f1ec486053c587321fd23a1c743097d4f0e39892aea7830cac3c381fb05d5030e05080c2a77f1f7c36853bd8882019a83ed07d073d4eee46188d8a2eb1ba48ba8568a773212448c53b78fba1d7a9dac31322860d1c12753b382de051c1a5811ca5a7052c96953b185be08fc10051c9867e47229d7c30d04854e2e02588eb2716250420a86e2a33b117c8ce535b89924d6a1a8c351049d154e2188552a75b011488f53ab883e09529d4c2e7014a4c1a9d3c429003d4e9613e91e8a7473e740478e34a4fb49f423a53a184f24a22898c00b22614e7e22a83e0a227115488983e0a73b))) (q (q (ReplayFast.packedGroup 6 0x1a5422a823f1daa0b94033883d107e232c44f88c307c214141e4937d0c1646442e28f090a1248b2172c107024e54647bd813327523c2211fc43b005e017c1d990b71ef616840898067107a232c44f92d7097208fc86d8f7c847f548478485570ac605bc0a48ac6822742dc7bd81272a8604bc20c84231e12153c0b7812106b2072a04fd3b1282654f40ba8f811ef2027c7bf94c71aee35cc23492c50512475494482fd0f4e08fc0898ed505ca0cf4880801322e606cc8954113851211a46b98d77258a47543d39289087600bc85b95431ef6019c2d0883d107e232c46183c926fa16d4242850309fa12e496b84531efa1be4a2a409f9aee35cc21d802f07e2510445f88c91fda232c4228067024e50cc7c18469258a0a248ea928905fa550c76a803705ca54bc8b980d302b205bc04f84a91e12044c7bd5543a16e55060978f7b225a3c2211bc2371da954f6a0993b102ea022c7965441887600bc2df9440a96b0524a5a55398b4212a42a655378a1a42e2084c03702115486229947aa9ff022c7a053b1811a05d211bc107006e054417394d32762033c11b94fe8a171a64285889ea35b132c98142dfa76a0b7c1d4810b0f4e46b2a8ec77f0bf1536e2279538a98b163c64554b38752073aa54c5fd2841504e0478174a76705542a6526d8d56094291dc16f2a7d469694481c8a2830ca418950a9897213e283fc7a70a013fe628491a490c321844278057017d05d60ba907f29664cd47258ff91c3e39348548deb02de3fa4a6250a98e2252a4a62804b08c64fec723923b24d93fe683f817529524ffca62496788b251ea495c59d0a26259a224c43907663d3c7c18f7920123ff445f41d588720ecc7be8f4f1f061164a9b4175a0fe52cc99a8e4b1c3e05d40ea826508923fe48548e4d0d2a1c44a6d8e0f125654fc6f550a98892002c8a04ff9a96641fc0ba800b2502391a224c1d504ca05ec0b78e471bd654844958e4c83ab002c037800b2152391c01083b302b205bc6f580630a1a47a40398e39089211a47268ff91ffa383c45f8037078e375c242949103aa3912854c46702f601da0bad07f1c3e392c99a94b322763934a8e817504ca24ac6f590a900264eca854d07f2966392c70f913b1c9a1a5438894db1c1e4cd4a8e817504ca24ac6f5816f00e210949bd492b88b21c4434a83b300c6143446b893b22b905d6a59907f266a392c70f913b1c9a5474014817500ea01bc21180131256504c6f5492b88b21a541d9947b117e0f1c24281d51c8a47846eb8151215107562d0815522cd05d683f8e1f1c9652cc014913b1c9a4cd4a8e845923d238e44958e490d2a1c44a6d8e0f1a1e342c1d9817902ea05bc1058deb00c61434a3d848b117e23341e483e10b6a17f4a9e804903a954f686a87a70e761a22a8ec7111c8e119c0bd859f26d24a04a2a8e3900260994a9e8e45282a37aca858dd7020e5472936c45900961a541d980630a1a51ec93688bf0bfa40448c98e48aa7f4dec1a5814708560482a9ec45521b6144c25c858128fe1f8c469894122b544ee1439101002a44ea37cc28b0b3e05ec23490db0a26132c26f858104161bd437c8688aa7754b497391aaaa731a5437250e1a1c21aea7eec1591fb9537638794dcaa6f018c28693bb8d2a4eeaa9ac8bf201154ce8f0890b2a5954c60ac8fe8aa5f01c400980cf06520712a96c509091a04c429b552b8f361e5c2bf552785124b1423482cf06524752a90c00b2201500e1439454a0ff0ff404d8e27296641fc71094030892113c225844d1c523874711804b2a41500e3918029085e500c95388e5118240248f083c91c1237442da9354a80710bc71194031c524a6c1d988e511c62304a7091e11bca409c6e854039c46167c2338cfd19fe10bc9b492c50512475470e92892a4e164c23a507f9c4e500c391907ea807112c2268e1d2806388a83fce272a5638a483f8e23085e168434a9529085e0ecc47288e3118251ec9708de5090a05248b3912caa5754ac1c98e1caa5711a4713907f1c46168467e8cff085e4b14144928923aa549ca94c58f08e9549e47288e31182232c970901125ae121471284b90f4e13f283fc5a1005233f467f842f08ce05ec86d85130972132426585811c3a4b5c46688c1201240441e48e091c4a16d4940945500160054024839925120c4c105907f039954963028658a7774eec804552382a20b9c0694a4d8e762932a90c4c902f6167c2bf83eb0df201da8c9c4632325547e25c90daaa3b05440e3551b8cea102a953c44d254d5466083933ea5e705bc979551782a20ea417081cf09ca034aa8ac2170489544e3ca8500a03310e41e490190d8154461438250aa1f033c761550d8d2a48faa85d1e1118a402c24684392a1304c4284918aaa0f0d343af54ed867e045a8f3c019260d3ff634a8455113d122e34a845511ad121e24584871ff940de8f0903723cd52cea7694b2aa0b0e3c3fa5501893a540299fc4a9267d4bf697e88c4aa0718841f55501814e4882a7fc0a3276953f68a18250a9f735146a1922d1d6d4d262429348a9c3018ca7054f982b20452a7bc4c907d5237e23b88df26a153d619294e30f4153ce34a86bea9e316d41e254ef81ae47c600c82088c1f169c8f8860ea9db026c04c8df6a9d710940395203847e0b7c9d882030042480aa74c06328f9539e4a3892712c1) (ReplayFast.packedGroup 6 0x24e411e83ab286a0aec32f8265233a48ea5f9c5b500f225c616f83f326aa3a5c9aa8d35047a1a5437c82df07da00bc21d83b307564f648a69131040639944b8924f1d3a2abc3f2823f1d3639bc2d081550a32048c37d835d18322fcc40b8c28a6ab0ff416f5285918a2144062510b8bf21a3269ac2df0df20ff421d902d0b8e34d488591a180f23a8a885c6950e1a1af269ac5c707fa00bc21d8931126e21dc46188450796019c03c8059024e07c405d8e65020e442a37cc2df07fe34d437c82df07fa3a0603c8e9e95574a240e746f98df22aaa558c17d0af91be603c86f8955f1f3c34a843b00be0ecc2c58507247e4a1449683c327a11be60eb941705be0fcc1fe823d07560fb435683c11cca34b46988e971d02468474d848d0f9e016402b93fd25122ac455786f9096e1d5c3f04e818baa3a02555c2df04be01e455551a18b4205541d591a129364ea41b787890932541a8d0c7d70fba454c3af8499098e459c241801307c934d616f825f00f234d2741c35d04a93a0630b921e9a6b3a0469a8e829d032aac734c23d29a52aae1fe8e8085bf01e416f46bba342478216fc08f28821c7c017843b0b7e0f2445f8fed118e24d49aa86bb05be1ab455587cf1cd2055474d4e698f8e43e41d5949b06de41b41a587371ce22c3c4088b44955743e40eb86b91a6e10543498aab1cd20954097944f814253b2a20c2df2827023c74f53fd846a09b415d53558d760b9c0a8949b07560da43dd86ad07564d543bf903d0fc14f4634a870d0d714ed60a995389a6f1a5438586b89a6b34d469b81d729a605441739417047608d408294d9062540ae05088269d571e5c37f46bb80f21aea5f7c5c70b7e4b520a2d2d3084e051235dc2df0d5a0f04017843b1d0a0f2446388c9126a211404783ab17de40ac03386bb0e121ab41e08e851d551aee09383ab0d761f1c1b7834b1ce339bc0978e6497df023c35683c105be3a142fa8e71075600bc21d83c9118e24d416f8bef0e123aae16082730e3e44f47554bef87562fbc35d87c7293a41b44088c1aa7630b8418951e785ce479a9d4c5a127654d2616782d106d1490620a853485bf01e416f51e7a3ce4e42916c26d25110b7e16f902b05be00bc0478e810b8e44f475191738e6644e613992f49ae3171ca6f900885bf00bc21d823d05be483c3848733011e34b469891391d46075c1d594170576099413692891ae216d41e488c7126a250435c915d0f9e3a7474d859f21d535c6a698e6507560aec017843b00be0ecca278d711d3601948f0848d117e231491f885122e63a726b8c26d075616846b846bf8b4243aa16fc23d005e10ec16f920f0e121ccc0478d2d1a6244e47328ea322b242dc2da8e9b0b420eaca27815521d60aec0e58b03229a09941cb8313044648b47f586bf025e24b47378939282a48ee8ae8e9ca45b1f1c9d984ef09da1a3216fc23d020e483c384808f22720b7a907c23d2869480e38694f2a057097c8155173a29a080ca0a82d701862ec289fc0f721d544f638694cea2731a5487c8ea285bf10ec16f88c7126a1afc3e3949e85bf0b9c16f512b82e6051c1a59116a12b09b49e84b039606073a738c25f1d0135d61b9836b028e0cfc8a48e6e9ae334b4698826f21d605541898b0381ca072a555c6930d2a4dec738494985a243d2439c4c908be15f237cc5e50f06080a375c4610c364fca2b2c4a72129158e09c85298f9e44fa27ec519029e153a224c2e7296d0f7e12b911522710b96361837285bf10ec01783c926fa16d49a4423f825e259c97242379e86171c79341d58b1a4ff20bac34b0299027e0ba941327623e046b98d77013e54f40ea825f1e9e43ec91d8f831e1208dc0eb84630096464c203861d07ca133416f42378d2a10ec01783b31efe532c2df83c9117e4da44b38f7c83ab54f404f941327623e040ba843b005e017c1d982371daa041c0ea93ff27f63e0c7be8695047e3d3c172883d10e622fc033900907960164093910a85cb48fc4b38f7b12923c2211fc05f05ca08fc03341d580963dfc2df83df29964da47f4816f2202075478443df887600bc17294cb241d08dea9e809f08c6504c9d88f8102ea10ec017805f076608dc11f80672312550211fd3fb1efa4ffc7c184591f021a5402591930bfa210c41e8941247e259c44f8f7b1e1216840b790a104ca1bac2ac856516bd08de2318f7f299616fc21d802f07922324aa19240813f504c9d88d771ae63e040ba8f792a7a027c12f8f4f21f6075c7c1823f1efe08dc9d894132a7a05d47c0809f04be3d3ca63923b1e120f7ca858f7a87bf504c9d88f792a7a05d47c0809f04be3d3c87d8f830086531c22a869524763c2421d83b3089222fc465952107be547c7be4449a8264ec47c08175013e54f40aa85a104be3d3c7bc90fb1f0608fc7bf94c703ae01946bb8d73087600bc1e4937d24061ac424291670a9a1cec2248103276a450c89e4449839e2aac1b180b9160508fea208113917e232ca19409faa7a504c9d88f8102ea10ec017805f013e3d3c2e381131daa531c80488c9108a019c093823f1f06112434a90190f8e14a4a9c8f7a847f049c0838d771ae611a488092c50512004c00592df23a9044ea63843b005e402485b88c91ef621142d0811300cd027ea9e941327623de46b88d751f0205d421d802f00be0ecca63809f1f06)) (q (ReplayFast.packedGroup 6 0x1f5c9db54a7824a047c1ab82c4a2171e543cc87490ea6442a760c5971f7d3ace760813502563aca77ec1391dd13b0677e812f1d814e561739394975f2eb46518c9d0c7e2eba9cac037272949be9378122a8ef126424154138a2621ca11ac23b046a0c4a1a8c26f06a14e561e483c70b6a1214a7753338a1214ea929c147296135d68f088c5201621442469491014254b40ac9395017d05b603c9413266e05b46ba8079011e51d49294d75a66e05b499980790e6a10ec032808f1a6234b4819947507563a6c16282c123c2123413788bf118a3f547f6900b28ee17442ee93c11aea1f1c3ea853b0ebe142428380ab1762505474e5477a0661cd4a5b928f0d9a1f1c29d853d221a14242c38e9d176205cc9f0539b8e6a08f42f094a728ed4cce03c816d011e3992891c34b273540be28c815506964ccc09187d70fba0064056912304a92bbe35094ea95cf101c9f4416d80f2504c819902f266e53cc0478e9b1a5a34c4083873502a20eaca8381c5058a0b042c3839702da39bc09994a515de2054573550782a20eac0e7485b90b603f29f4c59f27d153ce8198f498952054c2d08f48a9db10ac2a8533780f24cdaa75c34b0da21f6c904416d84723f54082816ca9bf0d7406b54d984de5042817d02f206301ec81854cba51e1484851502fa05e01e4a0953498fbe111c369502fa05e01e4017843b0792231480588bf1fda4cdc03290330e6a0eac1628239058205449a4826f28ea023c6988e9b028a04145d881c5039e14240ac8587231a14e419f87c706dd51d639a92678d424efa817c07900ca4cdc2da87350d9a4a4c947902f0e6a0eac1628239058205449a487c7087600bc969826f011e34c474d81051faa07149cc81cf02ee12142c3926728e94cde01f9336a96f1cd48ec53998d42034c1ae825500324e62a20c45d0a1a058497d5399801e0342949c7352915494e73290b71d3523fe47f9360a27b09dc89e52038f321e54347514184de0e8415d50138d4e404a89ec27b062539dea0b8fd5057d31961a5937f049e10ac9cc4883859e450243cc27321e908de4418232807f023c16f802f087608dc2df9011118e232443c88451076022c03c8e77227a31940338f4521d2004c005803f240643e47935203824e08bc0f8805d05ae02d407b950ea27b404445f88cb05be097c79390f922f63d14a198f38846f023c11b82df29fd44ce1399132846f022c11b5003a5a610ac9bf4237811e0b7c356843b240608a411e8f27046e097c80181d1227a455c7a2513d805e44f2901d44121f2023c16f920324a63d1434a802f04e24a4c2da91590e120afa949d4412526480aa20d203011e0b7c6ab8d5928823d1413e84690e6643a414482c300ea011c1c6949d874e0c4aa20c02f2406023c16f92530d5a08dc89e525385be097c9298f26a7f717f49f95355847a4a4e138903b226253aa929c2712076075c212824f00e60aec00583550401480e16f916980f240ca83ec42504ad40660a381c49ae3232c96b4d6985a20b4c12b4c658d2a16fc38591588b8b1a4ca6542df8b8a0b7c356923b155f1cdc97b45c585be17145578c6507e645ec7db8d931b2242ea632c3fd0b892abe557823d18c92abe38686950b8a0b7c017843b076640641fe907d22d22abc6b485c70d7a24b449c896722ba09948f483f31b2636447888d711f5d45a61f9917b1f6141f69fd894907e636424a4d45504f2167c0bd952b250201242338948a033171416f825f07fa537ca678aaf26a9171616f85c51fd708f48d0495b864a256a6b8c5a122c931968d082de92934a248ea83ad2525171616f802f087617143e78c65216e3fac80c90091ae2232439188451292019c7788da90266051478e501985be17146328feb293a41f2632c5c50f9e0b7c21d805f0766097ca768695299e4d542c58507247e480c4718905091a4a6ca508ecd1ad6051478345c585be1ab401783c10b8a5364a76916904fa11a439992c5296e1a4c35186a50fe61bfc3cc90bb0ea217e492985c72032456440a87fb07563192929d169293a0b7a8b4c5c529da536492982df005e10ec478907d20122324461884511ce019ca2091690e4654a28b4cfc51b4e36a42d0916922ca3bc40978f1ca9db0b7c12f923b20fb023c7b445c585be00bc21d83b30d2a53642e2913d0b8e4d540478d699ec235a46b585a122d24594766823f1e0d171692986d729b223c438686950c5a0b7c0c9828f005e10ec12f93550fca537ca94858f11ca23ac4608941122e0f248ae85c50d6e208c4108379064641f43d054df9ec235a46b59217a34216841d581550472090490b54d985be533e1389454a4a745ec16f5203805e10ec9b892529fd71f3c017843b00be0ecc34a913d0e1a480c2e38feb125a24d40938133247e23ac9aa929b12363c1aa65c2712075531e1d582baa96f09f4a2a92c5261a52dc3814949a1d2005413e917f129242eaa5bd0bb0eb21fcaa4ec08f1ad635a485d5441811e3f2a9aac08f1ec548ee874801522ad46861d5914d84e20aea855c17310e53a9603c8ea49d2f223c8554e8186de225c1b44d3588b6227a557c459155d1be63e7920285bf4d5437c82df07fe3a025f9c1d122ad1be68b986f892e301e474b46f9a6aa46849aa82df07fe3a0403c8bf305be0fcc34a93551a6a1be41f6843b1d2e25c438686bd125a) (q (ReplayFast.packedGroup 6 0x380c08991c51c09060e04c86ed0052031411e808f07de10bc22a8cf519ee45bc9cd8e050d2a1c3c9aa85b50baa17941e49153118e22fc46189351282232c47386b928fe11d425c858729de1ff423381830afa456c0c2826500e60aec024949ca307119c932516f811e373437683ef085e11541da8dff23c222fc46188cb11ce51fc25c916f1c0a1c3ca7084751bc2161c2ca851f030249d28b7d39b018940d605692208ddb026404780c51bf233d46e68cf707ee1bb470186050e2a24cc46688d3119e24bc42f894111ce39dc70286950866536ca4082650b0e40d46ff84a52247110c8b7803b269616d42ed86b9223f454c94c50358b2a119c03a8159030246ac6f04e77a3be12947628dfe8ddb45c46fc41d58bce4d0a062c1d5018a0f0437681191ab2022c68746ed8132023c062842f008646cc7018cf71b9a33d41f7803508aa0ed481a8e050d2a1c3c80488bf118609c446588e728fe11d425c85872206378403180a128fa4c044138e010a0a074423381830af6093c12894171cee1f04214841f0dd940d621780432366380ca3a8dcd07de4e146ff44fd888e13f2062c0c503ab0754793808b1c1d075604780991be9031655b80c507ee026404790350132023c67b8cf507ee11541da840903aa381434a870f086609c488f8dff088612949a1912307a6174c6f0800d294e018c70094d129dd447e1fb83b51d8a238ca7091031bc140d670186050e2a08bc9cf89331c0a234c4678445105a239c32c85b51d8a37fc252952f07b13b16218929a83ab33dc67a945082ff1454a1140c5804e010c55b83b5018a3b0c6fe805f03aa097c0bf8f432a3e51b47a081d11dfe4a8c49941d59bfa35646ab8ec303aa3cf48c48843107a24d446589331e82514437c8f429267010c9f341d580be3b0c0138043076a110c25281d51e820fe49cf911f1e8623343ef941f1dfe0d26050800903a2547a0eac4a508863b0c204934328660f4c2da8f43001e1a543868ec5025e0d2477f417f84be46bc7a140c5804e2adc22a808b1a1e342c6eb80f9106e3924204817f1c8a04dca288e4b087a24cc13881d5121a242449a884f2a9e16d40f480c5156907563e78271087a14a40ea85091c8e37ac233818125412ad61e883d7083e460a499cd0b1a1e5144725843d026e1be43e78933201614a40ea85091c8e463c6f5434984e252ea0bfc4091bae342c68786d7088612949a183d30bc6174c0069153294e391c3f2859102ba37ac0a7941f024640d488293b7210e0d241ae817f09063f5426e8ab482bb0574919850d2a31537e35091fea2070d2c9bf824f084a440aa53d24324424edaa28c4450bbe1cd493cd2792867111420493578bbe0f42950c34b26ae01da8c6c0991bf1439e6c18118956f2adc798808f1bf12ade04580991c592ad655a8ab303c62ada3e9c8d1122a15a2062c48501890466aa5803521ce04643e983f300864a847258dfd2a1639148d98e490e6a09c4a37951f28da0cfc00c8015001e37ac0969327117e3fb48c6947102b25144723532787924c9c2da835f0d994c9e1e483c70b6a1214a6f86cca543010c21d91b32542022c7a090b78e6a09c4a37951f002a42dc03952a181163d0a85bc2c106b250da3e9c1192a96439c3e94ead87e6170c302822f254250ca3e9c043006a4fe43e98d571bfa10ec8d981e11e811f4e1f9808b28ea39242e18605045e50cc469882d09431c4c32c41e18e6a111c1f9951f0d42522400c81db0da216d42ee87d307924c9c3af88bf0942120c46584b928fd0466aa590e729fe0fcc9fc81191d8637f479e805f0876123409d90b703c251b40508efe8233010c1f9808b1bae342ca858e4524aa40dc8d984671bd6392428f81810e6a3ab448d8183225e04647ea94a6a9ff552c873804327f255346fe843b236651d4a7f55538932507aaa6c0350116375c07c86a1106e4efc39a8e48a7f33d0c0458e4aa1cf552c873954ca2830294a6b50e7aa96450421c83b507e600fc80488bf21ce391413890031bd6018c2848ffca1cf0fcc80488bf119651fc25c803f08721a541da86d702ea37ac03189671ffa391c28284670b364a442bd93f921cd554695083e0a7df010c22a93ee8df310f437c5141aa9645041f9803f1bf9044e0899010aa9f1f3c9e85141a28255361f9803f1c1d45068a08dd728d70fcc01f5141806a0fcc02180f9007e402468588c910760174114946b04e245348a08073074e48c2a35c03f08721a5422a83b5084a119c72391cf28d637aaaa5d5491e614e7e302870b07f208bc2e092a1273d20de1fc8043045e20dc88f5549811638b2aa3c3250465448e28c814f22455516906934890f721ec35e554388ce4d8aaa0c16f00e2108c092553d888210cc716552590ca24627b2c3f52a4927864f081e713d500b60168dd30062382a016c02d00563b2a7afcf5f1eca0fc47ae4f5f87de0fec7af4fbb9f763f341f88fb49f770fbc1fd8fba8307119c0c154dd806a5372a97c00f2a3d33c66798cf10625547e13891f8aa33217c489856ca817170ca05550f9c02141c6ff45958b2a162470052559bfa375c72392551c89542e21784371c8953ce227844d1cb553be23a85992a52380280cc7292a51358e0b790189ac335846b18312a9d71f7c223941f09ca13f2a58c9410dc5357e6af80931b4113f63ef84fca76f) (ReplayFast.packedGroup 6 0x4a462d683e6a4eb16d436651eb8772002c8f552698d421aa42f95265a6ce002c92352638302160292ac33f229148ce21f94a08b63087c2d88626a42303749c1935ca40b19cc3d442dd863602e416e51cf8f22169ca7351a996922d144018b32a31f463c8d48c5f101233328d4c807103e31c28c7c81b10322004631516f806e0b9c104429b85362e2414a8b9685370a6c1518be2a2b31a742d9512f89aa13ac1f250f380e60e5c0384ec7a1e63b1c70150f3a1e6394409a8ef4a1e704dc09c8dda8f671ecc1a14b9988c65252076c48101da02ba5c9cb9905620a7c5c94b9997320a745d250e799ea3602168c2d305a2093a81bcd1d0d5a33d469bc7590ea20b4416783ab1a6e05543f0836a9a3b023c68e50038096118c1f34d1d927234727a1c153020e4842793c09b19f9362e49c8d8a9afb101c6be4f138fbe4eca6bec61b0d1d34a66be8d0d1a511f360a487cc9cef1a6c22392aa9a6f0b441678d369ae311142ef840507a934de1d5836885ab0b4416a95409a1b0b4c16892049a1311142ef86ca99eb02640478cf490f30b4c168887892730b4c16892ea92371114202935691ab10242f948cf8bfa21d613e84690d361cc438048258a3e44ba3e6c51928cd195e21f843b1f2d18360958f128c170ff401f45af814a0d3ca6b450f880a143a2cac03b248d154e2d786248a5324e4482450f8bce45ba1a8c09906a1128609b8e2e86a303148bd808b1c71046643f82d8821310e4a9e40c582320d44287808f021203147a0860507f224cc469882d0a523d0c22291d3246616d4793822f094114a66ac8d5700be4e7c22093ef1e4e182c2a98f3c8a1f0d4408c8109018a37f467a8cf71c060fdc49988cf11ce143c7028433273e52046fa85531bfe14a42ca93ef21e6018c6f0450f9c0624cc46788e711a620b46fe871507ee111473b91d31bea16d41178f6486a3143c047850f0046017c08c8109018a0ed46ab8d5904e246bc8b88f431e4e110412f835120063cf477f860b02663ff4972460b8a0e142479f90f31dfd143e08c8109018a0ed46fe8cf519ee0fdc13891af1c0a10cc1a890031bfe3784a7088e325350786222926a8233042408c81e1011e380c6fc86050e2a044c2178fb91c0a47146fa41e182320424062850f03c2023c1fb8e051bf237fc39a8029085e51bca8f8019001e4c9c46188e7253514a66ff950f0a1243cc6f041e18a1e046408480c5011e33d467b8e051bf200a421781e08a1f04641fb8109018a0ed428782711cd2400c0478df91bfe37d46f0900929c222fa287c11907ee042406281570a1e05d47348529007e097c792452984e210cc387869508aa37e46f080631bea40242e384b3118e230c282850d126a239c70086b908ea119c3e3858700e6498c2a7450f8e1e1a540478df9005253748ac8df50b6a08f49ec4119821237f479883f3007e3d0c8e281091ab2046479344b388aa0ed49dd4109813204220f7c039095a10241eb41839ae2238a084c50f018a04240c1808b03dd128ea5888d283df11148d791d30bda16d401c8e491c1e547c4998027045e00640e888cd106e21d407b81ef05ae49a20c1d1c503050426045850f018a11541da8d0f1a1638b472582710d2a0424707939f1c92400c6f5806306a2391421e812d0a12227c482852886a300e40ab90d9096643b422186750ba6178c33e9153057a15441b193b7014e035a084c039077209c46858d0f03ae40ec8b8824f083e10ac3558e4923a60cfc2f789330946029c24188cd07a6007c42f8049008e540408484e10626391c0688351024e51c46f545d5884615422a9c2e702ae436425990ed0886034c2ed84f32639144620490d88a1f02641e080c50a1e47140458e4b0226534c11e8e488a1f022c68781191c1d12ee21d950a846f10c42a988e5254d06a625285488307439c7ab40f9a36e24ca062c1830cae06a472483f91bae37f407c8025008624cc46a883b00ba08a40628237238a392a11bce4907f2181436b86ad0d2a1c2c88982650e6e0afa0d4c1830cae375c01280431bfa03e46858d0d1a12343c06284550c5a34dc8c78e4b03aa38b41f99335206e16d42ea85e50792454c46388bf119224d448b88cb10760f84a3f805d0c1612e411b81270252069c0d48deb12364954723875f0e1a1f949e8882509761eac3e694f4846f0fcc01283c9117e232ca3f84b908aa0f84305860d01f2010c464883b00ba23144288fed1a1a34240ee828f239e391c2cd929102b206046f580a1235202f405f85110a1e1dd411b51cf804a0fcc22a83c9117e232ca3f84b91a1e342c8a98695076a473c6f592550ebe09c40eb8353049d49560569476846f0c6411b5037a6aa031269bc0c5047a060c32b8dd71bfa391469b8e2d07e6495481b8deb0a3e246ca31912f001600541ad82009a6f45c406246ed90be452232bc6ed030603141ed8657295600fc8e293f88caf1bb40c180c524ca022c22a8f311e8218141fc8933119a234c4978941105a49ec7a1869508821c2c371915f0b6a34dc3fc8656a2bf00ec8af52658dda060c06292650116110434a805f1e823cf430283f90e164fbc889850904ca530477f5265830603140459233a38a3d0a8c7c5e125251bb637680c503060fcc01f939b27f145be01d844307a91bb604580c5030645c47984183818a1bb404781830132))))) (q (q (q (ReplayFast.packedGroup 6 0x3bf47615567825a04cc701404986c655a4a26836106aa0cb4ab780c9018e55b4aa080492acd55b6a26956caae338941178e08aadf513408681b72adb516480d556b9bb23ba404a8ed6aacf0c1c1879566aad3106c21486d2aacf4b2403955659c42558e0498f7aaac311141ec5459809201c22c0d44d2a9e51642c04b3f83860eba591cb3f164614ac598526f8836085259ec42904290d161c08344967701d480d49a5934a007a4cfc99f003d2b6e56d926f16792b6e59d8adb0c622b7259dc63f0c962ceaaafd55f011a023c796555f9bee026c6fe555d9642203c593555b8eca1dc459355598ece1db45a55539852254e2658c80f0ffa2d325e7ccb1179d481e564806b15f932c6658864d240d32c659e865515b532be2468cae979f2f3c58b494b966a2cc43258ad88c73252c31c45d588321752656ccad0a5a14bc6584cad995a14cc6615557811a555604d8e44976b2ed42998bc6aa9f106420e85809af734540468d7aaa9b06dc1c6818aaa970e2c1108882aa8306dc64a553d96962bcc57f81e52a71540e02784612a053e4e7c9880d0ff22d22a9dc0c7021954e6107895a9bf7381c0628dfaaa6740cca97c085010237f29f2cae300b22c725d6d3e5024606dc5d68c94962b2c5458d880f163953b620f94ec959f016456752b1883e094a94acb1f0ff22c6a8d4c3fd1c913e4e5a38b4b10022d3a64bd1a9192e204c3fd8b38992f2d2c40c8b3696232c4458e852b16292f4e21683bf1d292ebea568f9307ee3e6a5d6c423292d2d0e64b8baf175a18f432a8bd296832d0c5a08add0c6e2b7a5a0c65116812d0e5708b450c762d0a853c6d129324a5264ac38d19293cde1e990d9083210748534e9589061f143af4d5d8772335636385f099a70f948344cd18f2e0e3c4414c9f87161e641118882992f2ebc5d68cd90c822f6264ac225030d252e4a58645193e190c64e4c938b6a54bc6ae4bd59d2a3cda043ce051c96021c6e34bcf95aa192c58d4bcba5622f2c319864d0c922f525e5cbcb0c7a19045e74bcb979619546694639992618e4668864f19a518e631e863919a9324e64b8c930c6e3252322c6450c923362937cb430c6a2b82112d26f0239087e10f8224aa5f192c32189d89abb276c54c8647151534ce299852f14b90896112940482370764024811a965f45a470180991c912b3667b83511a492b166ae8d1500f634ca2b0cac50ac22cac2b38b388ac315842af8b2e958b2b1c562855d15994cbe024827500dd3a1e7438bcda65e02545e64e879c363dbc03f8e869eef54bc7bb870f1edd54be39387111f3d54b6024806eaa4b10f42208e2eaa43012480d551980de406a307c6dd0c1d2bae5768af30a562baaa8ac32d021950160649404842b086410a4383914a0e0aa5fc433297d543e7fe892caa171f3c886521989922544439817d24311b6636c83e0aa0310ec1e454ff886e4a2a90cd219244653d6944907e878b228493e889f126a22fc35c852b07894fde13993f6842b085400f51eb8f7a1fba2a9c45f26ce100c8f5804f0aa646729ecc217051949b601d81d7207649b420f86a90bde4c4c3af8789041122264448268807f0ffc01f500588d24012945c13127b107c620f928a81d7419c1cd8189031e451c075812283d71a84129400183e200040f554ef8b8e17047d04e8581023a12795cf2b1e69539e3ad87550a494f4e19393d2a9bb1d2c3aa85f8a9b703942bb818a9e57536c79585c31e6d536e2df85c11e49535e32694d183ce4b52a66c30705f2090a573d25f251d2ac6264845f020e167ca808407249e2b9c8ce8501095e185c3d3875f2446147455854bb8d3611948ff4d71807235c29bed06d0a0542ae2cf851f215515ae8d595250ad540e60508033025e40e49be525b883a3f8e1dc925b24710a2e1458fe2a96311f423d8122a1eb1c1c00a906721e940963c284b70eb64092126c66b04994b96167832b0625303e1c681bb031d2d964048cce96bb2d746048b5f0ace30625aecc0f16ba15745b24c0f8abe15846074cdf98d6337c9728c6ca957121429a54a7845608c496a54a5886e54ea635c7e318d54a6e402929aa94710f4aa754a1876a5482a4ec4372a59525621b9532a8fb1c9ca6652a788624a9a902ccf529452e66a498b989ff310dc7fc47b3866a481216ec77505b90e0e1c187b28caf10d432b492b82fa24aa8c9c04b232550a63539428a30310dc8c04d5799ea355a6d1cd1d1b4545de22c9176a333018c8cc43cd87720f328bac45922e94e2e22c938aa4b3115492c54778f7a10b241bc027106d161626e8584a8eb00e408384ad20e951c62348289258a4752a33c70f29b53ff61da8ffca8c70f244858538a84722f40058d70a7f3109436553e78bb646fa9ecc0331ae946263e794a4a01f04ec8079188a7774eec7d4872b1ee94eee392871f1ee54eb603e8e62a7374eb487b935d8e16181434a84550dc94d5e1ab8254a6ab1bd41cc87f09ed7096412e8f6aa66b4a8c9d15327a5ca337c637d2e5264d31ae6378cdf25ca31aa637c80110121fec6375327902a3392972c81b100a4b92635c8010ff231aa972c81119c54a6e3fc880318c13a0617c83a307223a0270ad29b1c294a8e12f825d1e994a869d18e1b04b6382a94dc5bf0b86385a94cc2b52a2946f621b91bc8b5f148c2d75293a07a054c7a183632a71) (ReplayFast.packedGroup 6 0xa5456b821718622be214dc38312a508961128edf026a3cca112c13902763afa03dc07b03860cb4086829b00f6085406483d70386161c26e8b5d05ce031c024836106aa0e843a48225011601e47398e751cf639ac12f91888e930e84063804906c20d5419682cf269e2bac441808b1aa63584a358d54853701ec0e181f306c20d5419682cf0536031c73c8adb0c8a0e8457588828c8b2f4cab18f2e853701ec0fcc1c32a29024e4aa87a080f70d8c03d829b0126307460d880f1821024e1b1807b053608540498bf717f6203c5fc409386c20d8c03d8ac5053608540f9832d0c8a0f0c0fc83ab175a3ccc0498f9683f307cc23781f88c8b3004602880f180511be10a832d07ae0f4400580c90832043480d81b700e107e67b880951f2d01ee14d821500920d841aa8363065a0b3c03d8b2300ca2c440fc83d716420f0c23783a10e922f3c31982b91fca19123a4c28f00ca2c8c9d186b70d622cbc5a3446f80ca2c841e183d70e9211ba597d55b05720adca9e8ad69643557459447498e9209746b7913726ea325c87247499eea02547ce446f8e92019423783c325463d6a237cb21165211bc35b8f668e93019412c825f1eea0f0c590846f1f0107e610a8355001e03240fc81dd007a4eac1e841f981920d841b1807b042a0a6c1aa832d0236003c005806516220b3c0fc82eb049e09543a4838b193e450c212841f11060f9c1e88e871ebe085c34641f9962207e410cc05915ad01ee0f9832d00f603244a5811b8756043203dc1f30092086412c825f1b5e3e1c1d583a11e96220c03d826d02363a9a10cc1f300920d5419682cf04322f2c0468d79165e44dc9ba8c978d4e0e2c10b914305192f2e5e58f50975b3a541eb4b9b9dee4f6c790429b853641b25aec08b2abd0a6e27184f50f2a07cc024836106c62e6c1738107175a0e341c7838b074253342bf808f16ba019414d85611ef92d762bf8ac516ba2f4c7c24bad818e0d841aa832d059e0ebc4418aeb22d12e6e10a877d09ea1e540f9836106c60cb4167810d05d60eac1d1820b12962b1456b806500b22c424a5c08d1735085627b821512962c9e1d5832d021a031c1d0836106aa0b3ca998aeb110633dc04c8d0e929708541d5832d021a0b9c063836306c213cc7818b23158a0e841aa82cf00ca45a45758cd11106252c5938ad703ca35ac04c8d4e964f1a0c64b494b8492252a575c30f175a2bac997494b96462b5c0f292d50c96252c593852b16953ca60f292d49e0708541b083a1075607cc1aa832d059e04340638adb11062eb4575932f1cf237fc0408dc09cf3022c03c8e7895d755040c58467292d08661d5832d021a0b9c0f98f290116384210acaeb03e601241b0835506c60cb41678215036e0e8caab84f3158a0a8c56b82191e06408478fc21726e930c66188c350a5a30ca618c5330a5e30c2781c4090416406c04f8d83012a340a10cc243042e0864a8c421595d613cc0f9836106c60cb4781810d018e0b9c5e98ac505520a541518ad70486085c9a3821497a7025c0468dfe95d713cc0f9836106c62f4c78f8b2315d60cb408682e71e46022c7044aeb86c20d8c5628f0306aa0cb40ee81e515ae54ec5754f1faaca3cba781c32d1d2b03240864bd389e607cc024836106c60cb41678bd31abf3dec659c08f1c412f4e5628b23176e1f3c3588cad17a6102439f8cc7168e14b46594cad813e406a5e9cd6f1ede164c9918cc728e21cea5dbcf811757023c7134b9b811e3dea597cf8704be43947a84b23995a2c8a110cbab03b208841274aeb848608645d5421593fe0852562caeb165e2b1460b4b2f8a6614bc6004ad797362cbc297852b15ad2e6e5db8bc70a5a2b8a14dcbcb052a0a8c14d8ad10a5e2e6a5e5cf6b1ca6096c7084bb5a28216bc8fa4bab83b24e9c12a4b2f976a2b62562c52d18091a46213801e8c331a447f286868bab3cd409a8ee083e70d8c1b081f3038613a42ea94ed00920d5419682cf021a13cc06382e705d2053427a84dd0b3655345628619075e0c2c1c7838b00ea2f2c5e9873f17562cba5e9c6910d1a185439d4bcba2a63a5230cc2cf065a07cc0e1836306c213a42ea84f3021a031c17390ed09ea13742cd8355029a553456282e929da01241d08bcb0d221a3488592b71106087c30c84271d292f2e1b1836103e6070c27485d5065a13cc0868355029a13d42cd954d059e031c17384dd158a0e8417494ed1abe0c3c9978b2f17962eac10f92b70836109c5e94d5f91061e645e58d5e958b16041d082b905663f94343863900ea2cba2c0d4cd075d07ce1b0835506c60cb4167854d0d86032c086849909ae0eac0db83a3296a02bc2c081f303f23f945628cd111062cf62bf956c958b0c3c59e926f0b663c022c0d13107560d841b18ac50a9e10642c04ac588461606038901a88fb3c7c23e8def02723c0a23ed5671e3d03b607680af08fa13e2024c04919a20d8c1b08ac503860eac0db83a30b02220c3cd956d9af615846adcb5d00ca33fc04d8d0e96770e2ca084adb9ab6022c6884ac5865a0d8ca268ac5075e0e341c58b3a8b0b16142d14ac5865a043406580c92ac20124668836328b61b34a26836107421cd415c888320da1e6c3cc8d5f17962b6c279840b21de524c0c78ac516ba0194a994d5f9abe3462024c36300921b341aa82b703d5525e18794969dfb)) (q (ReplayFast.packedGroup 6 0x137427981f9019213a42d282e700921e1c1aa83af21860e3479b94110b0911f61dc841b0da217e214dc0af038613a403d804906c20d541b1832d0d1e2d0c086878705ce09a488a85f284d352648a0847d043b53b49df40af838601ec024836106aa0d8c19682cf04d20e2c2d283af05362d2c4d58b450ff62d343cb8cd112b24154aa5913d043a445c3f894050eae415c0579234853709a41b1836100f6070c196838b075e16947c9826d19a109a61b0826915a20a6c2798af68537070c274836115f201ec57e836315fe1d8c42c895511de254c822832d021a13740588afb08ee12541f98963158225643fc8b0084d3125c0e1807b06c20d541b1832d052a0a6c5a58b0915c20dfc827820f1156222c1348069240e54ecaa0429b86c60d541b0807b09d21d2443684f3053521b63a4836306c22b8c3fc8ae48e930d8c1b08497065a0d5414a8cd109ba256410684f30e922b8c5698abf06fe413c03588ab111609a23a4c78d064a016414a8b0515862c4c164837f00d60384444429b8e922c2c5948b1d169e556414d88588e934a543b187f9161a2164a04904e892f0d8424b8acf09e62ba22d2c38b056e0eba24bc363092e2e3c279805917f5125e03d8497171a01ec279805917f1125e1aa8497170601642798be6892f169424b832d0f621d245c5886d0ff22e42436c1c309ba25648618b8716a20adc070811107020d145c088ad032e01ac43881668e931ec4164878d0eda0c943a48381068a22a44ab87f910b221b466884dd041a226c07084f317e921b62798bfc90b30c9432a87a08e9321643fc874890b30cb44ac805909e62d623a4c4f300b22ff22d2c4e900f60d545c28c0317d20c943d885a50ff2301a2d2c4e906aa2fa4164807b18061e341968cd109ba25641068bff16b60e041a280e12971125e274807b10b21d24196807b038613a442c886d10de13744ac880d0eda01ec0248355065a2fb460582c90f621e4c23b8b61068a22a445788b111ba25ac2d287d10d5a04343c380b105ce125c1e085f892b30e3c0e185770fe655342d7810c90df01ec40687fb184d216603d8363171e309442c8801185121661b181c309d2301403d8c250ece194419289f1065a1e5c66884dd181a1e844a9810d09e6249406480c7043e2fec1c38c1f10b22f92436c5330e932034601460d8bee4f8c1e942f198620bc22b0cf3b0c1a38ea03dc04909ee01ec06482e70196138c1aa80c70ac24ac41b187870f661e541aa82cf214e0f4c2c2d1150bf11586167836300921e1c3ca87b300f6032c06382e709c60d04064832d070d12868b49532870f0e2caa592c886830ee41df841b214e17e203dc32d00f60432187c0332302123494242f1964a2ccc2958b46844b08946fc84a11ba504de4ac81371bda37640948dfe80f71e540db83a300f6220a105ce4507fa38ba0f9c7bf2001046e6f38e2f0262374a03dc3ab203609fca96404980f613bc03d80cb065a046c03d86c3019601241b0835506c60cb40f9810d09d213b426b81b70746082c17682f106822cc459b86b7061e39640468f8886832c5402c834104ca4dd21a0c341101e32c45708afd042e33421a0cb4b15c62bfc401821719a22d3a187c6f3226d0bc61b085550ac21bec668828920350bb65768af3101e2bc2105c193041614bc176820d05e22d7c5f58c09182a04441c082c90f621e4c0708345115222b444d8871064a059c5c4806b042e2f8a178c52f00ca0bcc15182a905e10bce3e78e2685e30c3c80d95272a5a1cec10b8bc285db3344441857f1ab635ea105c2cf05da305c6618c8f16ea32dc66580650eca19241058cd1110615fc66785671af5082e0ee830f041a0bc4712895b04162f1a178c2a3052a2f1c10b8c3485db0bb417881330262164c6eb42ed85da0bcc1c08387070a31146288c491896314c616931119a2327c4a98217189a24945d083dd27010bce17982ed16f22dfc5b68b6916e24c44324837f12a62d9c4928c9f20822dea178c2cf0b0a2de45bf8b6d16d22dc417888a906810bc64ab88fd26220bc4192858b16ae130c7f283dd16f516161678585188a31446248c4b01c2157c0b4886f12ae23f498892bd064a0f745d08fe5189916162378cc11972320c1a088a9115a255c438931105e2162c0b4446f81c2157c23744bf8abe04441c080e108df05a4437886d11fa229c25f8745068907ce59081f312950a1656d8b10842b0e341c78584813b0a145d7407b8e922cbc23780c9042a0f5c03d8049164e2c5c70d809d1c592c5ea998b27013d1d26597846f01920d843a4821507ae0b9c03d804906c637e45918dfd07fa2c5c63b853319312cbe083846e964738146fc85c71be91d26237807b03e6041c72280991bfd11be196846f021904de09b90731b9904de09b812d1b9511be3a4807b06c20d541b1832d03860eac0db83a3165e2b1459186b708de2f3c12d82a3052a2b5c6008d031c163c7c4414c0187460b3c2df8c0119de376c1058dce98030e8c1b08363091a2ca46198131042e220c678953f19f52f3e70d8dd10b8e12347048b292a7e2eb60988de4965f0eac03d8b2183e62baeaaa8e208e9301ec0f9804906c20d8ca8a81c3075611bc3a48ac51ca51d261d183ab06c20d8c3a44adb95b614cc2968c8e95b731fc2978c748e9334847298e351bba389c441848d0546) (q (ReplayFast.packedGroup 6 0x1dac3d785a90e8d22f648388d7252e14e2322c5070c890f161d98431078922be21e87cf21c2542a455c7b10689090e19882170485222eaaf8b5d0132387a2c1c5e70812160a444c25104a6076c1a691be90bb452442e918090f31aac1a6913690df17ec80a91f890db11fc9c64859869609540ed8bb48fef1a84222943903ae17b401d945e8eb3013c31083e68eaf10c489484748ea737840478efe8e93010c8d94745887646ca3a0c02f0266142497146918e425074808464580c234d2320c2c706f63fdc27045f386461d9c0ce92b50b0b41ac8594581866a1ea22bcc76708ee251a276c39729a913863b782d8897f0b7483592b2892b14742bd446f8e821d1424943a18efa0cbc17540f381e64ca21c3c9211125067e06e819f25650d068f590870da10cb631686d70e261f948438ca719ba18f43208ce1217e2f72187c451089e3722178c3f302d90b5616a82f0860b0fcc1f042f38d2a117447042d585e60b549028d0a85e740dc07642f19272368a16ac21901da360416f8d0a843303b410c8051011e416a10cc2ed01d901460288d0a82bb1f940ae405180a234148bd821880a3086402883f7007633e4005844b076a34742198cf501e21d64181830105ee0c1487482d52502348c3fb8cf11a264e7c387869500c6143468b88d724fa2334204931525ad01461dc82ed21be0f6c181830500a10bb613882d085a731ac9938c72850b06ec03840f181da03c411082d32a3e368a078c0ed044203c414280ed0d5a34da14dc4670b3a05ec87e42959b02023c680428586a2355a130c63529a1088610c905c81e303c40fccda7011e348a078c0f103f221e46b94219810a023c67441f983f2347435688790e7d07e636b873301e235cc0428d2881e3026c0418d0d1a5903b60768cfd011e35ca076c0ed012a3c9a076c08d1a1503262bc839b01e21fcc3ab84ce818f22f400584052346107c35283d307aa11e48b040af870a0374832407b8e021fc2024c0ed164e03b41968121021a0b9c06380cb019202bc03d804907421e1c1aa822103f21e6c3a984f904321ab446a85f88433022c03c8d6128de349a076c361065a048408680c905ce031c06580ed015e01241b18219158a09840fc8d51011633fa130c2a3052a0aa456b8243048e085c33b82f0843319145e98e2083f31e1c1aa82cf0442220c1c59411222a094c0fc85f903ef107c355923882430eac07680af00920d841b181072782048426b84e104322bac0fb8284843301249e083ab01da02bc03d836106c60e1c4a58219162907de10c8aea82cf50243d0412182ce012408393c1065a415c0db83ab01da02bc03d836106aa0d8c07b812103ee2b64570880f15c507de0ee82d703ee0d0414d82a305da55744a587cf0a562cac59a8b070f26038419287f905920e0459c8cd1041a226c443826085db2cdc5a58b0b16522cb4401878d064a03849b08b4f12063344106938283ef16d417682a31ba238841878e1b23be179c5db82f31c3e1cfc3918b4682434f0482b83ab03260d841aa836303ee04841c3c3ab06c20d8c0328341958a252a090c2cf02420a8c5629554824333fc6e88e210262379408e9117024202b47118523245e162c9c68e1b05e632ba0fbcad7092a12fc0328aea82cf0124196810720ae4f040db83ab032603b4057807b0f0e0d841aa8363059e13b40fb8341070e11bc088816688df2d4c5ab880f16a9059e1c0846f17762f1c07087b1068a22b4438904b02cd11be1c0846f1782203c5df44bf97122e1c25f8b50870f160419285850be619543488b6302220e1a348c7b1101e1d8c5af87a128120d122f9cb5917ee12fc5fa45858546019467f8dd11c4204c46f294b1024212dc29193e68b03160415180651c420164646852f1951160660a8c0b097e2d821c3cc17181a0e1c5b143418682016424acb9d173e203c5d043419882310c4078c4485372b2c564880f158d07de58a93e503ee016457041f780b2203c56c40ed815e01ec024878706c20d541b1832d0a9a1b0c06581f703fe043427684d7075606dc1d194b501da0a6c348821524690a6e1a0829a870f0e0423743418f2e2cf214dd521110509a61348ae11636194c5a2426984d22b543278ade84d319543288b18842b0ef41dc841b0a9e12da0fcd26904a505363e29110815f085402480af2782031c064832d09e607ec0e184e90b020534937823907a617d20a6c32d015e0b3c02481fb038616041d08fe505664f0406484dd06aa13cc10f814d042a13a43c38cd111061bfc3a985f91e6e061c1348acc829b05340fc85a2842b0d8c1b081c309d20cb402480af03f6087c10e9499286e4f0406380c9053649bc10a8883075e2c9c134c08b04d10a6e1b181c3065a012405781fb043e50ba134c08f1ab1087e15c8677075e0c1c12241f98a3e4502057c32d038607e408684f305ce032405781c309d201ec024878706c20d541b1832d04d2087c1d7838d071e0e2c14d85ad068217e426e8f368683012419681c306c60d541b0878700f613a405782e704d2087c59d83ae84d31e643a99203168609a42f9421f818e0b3c196836300921e1c27482e707421374064888306820e1c10f829a83f3125427981f90192031c1aa82210742032419681c309d2169417380490f0e0d544418753092e4ac41e94497a39a17e224ac1c3065a) (ReplayFast.packedGroup 6 0x50a121c76f03c60b6443f829083630d54623414382862ae20cdc31b016a1dbc4a24121824203a455c80af075606c458f81c103660d946488b6f19562ff42958c8109aa32142bf855f0336329c15484731ef906c60d88c3b0242064c0748ab9016a090c648852d19021354642858b2595090e18d84e709b632046428775033e41ac56741b182420d8c6558361163e14bc2998c9109ce3202090c0e9157202bc0908ca7033743140a1c055176504860748ab9028607040d98c9116de11cc0cd8361187602e464084d5190a15fc2af8fbf0a8e04820cdc14303823244239819b02a23ba20cdc15502870eac0578581028611cc64884e71902136c6428b1f01d22ae405b819b195616841b180d317fa0aa476b4143963e02bc2c080e91572050c64884e709b616846408c85016e3ba4069819b06c632aa0cdc0e915721db49a888ed11e624944908055176619ec3378c9b19421abc7ed93d703ba30bc1598242828703a455c814302422c7c1b18c3b016a0eac76a82a917f9050e0748b1f03262ae4058812106c630ec069831b09aa321406f80fd10aa219c0a1806517f904864098caa81d303a40db8b6f037a2c7c27a8c9109c613bc0818c85190204849b08c3b11f623bc9a940e989ea32440d88c3b06c2012458f80e501d22dbc2bf8c850abe066c2778c8106c614b42a68f4683630cec5d98319036213d464884ef09c63204642877505b6225447a935326a22c7c295836519550cee05790c5194e13d464883350b0213bc84d866f09c6320464d8ca1190a0cec1d782b3047a30bc37f8bfd0dba11cc0f48f6886770e2c1c68c2f16de23fc9eb41b189de320405d8b1f06ca320405d8b1f0eea13d465581b106322ecc6558c81192214ac19a835717fa311c3d8909b19361adc3e88965114a413c617820387160acc1d741b18362326c05787b3194e13d44098c908363320405785810eea06c45d986810cde329c65086af040607a45fe420385b20e1c7ed41b18162079c3ba833509c6043427a8c8501ca32445b7936105b220cc481419f81be4aca057c77b19021ddc0d8819f015e316a0cfc77d187606c455c877b190202e43d182c70ef2326c3bb8cab0e864aec44688951066411447a819f09b6205c64841b18f4606c419d8c5a83631dec640877d187606c45b7877719561e8c27a8c910a56138c64287610c8e4c9405d8b1f26c223ec453820308de30ba0d8c4f519221e943bc8c9b0efa30ec3bd8c810eee32ac0d8853118b60e340db83af0b520c645d982b91026329a2d4cfd717f914c63bd8c8103621df461d877919363f645fe41b181ca138c6428777195613d4648852b0f4a1df461d8761112a23d49a99351163e02c40d8810c88df0d5c59440af8f46080c617877d18760b1c3bc8c9b19561db455c80b906360b6c44688951066411441888f512d602bc0cf84db192214ac23787d10d6e2ff20cfcab90eda121452a8a57190a13ec3c9847701be253426093510b0e16a422985070ada14c490040afa08a1df461d831b0f460b1c3a68b0d033e328464884db190a1e4c4b180af07b608343134743a0da30ec323837b033a2ccc640877b09ce135485f8c91190a2ecc2af831b17fa078c150839f116e224447e874305b12cce8368c3b06361dd42c292b28c8f03740708ab909c63212101d06d18761e541c583350b021d443a6877b0ef232041018bb30566085c1d78313048a4a240c980db03ba12fc55c4203993630ec11481e70c8e080c96a46478c8e18d465392cf19410cee19d84f5212e324440b8caa9663113ca5f4b2f81be12fa596c7a10c5a1cfa595c77305b12ca68278c46964f07a461d4b25a1361b32148c291279d2c8e3bc87b2964312942a6413fa78e04fc43488ac963b488c1f54b1b8ef6160258cc79305ea24042614b179d6e04d46f64141827e04d40a04169822205a258ad23100ed2c4e18d93cc962302ec05b897c8253429409a8df90252379a586c791042602ba585c76921392c2606e9382960f4afc83c80fc8e071bf41118702960b11142f686ce9603322c5d4863b19112bfe22283d295fb16c431383bf003d2bee7d194ef1eb12be627d90c70a012bde3cd951289db085c2764af38a2e1edc2a84af1998a331c4088c5c95db12949d4422d845a502a575d1d5251252ca570c7e508b2128e30284a3126504d603c8ae1011e04d409787530162049c7388af115da16843ef93b315d6526c36190ea95e316846a68d4b1e362bb41d582df21d6072c5818f0b021645b486a8423292d2bb60468f0895d716846a68d4b15d63c6c16f8f0b088600ec2528ae90bb64d2a575c4470fbe47bca2d854e95d33c0498e8499276d2b8e3cd879907c52b8609d808f025e3c5256dc23921a92b668b093428b67110c28a851722c20f4425885b295af168428992188b67108c21591530c2e16cc00a83e695ab3334667881118c52b4e8a9849f22424b0a568c2fd05f2063a567c0bb05b52b3619b83390a0108763ef821c9597497ca5d4ac987b618149ce8cd88a4314849c64ac792b61b42000c2d700012b164ad956895870fcc5164ac1803a00441044abf89e228b24adc7d50fb644424acc5070f9e48724abc1d904fe47e24a5c4370da21b3c3e385b528c51b8610986e1129d05a61c090c102d221c643888ac91bb4bcc0b7801300dd23560a3941a8b53)))) (q (q (ReplayFast.packedGroup 6 0x178449c88ff0816117ca7b40f983fa004400585d90bc21b1436486c701f207cc14b846d05ee0c0c84b8b430e0a41a4216857107c911b63ea86c703fa03e40f982970dbe00349c688ff1686139c910429788f20a5c0f985ed0bc202742af83ff1b0201e423690031d1d157e1ff8e2c88f30a5c07c85870fbe00842f687c708f2157c7168e451c8e12ec246850726e5157e01b8dd688f3157c14b81f3006e17b423c8edc8abf0a5c0f980f90fbe07f42f685e10efe1b1c16a846d1686157c2c082c5011a3dea236c1fd001617642f086c708da0afc80d91e900e611a4311455f9686139c2c088dd058a12340468f6e852f023c14b446d8bb2178496682230abe41a214bc1f303fa17642f685e10efe1b1c14b8085013636ec70d82bf04fa0b14966858116850a5e0f9840108da10c43568d1d01f2161c01085b5079222fc46188cb11ce52043238e5b052e021404d94211b86233c7114647880210c42d4c44d203111b60f987df004217b42da808f1c9e38bc134c44d07f610bc1e488c311ce40620f9c0f90b0e1f7c01b85ed0bc21f1c2da846d04d2023c0f9426988da002c2f0826888db03e401b85ed0bc21f1c2da846d1c92161c21f8eed1f3604ec24692fd230111b63ef85e11f8107ce7288ddb1c66395c2838437091a4dc48c040f98fbe00dc00585ed0bc21f1c2da80f903e611b47248fc11dda3e6c7e3813b091a141c327446d9c9201e40458e9f25023d020f9c0f90fbe00dc010800b0bda17840f98269810a023c04c8dc52502380a0f9c7c7263e023c7288ddb1c66395c24683fd0eb903e60fe86c70d5a03e468e82690c8e07cc2af8401010a023c04d846d0b12388c3a18dc288db2c042d48223051211b23aec5070b124dca3a1c27d057d1b7e3cc87951685157e36286c90d8e45ac987855e852f07cc68a855f1c7907ce0f986c50d8e23fc14b464781f2100413480f903e607f42ec85e10efe1b1c323939d0b262c02323c647259a47a4236c2bf203509a607c87df03e607f401085d90bda17843bf86c704d211b42008647259a021404791e91b81191e5a18b010b022512236c5b508024e74580864708da18140478e5488db3274a10871508da23349308fa484d31ab407c8d1d0fbe07cc0fe80210bda1784362877f0d8e16d413485fd0f32157c2008927085e0f2445f88cb2842191e0478e3a84d32d0c37e858108d2215207cc7df03e61b14363826901f2191c37e84691d3601e4722464781f209a43ef80210bda16d42fe87991b2e3e5c25d88ff07fe0f247df88bf1196157c7d7845307c1157e36286c90e8645ac3dc938c81f309a43ef80210bb217b42f080f91f8a157c966903e8abf1f7c00589511f7e1dfc363832c81f316d47cb8e451f8a3ebc04e80f884d300dc2f682691dba09a423cc037004217642f086c50b6a375c1ff9501117e232c23c8ef112663b8c81d92cd00f2400c7324479806e375c69f81f30022002c2f086c50d921b1c23c842d0e061bf43238cd288f311a403c8e64852f119437e40f981f25402134c7df006e07f4008800b0bda178436286c90efe1b1c13484b708f611e421682970abe3e64716846700f23a3a2afc55f08d2119436f455f8b6a460445f88cb0abe4d3c2338fcb12663ec22afc55f12a21b7e723865380f23a722afc77f273a2ae45a14297852e1dfc0f981fd0bc21b1c2c5855e8c9f10dc97491808abf2ea46458c910ca232342c0880918a90a5e36480370efe17b43ef8269096e1d7423c81f303fa002c2ec85e10d8e259447f809d0e864d3c9668a570dbe157c329864f17122f145e48297172d157e55c855e8dbf1b7c56586551652157467084ef00b62af2594cab919792b2e5ee855d17791b7e329864f0dbe2f7c55cc58110a91b7e2ae8bbf170e2e5414bc5810dbe0a5c15e8f8294af51e47cc496587d202724a2c945194e202c62c4945928a18ec40f8c56928b207c5d148dd98f22e9c31d8c7a84d307f43638269091a0ffc16a8ba718f6237431d8c7920de1e540fe80110bc21b243bf86c714aa4e343db858112c909a60fe85ed0bc21dfc3638e2d027609a44a24a5580160034263848308460f924b2c46310a909a61b2858104d125162f681fd0d8e38b404682c51edd249e0478e2e91ff1e6400885d90bc21b143648705085a1edc28d938c91e714749c648dd974e31ec3288c7c914f3a7c03c8e4890ff06ec42a44f98f2a13e2436c08f1f35219e746816d1d251ece67680851a1d0a2e231840a83e70b5436481f303fa1764362877f0d8e0a2a0f9c7b50bb21b14364877f0f661fb416a81f28f6707f400586c720860e3c1cc943b0f652156162901a8517421c3da800b03e6408c1cd839905161ece15e901a8f4b0c1c313908a8e87002c23083e508fe486a0f9d2ad00221e5c3f881f32551191e3cd87b910d9183e565844507a916a63168c8720d22c022afcbc30caa33122a3c27111b914c670683f71c1d13b622a911c866f0cdc2764473826a2eb4710446f81722c4a1c3c3310572430a19dcacf03323a5a148c7790be106c650188111401050e28f846724c504863b387a081d303741bd9064815f02bc2c0862d024203a455c833517fa050c862909b0cde329c64d8ca1040630bc9eb81b1124e32ac447836318760c6c9ee41b18ed61ac410993d70c1e249c0f488a71876413c0d8414381d2) (ReplayFast.packedGroup 6 0x1c47434b51877e0eec54390ad13a92d3e2058a52969b27743ff89de8c872a4c3218a868f4b10a41df842107761e9259bc62d166e252c35683b910da2b2e6c5895a929710a4210930d1595194e329894b15312d2e3cb87b522212d1e1dc83bb08152d0e51d86311469138618b84e096832a343198a52967b023c70d4b3784c62cdc1dc8429003a09441438e869677294452987f914b12cde31682630e7906c60d889f4966b2b1c4ee4b33877e0ee400e801125a22ca63bc85f69603102c4e64acb87760efc31183b91afe36246c786050e262a4255cc01d002241b453ed09b0401259654c8a91129718fc4ec488793fe28044068a0290db10a420d86d085ef0bdc3a887a886b301e47164263929610a41dc842104c636241ac8d8f0e624c321acc3b9077635fc3cb879506221e642138421003618145498a970ff220143f28a95146e36141d5835906ca43c40628c9484c7252c214801d12ca098c976886c91032ae454a486d87720eec04e842908362594078895b0da60ee41df85f70ef21e1c1dd87310c46102c4f289cd14a22824525863f03c64b52131c4290836252c4b280f112b61b4c1dd83bf0e62188c14786ad0772007400881dd14fa4b444368acb081627944e68a511496098c108863f110e2204aa34acb87720eec04e486d87760efc311886c958f272c40889da95732a4c4088a3690db0ee41dd840b013a27345288a4b0c7e21b253ec3b90776426c15c8a7b8816027452bca2d14a22044529494b8e6a252c4b2c2d50a75252e214841b0da21e543cb89450f722a8c54c8805147125161ac887e924f109c20d84ef09ea15223aec75d153a2a644088a3891bb23745408a83101a29fa485c9ad135220344d548ff87720eec7cb83f71f21237646e8a9d10322a9246ec813101e2a62467ca4514a6204c52748bd8f722a8c4028a9890ff10a400e82548f731ee4404881b154d219e4338809102a2aa2433caa30ffe2a723dcca3f100228ea3d9c05b13191d763ae8a3d101a28ea3aec81b102a2a923a1c81b15011c1699d80708dbf10fc80685388d930cc410146c588360efc1de93b7283d194e31b863b13b5191e27989888ae31e0c103455f951227543288a8a8a7b1784562453b8852106c56345218f4e458a23cc2fd217911b66f58dd70262391219ec7230e323e320ffc443094a100c1e841fd8bc217b471985b503fe376c0fe8e5128721a849bd833f10ba37ba0fec5e11a32345c2f685eb0bb221e4888844722a64d0419e8e5f278640140fe433d8bda17642f093411a3217ac68b9153088e0cf472b81ff10f2376c22c846d1bde15942a493a90b0e0574701446d8bda17642f09341088e346468b88792aa64e3219ec5e1067a4e3c6f7433da8720cfc2f081ff1bb617b471985b5067a217470194431ca10cf62f08d191a2e16d42f681ff10f24e3428d8ddb1c660cf40ac815b1b8a119c262857d0b0e166c72891811216527219ec5e11a32345c2da85ed0bb207fc43c938d1bb638cc7fc8e51088e4d0424c924283ff17840ff8e03067a02046e2433d8bc207fc70191c5012e3892145c5e10bda46a471941ff8bc234640838d1703fe3894a91849d271a1f54a4f41ff8bc2026c72441fd9b8a4c8472441f39266375207cc08f1dd1008607c83ed0fbe00dc01085ed0bc21f1c0ff81fd1ca2376c719848d052e07cc72b41fd83fe03e43ef80370022008400585ed0bc21b1436486c70f8e16d40fe833d08da3b8423c828b01163cd223cc5e10bda42c2145c43f051601c4940842d02b205bc7d385051e1e443497391ec88db10fc1f69501118a023c04680792016219c145920b091a3bb219ec08f1f8107f63ef803703fa00342f086c7024e3b1c19e8dab1dea36b409a8521023e05bc752433d827650d40468ed8852f10dc283858b26e507fe14b833d0bda03e416a85e1081607f436381ff1c5a360c045808d00f23cc47b7846d1d1d07fe0f985ed01f20fb43ef81ff006e1b2436387c70e5211e229ac44d2a5111e604784788a431f5429044799ba638c4717844d0a0e163c21892a7187a29ec53e88e5120e22f405d8534867b07cc14b80f907da1f7c01b81fd00421b1c3e385b509760f2446188e7067a14f429d87290b262f0c11884788a7b12ec7238e451bae141c2c5848d26e511e623c853b8b52393a23cc729254e3b140428dc31c461d0c72d433d81f20fb42da80210fbe12ec1e488c5201607cc2f682d50bc20a5c01b81fd00221b1436486c70f8e0cf4047853b1f7e164479e8d990816023403c84788a7714f409d848d0a76482c283828b0ca514f62c58eea867b03e41f685b500421f7c25d83c9118a402c2f682d5052e00dc0fe80110bc21b1436486c70f8e023c20583ed067a3664045808d00f23cf423ccf7b1d3611b614591d723ed0cf619e894b0a7a1414283848d085a117c775433d80ca04ec6098efd0e5650d476a429781f21f7c0ff81fd0bda178436381f312720a5c20585a309e613c4a1a8799203647a47f4822321aa06ec19e4303826a3ac476f429781f21f7c01b800b001a17b42f0840b09ca13641f584230516120c14b83030faa4e343d981351a8e04cc69c4303824e00343ef81f30b4607f4363887f023d0a5e07c85e10bda1364005840b07d60a2c27887df03e6168c0fe86c71682070436381fd10a907ce07c800b0bda)) (q (ReplayFast.packedGroup 6 0x26a4213841b0772046c5ba854e975f004400d80cf01ae070c27788dc96e30d8c1558b71175e10a41dc801d13da094412a82b306aa0d5c4ec8bbb142626a40f180651c1515c600e80110efe15c25dec1e912d92eee11e9452975f098c1dc8baf16e200748ab4bb5802e43a42504baf975e1c8c3868f9e975f3e7438c8fac975b1abc4f54b71885200745b883af071609425b8c363066a0ccc194894508520ee400e8011003609541ab834b16e12ea64f88b9f93de20344f64965822206543a9436386c62d6c2d2832906660bfc13182ab173e2e9c078896513de2ea44f887f913e61bd439d4ba9877e0ee400883bd00360d949db8995019e08925d3c01708422e8e15b8b56973f0d8c00b8421066a16945abc07309410d8e13182ab06c619fc34083ab12ca271402c89e486c7098c1dc80f105560e9c1d5896516ea0d8a4b2c3b9085200740088b57226e0d54844820086c70e8c13183bf077200441de801b13de27a44ca8803101e27cc4f88797255a1ed41b193b7282a1f8408d878101ad252e06e84be8d8b1bd412b43a7885200749ab42ab84c60aac39f8429003a1b12155c429003a5114214801d26ae259446e894b084e006ca34890b173e048c08f81bb05560e9c54e8a990ff22a8c5d0c57720cd0e9e13183b9002e10849dd83a728ca1c7c5ea8e3485570ee41554b9f92ca242c46e887f06aa2d8a155c2ab1c652dd61428e8696c70ee459b8129823616840944b378022006c06784e901ad25962c08779066a425c836826308520ee400e80110412259459b8251056e2d5e99a92a0966f0ee42ee8a9d15120074008820908520ee435b8e351eb6278412c81e91eea271c591c2b304a1259683685810ef200740088209066a425c13183b913e227ac4b285dd13d925962c0877b066a425c13183b9002e10849d187cf15f64ea42d28f2b00e63a12362c2b704a118461df83bb16ad17762ee871f0e463e6a2eecfa90e523e722eac9dd14a62a34a6b8a168abf2a2435b8a9c896b324c2af4303877e0ee400e8011295e17d2177c3bf07760bec198862712c9046e181811a85570ee479a8d871b12175409581391e1e3e842d786c5096a4442131cb6304c62dd459b42638c222c8c17780f10556098c1df83bd10fe0e24ab485dd20a22e7414283af05fe0d348514b9d973a2e7c54287f915052e7e401880f15512e765528aa70ffa2a02142c01708420a125cbc429003a2e561aa825496eb0ee45e64b2385de03c43ca895b05de0aac591956885df10a420d82ef0da12dc6067812912150bbe177822916e20aac1b18b3705de0ee415789ed1426078c6b28b7497131e0425b42ab966e0aac17782a313c52dc600e801128191bc61df83bb0de23f7a59bcb372ad20ee41318d6f1ada256a4f0c9e103c607945084b378772098c6b78d6d166e3dcc214801d077a428c94e8b8916e12e3e51e83bb0eba28e48378813146e2e3651983dd09b628c25c4c26317112dc61dc8263166e3dcc2ee8429077e00741de8b7110da19cc59d8b8ba0a209525b8c3b904c62cdc7b98429083619d4368491d945a2e1433c875c85572cdc13183b9073a24741558f7316e22e245c28b870eba205433c8a5297130ee47b783b907760fdc7b64b87970a1d7433c8a4e970b19d43398a5696e3098c15583b91ade35b45624b698f66294a565c9b11552202c54149b1902e1ffc542499396d22a9440e8a8285570aac177491d966e0ee43088d891b0e256a308c611117b10a400e8e828c230bbc11482630c220ee445e895b1ade08ac6b348bd9ada08ac6b24611803a00442f0820685df26c4177879516e10bbe4d88b5b0852106c30882ef25721b3a2e5c4e514c50bbe30882ef13622d6c5b18b370d5a0efc1dd88bd01e21cbc7ef85cb13b62a4c3418a5112b60ee41dd879b1afe0f7453845cb864620145478a970eca169c9a685ca917b10a420d86ce8c230bbc4d889930d8e22f44d88b630d5a0ee41de87970f6a362c85142ef93622d6c4c98b63166e10a420d83bd13962b2c177879725721ed4367893921450bbe51d86ad077e0eec3dc8a3f1472200c3638683215e28cc51a8a2d146e1d942d385cb123a247c49289550eca1e8417783270c2225fc1ee84dd14612de61ee8a3093632d8c5bc89b097072a9c3ff8aa493632d6c4c98b63166e1ab41df83bb1396277459a8b4d102a205c7f089d913a6275c397867f0ce64cec9e289cd13aa26c42aa85730ed6169c4e885cb07ba038448e904509852e065b488110ffe4cec5534b7f947a28ec3fc880f147e4cec5194b7b93ea0ac44ff499396c6264c4a28b798852106c36886772ad12b2e214841b0d0219ec3674993877200740088993159603c436389c513aa08141b189c703d22dd66b3895a95972dd44ef899313b220044ed87950d5a0ee45654b7593261e5c5b8c93912b527262cf92ac93272d8c59b826313ba21b43978b7113b61fe440789df13a60e3c3f887f526761eac3e085550ae626c44e489d101c2264c19489c726624afa4c9d0c3032607040b4899296e32d8c4368429083619cc3694b5996de2d644ee4b6f93b20cc451c4b6d901e28ca5b4c811102e2a025b3c98b102225fa5b1cb3704c60ee47b9809b1f352d8604e8a2c96bf1f149c68ac496b710a400e825096b320344ed4b578dde188a5aac3bf077628dc85689ca96a7) (q (ReplayFast.packedGroup 6 0xee43ae8b3511fe2a344088a8a91ff19dc2fa45f9877e0ee42a285f92a3a29dc40e8a8a8bf30efc1de8795133629dc40f8bc11511177615085dd151a204440b8a8b14ee13c402c8a488bbb0a8414883830366098c213841b077e0ee42fc899b0f0a1d742a485dd170617965ba8155094117761dc82630bea0a843168811142e41dc4f842a18366098c1df83b9054217742fc85f513361dfc48e875d0cee01644e545dd85220e0c0d983bf077a28d42ee80f10bca28f42a28a3311fe272c8478a3b100628fc3cb93b691ff06cc51a85e5147a098c1dc85dd274603c4150829107060efc1de89c5276e27846b3466f900628fa2f2c26307724e8c0d985e48bbb0a8414883830366098c1dc83bb147227ac51e875d0d5e3e547ad88ff036628e413183b90cde17724f5c429077e00741de85451466201c40c8a3f14761ddc5c542a1870600741508011036628d413183b9274608244e2c3670bca28f21adca3503ba0efc00e80110776281c10393cb215e224c51b89210c620c0e2d385ce85430e0c0d9842905420c0c1ad9136860728f4214801d0022080484d8a3b0eba1fe451f8bbf20750a86214835f226d0a461c182a1085206cc1488bdf14790a460d9826307720a4418185f5146a2bec3e793a286070ee41318291138a0ce40d98303133628d433788ff939607944f1466f8d0219bc3428a39146e28b44098b8c86070ee4131829106721f1c0d9875d27460c0c33b85e514690c0e0d98a3b101e28cc3fc8a3f04c60ee43e3875d2746179451a891d0cbe0c0c51b45e58d6e278a181c3ed0366098c1dc83bd077617f41ee868d1462537484f429184c60ce41dc87c703660efc00e8011077a0eec1488a3b0eba1e343fc8763101e4e8c51f8a330f9e0c0c31688ff040a2b1c48e85e50cbe0c948288a37143608441ee8a31019213744d9921112fd23fe34188ff14590c0e13183b90f8e06cc3ae93a30f9e28ec3fc8a3f1f42184451b863f166a29ec39f42918772098c1df830313420a4418189a120da2b024d0c01d002219cc34082048607098c19c87c7036610a400e8a39102628cc26d8a31134206cc00e801106062ae41044303803a0044181891d145a1a141034303803a00445c783dd040e19bc51b42a187060c0c15049c59eb61f3c7ac433987720eec7ca87cf1f210c0e40b881504c610a400e8303179a271419c89eb0d024a6412849eb933627b454486b7132d2716131899b077227144ec89ed15121adc0f28f5a938b098c4cd83b927461f3c7ac89c5134a1adc4f089d4938b0ee47ac82632746266c4e289eb13d253bc27a867f12f2016c4f243038772098c40a87c7036600740088be3040a0c0c5c393a30f9e23fa5f1c429003a00445e6909b134208225e6c8110f8e06cc214801d0eba2f345c142a188520a841c18bdf803a2f561af825485430a845e74a7b87720eec11e8a7a97a74cec4e04bcf954a201455481b30eba10a400e8bcd977e09425e3c3bf0772078c0f28a17151a1e1c2fc4bbf885200749aa87c104a92dd600b842100e201cc37a933a968302e41ee8eda93370efc1dc8b40854f2a0c27a8b688543266413183b9003a00444f8899b05422a34104820520da1a0411e8a9d054e1ac47ba42a183ba27c41df83bd07762ae484d906f0ef218b433989dd152a219c54e831f054208443c89051103e08cc5148a8310fa0b241bb84f509b641944c680df14e5266e1c18263077e0ee44d2899b16831de42fc49a5885200744d0c35b04a9266e4cc8a8d13e206cc13184290772007450b87731fb207a44498f5b12421ac41b58a9d04a20d343789355152a2aa42d3880b0b9e2a0c2788b409333098c214801d0eee4a743f0499787724e8a4c8c3bf077217c42fc867b28a50e0e0d98263133a2dd44c889ab0706205c40589ad135e1ddc9604383870626644c889ab134613d400d801109ce03443ca82cf0efa444443c83a08707268c4c889ab16ea06cc4ce8263077200441de801b05ae0c5c4cb8975019e26944d68777096e1f8496089a10f7626bc3ba90b313360e0c44649a585ae26444d58b750366267413183bf07720ef43e387ff135e0db49d190510f9e1dec76f80b91341265e4c884f5135526465ba81b3133a098c21383b9003a004400b842100360c8c408881d100a206c4d689a3135e26a496092b91fde1ed49d190930f021e0c03b8997023e26444d280d713322efc5e2c06b20652efe1bc83b90326549414e806b073e36ec7368e911cc622dc28488911fb2403a5bac1b3133a0efc1de8b75177e26ac402881b135e26a43cb8bc0977f06cc4ce8b75077e0ef43ca8bbf1346207c4d48bc181e24eda5dfc1b3133a2dd43ca83bf07720ef42d08bbba1ce4eda5bac4270836153c4d685511022139c4d54b7195322a8c3fc8a9c96a70374583c0b9160d0856213877b04290aae40989a283672dc41d583b9002e10840d98b9716e2004400d909108520074a2282aa86c734ec9db42ab972e2dc41b183ab0556098c1dc8b5313e2204c5ba89e896a751a41b883b9069a2d4c39286b31c363b4c4d6834b02692d4e1dc801d002236347ba8e35222209647ad85e504110d8e5b883ab06c610a400e8b53172a2eea5a9c3b9002e10840d9c1b316a52eee1d58bbf0022006c0678bba977f0ee400b8421036e2d4a5ddc429003a51141d583710696) (ReplayFast.packedGroup 6 0x46e0a7802d024e098c213841b077e0ee400883bd00361df48369051024604a42a78363211a199c33f836b0236034426a835b09c72634529839580b627721b5c02d024e109c20d854f029e098c1dc83bb09de138c1ad8a7314ce294c5418a9507ba14b47c8436386c62a7440f8a8286c7205440b8a7e86b7205c19c8a6b148a0f7453c4129829e00b40938011003613d427380d102510c0e3c18b4a844b43a40c4414f90fe00b409381b304c6004400d82250f720a840a7853f0f760d7499e80d70b9e299450a8a9901760d8c1b5414f8366089415087b9005a049c13183b90022006c51d8a39147e1fe451e87bb06ba4cf450380d7145e1da40a780bb21260d6c51a830313c50a862f2914a844b06cc1df83bd20a2419c1508225132628ec5b68a3c844b00b4093842708360ee4008801b06ba1e0406b854b0236505411242a1877a0efc82887c1005a049c13183b90022006c32682a106ba4cf43ee8544854310a400e87c1072a1fc48aa82a10366098c39f875c854306cc214801d05421d7441a8a3b147a1fe451f86c50f931f049aa82508d8b00b409381b3106a0a8451e8a3b101e28cc3fc8a3f0c9a098c1dc875d27461f3c3e48429003a22f44d986c516fd22f650d8127084e106c1dc8111068a3c34456855110d205040ca889389d225fa41ac02d024e0a844c9853f0c9a2d8c01681270542264c29f864d036604a41b7866f877e0ef417490508c9b109c00d81231742047a29fcb831022201455442a18c5a0a8445e853e82530ee4094453f805a049c008801b0a7e035c254802d024e004400d80d70f0206cc13187e1166e1ed42f2866f146514fe01681b307720ef42e78a07063a1da40a792bf12aa223c5678b89145d053e0d9802d05aa053c51f8803146614fc51780bb06c5053e3cb814e8b9f0efc1dc83bd103a201440d85cf0f0212dc29f85e514fe1e5c3da80f10ac9173e2e7802d0772046c0168127084e006c46d45f98772046a2e7c02d084e106c093854b077e0ee41de801b0fba0d8c1c187971fde41449db811f01e235244de811114490e0e53480bb14310d8e1df83b9077a0d8a150c02d024e06cc1df83b900220ef400d8a3b05420e0c29f8a65117a285406b80bb06c734f41b14383805a06cc51d82a104c610a400e8383253a4cf21c1c263005a06cc51d82a1024e109c1dc801100360e0c54c87b925823fbc3c1811f0a8b035c08d43838852007494e836b94ca098c016812707720074008801b0fc2424c3c18a8b142a035c05d820913de0c0e0f48eca8543049c213841b0772004400d85e515021e5c3da864d01e244443c087830a96035c5328a150a5a0a4605d8ede805b06cc1df83bd07060a44150802d0bf20dac41a83030a8a17943cb85cf15022f0432645cf83660e0c14882a1005a17e41b58835060615142f28797077e0ef440e881b178229fa181c1dd003a00443ae89930a820c0c59a820700b22e12270c96d142d0c0e3ae862d077e0eec33b90af11020c0c491891f106625542e78a1509c22a922e7c811257e285a181c3031022299c54685a70ece173a181ca8b154a1dac18148358bf200b415081b304c610a41df83b9106a17c43a5877f0eba224c5c193552075224e13183b90bf220d41df85f10efe0a844088bce906b0dac560802c8f170efc1dc87790ce617c2156c2ad103e2024542474380b627622fcc02d06d6177600e801114fa0822016c02d06d726941c1402d84c60ee42ee802d0bf24e8c1b58aa50d6e27ba1b5c02d0bba16d42fc838305220a844c985410f1606cc1df83bd10222014554905106d517e601682a105220e0c2a285f90d6b19343a18a7e8c9b207c40e8a988bf30a840168383052215142f28797077e0ef45e045e58bca2a144028a808bcb20744058aa682af274c40e89da805b055c01645bb93a6202c4ef42ad9546202c53f41578f2a0a441c183bf07720ef40aa8bba829f0efc1de93b6805b17742da82a1036600b450b83170ee6053c529815713ba17540f3864d055a199c54a85a70b9e248c2d5c83305b10ab61dc83bb13ba079c2da83bf10ce2a7434582ad1fc20b0c7a641578ee60a8418b82910a4e0e0c0ab854114ce136c5398477092223dc4198927216626320abc42708362a0c2a4881f0ef6431454e414f8522109c20d84eb09e21522016c5dd05420a441c18263084e106c1dc88170b7617e49d186b70d6a053c4d88549141e00b431686350c9a18442758a4a829f098c1dc93a30bba1ad435b82a10ffe0a441c184f1029e282452c81e7005a2dd473f862d02aa0204795414f84c60ee49d185dd0d6a1adc15087ff05220e0c326802d0bca2862016c76b07720ec41dd81e71eaa13840ab814f11263b2c782802d1c16248403180a100ce173c41e85ab268917e640a83b91426079c0aa8f250116382a2ddc5dd0ed60a8440b88150522149c1c185bb142629fc26d854114de298c23b849111ee20cc95d84f5131116ee2ee876b0542205c14885270706098c1dc93a30f9217e44e389d3058e150426d89cf13a21e4c23b849111da23dc41a88330b7613822fcc263084e106c34090c50ef615242d0873f176a1cda2eec2a105220e0c0d98263077e0ee4008801b077617e42ee88ff13362a3450889d5102a205c5448a77215e150427884db150e13d452f8a4914da261c06a8b4091ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2754508819d01ba078c25f4267a13619cc59940e9819620541df83bd10ce27fc4de84e709b60de45318a6f0f26099c544909b0ef2276427a9051063e083c14c8989144a067416480e91165099e40a802d078606962788a4e831f01f44ca807d019613c40d2807709ea063a131c9bb078626da03bc017084201dc4fb8bc51369063e00b842100ee063c5e2805712ed069603e80cb09e206fc4bc805713c9063e02b897a819720441ce89ab0eba14fc0658a2701f31f049aa8b5a8197032c1ce881101f22d9c0c7853f073a2efc3ae418f932606fc4df839d002e10840d88077178903e63d882c9073a20444c9853f031e032c4df837b0eba0c840ce80dd01f2226c0ccc16b0dde1bd44408213036105ae106875d077e0eec3158881042608440d88b3507324f1415a8555051a01a40b588710685063e3ae83bf07761e443c9888114e21bbc3158573060e1fd207cc811019626fc1bd88a92099032e29f8993073a1d7440883bb073606d45c08ba10aee032495b86f5144e29c44408cbb036230ac16482130196262c19080df113622a49e3810f01cb2dd40c440cb873a1d744c9853f0aee0e6c0728b75031d01f640b8811073a004400d812700fa02c407c82a70eba264c29f80cb019e262c068866f0642069451382c906ee06644df839b170213442bb92b70dea29c44408cbb0362037c10990628333037445588a910ae03f2065c127102e03e415389930a7e19341ce875d0162204409e89bf03320d6c1bd80cb09ae28541318a71058e0c5c9e68a270f260384446888f0f82419c832886b116a4d542aa816b073e099c0d8435b833202c409380110036035c532866f0a66289c1bb8111027d0a9e15384ef09ea13dc1488a44854f02c409383bf00220ef400d921301a2139c27584d515960d8c4c28af914d641443338321034a274c3c980df144229e410880fd05920ddc83040f9824e004400d80f9054e41b49ea42a781f202c4408839d077e0ef43ae89930a7e18444408791095e13a42689051131629c45138321034a037c164837701fa214c45290651156084c4df81b10dea2e02131c0b1024e004400d8a15019e0c5c9e6888d114a22ac4df813d873606e4a6d412987363f9a07cc12710220e74213841b0022006c2a880d701a241b43ae89930a7e299432686110a6622041dd84f309ba041c52b8a7107ba158203ec127102e204440a839d005a109c20d83b1077604a407c875d132614fc4b9864d027a1544532807d0a661db43088d431dca351477a888107e218046ec8a5708763ba426c844b29f629c493e87af11bd04f609389930a7e1934408839d005a0eec131813d0b4213a42728eb31316295c0d283ef1d85098e13184d1142a13a4538898b034a037c0cd407d824e264c29f864d0f2e0e743ae80f1102200b4213841b0aa229942998dd9026e0a9c767853d1dee0b7c76b807d16ea399a153cdd9073a1d7440882a71dee1cd4ab542a783ba14fc1ce875d005a0ee435682df0b8e3b5c54588ff053253749aa81b0852300b41b18a5d0ce60a2e1e18a76841700b484d868102372a241e18a6281f304a407c8127073a0dca07cc12706b6046c3ca88150852106c21082cf0efa41b48889119041603e43ca87cf0a6604cc5318eb90ce62b12105c795059e41b431683a11bb234cc3e7853309e23774520828b158904a60938817005a10a420d8421077604a416782910f2a0d6c08d877d20da444488c813504160d8c699867f1c760fcc522420b8836049c21484210f2a0b3c3be9111223204d401684f509e211b410580b707fa2902105c3b913062604246820a8523049c408839d005a264c29f864d026a04f41318a65016e2d9c148878715160f0c2798a56852314fc093839d077e0ef4828836e84c70ee41de81b38f1212da09ec12713260e74213841b07720eec2a885a109d213944c58a57034a4212094c127102e04f408d812909ea053e50780bb14b904f6408839d1326285405a80bb16ce13a453241299622282c05a89828237139c10a402d8772098c0d9802d024e053c08d812905220a9c1ad834f274604f455487cf1dbe139c1c1413d84c6053c08d82a70a5a219c3c583b9005a049c148835b0252109c00d87ff06fa285c54683170a8a26340d280b51d7e4f7c44a888f10d222d42fc839f021e047c0b793ad027915160a7811b054e06cc27a834e8a5b00b4093814f054e0a441ad81290366098c1dc8a3d140e4e8c3e78edf016a02ec4bf84ef145d0d3e5658a3f147a1ff451942a7829e1e541df83bd054e0b549db4339855a28fc4038a38854f26640a742918252053c01681270022006c2a2412988520074741812902360a440a78867211a2d34836867f1552202c153412982360a442148427029e1e54167877d22221f144d8834f02510a460a78795059e1df4888811b005a049c0d984290836108451f8a3d0ffa28cc88c81288237053c01681270366098c213841b077e0ee41de801b077614b408d8a3d05221df483690510246286c0948a330a9e204c29783391e1a28e4088867f0cce26cc5168a3701922de2148c14f005a049c008801b052215169ea80d6852306cc296811b140e28f40a7802d024e0efc1dc83bd06b60db4828877b145e14cc148452d829e1ddc1b5c2d516950d6e213841b0a9e139c2a8411b805a046c09381b306e5) (ReplayFast.packedGroup 6 0xf0c546909b07290c7e3fd819d051a139c01682a789e213d452789890236426c3a1429994ce1fec531428d851a1fec3fe8a7e851b2a744038a82833b1f8c213841b0022108400d828d033a13dc278867f09d6263426f8a8320da299c2a48a730af6285c06a855d01be02e418d894d1de6240c2cb885a833b099c1468a8d005a294c1e1819d14ce1a0427784e2851b099c078828d0fc61ff414c8a77063e13d41338a1109e2292427380110036261c06a82a70d02016c4ea42a789ce297c4c380b9149200b41dd84db14da016c5a883dd07fe3b9a14cc7ad0ffa099c3c7802d0852109c20d83b90022006c3b5829909ee13c433f84eb130a137c8368a5d0a9229ac50780d508ee02e41488ef50f9e1b4c77d42998ffa0a9c175829914ba13bc3bd8985218a016c4e9429981e20a343f1831f09ea139c505829903d2279a14cc4e70022099c1df801d07760a644e78681215e2984319820925a90bae52284e714810a9e3d687fd01e20a343f1878f005a0f0c52282a70cce1a0452589cd063e282417584db14850bae0f38319005a0f0c3b587ad08ee16ac175431f8f2a10a4213877d22220d543e242eb8b4e1e3c3a382c7059228241aa8a1c854f00b41e184850ed6099c07887950772004400d84f520da136c4c08a0901aa290c16380b908ee0a4415388f70e8e4d442dc8ac51df50a9e419846e85230b1c2e185b726360b72146c7e300fa00b451e834f0ff6139c51c8a2f031f099c2788a3501d30f0c516407d805a0e7403e87e30ffe0d3c29f886709e2139c1338a5314ce0f0c546407d873a01f455480e90eba2a940c78a8d051a18b4318861111010a3603e8aa901d20e745528323031e2a343b2828d034a24944a987a0851b01f455480e913260e745528323031e2a341468a5709b229cc3b2878d267649344e08a2906f60b2407088990eba0efc1dd820d035e18ac59a88810d06084c39e82b503610a36552802d0c920f0c533931112a6257c4929045034a4cec4e0924d14520a342688a72851b1e34070938304c30efc1dd820d0c56220410983dd0362130c2aa93c4834b1d7436b86f50dde06c44408213129d063e1ce80e900fa2aa44c98aa50646063c0d28b3500b2295a0fdc65f0c2106be3ae8211041e220437881b0834b1d741df83bb215e22040d28213177e06c20d2caa514ae1d741df83bb215e220431e81af03f6069453341fb8c7a1d9c3d08953124a411426e8a7307ba184c4b186d717a506be5528a570eba0efc1dd90af110218f43c6898d034a299c090895f09fe0eec2b980c920ce27045848a28834b19dc1df83b90f0a17dc0ee81fb09c1063e074839d0eba0ee41dd951a81d301f4074909b04ce27741b184f509e22da2074c07d005a2a34074818f06c503a603e8a8d005a03a4541818f89e2294c1e184e714cd03a603e8a8d005a063c340867f13ba294c1e180e914cd063e03e8aa9031e2a543c8906d142e0b1c18b819d14a613ac53381a5218a137c27b874b14e626349aa80df035e280c9598379042641820d2ca17151a007400889dd040e09820ced06d151a00b400e801107da0f0c533877b218a081c2ea418f8cce1842074c4ef0f65032e3bd81a520d901f640b807d019603a40c78acb06c64d543a590c50339069619780cd13420baa0c7c0e900fa032c01684e7031e069427886f10486136c1cc86f526aa4cec3fa874b0f561f042aa84f5218a0a34131837b054e273c530898314b60a4450f42a787862754543898714da288c148c31f0422037c1ee82c916310a364e68a41149226045218a1d14960c7c108876d01be1e4c23b82c906ee3fea0d2c18f102a00b408d81a4831f20541ce83bf077a0eec84d877920de13d4133886714c627644c48a9109b641443b6831f0f2208445378a2508ee037c164837720ca0bd444689012166130450983dd170e41b2074c07d0196205401680e9031e139c148828d10ce13c41338242851b2054016842908420eec26d8ba1267604a43d584f509e20a3483782670e010a3636b828d149e27345208a4914862874377876d08ee0b248e78a4a851b0a9c1e1828d13a90a9e4e7829980b6260a148c02d213613c412181290e96431485f820b149d090e52c8a8f078629a20c7c817005a0efc1dd8acb06c627ec064837914d61e4c0c7909b211a1a0485f90af14ee283c3bd8a79058e0c5c52e82130786291427b898501be4db20c7c363033a2b2a074c07d0196205c0748acb06c627ec4dc818f033b274c121819d04ce29da121c3630cfe291414884ef00b626120cec5b513a60074008906d0c22081c507826114f1063e1bc8817005a0efc1dd909b211a1a0485f90af14ee283c3bd8a79058e0c5c52e879104260f0c52284f704862612074c07d019600b41df83bb01d213c40c782672ad2139c0ce908d0d0242bc27a82990d6e3eec4fb89b5149628244c0879104260c5c0f480dd0c810a6652f89fd13762a1c508898706f21e4410982c7062e090e95d80dd1fed067603e80cb09ce03a40c7826709e200b40ce862d0cce090c52489d509ea0a3602d898684871dac35b824307860a32121c9cd13ee090c525428d93f2273c530824385260c7c10781e50b4e17320cec07d01d2063c065826709e200b41dd84f520da139c0ce94ad14b227344fb8a090c220c7c12186351495067652f89bb130e)) (q (ReplayFast.packedGroup 6 0x1e1c5c540cb80fa00b40a080cb1472204c51984e709ea13c4517897f145a0f0c51a909b0331032e836802d04ce19fc06580e9146905061de83bf02d201f451f877d20a241b406e842700362674091816b1466204c51c867f028228b20b5c4270836004400d84e709ea03442a88136828301f40db908d033225fa06ec07d084e106c0c980dd028205ac5198813147206dc4bf81b90a9e0674836908d0cfe066a0dcc07d028203740b58a33102628e41338a35005a06e483680cb0cfe03a60748a2e837301f406e814102d628cc4098a39036e064c0aa819c836f099c51a802d09de28bc1e184f71459067650388131472099c51a802d0022006c4bf819d145e035429583c3017228b433f84df1dea28c42e18b2e833b1dec27590c5033728b40ccc05b139505ae03e814101ba136c518816b02a2139c51781bf12fe1db40c98199140e0c6c2c2819e8333005c21081b500e241b41d089a1203608f442a416b828201f406e84e7145e00b4213841b133a154429984f5133a28bc008801b077625fc06880b71dca13c4561414182820eac1424141828203741d582672ad205a421484270836007412a835506ae03e42ee854f135e2a144f98a19151e14bc0f48bca828310a4213841b003a09541ab854f0281053e4f4881313d90506214801d172a10a420d86d102d2039c06e801b06e217745d7906713360854a0a8141102627b44d48a891a661adc5cd414194fe268c0a78a771a661abc77b413f884e10840bb93e081cf2a8c4098a8481bb05041d58141027e203c3c6816900fa0efc1dc80170eba28fc519819b12fe0c9c0cc8a1b059203745bf81b5073615dc09486d70dea1bbc399873121d219340c8874b036222042f880db06fe084c51a889d12524b1a06ec07d027e203c519819b12fe066450d87b105920c9c0b48a3f02820a3c3c68193136603741c080e702d60e04164875d267222a402a89cb056a413c0d840e78eba1b5c37a86ef0362220403580e6833305a403e8199147d066e09f880f00fa28cc0b48a3f0282064c214801d037206fc08891552499050609f880f02d201f40cd8a3f146605040ccc59f20cd050609f880f00fa066c5198169147e1d743c681930776286c16487b102822dfc06481b90dea1bbc518897f0362220406f832706fe084c44d82f5114622a44b4883112be0674860414180fa066c50d813f101e28cc0c989b3022206fc4bf80dd064e0e043d8875d0f1a06644548969218205044298953033b06740db805714ad06de193880f0ec600b41f694950fa21ab4596419d864e03f20a0c0dd07020b240b4807d147e1d74832816b0dea1bbc0d88b0d1101044600d8427024a01f44d98a1b0f62203c519899d068a044445488ad10d205042998a2f112606661c082c902d201f451f875d01ba066499c419b90fe0a145ce80f911b904fe03e8429003a28ec5ca807d14760eac03e8a3b142a0a140cd813f13162c4c05a83a7135504fe46e8a8100fa28ec0b48aa70326109c20d801b036e06f44df811f1356153c29780f9144e0e040888b17016204fa0cdc07d147605a4553828511ba10a400e888d114a066c4c581b7037a26fc4d588ab0f92289a0cdc169154e0eec0cd80dd01be26fc0648a708337223c03e8a3b142a0a1446e819306360b1c1df83bb00aa015c4ed8a51066242bc3418a9304961e441068217105228040cd837f13560d5c513416980fa1f8c0ce8b9d051a2dc410387f9147605a414c82850ff20a643d6825d10fd0a6615c89db00aa262c02c84f314a109761c48a150ede0074008801b075e0d5c198833313de26ac4ed82011316033c14c81e3016a20cc7648ebd1b9e25ac09c825d0fa10a6618a833105b2078c4ed4169833a01f410387f914761f8c1468b71173a10a400e832902d216941aa825682d31fe4213801b032606ec0e181c1137e047c4c589ab01ba05a41aa8a2682d31eb41a2811102d222b42b3886914e2050429984d114c90536214842706160e240a6420780fa28f45cb819d154a01f451e87e3051a2dc45ce83bf0776285c18e876905320cc415c90af152a081c31686770d062a3459d931112a62554492888f0dc2280c1c58203167e07044c682db016a26b2103c19d154a1f8c1468b71077e0eec14c90af152a2e741038a6709ca2cec31e807d147a0ae41988a170ed20c7416382dd041a092a14cc20714ce06743f18b9d09ca0a644ee42dd8f1e13a426887a1131a29cc4a980df07ba249483287e70c25081e0ce8a170fc60a345b88b9d040e0c7c1a189dd05ba19d414c42dd93ba2a9418e87690c5a1e844aa888f151a1a340f384f305ba26321a1c19d0fc60a345b8802d0cee1a0c54683c316750c7e1038a1700fa28f40ce87e3051a2dc45ce834f063e0d0a1a7c207152a285c0ce8aa513ba18fc1a781e313e10d3ea2992d4868701f451e819d0fc60a345b880f1173a10a421383bd06620ae412281dd06861cfc1d7830b07122d7a1a1c1930376070c4e0894b13190c7e2148421063e0ae410b87070e790c7e17d801d002e089c15b85a5050b0a1480d4207833a2a943f1828d16e200b41df83b9077642bc10389dd0cbe01645a74207877e0eec85789dd142e00740088a8d040e0f0c32581e714a619a496a429980b22cea146c8010ff62a920cec19d051a139c14c831f005a13c427a8a53131a) (q (ReplayFast.packedGroup 6 0x20340498169015e039c1c780dd00fa0ebc1948b6f142604f431682ee810f024c0b480af01ce0e3c06e807d01aa10a420d86d100920fb4016801701ca10840399337015e221c54c816901ce024c21483bf0776021c316871f0e26371c730806b0e0226fc3138577061a303a043c04907da00b400b80e5084201cc0578a9901ba021c3598ba881cb02bc54c816901ce01241f6809301ba00b41df801708420eec7f08a9301ca0acc4368653173e1acc04390e90e09021e0b6808681cb02bc049816901ce0e3c06e807d01ab0ebc198833316b201544c54049815e024c06e816900fa0124073838f01ca294406a83af06620ccc5ac805b1315035605780e50126037400b84210282276c19880d48283012407280af02d2039c5288229057e0efc1dc83bb1fc21a3c04e40e58092203452780e500b22762072c09301ba01f44068a4f01ca0ccc5b7805b131104f683b8ba881cf2a9c4068aa2809302bc04980dd02d200b41df83bb01e2012419882b9070e42bc10183af154e2cec54b8a05071a0e240a6878d0ec618f410989c31456039c121878914320c74908813c81cf0ae4198821f0cee17ac39f404981ba048c0a080af02d22a9c59d89df0caa012450c907713e501260b480f1012610a421383550f0e1f1488883110092039a0a0c0af02d200b409482431676277c02d813d89d2263a094c0dd0245033602a8059130102be06e8169005a033427380af04ce13c4121812396ea1282064c4f1048502be06684f1019a139c0498169005a03240578243213613d44ef80e780b6263a064c0dd01260cd4861879505aa14ec07383bf002e0eec0648fe102461a2c2c084a10e96460c8114123819a024c06e801d0022005c00d8779132213d41b0864d02d625d402b899e81cf0cd4072c017084203561018b56819b03340b480e701aa0ef41df877b20a221fa06ac0cd01aa233c06e809302d2039c3ca82d50a76109c20d801d0a9203944cd909b272217743bc8427077e0ef400d905106c2048c09b82ab13510396016811b10260a2c52e40d589ee024c27580cd003a004400d80d501ca41b41b086850cf2034410283a081cb283c4098a1281ab0b5c066879505aa14ec213841b0022006c2a480d501ca29744c28a7f017204a43e7814f0bba266c76881e914ed04a677b86af0e3e29dc33c8ef481cb1dbc4098a63131214ac23780b9112a23d426f935114dd0336049833501ba1694064c01708422d5a049c07d005a03240668a33102628e413381b7146a25fc04983c3145e1dec8628198812701f406480cd1466204c51c81b712fe024c213841b145a13ac2a481ad03390336064807d157e01f42738a2f005a0f0c51a909b139613d402d897e8197139c517818f0059032603e8093140e1dbc1638169147e0ef41dd875d1476203c18e8a330196033451880c9099e13744d984d1061225fc51787f5256e42cc37a8881111a2c340d840cd80fa03740b48a3f0126281c3b7875d14760c744078a330196419c50d80cd14ae1ec4072812916fe04f437a86ef021e06c4440837f0c7a059c860412981ca01f451d80dd02d228fc0498a070ede1d7418e880f1466032c0668a57005a26cc2748a2f078628d40fd888107ba18f44b180e991f21e82072c07d01ba05a451f8093140e1dbc51d831d101e28cc0659067019a039451780e90b4504460b0875281d315041b640e58972121427f40cd89b2168c518852709e613944bf8a2f017242cc9a888f51129032e03e8a3b101e28cc0498a07063a1dbc1638169147e15542b98577146226cc07080cd14361ec4065897f01ca295c088894d01d1044603e8a3b063a23ec44790b301d3139451740e580fa28ec163831d019a286c070878d01ca240c480938312ba06bc95f862d0c7a2d52072c07d147603843c6875d02d228fc01684c307ba0fc451b92110dde0982066c0e100fa28ec3c6875d02d228fc1df83bd0f82414492693550dae1bbc0d88881070a084c44e82f512522404963894d146a1e1451740cb80fa05a451f8a3b101e28cc2b98a310aee26cc07085550126281c18e878d0eba0b1c2748a2f129a420447d89030c5a15e49c186110c062202049c16900fa28fc3cb83bf077a0b3c0658a3b0ec6203c5198093133a033488890510f56286c0748a3101ca15542bb89b302220d140708195115225fc47e84e9129a28ba072c07d02d228fc06e80cb14761d8c4078a33012619343ae812901ca26ca094c3bd077e05a403e8a3f019a41440658a3b0ec6203c5198093133a05640cb811081d30ef41df816900fa28fc0669051019628ec3b1880f1466024c4ce83bb019213744d98111032a25fa066c07d01ba032c51d8763101e28cc049899d02d228fc016842708361d2c3c48787025228bc2a88a35136614cc1e18a5709b2168c518855509e6038491580b712fd024e03e8a3b0eba05a451f80cd145e03a452b84d91462024c3a58787025228d44d980e10336184444084f3168625fc19381410241066e03e8a3b0eba05a451f862d0d062cd419287a1028342044a98555124a06943f740939476295c26c8a310f1a1d741678797077e0ef488890510f56286c1648b470c5a24743418669146a2cd444085a7064a15e404940e980fa03340748a2e819b0ee41de80cd0a8206ca074c07d02d228fc0168429077e00741de83c3146a) (ReplayFast.packedGroup 6 0x36c3114199928a012209fc02d04ce13c44ea83c3139901f602c8a2c80f70ee41dd840b16c1012603d813f0092277415189f080f701ec03e813f0852106c1dc83bb03320124529840b0cea1b4a0d8cf7f1ef218147c1419980b2066203dc07b0362027c0f141b180f60ee4049cb3d1edd01f603e8b970125066602489dc812704fc049819913b6276440689dc833301ec049875d11ba01240d8838f0332070c7ff41fb8e1e38a20cdc26b1c49046632989d7152219445494093827e514c04940db8852004400b842100360eec3818afd0df9024e09f84290836036c365819b0cf2012404940db827e01ec1dc83bb1336036c205809d033a175408c8a4e81b7266c02480da8233292450482af03ce1abc7a940db827e277454e8a17151a0abc18c877303ce046406d41a5a15a069209fc049027d05a60b48a99034b05a45488631151105a6321862f0c6e2a2a09fc169153a080c0d28169153a2d6c10b807b08520ee421083bb027e1bf40fd8206827f01ec1dc8169153a0eec09f820794a611c40d6cf7907e63dba09fcb5b05aa05a42108429034a4c3409f86850732237426c81ac827f2d6c1cc807b05aa05a42108429034a4c3410b807d0d920cc41898245027e21e481141fb877e0eec0fd41ad842e005c00d807d0d920cc40e181bb20a506960b48a9d16b601ec214841b077e0ee41dd8fdf152a069436d8aa907324f640d686cb040e027c7bb8f74840f2a7403d83b90e3a1c4404f8f9c835b108400b807b16b60efc1dd8fdf152a05a454e81a50db62aa41cc93d900e21e5c1dc82d5066e263402b8a530cfa102a0d2cb5b077e0eec7ef8a9502d22a7403d81a5035a2a9431b82071f1619f452984711f05081e0b48203153906960b48a9d034a080e15489f0834b05a4214841b0d9601ec0d28f8c835b19ec0d64201843607ee3388626831f2dec14e829f147105a60c7804914a60eec0b483b90139078e03d901a831f2d1c0b4c07b005a05a43978cac82d319dc03d804902d21cec5548797031d06f617e93ae83730ff47bc408780ae25fa03dc07b010e06ce214801d25d901f603e8049147906c60248169155106be1dd94ac835b10a420d83bf077206b203dc3bb077e021c03d862d215a10a420d83b9168e02745278a4b0c6e18bc5288a49035b1de436885f080f701ec0d280870852106c03d86cb003a265c5918429083601ec36581af010e06b4342875c835f01f41dd8a39145a11c4a6441ad80f610a420d86cb034606960d289f1175a27b20d2c55f0d661ac4546407b810e10a420d83bf077210841dd807d009205a451e8aa905660e3c368807b215a17c4380874b0fe101ee21483b9084208f433294dd00f5068e72e808f1f99021e0248086833b0ee41dd809d1601066e1df83b91651021e0438aa513ba024c27b819980aa2632049c09313b9036e31682330422016454a866d14a5021e0cc89dd064a1e7414783bf077a005c1dd807d02d20b5451e8aa90f2e021c15b8fe111ba2a7443689f1152a194410880db2a8e21f444288a512be066ca29878706c21d7c82889ad0c9a1eac5148345138206ec2bb82252675066e21483bf08fa1d843d040db83ba2f1a043c07d147a05a4554838f0f2e06644ee83250f1a0a3c1df83b9003a005c5018087041e49343f88a290e960b241bf82bf092e07ec0ee9453044e2a54441863f01b63fd4aa341998332280c4ee8a8d0c961d944f881e52a7106664ee8a8d0c961e7454689dd077e007400883bb00fa05a451e8aa9056e3f8434489f1040a3ca20cbc5870671065635092da831f24e4562418d8e5a0cf20c5c76726a1061e21e895883030c6c859416b887a542a075c80901d504fe2cf813e805f00bca804121864e04820b3c59b2825053e22291ca829b1ddc2c0414188c21d62024c7c7009104f60988d74826f10dc35d4129805608fa091c43725c503e63e6902e81d71c2463740e78e2a3d92072c19306a1037622c850a81ab10f42b140cf876a122a05ac1072a2d02be3e69164810f01241398087057d024e02c8a52810f0ee41dd8733013a2d3a024c09301ba02bc02488dd002e10845d18093085200749ab80af0092024c46e80dd173a430c19480f906e1012602484f3010e024c06e8169003a004400d80e501aa263c5d389f310fe0e241aa8357075e28644d780cf066202d40ca89df04020632072c08701ba048c0738049010e02bc04980dd02d200b4553898f13862e9c1c683af06620ca44ef8a1901d62b442ba8a7501be039439f862d0cea25b40f38a8e81cb05a404980dd075e0ca450c80af154e0c9c07289af03462c2a075c09f030253ac2d140e7810e024c06e8169005a004400d80d513860e345d38479075e061c0c5809f01ca0ca44d780cf0b3604da072c169012603741d7833113be0bec17f80af154e021c07880490852109c20d801d00220ef41dd836114320d5c4f982010f8a078c36990a30cc64b5431f8a9681ab04a4043c049015e024c06e8169002e039c043880d01aa0394509835506c22894485864d09e626244b289bd267615dc87480ea81cb021c024880d0c8e021c0248169015e039c26c880d14de1e5c01682d5012614ec3b1878d077e0ee406f80e5111a2254447904511ea255495f862d09ca298c23b80b9129a124c2aa87cb20460a443a585f11511039623785ca81ab)))) (q (q (ReplayFast.packedGroup 6 0x2dd402492b91fde1214016805500fa13d405b83b907760f0c13189fd01732f142cf9087013a1ccc80d40b780d603c4024877f169602dc05c8a58816f01ac024877f019219dc03d880514a201644ed407d80aa01ec07680b709b6036c03e80cd010f262c402898e80fb121403d802d00fa021c12183c3100a294206dc0ed00920ef41dd87b5213d033603d806b01e201243bf8b4b00ae032e528880514b102e603580490efe032433b80f1169601644ef408780f60c84242806b01e200b4076804907720eec5458a490356201404e82430c5a3fbc5a589bb16a6021a05bc055090a01ac076804909fe423c066813e80fb26041e1898680ab01ec07684f109b213cc02a83210646262a02ac07b00d603b4024805500fa1dfc0438a8b130e29b416381ab100a037c0cf8a8f160e214c7f792b90c5a26ec4fe8611161a2a1a03ec07b00d601241df83b900fa201454586c70cea17c203ec06b01e201245a5807d0cea2a3a043c77f0f06284203ec06b01e201245a580c9151d01561dc83bb00aa18b420540558ee201ec03e80550172262c3d0897912aa223c7ec405580fa012402a8a15131602dc1b389aa80ab01ec402808700f6201402a408780d603c4024897d0606263a02ac06b07720eec205868300aa01ac0788049138e0c0c4ef407d8ee201ec03580f1009201f404387a112ba20c406d8b4b0f062834065897c81b701ec4028a75131e032e0d593d2810f01ec03580f100922854538898b0f0606ac06f8b4b01fa2a9c418837d117227bc152839e80fb01ec03e8a71131606ac06f81c3097d01f63b887a112aa223c9ef407b80d600b407681990092032c51d80db00f61d843c0877f0f0628bc51a8a0707860c7451684d909e61e84518897f12aa037c05c88ef21022c1c0c585550326149c2d1407b833201ac07680cb147601ec03e8675146a1d9434189cb064a19a451b80f100922d2c51f80db09ca136427987a1145e28c44bf895301be249484087e512c101f603d819900d603b40168a2d00fa272c33b8a35078628bc274808680fb066403e407b833201ea06dc06b033203b40658049077e0ee431680db0efe335206dc62d14762d0c51a864b16a903260358049077e3572035c19901b628e4024806b0192036c54c8119100a0dac55141198c5a0efc1dd87510efe069408c40db819201ac316819900920efc1dd87b905aa2d2c08c877f215a05a2064c06b0c5a00b407680490eee13c417b90bf169606bc0ce80db149e18ec525406b805a03b40cc818f00d628d406484e7145e0f0c55f40c98332065c0358a07058e063c51a811b005a03b4024842908421ee451d87b51fde1e3418e81b3136628bc1e18a2d09b228c407090810aaa4afc84387f312a60dd41cc87a5211641944fa8671041e272a035c18f0236065c01680ed0092206c15882d501921ed47f78b4b03661ddc5328a15151626fc1e182c7062e06841bd8a5109b229c43c980e1034e06dc54981e314022b0403581c383d227ba035c049005a0b545a5877715160f0c210801701da3fbc038806b02da070a0f1c2130dba41ea0e1ca8b00921ed420d83990fe227bc8e886b11c2d01ae02480ed1fde0b545a58777137e108400b80711cfa3c8c0358a01073227220dbc3bf077608020d3c11b103601240768197031e03247f782b105aa2d2c3bb89bf15162854210801700e206641df83bb0ae2276c0f392d50d123f8450082c300d639f2064c809005a03b40cc87b909ce03220c7c11b01da0664024877f05aa2d2c3dc84f52136063c404898f00aa277a0c7c97f00aa272a08dc199009228e40d38a99100a2a8c08d877f06d5046e0cc8a39009203b40d38a99100a2a8c7f789bd06f606843da819714260c5c01681b314c6046c52784d914de038484092bf0aaa257c3f988bb0732063c1cf41b381da0124214841b0d9e4cf20d3c02d01da139c153419781da066402482cf0f062d2c0cb8a391546201454c84e709ea41b42788989149e082c02a89d8832f01243c182cf169603b40cc87b909ea13c40cb8809131e015c52c419781da13d40cc897f00ae28b20abca6514c218c452f40ed81da01240cb8157034e1ddc114819900920a8495c82ba834f055c0d3819701e206640248b4b054206cc33f81c3101606da0e1c05914b106de024819701e206640ab81a716960a840d9867f036e03320d9c19907720eec03d840b013a202c52c4157832e03c407681990092055c5a581b30b76272a0abc197033201241df83bb0efe1ddc3c18157147628d44e58a07215e278c51b81e9168625b20abc0490eee055c214801d032e4bb407641a783320124214801d1466070c0d38bd51345070e0cc8a33032e03b402481e3141e07943b0877f0eee29dc0e1820313a5070e15a89e913f60de40e142039502192c83b89e883cb0664519831701e20a3c0248b4b150a0df41cf88b711220a84847826713a629dc0f38b2a83c7065c07880490f062d2c0cc801d00220eec15083670daa423c83689a313d229dc4e982050cfe01940f285311489070e18b828f077e0ee41cf88b711223f6416c8a7703ba1dfc24b419785aa0664024819703861ad45198a3b103228e20cbc197055a28ca076c199009200b40f180ed12b632b20f1c7950f2e0a820e1c777169504661df83bd023212d43cc80db0efe416206dc3bf0776) (ReplayFast.packedGroup 6 0x10c40654089834e022409e8e3905de04f404481a71c7225c40d38089027a0b0c6c98d9121760692161c089027a069c71c82c305df02347bc42c3811204f40d38e39027a0b0c4b841a78636406c1778089034e342c39784610d36186c845930d05e90c6e9ff81a685df069c9ff901b27fe0b5439784610d36186c845930d284618b404481a5055e05b41f6901f291e488a0d3c19908c21cc413990130c42511a0ccc3932035022604482ee831f02146e14089831e0e4c80d855508c202220c7c199011e069c2308085031e370a0ccc08f034e4e940cc83198136388a18bc159224d069e04781a72106069c17793a501363882101c4450522148c1014315897215a20d3c2ef0726069c80d430d888a22248fc8269801e0f4a0d3c269010a370c25082ef034e0bfc1fe84610b3e13249778db30b265254181c2111b6109a61778731034e118434d930d0d5a347404282691b8a434413d82f5a4a2013417a42698aaa09a217fc0851b75069e17786ad1a3a100c0d342fba6ce100c005860e85eb488c7ea87a71af9069ea11844508c21a6c398930d034e474492485d70bd2126c52a860c85df023c09e82ef05ea0bde04d8e1c85eb1cc404c92f701710bbe09e82eb811e02146de42d982b6529215fc48d0c9d09a66db8dbb1b8600d42e18268812b04ec13b40898e624fdc8339132803b007488d8f78803b00746de80891c39007604a801c836711342288e98827b06cc04b83db057e04f4161c8750b62547a15fc1b309410abe1ac8e8e81ff00dc173815101fe4c12156c09b1c4909de2c58507024508a686485a882471234019812283670ab40d942138452026c10942299a1e02346bb42158fbe2bb2109c08f19fd06ce80d813d07b608a20a7c5930e5211d209ec13d23e60b2409ec13d034a0b6209ec69b05b21cbc16a82af05860bac81692f5291e0fdc047802719da44f409e8db3028e0afa09ec72f25ea523c34d82af19da44f49df8dc10dae053c10a827704f60eac162844b0c5a04f42848db102a204140518b03038a161c0ac81772892084c0d9848509ce4b8414b88bf0f8e2444635856c8367034c06882e9001e06cc33e867b09fd06ce39786cd251e06cc3ea923c85d71a6c16c872f05aa0abc161862d1b7e46bc15842dd813202e204bd55f012e222a16dc16f233d0b3604d82cc85b30ab480d42cd811e3742165c805169104f621883ef02790b2687c901a85870b0c163c06909410b0e397913920950afe05482b98a46532a159c665296d0ac61788e8e855f11a498690ba855b1a6c155d101002a5442153c7c729564e62088c15f02210a862d084471e86054c08382a109520b3c996840b22ce0f348c342a18b423d0c08384a926f90a7e2f0829d851600648b742998912123c4a34293828e0652052d2d310b216bc28f84af0e9e0ba429280a50296035a148d24b02310476009811c851f529c7bf822f1e9d098e083826284770eac0eb8271282e46849fe8251047610948ea428d820e1122145c2e702a24c1a142c49b07a50a0e06c84e523bd084e6e182131cad09ae8df87eb0929099e149882284c712b4a91426185ce054498380d300321214a78916e84bb10bc2188e2e83cf1a7c0f3424b88120362122c7e90ad9090e350937e847f49241e842338b6a5582116d21f237d08a6398827322ae4fdc16085b1074a404c37f84650f821fca113c2710d424662081c10302ee46b2112c5930e46322a10ac2151b75087e21984311ca5086e2048502842b0b5468190bb1c6d084e16a8d152176396a108c1072a0d083e0aa8ae8810f1ccc13e8087217508361da889f11961b62105c16f11a9081e28a8548840b46fca194203a37e0f42100c579105107ee2d08aea8183121406041578d4e055a0fac2730d4e46620f6c3ab2515039e499929f01cd079e28e811883cb42a496b41e38d424d220e1c51308ce04620dcc72703f506de1a59392836718548ac41af80c649ca0d5c3fb23c5069e39887d5255d069691d84a0833f0d3412a419d82d21492008c01115e503be00880ee81e7004407940e38022038a0ccc0111ced065e00886f6831f00449b1418b8022443a0b4c0110f6d055e00892aa827f004486b411b802207d208cc0110859007e008801e81fb0d1c1418252815702ac9c640ed8032028ca7e40dba3364522066c5070ead001e003841310f607b2065c5070b1214e2064c035045902e6aaf84a1011e48ec6fd40b78022550a043c7991d5501fe1c792ac80fb52443a940778a0601dc280407b85960b3441340778f0a44d2035c353247101561f981b880930ff40b6402d8022451ca3b87f2805700ac09a8066803b01fc744401b8696051ca2e8256802f1e6c27c401180f601ac07880ed0092004400b84f109ca29944028a691fde4ae45ba8b4b136e27e43bf8783178a297c505859f210e1bbc4f381571779005e00880ed0b0e005c27384f505d6015c4c14017802201ec03580ed00920ee41dd801714ca29044028a691fde4ae45ba89b7017227e200bc06b01e203b4024878109d22d2c00b8057019601ea00bc08700f50046242807b005a03b402a807d09ea02dc0088243100a29441e18a8a8023015402480ed00fa13d403d806b01e20074008801700363fbc95c8b4b0ec21e0c0648a51136a27dc03b8a0906460dec14e81bf0676267a064c0ed00d6)) (q (ReplayFast.packedGroup 6 0x3f494483a903760c4c07691d5008e03d4a1b84d1273101ee08d802f00a6008438d87e5003a06b435080fd0fea308c12c8f61287201ec5a48179024233220d6c71b0fca00742c586a101fa1fd46648c23024209d20bcc35706be31b440b8ce282430704082c2a518d900be93380530566387c029810505663de47bd83351aee3dbc01782d502361f94010801d0d42032c07e8f090fea04cc5a4815107e60dea082c05300424bdc19a8f7b1c3e00bc029811b0fca0084082869329260b5400e80cb01fa3c243fa813319924e245a441058a0e118c0259176805f06ac0298021005e4bdc70f402f85aa014c010811b0242041412e92f71aee032c7bd8507066a3de402f8459035a08341bd88bf120a054408382a724ea00ba082c021003a04143fa93c502f24282082c11b0e260b54029802105a6041470f82b91c910b4e16a83350b160ae47e0410582420084a4982d500a6046c3f2801d22f61a8406583831ef603f44ab8f0902660b4c76a8151020a2ab42038057163d0b4ea9894a48573523c5cc412180a6008497b8f6e8157118c02587190b1e11643f288eb11c64e2c4a089110bfa45741f584150629014e04d805280f7019461140538156046c38c858f0fca008400e802700a60acc59e4053876610bc1fe80350a6a239447188c125c20f242da85c90b7a0a746648a9f194e037427984f109b22af46708cbf00a61e34090847700f6538a14ec7f5210e4f140bc837d00e902ae010808f01564bdc70440ab82361c643568d1d0156386c217802907fa14d447288c1079216d4a458e21270a0a746e840ab804200741d592f501564a0c9e2879529260cec205838e84f30d04611427580ca2d2208dc01d023609d40468e4c84eb026c08dc021003a0ae497b8f8281574bd413c827507560b149b2823523aa011c8ec943702361f5405542b9803a0ac4159d2f700410ac60478e28855f3324a828c5c8043406c0d58020845302146e441ab888e1f7c0aa9499219d063e8ee93c503d500d61fd82290355008601a802105de391c6df80411a1e007472682d525ea09940248deb01970ae497f8aef2911012622e816128824ee40364021806a0b5401083ab25ea215410b94d9019618b419b83a10091032e03c8d31055e0b54158816d1d3e0bac1f6948f1faa488c0d384cd05660fa201ac25d05a6023c17f9083031e0eac16a8021205a0074a798507006a02141fe8dc91d8a4e143f288e511c636c448388c112220f242b681070b6a056436681c50f8e049c06542b9828e065615c81948093085c3ea87db003a4be4124832b0d420e1c0a8835f0092482412a88a723b200540ed85fb0712102c31c4387838a0e1c1b443a1870a417ca1a4387869643321c2c3a507410e0e1c2838707063dfa1d2c445285d0e860108336873f329462c87ff194d0cde80d801d07561b34a2587ef01d61de419b4395984220145f842c3a31e0b0c1ca881d101633821cac2c3231e31b44018c6887071c6c7e740218042406a1bcc4070636069a0fec4c707c500861bc920f0fbe0082071c08f0705008601080e3088a5222071c021053a0eac1bc801d058a417c8438049055e50e400e938f06be229c0718e4d08da1c4c16540e39762038c09993c881c701e41ff8e9d1cca09dc74d4049811e0bfc04283fd1b9237049c28db0804300741bc85b50bda008412e81d7287240fc137833f06ba441c9c780ef2832038c11a810700920abc6cc8d4d10ba3502024c049011e53ca024c5ed0b6a0b4c024808f03fa0bfc01483fb287d0e3e62c8ca3100a329a14ec10705390e367e2858b1f950e2e77c81331d750e26312831b28ae0faa165cb4505962c3a024c7290e32397c0248faa86f34dbc1bc425d8cae12ec12e8e2c870f1c4c3958f82870b1cb439487191f150e0e0428cec87031fd43f782f90e961ea21bfc4db09e20f921bec41927f10dee76a8f7b08e651cc0914379a0361b3400e85eb075653643fa8379217e03aa1bcc3ab10a906662628198829f10c40a7437788aa128a1adc42f06b504de03181368333119c0cc40f3801a03ca192c81306490c8640a8320835710bc0d541b3889606ca0cfc6ab033d087e21a821e83031dd40c04375888e453a1b8c6d715910db66b48888865b155419642fb85f6154a1b5c793090d0d8e2038ad686b70ffc34843598e1e2cc209bc3b3026d0d5600e91fc86a310142d942f380c20bca1a7c43f0e810b46168926c81df03bc0c842eb85d625c471c419982f649c209ec0b91e7102262cf91c6803b02248f98089033204f487c801c868b1e5c3df875f08fe11ec27f40f3890203ca17bc2f71c710cee1f680d901390cde2c0833681e703cc267433986720cec7608f3e866333141988cc68687146c479433d95c6069a19dc5910b163cf219cc5990b26163c7a34337a1360b1208fc16f023d0cd619a858b0b263df219acf850b1e3dea199ccc9198e1ffc62e41a7a446495c1894199834e0662198c7f919910ca657883291996206c6304329902a204c4068c5e864b207c4038c7286431fec4098c62805b0e6c01642d38b26163c169431f895e034a18ecad52536332c3ff8c5e86371e6ca4242ad811e0ab2177ce450b16391a12ec43504b90b4e0478e4e8587463c8148cc5100a3172075cc6b05a6337c075880d18e1069e87c8088834b05f43f6857e8197) (q (ReplayFast.packedGroup 6 0xeac082871300b609e497a82c50196085c5a480b500ca3a04687846d251209240178120820b392403c92f71d3d03d607685a300f6007472680f5011a3e0a07ac01d025a3932076c02101da4fb407a801d004203b408d807b03020cd42c5838d0e361f940824181832a0084076807b01ea007408d87e519921c6c6bb82190301065601080ed00f600746d48da70303177c222927882f31a7434f820481eb00848d780ed80f6008400e80ed070603d40bc87e50302421c93d8189848e0a3c5ee4181803a0e0c0a58021088a06243f787bf035105e607a801d01da01ec01081790b223d142528f12829b200c5d2814d17b105e600e838300421f7c0e040f5803a03b41c1807b01ea1f940a583350b1606ac843810585de008461182590d422c147b040f5803a03b41c1807b1f06393400e838d0042304c00e82590fee3da2076c0ed0fbe04143f2802101da086403d817903021e5c07a41818312204c1928819032a33920bcc021043200740e087131b4203d2082c0ed0fbe0412096c07925ee3a8a082c07b003a36a401080ed043203d6252810481db00740d5908701da0ce41d5812c81db00740d580ed0fca01ec0a587131c9200748438021088a03d4096806506ca2ce2076c07b0042111400e8e4d071a0d04076812d0756022c7a2412d825a0b0a076c6cd0bd211141a080ed02f2160419840ed8d9a17a42228341030203b42c081a08313338c40b880f18da06546704181888a0d0436680ed199e17a44068581199904162229377290501ee3568d1d030201ec01085df088a0624367407b803a041484381ad00f606ea0c0c07b0302008408281bf00f60ab43f2801d210e06b42228283048e2f7402d8ce10c7e192c32a8cdd19ae329c201939c80b71f9402d41bf803a163c0d6814b0fca01ec10e4105835a01ec3568d1d00420074082811b1a1206240ddc58f19921f9410e4105835a01ec2c781050fca00740a580970d5a34740108445003a0a0c1c28247055a084c02d82752a0a0ea41d181bb19c22f740df8fe90c7e0df49ce8cdc84eb0ab400e80eb0fea4f1414e830723d2476c11483710c0a319c4088cda8453023c17b4105835a01ec2c781048303007410e4105812e0604082421d81360ac20c0c6ad1a3a008400e8283070a091c0958213030254149e282b1294e2e4a0c0c6ad1a3a060407583a9074606eca1b81bfa8b247520c0c4450302136c27885e9269e16040df83f5073d0416010801d029605e43f183a9020a0cc20e0ccc7029605e43fc8195198906fe0478e42835b01ec00e872d0e320ac20d5c3a5004106863fd88011995065658d85810bd2520a0a5ccc92a0a421c0a5405b870213d42788181157a329c84d805b17b906262ef94330812139c8e087990d0d060627384f107a105e6199814b87020ca209cc08f045104ae0478e5e823747ac8438d0881db0c845b28c6080f7163c3568d1d004211141e0801d068203b403d81390fca046c2d185270fbe4efca4584a52932338c2f4821d025632d43b680eb06c20d5c61f8c4f0f621f444b48891116206042488abd08ee137465f413980f60074055c08f015504b682f82c482571e5426d84f1241a120c0068afe820b160484b85e90d9901ee0768021003a163c3568d1d00f61f9408d8283020a177ca47945108120c4418587950c310416222834107561f942c7811b25ea0b1410b83a520be032c97c8249020a358c090c32b070d041697a83ab058a085c97c8249038a4bdc86640cb99c231b40da81bf06ce2df455e8c3f0be6015c65a84e5071d01ee010801d00f618b4065407ba5ea0eac1628217004200740d580ed088a0d043568d1d074a417c3e382c3050602d403d8147059604140328d25005e08a2082c39504f101ee065808f00f6041472a40b5a45202d412441058862443480588e9080214d2076c7190e52008400e80cb8d5a34740478d2528a2397a03dc07b0716377a03dc1351caa04c46f9402180f60084065808b1c8d032e04c8021804201ec048ce01011e3cfa03dd26700f6032c01085a3020a007404887e50b2203b4048871b16ba387a048c01d01223e0a082c0210b46032c2c8807b003a04140bc811b855e33241ce9087278a0ca459282bc820b046c01085a30196164403d801d02f20484389814b02563914a6c946d28de1fd46f5812d020904ae2c8801d02725364a36946f0fea3c5409581048273164400e813929b251bc3fa8105820a2ce20a5c45905aa168c2c8801d29b21fd48b48d0f1c8a39246df850702be2ddc2b68189122606540a58907237a375a090c01d024105e63f281218116393208dc0cb00f65522082c35706be0c8466740cb804201ec93380ca81eb0d0460c40cb803a3d143f283390b46032c796871b031e3322065c01d1e8a032c062917b0279032e8b48dfc80f7008404780cb01ea041404c842f003a01ec70341058042128207ac021011e4632076ccc9055e1fd41cd81a116e5032e010808f003a1c64055c0991c0d01ee05c805307fa14d2029c46300961f94226858f11c602ac9c5891104ca17f4850856f07d500be0b783ab25ea4cbc9d08d62804300bc01080531c8e4bdc0468f7c80a700bc010808f25ee0c62017d26700f600bc029811b0042342c68780cb1a1e0bbc685871b0fca007435080fd0fea308c6648121169211b408289570d42) (ReplayFast.packedGroup 6 0x12b408381ef083e1cec3308503271201cc87180d3278a006464f8e8301d506de202934f098e1334801861d0c2e118c025949305aa111448d81a7095646fc89784d109ae47fc0b483450b26060418e41ab812e012c0d592810d5a1ce4a3e84630096524c29382d50b261f3c8f493c50806400c9a792cd044613343a6875503021f84663837f01d506ae9b58bab00964a04231804b2926149c16a840320064d3c26381a723fe539c9668072834f111434f91c1047d05ce017901a818f2a848438a9a803705bc00d404f818e013a05ac14707560d2c92983690f061f8435581aa8163100c350834b0526095421181db040500be0db80b1005e45ec05a404f834e013a06cc1db04a102f62018284805f00bc25040598f324672017c059005e1c3c05a86d70806013c04780851b8a370c20080d9254d013e201845f26ce13242cf919d0016013c8ed862507aa1d5420e88730af605f43f84059805e02d416a808f080a069c0428ced1b860a946d891711b6e009c38786d708621f3c3f280d9254e016402b81731b664cac098910d121a242449a884f0df2528c0f480bc82e70eac0a3834b18ca1bec1b7836904de09b444b928904822aca06cc8eb1282239449789070d2a061ca51915d090a16d41328ab4805f05cc05a86d70a4e0b54201808f024a0364102808519da36dc6e28dc3045e100435094d9061a1fd401787e5056a2eca102c445080608920d3c40508be4d9c264859f15c6013c102817d29ea069a0b9d1af011e04960428dc6816b0b540b980b501ca02e409286d707561ab413887370581049612683f702e603141da82d5016a1c3c34a808f0dae252414e825900c608dc68a812484b333cc092424d82e6023c16a80e50172341c36b812584e210241d5914d0582090411c824d0cee435490f8ab5270e46fc3e1836c816b0964092808f054e0fdc062844f08620eac3fb946d25ee51bc8a689570e120cfc05a859308ea08644728def0dda376a153c3f7018a10c472e82190b12252472c4259824a023c72082dd011e38fc2008e3f0e2a113c4a48e3d0b12141c95388e3122209c4a8f801500de056497d4125811e0a9c12c406b82de01bc03a801300161064211806b0249006e138801a854f03141d583f7076a113c2188409129246bc72c8d210b12141c138914d22060b046f887090cee018c93e8ab50d260db212cc08f235e39020b9c259011e0b7415382eb00860fdc1da80850e1e1a54227843119da371410c860512660ddc9cf85870b1213b446687e3205a370c13281af1b6605cc2bf84c505a10a9e153917120590a9e0428ced0756113c175804307ee0ed438786950d5a1b5c218852703ba009c1528db1054e36cc99580630a1206bc11b927d11c223346e1858710ca20bc96b91ab2292074425c8159067e1bcc12a42a7828e44ac1a592dd08d60dbc1b48169112e0b8c3f042a58756041c0658151028a541c00c80a3038a167c0c8d417032103ee07d882884b3023c12c843105d60fdc0428dc504fb164c10c4259810a46bc6e340b1836e02c412c80ab036e02c413e825923d20b7212cc2d52476023c8bd826b1c860a746f9806307ee0ed42838589089a10c41d5827105821c24953927d11ca1a4c42f825304a20cfc00c914904b10a76138910284f3100c9a7426b9292396a12cc0cb1bbd0916138951f002a01ba058c0850161089622f8ae305f5081622f859f26ce1324439800b0de6496a0c1c3ab0b3e04b20a0c10b20fd031e232814108062b8a058c1b7094204e404782d5030602c46e28733003a371c06384091b7a1c8c1fb808f1b8616240d0801d1b8e10c423a88e3119650843e782730bfa329437f807f0581060e04780b11b8a1ccc00e8dc7018e10242cf8dbd07ee0892058c08f003a371c390840119d6339c0c981830342370c2c48507254e23ac47188e7105a232c4888839040a36f41da804328424b5c30484bd21f240b411785c10cba02c4013805d064e4f4c6d880f710a600e4256906520ea36cc0b182448163023c353827301620094a148db3265604c48cc4205811e00746e387210802370c95388eb105a118420190f9205a08bc2e086590bfa09cc35390f507cd060e04780e30b3e05046de81830606023c6d9850900860ed40588025265604c40fa41838896119420092ef0972060c0a7414188060504230859f099246740d2861f251209ac9f440c788c2100c57187330c36031c84582f481e716247f48159235615ac43184b911d203cc9a741bf90be44220dbc2d5011e08140df82fe803706dc215801a837f02646fc81bf013237e4218858922f638ac1da83f7043238cc12c88e304e209e40e08e3484f353846f38275828e319212cc4310b12113c23a870925ed08664999277290108160478e3724760bfa0e0c73525ed06fe4a48e30837710ac96940cd8b1203320d6c14906a606ae96c91fa83531cfc00e873c81930fc406441a188a211346e141958866112c1f7941d280d062e2df82be831316fc34a83c483030ea41d18312825b05cc0a381ca82430ba418f411b88464642082ce511bde52446ed40f5820e05440e740f387da4a9a065c15121c501ee220843d1c890196234818a80b70064079402f81da01ec010801d050603d43f281ab210e00bc1c18188805f008410c80ed0356007484380f50fca0a0c2d1807b088a))))) (q (q (q (ReplayFast.packedGroup 6 0x46d446188e71d8901ae047908302721c6439a902d011e0214673830f027240cc071802907fa10bc1e083b30b264e1476280211b6223944718555204e167c55881071182232c6d98dbd15760f1c1e492d7035e16f406f869906d5014e01782d50c16014c035811b013202e40798d25047503ce05c802f0c160b5409b80f322fa33cc11d4137817200bc30582d51a2208ea08dc60b07fa420c0429033027203cc6d99385051a36c2079c3fd0766018c28480f280d745ec029802f0c160ff416a830f010a038c819813921061c3c0358dc30b124a9c1ad88e51b8a23048f08e691b6101ae3878695215636cc0318509026e06246d88ab11b89014e017860b05aa014c03580990172046c72a8e191c8609ac2c481978e46065208dc60b07fa0ecc34a870f032e38444a48e13046e4a9c03188e51bc623040b7827123c201d408d8dce832f1c3c34a860b07fa10bc1d99009117e230c473844f08ea09c4a2a85931c9e259c00d8dec80d7182c1d99083205a0214819813905d6501c3878195117e1624a708dc3225636ca029d17b005e182c1fe842f076640b404290330272420c2e390090d2a1c3c46388bf126a53841d586b91b661f1c929402f80d62cf40f3805321f601ac0f3802f00a6023c1c9801d08860b5467f8e1d1c4e382422583f70866009c04b92c5051251c40cb87231c4612942d0928903723894ab881e883731e9c10d41978a2651540cb829a80a700bc0f3806b0372014c04b8213011e087411481ff24f6389a0ffc3f7076a113c16a84330e1e1a541068e23094a16849f5912303fe3792029c1b9005e079c03582d5043e023c0298e26843f143ca4985ed23be49fc1aa41b9805e079c03581b9012e023c10a8e268373110c16a8433012e084c047821d1c1206e4227869500a638741fb939f1c4a083471184a526864fac2d085b50ba6178c6f29153294215244969378841b0a6c86d94550fc612e4132915b21ee4b5a029c08f0372087404b843326d2388c10682ad0802014c2d4420d812e4da47118463225a37947f4815923d2099410982d5080a434c1a89003059a17f405094671276217c884812722d900be035802f1965079e035901a83671684789417382aa144c8b6412582aa45b2035c08f00d648ec035802f05fe48ec0b984a1003a049484184a50b42055c0d980851b8636f41fb929303ce43e46e287211b6200941fb85a1086640b411781e98b8214d402188eb11c6239c41688cb1072197496b805d0f3a4d7a0f3c73308121c8ca6241578886055a0b9c4a105aa05cc841406b805e0b5403581e7011e07a20fdc15503f507a6717918d1c6e340c0f48e33041a38d42d080af1bce018c8bd8e2b05420ed402189331ba623340128348841b38cc38a8d0308661a541068e310b4202bc6f380630a1a4fbc8bd8e2a841b4da414d8e2b0fc60dda0f4cd03242d079e035808f05fd040e2cd935a80b301641b140f9875603e2035c02f0206079c16a806b03d2085416e41e985ba07a455741ff92ce24b20f4c2d500d60b5422182710b4212949a184090ba6178c00b83d322a6002c007916d0a9245e4073c35f20f901ae047806b1c7639540c68e5103d2039c8e28e1081cf38ec7288d11045e039c2da844528de547c350800f03b61b4c1ec87bb237d07a649988d31282031402183f7043e394c10c8695273e4d741bb8e1104ca5154727855924b2018c8be8dec80d746bc10f806b011e394a035c08f03d238ec1fb8e550e1e031472785350d2a344447194a11bda09c403541e9811e38ec72a89490189079e8bd8103805e0b540f481ff03ce0214081808f040b371ca2184a08207023c0428dc91b7a12842ce870f0d2a0fdc6768433020640b48b88dc5126618144669113125e0994891849f05a1040e6de84a10b3a33b4221939f1b8a1294204820507a609bc136810322890816252844324864d0c20485e307a60034007922107be1eec56c41ff805e07a4047808524ca37020f4c02f03d2023c0f381ff010a37246e18dbd076a0fdc25093eb1b66080e031850d0b1e0d620ffc1e7010a37246e18dc71b7a0fdc9f681ab1b8a163c3f28219081e0dda0f4c02f05aa079c2508173880607fc923800b094a110c0b941e7811e420a0b9c1550b4205ca0dbc7191cc106ae6e287151b91063672a87151ca105ce00b8ae922ce4a42058c34b0d42095400a80b10526108c18d40eb8b1e395a044c90504aa3fb492a402f805e03ac0b980890452025c16d9403011e3794031801d1c4e0fdc1da8e230e4608dc34982aa823f00ec98985ef09a60f52066c40922c20f42044c02f167a05cc075802f0452023c10e83b507ee02246f280630a1203345db80f38b260d62066c08f07ee084c04b843105aa11140668e2308ce4a040f3800b247209f415640cd9bca142403183f7089610c42c482191c4a50cc0f0848503d2033429b820d1209022610e808f0452025c0798bb70d2a1c3c08f8e230a3e20949268088823f0fdc1da84310b1208dc10c8e2508122932079c11f01e6388a08fc44502de0fdc21885890432389420485df07aa003400580710846051c08f40f388ce147ca6f40eb81d600bc59e40eb805e05cc1c9809703564fd40db818d01d64dac04782cd1c4653cc0798de480a738a40298e2283d3149c2398eae81d710149a784cd27ea400c231804b24d6) (ReplayFast.packedGroup 6 0x6c7e142b980363f02159c01b1f7d0ac600d8e46855f006c7c742ad80363e5a155c01b1f310a9e00d8e8e854b006c76e42a18036360a14cc01b1dd50a4e00d8ef0851b006c77442898036375a142c01b1da909f600d8f9e84db006c7e5426b80363f12130c01b1ef9096600d8f2c84a3006c78c424d80363cf211fc01b1e1508f600d8eb4846f006c737422980363c6a112c01b1e39088e00d8f06843f006c78b421d80363c5210dc01b1e21086600d8f088427006c7e3420d80363d02102c01b1b41080e00d8fb683ff006c7d841f380363b8a0f4c01b1eb9079e00d8fb283cb006c71c41df80363eba0e9c01b1ef106e600d8d92836f006c7ab41af80363d8a0d5c01b1e9d068600d8f60832f006c76641958036383a0c6c01b1ed1062600d8d6a829f006c71641398036387a09bc01b1c9104b600d8d0e8257006c732411b80363a8a089c01b1d39041600d8e9e81f7006c74d40f3803634aa075c01b1b7d038e00d8ea081af006c745401f84aa472400f40c1868e4fda05cc3ab24a502de2fd921523b502be24e80d0814b10640fe409b8fca2a8204cd45b0a91006e04d801a811f085c58a408797e6209a042c73321b900d60aa87df293643ac3618f12805f547c00a91788037021404c808f006a006c017802907fa10bc6fb8cad1c46021c29a88e511820f1c24281b2810f006c047802f195a007438c8e28810b02140478035003600bc6dc80b7195900d600d8035012d014e052834b261500d600d802f011e3884656801b19fe00bc01483fd085e0b5400e8e291d8a4e144728dd11182041c1e383c9090a16d4350901b02a203f4069895727320b84a2691d4803700d400d802f00a602648bd80b907824bdc13891c50d42094400a81db00e6108c2d087df088e1b4c2a484a7092d014e01a801b005e0b54029809922f602e406080d7011e021c2178e411cba02bc91d8e60815f34843a4823b1c2d021e04780871f7a39046908ddd047639642c780ae81bf109403a40af9c2e34842d080af1be2028472c850d00c6010c7308d1f1a3600a41fe842f0766037c34b8699036e11d43f288e511c6239c85a88c10012244441c84bd078e0f240e981df0ada017414c816301f5037e72c850d00c60ff421783b3036e49f206bc0c122f602e4217860b01ae037c22680e301d6168491d83b31cbe34942e29011015e22fca3d8df281d7182c2d080eb015e341c0898d1881d71a5430583fd076603cc0898def00c61434075835881e710bc1d98de91c7e53a445f901081c70f04205860b00520ff421783b31c2a17d41e488bf1186239c071923b0c160ff421785a91cbd038e4658a47089a1a54387930128f611d42ad855716d64b5c0b78de881bf182c72b8e3d022648ec72d40d79fd6021c478860b00520ff421783b301ae168406f8ddf1a4a390c70c80af008640246f988bf1192018c050947b105e1a4c0e8827104a1037e2a3870f0d2a182c1fe80df01c6378c2c7819481c70ff41d9820281bf10bc1d98de91c1a53a4a9a40d78c16345490b40c1a2f64a4c05c4053813200d416a894901e500d60478053003600bc04284a11b8633ac67381a100520ff421783c1076600d46e3801d088e37240358dc5035616842d487e50b1e23944718219118224441e383c91e9212142db8db1251a36cc031850d01ba42d42b6829911f6258a035c735004100d66e183fd085e00d46e490f91b6e402446188e70e4614d201acdc30d2a1c3c2d0803500520ff421783b30a6a239447588e3118225044b383c722ba36cc2428265029207c481d4053811e014c00d80850409014e2508053005e006c16a813900d643e430580851b8a404445f88cb118e20b42df872108ca038c2ce86ad07fa10bc1e0902d0bea08bc7dc865d0bfa09cc353879d243e1c1c3f58565018236f4205844b03c9030649581670992521ca81928880d704e4232808500d602ae87c902c80d7182c1fe9009117e232c37593f3295236f2029c4a1005e182c00d82d50b3a0214071803500a636f40898dc5047a05541d590eb298e072c1cb922c80a716743058085252636c4071870f0d2a00a421783631b8a16fc80888c7118a24d44288155075643ac35c812d01ee1f1c995837327660b5c06040358e1e1a541fe842f205a171c80488c7126a05541d590eb0d721f1c172854c8037023c00d923b0942006c0178085210600d40d08dc30b12014c6de8085003a371c87c81972059014e00e8dc70b120d6c3758dc4806b00740428dc721060ff421787cf006a371480887210b7e231c461893511ce1ae4208814e806b420c00e8dc70e6650046de85930e4606549078db6803700bc01482d500a601ac04780990036035c05589491cb602ac21792f7238a1cd470c80350255035e04c808f01be046c079802907fa10bc8bd827128de547c350824500320054007815902de01cc762841911ca238c46088cb078e0f248f084850b6a1b4c1ae835f01ae07cc082411b81320704079d17b0171037e6ff81c11ca206348bd91c51c763ab4708401b9cc2394c702801b054e45ec720401b81be006c6f840df84e2515472c85891a420ff4a4a8ddd020e0eac0a882bb038a090456d406b80a600bc1fe842f05aa023c04290330272420c6e3806b270a3b146d888e5020e2304130406b811e420c09c808507fa10bc816806b1b8a)) (q (ReplayFast.packedGroup 6 0x236443180a700f20bfc096831b00c20a240509149235620ac19f815903a20eaca0b81cd245a093a05fc03100f20c6405f8079062a04dc034820da35e406a05fc59f00f20c5418d804f03ca020c09c820d05fe24cc466885f0a4e0eac07a8289066202848d58317017d084681f8194817f009449988cd109a02fc41b848523be0652106c0790106060c09c41fd80f2053a0ddc2d3033646cc0d540538376014a080d33f29a6085c08041a58a0e50b2053c4ad020e032c0a881210032029c05180d3224a505c17081990625062e386915c830309bca07415f893640d20abc409088616849a184a50b6a174c2f18017223e1b020a2c0a12292465c415413d8d2a1c2c5704125801e0f3c0cf822c821b1a8422291f906da09a207fc6e90dca200c3fc918481cb121478940c58606039418c40c1861e031409e409d827604cc11e408587564bdc8e2951f12ae453439a8019001e4be41a2824880a300e40a74037887e4a1a018c01d06ae01e48248037058e030404282ff0512028401b82c7013a014402781e5008a055c19882cb0a120ed487c8195006207d204ec2c7013a00dc060c0cb0032455a04ec09d010a0b2c17f82b105120cc40b091ab1fda02a6482816a813b021416385a100d205541d590eb0182057a048c409010f16842529343002e178c2e99153024902160349429203500de03c803680bb06040e44037a0920b1c02e803700ff167c1084037a09201fc096805d058e041c034815107564a4c0e290cd006e1a9c139819928560aec3998248806f0b5401b833b293e0b9c07f828b20e247c203fc05d058e04b40a2407b80f60c5203ec64506bd017600e8079029e0d5c02e807780f20a2202ec07900ee0174232807d00fe1324a8180910b3e42ac0d2809d0152020c0428087043102a68f088c52016123421c950904a10276855859f0992149c1f683ff15c6254419282512512488c284813109f614045669025065e48943e78bef057d0246040820d01060964a148753010f142409887cf031501fe02e807700fa027403f859f03ca478445f88cb08ca4bc425c92ef195a02160f682fe80ff478445f88cb010200a41d9804100c204f410692f1010612e412c807f010a1d4a03fc439091a47844638935118a402c2df807f117e211c232851f0afa056416093190d2609949bf407f8b0e1f3c1a4407d80520ecc020806100fa54bc855807f05720874041901101420d6c6af407f8992167c0d2950308ca144c877808305aa4a24875813880fb32b487c809080f7404409b407780f232b403b805d00f612342938465087250042cf81e507e61f3c8f088bf118a232c80592f109724bbc17f8331266501eea00808708ca115c1f991e1117e232c9fd830480ef0b2c16a805d08ca01a4163892b025a0bd40f2845707e643e49f9902d0bfa0b14804405d80f20a24158808300ba01dc09c813707fe0b2c03d942905fd01de03b805d05aa00a48b982cd1abe12343e78187052e24241f680551186118430d92511fe646041e5930900fe16d40d594bd050101ee0b0949080ef0174041807b00ee02a203dc25700f601f203bc2d504ae01ec03e83ed07e6021c03b82d904b101de230861b261207f4571873305ea0be484585a3021a1a9435191210f4601dc343407d810201f41264257810250a412c405d80f2020c02e407f8d4e4e5c12b405d80fe017409c40a987fe02041064087810204f202ec0290082079416385a1010e1bac09b9011119220ec87c8195045e44fc02e408787fe1bac09b407f8512115c16a812d0272020418185a100fe04dc80888bf11960c142fe808721f217d490f820e810f115c80888bf11960c142fe8419083e0d749fb407f80520fcc04083030b4204b422b83b30082018439990f904e6065480488bf11960c142fe90130dfe1064211807f05fe0216050808680ff0524a1880a9284e01fc042435f925a0b021aec273272d0b661308d5f0b1a0b62176c72505d90d6e04388be812300cc21c83b300c206540f28137008a479445f86a704e6455c9bf81d120560bfa03dc07b01210d66220802a86af01e418a427b8f9a09ea1a9c71f115d09ee221928d02321a8c19c40ff875603fc13d4349a4820b021a2c15125bd0cee0a891e6858b46dc1f042c18f9e1c7c35c41198a3204620cec19d023109ee16082c504f608d2176c71f03350b6614282d90431056e293843f00360c5203dc15b00f508ee2e394a2823f1e6c08f41119272044202cc40700b1000e206800283b30bb411d41ad8d5606b2076c55501d906660ec921482eb146c0cc407795ee01da029c17500a50ce62588ad283db10dc0f642f58e660bd2148c4450521032638b80c8866f0ad4a694335a10e1fbc3df854882bf4c5c0e54007887a0bca001c003000d044635091f9242a46ea048c111012101ee0af821e8037006c03d428f80360a3a199c01b28e506c600d81b08663006c236432b803639c2194c01b1fa10c9e00d8fce864b006c6cf43218036353218fc01b1b490c7600d8d988637006c68543198036393218ac01b1c950c4600d8d9a861f006c7a2430d803634fa183c01b1a5d0c0e00d8dfc85ff006c6f542fb80363bb217bc01b1b510bbe00d8d9c85d3006c69842e580363d9a171c01b1f690b7600d8fc885b7006c77742d380363e0a166c01b1aed0b2e00d8e44857b) (q (ReplayFast.packedGroup 6 0xd945d2408f811e0c4a095c1ab024302340ca411b811a0c62089c08d0629042e046814e813b0cc409a809d051904160e98219050a0ed48154103887e006c15e4101811a079206bc7f1030a035a07dc3b5004e1a549cf813700be3fc2079c08305be406a077c08d03a503ae818806081d301e416e82df013d038e33b824681af0e6403a40c7803a01f205fd26b00ee49149cf82ea81730ce422186a3023102c6a4981b8815f05640d24005800a0caa054c005060d026600282e8810700141534081800a08da03fc005025501f6002811a80f700146da4079800a044a03bc005020901b600280fa80d300140794061800a03aa02ec00501c5016600280d6809b0b84a7e401f8d42007a020c72b0e3e2eda01ec19903020c4a018c15112ae0172002c08300f204e41638079000a00c40a7804100f205cc1584031800a010403c82b10b3604b416a803104de4252018c079009a079405f83f3025a0b5401e800500b206542e39009118e22fc49a88cb28fe12e405f803d0872001402080790562144c2cd803102aa0eac9e887c721960dbc20c924d0af5016681d841f0d5201aa026c005008201e4158859b025a0b5401e80bf0d2a1174356845f0992040c0b392650fc60e6c0a782c700b204dc03d870b118e250437185fd163a042c8754005800a01e41654041858e0104002807925260b2a020c2c700ee0104034901b00f20014165812d01f10106002807905961684096831b007a00c418c85550d5a01a417f81610082053c252844302aa2bb4107916700220cd43ee875b019a1c343f2873720922df41d590cd0f520b0a020c07905fe009402080a10a1a058400282cb0b4200f401883190d2a116c2aa806100d20ecc21c808323860bcc09c8127105e07441d581cb1606064201ec04d00f20c5403c904900f2001416580810606510c03c82b1000a0b2c04083030b42111c096831b01da1a840cc803d00fa0524a18928d035a05c43ec849900da01fa01ec079000a0b2c0408303025a0c6c0ee806900fa111c7a4806b042a53640ed803d01dd01f635081990b4204b418d8155075653648d2404da08e0d5c03c8005059600c418c845d009901b615b8aaa809b40fca1c839103ae111c096831b0fbe4e3c080819f00920bfc1448565009a01ac921858706060574158406b8b42083a026c565040e15949c6809880931d6c3a685d92a8901161a3912504a9001e17e8309009a0de2002c52700f202fc22e80070562141c03e810f02c200140f2804500d60124198806c809301ac1638079000a0794022807d000e0ac4096831b017e041c05881270242162c024826501520d348fc807f0032003c05740b180d601e400281e5008a001c158807d02c2141c05f845d00db01b448c81a4815309940f5406d88ba2124432806d022a099419f81ea80d701e400281e5000e0ac403e81610a0e02fc22e8061062a056c06780b0800b412c03c80bf000e0ac403e81610172117403583150d2a056c08785270662001405440b9817e01e403583150d2a056c00382b10a0e04b418d845d00c201a425080b9082e0ecc053814e817301e405f8007056201f40b0845d122a0692035c079017e001c158807d02c201ac14491ab08ba217c058406b80f2149c0349227029e097480d8079000e0ac403e8161017e117403580b192260692035c04100f2001c158807d017e23042c5806b009204dc13291b5042101f6163807905fe001c15880bf01620654a608265271e0c540ad807d026e02e40a78583090a061c29480b6817302fc34a826500f2001c158850708ba01841d988a1128202de34a818a80fb4e3c31680bf00f204dc18a870b000e0ac401887370fca1f3c0638079062a1f3c00382b10b1602fc3f2870b0d2a056c283845d00c2228403e8941122e1b8c3188820816301e417f80b104ca09d2058c07905fe001c158812d063602fc018806901d21a4c34a83152096063c3f2806b026e02dc058814f0b8602e43638c37056a08bc5e840b1826e066418d822f016204dc0f286290c0a30e415a8bd6816f01ac0108445285e1b3c2f48291016e11ac201832c80d746bc03540e980f2001c1588507017e117403087e50b16057c18a815b0e1a1f3c373893b127a241c49780cf11ae245449f818727a20edc0d285691042208c3b385c102ca130419180e882bf01e400380bf02be1c2438d8713004204e48d7813682bf01e400382b1017e1f9422e86e7127a24540d2815911a9036606880d301464ec205fc03100f20c6203fd12501b21d7a003c0792a5e01e40be8195017e0ecc018831900fe0c540af8509000e21940bb904a82fb02fc21b83b3006201e418c807f062a1a54030845d02be142444f892d047505de096831b03ae060c0ac817d02ee46ac11a93910511060e2cf81d70756505c0e693fd2511057e03c815e80ff01e403f815fa2560bfa03fd04b017e057c0f6904b00f201fc144415f80f204b42cf83ed07e60ffc0f281370992493c00a804d0282044205fc1fd00d2406c03c831b009e07941da80bf00620c6434a845d087a149c0308183032a057c17f850927de227c09b89050b06121425683312315057e03c831b009e079409680310632057c8b8813707f24e6c13282d08307060c03c831b009e07940188319017e009c1da869508ba04b421e80410b3e018417f8509082e) (ReplayFast.packedGroup 6 0x12600284090016110400d800705aa008c02994a1125a20f40ab8067013a04cc06584ad24d6041c18e80130146016c27f84190a4100fe002801b000e23c416a800b00be014c10f82ef04da07fc1da803f01d20b7415584410d2a07640d7825f009200ac05382988093001c421883d126a227c0ab8509056500563e78014807f42dc002401b80360174002923b0181009e005803f0091006e045800b800a014c17f8057018a001c158850d00ba079403b806d000a0a24012845300860ed40138315025a0b5402982712476076418c81950d2a4e7c09b84090036168422184a526860f4c2e985e30016003c8a98073220a039c2a4401b800a0a2417f850d00c60b2c00d809d082e23648e18863028a056406f407783ca014c17f850d025a0b54053806d800a053c1f98027062a042402982ff00c604b491d81d9063212cc0ca4027800a01b497b80050e6a04dc01382cb003a0c640368007056211648bd824503ca056449991b10349009e002805305fe01b400382b10a1a018c096801d063201740f283b5008601dc39a813712660764122951f28de23340ca815903a20cfc949885f004e20dc00482890166045203bc00525ee01b6002801d018901a615c893303bd01867f480048053150c014405da2f6001202cd1e90009015e91d800480a70a740024049800a524c6c48d9528d6346200ac0230dbd001600280070941001680d805901ee0264110800500a6005403684a70932483425085a100ae111c1d5815500d61f7c024934906e613f40e490cd20ad016600a806d00a61294041800500f212842d080ed0e6a01dc1ff805700fe1214030903909fa0202029c01500da00140d984a0800b1284030805d01e6014c03e80790fca0174386801500da12840aa844300c2088404c85a115da129403593eb066a1f5c3ad8ad926261cdc8168b49017e0012029c06100a601fc02bc4a1002a4a4c036405380a60b248164053803a017403c825f2036015ca148053107a0204a61807a80af007402e808d06b250a402c4053803a0174220801500da026407c93f701020cfca9b401580a60204075807b000e01e42c58015003a01743e780612036008c0999233121e21149de825f0155014e075807b002a007429380b52035005606b8061011a01f4030801500a6141c02c805705aa022c21f808300f601a409d813300fe51d404040698132008c02f806704be40b41d5803b22e2075c43c93fd00ee505c9f782eb080601a42f791db014a02f2034c403007653941ea84190679015e030884310822504805850702d602dc06a813304ca01ec13a808080a7022c02c82df00f5005607a80d700ba018403e80530fee01f4030805d01ae03d402980770e261f9411080990aaa40b4117901b002a0fb435094d9031e04340cc808b00f6015c9448ab3056a2af200ac05d00fa035c07a902d00ee0184029901b045e1c4c3f280990aaa1a840c7819900d2100c17586290c0a50f45eb84a1056a090c00a4069994e2ecc15a810c80a701dc38987e50b1608840348099015211642838555087e017c041802107660ffc0d4809500fe03fc816822f236a170c7dc88c7117e181c2ff882d12220374029865d034a15a4040879f01c20d3c0b1820081ff0ecc21f805f01fe48fc3498337207503fe21f8023117e022c9ca815100f503d602e820d0106017407a8735203503d61e0805d01ae155401040d780c201e40039168818f14344b78fdd2171023e09a944e809f078c2e8806a806311640d2402982d2401a003c08f0052167c030912b0102013c041803107560b7c02e800707fe03d4a7f807e809f00a4030808f2256088402782eb2036005602183b5010204cc2848023087e017c1108099014e01fc050801500ba07d403e8ffd27de20f403b802b22e2097c816401580860ed428480c70d4246bc3fb8455233201dc816826507f208bc38989330c0a23344698907128220b407f865a800f00a403b86a100c2167c110809903320bc40b682eb07da117c264924f000e050400a8110811f00a403685130b3a018401881552886017416f9105010500c680d8029a806119c014924d2502035c00a87bd04a900a614d81212aae167c8e382d502f654aca67808f0352553c2158467023e0484a01811b02f6500c14d859f299e023c39d825d05aa54ac2bf84cb099212e40a181e5029e010c22a802907e646e424680310511050e0468121a8060a6c2cf91c705aa05eca9594cf011e1cec0d4954f0afe132c26484b90856357c16981d30272010c22a8023087e04840498055237212341428031820e00c2090c2d502f6167ca958467023f43fc7f1408fa8060a6c0bd859f0afe13248e385050286553ca9594cf02ea0b540478d5f05a6074c10c8063023e06ac0908bb7087a3ff449686f904be04e2090c08f28060a6ca6782d502ea05ec2cf952b2a9e471c215851d0afe13246af81d30086047c0908ae7012504860e9809f086e06ec85186ce823f1474215811f0126056c04f408fa806046c0ae808f045604820aec59f238e14740bd857f02ea553c16a811f299e057404f810a82bb167c8e3817b2a9e0b54215952b02b70d0c367408f8536167c0a1808f02b6041c04e415b824e05ec2cf81c6811f05ec2cf857f099654aca6782d508ce1c6c0ad94cd202e023a0adcbc315be2f743fe8bdb1016)))) (q (q (ReplayFast.packedGroup 6 0x654003801d06320ac4115814f07e600843f281510df62e443418bfc8047027c9d1401580021ab404f814e8003001c011802f05620654165822b002a078418a872504b612b40f781070b6a469c4578931024e21dc00080d2807f015c01f40158046065409b83f9000e0ac4229802f045600e425680150632020400e83150e4a1704aa880570d4e17f403e8700802b0fe4017939f0e2e0c54119801480470f6c01180490196023403b80b100fe007422280bf23a651d49ce805d0266054456e40b180a6011c9cf80c100f1008e01181e1011a01fa011c08d00ee011c12f8023026651d402e4023800e01a401193bd1082402c0b540038006038a002c0b1000903be00180ee81db000c09540c7818e0012075c1c3000903a6001810481cf09e4002404180060102070c00303750136026800481bf000c17640dd83f6001206bc3930009035687d8004819f082c002406580ca0012065c003051d025e001809680ab000c02a40c581fa0012060d13b000902fe00181b0817b407400240b592ae0012059d003000902be87980048157343400240a9a69e001204fc0050006027a053d17f0009029697980048147464c002409ba7fe001204cd0a100090256a46800481274e24002408f80060d52043c943000902167e9800481074354002407380e60012040c469000901fe0018bb680fb000c0d4407b8006024a03cc00305a501de0018d5e80eb000c166407180060a12037c0030e7101b6001873a80d3000c13040678006096202ec0030431016e13f800480af0a1c00240538006066a025c00303a501260018246808f000c0d5403f80ea001201ec071000900d60b78004805f000c09c402b88c60012013c04b0009006e00181bc802b08c4952893280171c3404d950c8007001491d800522f6001400d80070016008c0298003002a089413682030a1a0ed4021802704d604cc0158047052500ae002803d0005009e00280150406010c1da8053044a006c003826d0a1a000c005802325260a4c09a8046802b000c01380150036002c029802b005e086c0218745047e08540028053005e0054001802b043624cc46889150036001c10f88f1043a02bc122402f802a009c001802b0036001c478800b00a600bc093813502660eac01a8933106e234407b8915039e07142c385a102b2015c97d82b2806b07cc94981de805f000c00d800711e200d4002801b000e07fc28680b105aa547c0178245007e076c20c815910be244c0d2806b03bd00d60138015000600ac0ee801b000e014c49988cd10be00fc02b85a1006900fe002946f048a0cfca7c402b83ce0ed402180050056014c128801b000e084c286800b004600fc17d80478142089a01fc005007b021400d402b80a6094400d800b026a04cc17d92930571000e01380150036001c478800b00be014c01580030346094410981e708821a5412f850d076a033c07d8129119a04cc17d929300d1000e01580270036001c478800b00060b8c41b80f7007a1afc081403d800a24cc466885f0016010c3a293a3076a014c114801b000e0b74286831f05aa017c46b869304e2029c16d808f04a5000e117800b00be014c220939f0e161a5412f85c103fe086c35e80030a1a4972015c027002a006c003800b00a60894136820306520c9c1da844104be17040248293252609ac0998352804f001400d802705ee07640c64027805600f400a801b000e002c02f8053004e0b9411181af03d2011c96a4027800a00ac01e80150036009c10281d8804f0014029801b000e009c02b800b00be00fc9f780b103b1015e19982b30a1a087201fc005063e0762013c005003600fc0ec831f004e0a8201fc00500360b548af84430bb600fc058806a807f015c102803e80af006c003800b00be014c01f832105de0c7c023c50d27dd00fe00281d9003500ae002803d0036002c220802a807b00148e28005002a006c00388f105aa002c029818d044606bc0f4818925aa143449988cd11a2217c48a8957048a056486a91ed034a0eb40cb903d034100ae18f81d905c9005600a800500360704002801b07560b5418f8271229a08e412090d500ea01bc21280470079005600d82d50016014c22082df002a104c1da82af007e07a412f80570a22055c0f98937108a00aa02bc00b002a0ed4101803f03d2097c029821b0882008c0ef813300ce210c49a86f8807f006c00582df22e20aba00ac005003600fc00388f100a6005402b805b06420764111405b800a006c00582df00b606dc15081d880b7006c16a8409010e1434005844100be016c25681ef0b0616d40c681a12a1e528a02dc0050a1a010c00584410046014c04e827122e206340cb86950142470c0ac80df2331015e002801b016207640f440158036002c16f8441007e008c029825f002a086c10182af0d2a04a4204896703e6436441e805703bd0056005825f00360b7c220803f05aa017c02980150056210c41e893500921a54094950d047e055c10e4049800a002c029802b107e20f4021802300be08940509537294220ac19f869303a248da00ac00b04be006c16f803f00a60124112827d05261434288826b0266162c00a40498016097c00d82df0882008c029869500920a9411f929329420ab441e80578266019a024c6950016110402f8053009208f40f785110b6a08749f8892d2945) (ReplayFast.packedGroup 6 0x5e41ea849b09561b4c05a800f00424a24a0c8254802b0fcc0914013803a001c00f807d02961114141834100922f72008c001012d002e15887e50631000e001800a800b000c0058013012e001c00080c1004e00440b540018006049c00280008023162c3e780090e4a243449a8941122e023418c86f9016e1f941334005806a0d2c08e8004801700641654005812a00d4211803c800700a400184430035000e017802b000600a40028797066a1fd43f784a506021d540358024800b00cc01680050052000c0368015220a002c28a8010800b00a404f802b00060c7c00282ef05420bdc09e84a5040a102400b4011801212945909167002203349898049294e2f745e1880b0299002e0148003002a027c01582cf03f2002c18882950fca129465a8c3f01762d22016c155012d000e0018029013e2adc221808101561a9c053806501d6145c28a802d15b201f2001c029013e000c16a8443000e0204048807d005900ce014801a805b021c0169067010900a6004808d0052025c096926701e2111c027402f8b42025a015c007012d00a603e9266804f00641584025813e2ada011c9390249008618580448003000404e4019811a002200ad09900110036000828880170004186400980120004038802f001601dc09d804d00ce001c034800d00aa09da006c04d00ce0024017800100e2002c03b813b091a00cc0308159006a017405091ab10c25242005c009013e00bc21d800100e200cc005800d0096010c0458067000e16840348015117e03948ca401580ba1434025800100e20284004802f026a10ec02f80331fda528407481170d26466a006c059012e009c015807505aa02bc02d80dc8017002404f802f011651840334009801601fc00a806700120062005c01500ce002402e802f00be003403c800700d2000403886ad0882008403b813b02d601b448281470df6002a010c07b002a019c00493eb00b900260068079002a019c0038069000201c4031850d004601dc098800900fe10f4010805300de01049f7858b0fca05ac025814b120a024c4d3950c8043002403f8025004200ba012c07b001a008c2048077001201fc21e80790d2a0054033800700d211640008071004a01d416a8029007650942f3848503ee04c40eb820904aa0b5c19f80c322a2212a014c04704be00ba004c07b000201c40118077002a019c003806900ea0b54222802f0012177c204943302f20f54242800f0b16022401b4009804601dc00080710142018c0068079004a014c014804b076a010c49988cd10be002435080da805301ec222800d0046043c00a8067000e01d416a802b0806039c05984c7034e067443786d2804701ec011807f00ea0b54014804b005604fc1a886a1027e05fc0474029804601fc0008071002a019c017812f000e01a428680a100c6003403c8025076a010c01480531266233442f8009022e074419f92ea80534fb403d402380f60054033802f000e01a42868063001a01e4220802104be011c011804b27de075402940238b2a01ea010c441001a01e434a810f002a019c0038069000201c4094896f06b20ed40ac88430096250404c8265016d003603d801500ce001c034800100e201d416a801d00fe008403b802f0046110400680c700b900362218081014a052428c827b0172046400680ad07b2154435180288043007403f800100e20054033800700d210f4010805d005e031c011c02f003a01fc06a825f008d008600a8067010200d401f40158326025a000c0150002015a00ac0970072026c0108039004601cc08d80230072101c0518083004201cc05484b90bfa0144003801480a3009c015850700a1020e01c80210046555c039c407015212e40518077000e01a428380790bfa009c01580518b161f940289174804700e4869801b02a600ac01c8001000a028c2d08f43276a12a430b81f1059e0dd2010c02300e601ec04f87090042025a039c023007235c405e807f0e1a01e2011c0970e12008c01c8d710043001c010402380e61c940114073807202f484c404181be01040d1405184ca01ca01cc083013e000c01c80d700a20004077403980a2000407784ad007200ac013840301660f5c80a807280a3020c04f800103ca053c028802b004e12b420180b307ae16b406b92cd00e5020e04b8001003e489c02bc10100950136045802e8003025c026800104c6000a026c0010782027c083829f003f001c03e80208037027c0014015811a0ac2000d2930001004e089807e8007042c03d40018086000400180130216010c00080030026027c00e80ed04ba023409b80c90631004e03b807b086e027c00e80e0800700040218007076a000c03b806900f6141c229809f07e6007403c802f020e162c3f280150972004c242834f0033033c02e4013813e00bc003806902a2017c283843700ea0b5406982e10026105c34980b5018a020c00d83128027027c003806902a2034c00e807900ea0b544318915034a0564009800f26061a84026401382a200bc00380690a0e41d4068805d00260064099801e80370c2498180d8802b114c3e99358800702340008007020e0054011801d0632053c09682b1032a0b2c1f9822b0d42015c05a81510df60314010858b0fca000c5728bb3179213949cc8bb90a662f82001c6830006006c64d92e5164d015e00080150046)) (q (ReplayFast.packedGroup 2 0x6540c7822b18462e4400986770d0619aca19802307a900460038ea915ea06d460c400f800a007404b80070006006400682b1063200440078159006a00c417f8913014206fa007c0110006025c0038005003a006415885070b160034005812d00120aa416a82a300c207940098015029e11142ef94330812) (q (ReplayFast.packedGroup 1 0xc6438d8003012e001c15885070b16002c006800f002201840f28015029e004c125828300fa052a009c4450012007418c871b000e0ac42c5800b025a) (ReplayFast.packedGroup 0 0x19012e00040048005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34802 : (runProg 6 (evenMask 217) (s34802,get4 s34802 0) p34802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h70 h85 h86 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34802 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3269 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z930 u86 86),Z4412,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u4 Z1837 4),(R Z5474 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2597,(R Z6941 u70 70),Z2597,Z2597⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3510,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u85 Z1187 85),Z4664,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z5760,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2691,(R Z7087 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u108 Z595 108),Z3722,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1383 91),Z5114,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),(R Z6062 u70 70),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2855,Z7301,Z2855,Z2855⟩⟩,⟨⟨Z765,Z4084,Z765,Z765⟩,⟨(R u27 Z1565 27),(R Z5313 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z6538 u104 104),Z2432,Z2432⟩,⟨(R u121 Z2978 121),(R Z7664 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3285 64),Z35,Z35⟩,⟨(R u91 Z979 91),Z4488,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),(R Z5503 u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2639,(R Z6976 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3578,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1212,Z4719,Z1212,Z1212⟩,⟨Z2150,Z5782,Z2150,Z2150⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7149 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3780,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z5158,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R Z6092 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2871,Z7385,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z785 8),Z4156,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1634 94),Z5361,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u108 Z2474 108),(R Z6616 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R Z3076 u44 44),Z7755,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3376,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1033,Z4556,Z1033,Z1033⟩,⟨(R u37 Z1915 37),Z5665,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2657,(R Z7006 u70 70),Z2657,Z2657⟩⟩,⟨⟨Z483,Z3633,Z483,Z483⟩,⟨(R (R Z1251 u72 72) u86 86),Z5059,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R Z2194 u44 44),Z5835,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2778,Z7193,Z2778,Z2778⟩⟩,⟨⟨(R Z695 u30 30),Z3824,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5183,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2368,(R Z6204 u104 104),Z2368,Z2368⟩,⟨(R u57 Z2915 57),(R Z7464 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z819,Z4248,Z819,Z819⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨Z2554,(R Z6895 u70 70),Z2554,Z2554⟩,⟨(R u121 Z3144 121),(R Z7804 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3445,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4604,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u101 Z1996 101),Z5736,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2675,(R Z7034 u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1345 94),Z5085,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2258 108),Z5870,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2824,Z7253,Z2824,Z2824⟩⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,⟨(R u94 Z1538 94),(R Z5219 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2392,Z6338,Z2392,Z2392⟩,⟨Z2946,(R Z7540 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z888,(R Z4320 u86 86),Z888,Z888⟩,⟨Z1788,Z5417,Z1788,Z1788⟩,⟨Z2580,(R Z6917 u70 70),Z2580,Z2580⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3273 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u86 86),Z4432,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u108 Z1858 108),(R Z5481 u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2604,(R Z6947 u70 70),Z2604,Z2604⟩⟩,⟨⟨(R u8 Z363 8),Z3539,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1193,Z4680,Z1193,Z1193⟩,⟨Z2126,Z5769,Z2126,Z2126⟩,⟨Z2695,Z7109,Z2695,Z2695⟩⟩,⟨⟨(R u108 Z607 108),Z3745,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),(R (R Z6069 u70 70) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2859,(R Z7335 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,⟨(R u91 Z1580 91),(R Z5320 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z6556,Z2437,Z2437⟩,⟨(R u121 Z2982 121),Z7679,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3319,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z989,Z4508,Z989,Z989⟩,⟨(R u101 Z1899 101),(R Z5508 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2645,(R Z6980 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z443 65),Z3593,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1217 8),Z4732,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2156 108),Z5786,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7167,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z672,Z3789,Z672,Z672⟩,⟨(R u91 Z1421 91),Z5163,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u64 Z2876 64),Z7405,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u8 Z792 8),Z4176,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1644 94),Z5375,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2493 57),(R Z6624 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3100 u128 128),Z7763,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u68 68),Z4568,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1958,Z5685,Z1958,Z1958⟩,⟨Z2661,(R (R Z7012 u70 70) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z499,Z3641,Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5070,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),Z5849,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2796,Z7203,Z2796,Z2796⟩⟩,⟨⟨Z701,Z3837,Z701,Z701⟩,⟨(R u94 Z1476 94),Z5189,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2376,Z6254,Z2376,Z2376⟩,⟨(R u121 Z2930 121),Z7475,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z826,Z4268,Z826,Z826⟩,⟨Z1735,Z5402,Z1735,Z1735⟩,⟨Z2561,(R Z6899 u70 70),Z2561,Z2561⟩,⟨(R u64 Z3160 64),(R Z7809 u104 104),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨Z300,Z3456,Z300,Z300⟩,⟨(R Z1169 u21 21),Z4620,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2000 101),Z5747,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2679,Z7051,Z2679,Z2679⟩⟩,⟨⟨(R u91 Z548 91),Z3692,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1352 94),(R Z5092 u86 86),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2262 108),(R Z6030 u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2831,(R Z7266 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z747,Z3876,Z747,Z747⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5256,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2403,(R Z6370 u104 104),Z2403,Z2403⟩,⟨(R u57 Z2950 57),(R Z7544 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z901,(R Z4344 u86 86),Z901,Z901⟩,⟨Z1815,(R Z5445 u86 86),Z1815,Z1815⟩,⟨Z2584,(R Z6923 u70 70),Z2584,Z2584⟩,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3277 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z945 27),Z4448,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),(R Z5488 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2618,(R Z6953 u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u8 Z367 8),Z3566,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1202,Z4696,Z1202,Z1202⟩,⟨(R Z2138 u44 44),Z5773,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2699,Z7131,Z2699,Z2699⟩⟩,⟨⟨Z621,Z3750,Z621,Z621⟩,⟨(R u91 Z1392 91),Z5148,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2296 37),(R Z6080 u70 70),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2863,(R Z7362 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z776,Z4124,Z776,Z776⟩,⟨(R u91 Z1590 91),(R Z5326 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u64 Z2445 64),(R Z6570 u104 104),(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7735,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z1008 4),Z4524,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1907 37),Z5552,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2649,(R Z6996 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨(R u8 Z1221 8),Z4950,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2160,Z5805,Z2160,Z2160⟩,⟨Z2766,Z7178,Z2766,Z2766⟩⟩,⟨⟨Z678,Z3813,Z678,Z678⟩,⟨(R u91 Z1425 91),Z5172,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2346,(R Z6140 u104 104),Z2346,Z2346⟩,⟨Z2889,(R Z7445 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z804,Z4192,Z804,Z804⟩,⟨Z1659,Z5379,Z1659,Z1659⟩,⟨(R u121 Z2529 121),(R Z6884 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u57 Z3112 57),(R Z7771 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3417,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4580,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1962 37),Z5705,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2665,(R Z7023 u70 70),Z2665,Z2665⟩⟩,⟨⟨Z507,Z3647,Z507,Z507⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5074,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z5853,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z2803 u86 86),Z7212,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u94 Z709 94),Z3854,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u85 Z1487 85),(R Z5193 u86 86),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2380,Z6304,Z2380,Z2380⟩,⟨(R u121 Z2934 121),Z7506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z830,Z4284,Z830,Z830⟩,⟨Z1759,Z5407,Z1759,Z1759⟩,⟨Z2568,(R Z6905 u70 70),Z2568,Z2568⟩,⟨(R Z3183 u30 30),(R Z7815 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3465,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z4640,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u8 Z2030 8),Z5751,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2683,Z7066,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z557 91),Z3710,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),(R Z5099 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2266 108),(R Z6038 u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2839,(R Z7270 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z753,Z3891,Z753,Z753⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5290,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2409,(R Z6461 u104 104),Z2409,Z2409⟩,⟨(R u57 Z2954 57),Z7646,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z909,(R Z4364 u86 86),Z909,Z909⟩,⟨Z1821,(R Z5460 u86 86),Z1821,Z1821⟩,⟨Z2588,(R Z6929 u70 70),Z2588,Z2588⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3281 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),(R Z5493 u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2624,(R Z6957 u70 70),Z2624,Z2624⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3572,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1206,Z4712,Z1206,Z1206⟩,⟨(R u108 Z2144 108),Z5777,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u37 Z2714 37),Z7140,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z650,Z3757,Z650,Z650⟩,⟨(R u27 Z1396 27),Z5153,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R Z6088 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z2867 64),(R Z7373 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z780,Z4140,Z780,Z780⟩,⟨(R u91 Z1597 91),Z5336,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u64 Z2455 64),(R Z6608 u104 104),(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7743 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z4540,Z1022,Z1022⟩,⟨(R u37 Z1911 37),Z5580,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2653,(R (R Z7001 u70 70) u104 104),Z2653,Z2653⟩⟩,⟨⟨Z475,Z3618,Z475,Z475⟩,⟨Z1245,Z5020,Z1245,Z1245⟩,⟨Z2170,Z5826,Z2170,Z2170⟩,⟨Z2774,Z7185,Z2774,Z2774⟩⟩,⟨⟨Z686,Z3818,Z686,Z686⟩,⟨(R u91 Z1429 91),Z5177,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2353,Z6172,Z2353,Z2353⟩,⟨(R Z2908 u104 104),(R Z7453 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z810,Z4228,Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5389,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2547,(R Z6889 u70 70),Z2547,Z2547⟩,⟨(R u121 Z3137 121),Z7789,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3437,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1107,Z4588,Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z5713,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2670,(R Z7028 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z511,Z3663,Z511,Z511⟩,⟨(R Z1329 u30 30),Z5081,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2254 108),Z5863,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2807,Z7234,Z2807,Z2807⟩⟩,⟨⟨Z724,Z3861,Z724,Z724⟩,⟨(R u94 Z1530 94),(R Z5212 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2385,(R Z6320 u104 104),Z2385,Z2385⟩,⟨(R u121 Z2941 121),Z7525,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4300,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1763,Z5412,Z1763,Z1763⟩,⟨Z2574,(R Z6911 u70 70),Z2574,Z2574⟩,Z3201⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z3495,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨Z1182,Z4656,Z1182,Z1182⟩,⟨(R u121 Z2093 121),Z5756,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2687,Z7076,Z2687,Z2687⟩⟩,⟨⟨(R u4 Z576 4),Z3716,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1379 91),Z5106,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),(R Z6046 u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2850,Z7281,Z2850,Z2850⟩⟩,⟨⟨Z758,(R Z4064 u86 86),Z758,Z758⟩,⟨(R u27 Z1558 27),Z5301,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z6472,Z2427,Z2427⟩,⟨(R u121 Z2974 121),(R Z7652 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z923,Z4388,Z923,Z923⟩,⟨(R u4 Z1828 4),(R Z5470 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2592,(R Z6936 u70 70),Z2592,Z2592⟩,(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3270 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z931 u86 86),Z4416,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u108 Z1846 108),(R Z5478 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2598,(R Z6942 u70 70),Z2598,Z2598⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3512,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u85 Z1188 85),Z4668,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z5766,Z2112,Z2112⟩,⟨Z2692,Z7091,Z2692,Z2692⟩⟩,⟨⟨(R u108 Z598 108),Z3724,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),Z5123,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),(R Z6064 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2856,Z7303,Z2856,Z2856⟩⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,⟨(R u27 Z1566 27),(R Z5315 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R Z6540 u104 104),Z2433,Z2433⟩,⟨(R u121 Z2979 121),(R Z7665 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3288 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z980 91),Z4492,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),(R Z5505 u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2641,(R Z6977 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z434 65),Z3579,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z4720,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2152,Z5783,Z2152,Z2152⟩,⟨(R u101 Z2738 101),(R Z7150 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3783,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z5159,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R Z6094 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z2873 64),Z7399,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u8 Z788 8),Z4164,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1635 94),Z5363,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6618 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨(R u108 Z3092 108),Z7756,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3378,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1036 u68 68),Z4560,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1936 101),Z5669,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2658,(R Z7007 u70 70),Z2658,Z2658⟩⟩,⟨⟨Z484,Z3635,Z484,Z484⟩,⟨(R Z1252 u72 72),Z5063,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2195 u44 44),Z5841,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2779,(R Z7194 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z697 u30 30),Z3830,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5184,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2369,Z6209,Z2369,Z2369⟩,⟨(R u57 Z2917 57),(R Z7465 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z822,Z4252,Z822,Z822⟩,⟨Z1726,Z5399,Z1726,Z1726⟩,⟨Z2557,(R Z6896 u70 70),Z2557,Z2557⟩,⟨(R u121 Z3149 121),(R Z7805 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3446,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1121 u30 30),Z4608,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u101 Z1997 101),Z5737,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2676,Z7043,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z541 91),Z3689,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1346 94),Z5086,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u108 Z2259 108),Z5871,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2827,(R Z7257 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z740,Z3868,Z740,Z740⟩,⟨(R u94 Z1539 94),(R Z5220 u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2395,Z6340,Z2395,Z2395⟩,⟨(R u57 Z2947 57),(R Z7541 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z894,(R Z4328 u86 86),Z894,Z894⟩,⟨Z1812,(R Z5424 u86 86),Z1812,Z1812⟩,⟨Z2581,(R Z6918 u70 70),Z2581,Z2581⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3274 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z935 u86 86),Z4436,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5485 u86 86),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2606,(R Z6949 u70 70),Z2606,Z2606⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3540,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨Z1194,Z4684,Z1194,Z1194⟩,⟨Z2134,Z5770,Z2134,Z2134⟩,⟨Z2696,(R Z7110 u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u108 Z610 108),Z3746,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2290 37),(R (R Z6070 u70 70) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2860,(R Z7354 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,⟨(R u91 Z1584 91),(R Z5323 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u64 Z2438 64),Z6558,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨Z2998,Z7683,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z1001 4),Z4512,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u101 Z1901 101),Z5529,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2646,(R Z6992 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z447 65),Z3594,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1218 8),Z4917,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2157 108),Z5788,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7168,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z673,Z3799,Z673,Z673⟩,⟨(R u91 Z1422 91),Z5165,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,(R Z6137 u104 104),Z2341,Z2341⟩,⟨(R u64 Z2877 64),Z7408,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u8 Z794 8),Z4180,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1646 94),Z5376,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2497 57),Z6658,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3105,Z7764,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u68 68),Z4572,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1959 37),Z5696,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2662,(R (R Z7013 u70 70) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z501,Z3642,Z501,Z501⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5071,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2203 108),Z5850,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2800,Z7205,Z2800,Z2800⟩⟩,⟨⟨(R u94 Z703 94),Z3839,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5190,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2377,(R Z6262 u104 104),Z2377,Z2377⟩,⟨(R u121 Z2931 121),Z7476,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4272,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1737,Z5403,Z1737,Z1737⟩,⟨Z2562,(R Z6901 u70 70),Z2562,Z2562⟩,⟨(R u64 Z3161 64),(R Z7810 u104 104),(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3460,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1173,Z4624,Z1173,Z1173⟩,⟨(R Z2009 u104 104),Z5748,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2680,Z7053,Z2680,Z2680⟩⟩,⟨⟨(R u91 Z550 91),Z3694,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1357,(R Z5093 u86 86),Z1357,Z1357⟩,⟨(R u108 Z2263 108),(R Z6031 u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2832,(R Z7267 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5271,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2404,(R Z6372 u104 104),Z2404,Z2404⟩,⟨(R u57 Z2951 57),Z7554,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z905,(R Z4348 u86 86),Z905,Z905⟩,⟨Z1817,(R Z5447 u86 86),Z1817,Z1817⟩,⟨Z2585,(R (R Z6924 u70 70) u104 104),Z2585,Z2585⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3278 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4456,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),(R Z5490 u86 86),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2619,(R Z6954 u70 70),Z2619,Z2619⟩⟩,⟨⟨(R u8 Z368 8),Z3568,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1203,Z4700,Z1203,Z1203⟩,⟨(R Z2140 u44 44),Z5774,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2700,Z7133,Z2700,Z2700⟩⟩,⟨⟨Z640,Z3752,Z640,Z640⟩,⟨(R u91 Z1393 91),Z5149,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R Z6082 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 Z2864 64),Z7364,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,⟨(R u91 Z1591 91),Z5329,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u64 Z2449 64),(R Z6572 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7737,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1011,Z4528,Z1011,Z1011⟩,⟨(R u37 Z1908 37),Z5557,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2650,(R Z6997 u70 70),Z2650,Z2650⟩⟩,⟨⟨Z460,Z3614,Z460,Z460⟩,⟨Z1232,Z4951,Z1232,Z1232⟩,⟨Z2161,Z5812,Z2161,Z2161⟩,⟨Z2768,Z7179,Z2768,Z2768⟩⟩,⟨⟨Z680,Z3814,Z680,Z680⟩,⟨(R u91 Z1426 91),Z5174,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,Z6152,Z2348,Z2348⟩,⟨Z2892,Z7447,Z2892,Z2892⟩⟩,⟨⟨Z806,Z4212,Z806,Z806⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5381,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2537,(R Z6885 u70 70),Z2537,Z2537⟩,⟨(R u57 Z3118 57),(R Z7772 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3432,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4584,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1969 37),Z5707,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2666,(R Z7024 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z508,Z3649,Z508,Z508⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5076,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),Z5854,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z2804 u86 86),Z7228,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z710,Z3858,Z710,Z710⟩,⟨(R u85 Z1493 85),Z5201,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2381,Z6312,Z2381,Z2381⟩,⟨(R u121 Z2936 121),Z7509,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4288,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1760,Z5408,Z1760,Z1760⟩,⟨Z2570,(R Z6907 u70 70),Z2570,Z2570⟩,Z3192⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3488,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z4644,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u8 Z2031 8),Z5752,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2684,Z7068,Z2684,Z2684⟩⟩,⟨⟨(R u91 Z558 91),Z3712,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),(R Z5100 u86 86),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2267 108),(R Z6040 u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2840,Z7278,Z2840,Z2840⟩⟩,⟨⟨Z754,Z3962,Z754,Z754⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5294,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2414,(R Z6462 u104 104),Z2414,Z2414⟩,⟨(R u57 Z2955 57),Z7648,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z911,(R Z4368 u86 86),Z911,Z911⟩,⟨(R u4 Z1822 4),(R Z5463 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2589,(R Z6930 u70 70),Z2589,Z2589⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3282 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),(R Z5496 u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2626,(R Z6972 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3574,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u8 Z1207 8),Z4715,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2145 108),Z5778,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u101 Z2729 101),(R Z7146 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z656,Z3763,Z656,Z656⟩,⟨(R u27 Z1397 27),Z5154,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z6089 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z2868 64),(R Z7374 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,⟨(R u91 Z1598 91),Z5338,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2462 108),(R Z6610 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7744 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,Z4544,Z1026,Z1026⟩,⟨(R u37 Z1912 37),Z5616,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2654,(R Z7003 u70 70),Z2654,Z2654⟩⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨(R (R Z1248 u72 72) u86 86),Z5038,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2181,Z5829,Z2181,Z2181⟩,⟨Z2775,Z7186,Z2775,Z2775⟩⟩,⟨⟨Z689,Z3820,Z689,Z689⟩,⟨(R u91 Z1430 91),Z5178,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2354,Z6194,Z2354,Z2354⟩,⟨(R (R Z2909 u104 104) u128 128),Z7455,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z813,Z4232,Z813,Z813⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5390,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2548,(R Z6891 u70 70),Z2548,Z2548⟩,⟨(R u121 Z3138 121),Z7791,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3439,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1108,Z4592,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z5716,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2672,(R Z7029 u70 70),Z2672,Z2672⟩⟩,⟨⟨Z512,Z3665,Z512,Z512⟩,⟨(R Z1330 u30 30),Z5082,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2255 108),Z5864,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2811,Z7248,Z2811,Z2811⟩⟩,⟨⟨Z726,Z3862,Z726,Z726⟩,⟨(R u94 Z1532 94),(R Z5213 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2386,Z6328,Z2386,Z2386⟩,⟨(R u121 Z2942 121),Z7528,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4304,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨Z2577,(R Z6913 u70 70),Z2577,Z2577⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3496,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1183,Z4657,Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z5757,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2688,Z7079,Z2688,Z2688⟩⟩,⟨⟨(R u4 Z579 4),Z3718,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u91 Z1380 91),Z5107,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),(R Z6048 u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2852,Z7287,Z2852,Z2852⟩⟩,⟨⟨Z759,Z4068,Z759,Z759⟩,⟨(R u27 Z1559 27),Z5305,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z6476,Z2429,Z2429⟩,⟨(R u121 Z2975 121),(R Z7661 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z924,Z4396,Z924,Z924⟩,⟨Z1830,(R Z5471 u86 86),Z1830,Z1830⟩,⟨Z2593,(R Z6937 u70 70),Z2593,Z2593⟩,(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3271 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z932 u86 86),Z4420,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1847,(R Z5479 u86 86),Z1847,Z1847⟩,⟨Z2600,(R Z6943 u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3515,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u85 Z1189 85),Z4672,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z5767,Z2117,Z2117⟩,⟨Z2693,Z7092,Z2693,Z2693⟩⟩,⟨⟨Z603,Z3742,Z603,Z603⟩,⟨(R u91 Z1385 91),Z5128,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,(R Z6066 u70 70),Z2276,Z2276⟩,⟨Z2857,Z7310,Z2857,Z2857⟩⟩,⟨⟨Z770,Z4096,Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z5318 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z6552,Z2434,Z2434⟩,⟨(R u121 Z2980 121),Z7673,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3289 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z982 91),Z4500,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),(R Z5506 u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2642,(R Z6978 u70 70),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z437 65),Z3589,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1215 8),Z4724,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2154 108),Z5784,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u101 Z2740 101),Z7159,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3784,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),Z5161,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,(R Z6096 u70 70),Z2325,Z2325⟩,⟨(R u64 Z2874 64),Z7401,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z789,Z4168,Z789,Z789⟩,⟨Z1640,Z5369,Z1640,Z1640⟩,⟨Z2488,(R Z6620 u104 104),Z2488,Z2488⟩,⟨(R u108 Z3094 108),Z7757,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1037,Z4564,Z1037,Z1037⟩,⟨(R u101 Z1937 101),Z5670,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2659,(R (R Z7010 u70 70) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z485,Z3637,Z485,Z485⟩,⟨(R (R Z1253 u72 72) u86 86),Z5065,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u108 Z2197 108),Z5847,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2784,Z7196,Z2784,Z2784⟩⟩,⟨⟨Z698,Z3833,Z698,Z698⟩,⟨(R Z1470 u30 30),Z5187,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2371,Z6211,Z2371,Z2371⟩,⟨(R u57 Z2924 57),(R Z7466 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z824 u72 72),(R Z4256 u86 86),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1733,Z5400,Z1733,Z1733⟩,⟨Z2558,(R Z6897 u70 70),Z2558,Z2558⟩,⟨Z3155,(R Z7806 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3449,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u101 Z1998 101),Z5742,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2677,(R Z7045 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1347,Z5087,Z1347,Z1347⟩,⟨(R u108 Z2260 108),Z5872,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2829,Z7259,Z2829,Z2829⟩⟩,⟨⟨Z742,Z3873,Z742,Z742⟩,⟨(R u94 Z1542 94),(R Z5221 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2398,Z6362,Z2398,Z2398⟩,⟨(R u57 Z2948 57),(R Z7542 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z896,(R Z4332 u86 86),Z896,Z896⟩,⟨Z1813,(R Z5429 u86 86),Z1813,Z1813⟩,⟨Z2582,(R Z6920 u70 70),Z2582,Z2582⟩,(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3275 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4440,Z936,Z936⟩,⟨(R u37 Z1874 37),(R Z5486 u86 86),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2613,(R Z6950 u70 70),Z2613,Z2613⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3563,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨Z1199,Z4688,Z1199,Z1199⟩,⟨Z2135,Z5771,Z2135,Z2135⟩,⟨Z2697,Z7114,Z2697,Z2697⟩⟩,⟨⟨(R Z612 u68 68),Z3747,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1390 91),Z5137,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2291 37),(R (R Z6071 u70 70) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z2861 64),Z7356,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z774,Z4116,Z774,Z774⟩,⟨(R u91 Z1585 91),(R Z5324 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,Z6560,Z2439,Z2439⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7685,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z4516,Z1002,Z1002⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5530,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2647,(R (R Z6993 u70 70) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3595,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,Z4920,Z1219,Z1219⟩,⟨(R u108 Z2158 108),Z5796,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2753,Z7173,Z2753,Z2753⟩⟩,⟨⟨Z675,Z3810,Z675,Z675⟩,⟨(R u91 Z1423 91),Z5170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R Z6138 u104 104),Z2342,Z2342⟩,⟨(R u64 Z2879 64),(R Z7426 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u8 Z795 8),Z4184,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1649,Z5377,Z1649,Z1649⟩,⟨(R u121 Z2516 121),Z6660,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 Z3106 57),Z7766,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1041 u68 68),Z4573,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1960 37),Z5700,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2663,(R (R Z7014 u70 70) u104 104),Z2663,Z2663⟩⟩,⟨⟨Z504,Z3644,Z504,Z504⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5072,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2205 108),Z5851,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2801 u86 86),(R Z7207 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z704,Z3840,Z704,Z704⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5191,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2378,(R Z6264 u104 104),Z2378,Z2378⟩,⟨(R u121 Z2932 121),Z7502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4276,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1752,Z5404,Z1752,Z1752⟩,⟨Z2563,(R Z6902 u70 70),Z2563,Z2563⟩,⟨(R u64 Z3169 64),(R Z7812 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z326,Z3462,Z326,Z326⟩,⟨(R u85 Z1175 85),Z4628,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2025,Z5749,Z2025,Z2025⟩,⟨Z2681,Z7058,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z554 91),Z3707,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z5095 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2264 108),(R Z6032 u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2834,(R Z7268 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,⟨(R u94 Z1549 94),Z5275,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2406,Z6454,Z2406,Z2406⟩,⟨(R u57 Z2952 57),Z7643,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z906,(R Z4356 u86 86),Z906,Z906⟩,⟨Z1818,(R Z5451 u86 86),Z1818,Z1818⟩,⟨Z2586,(R Z6926 u70 70),Z2586,Z2586⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3279 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),(R Z5491 u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2621,(R Z6955 u70 70),Z2621,Z2621⟩⟩,⟨⟨(R u8 Z369 8),Z3569,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1204 8),Z4704,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2141 u44 44),Z5775,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u37 Z2703 37),Z7134,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z642,Z3754,Z642,Z642⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R Z6084 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2865,(R Z7371 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z778,(R Z4132 u86 86),Z778,Z778⟩,⟨(R u91 Z1592 91),Z5332,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2450,Z6588,Z2450,Z2450⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7738,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z4532,Z1016,Z1016⟩,⟨(R u37 Z1909 37),Z5570,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2651,(R Z6998 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z471,Z3615,Z471,Z471⟩,⟨Z1234,(R Z4965 u86 86),Z1234,Z1234⟩,⟨Z2162,Z5813,Z2162,Z2162⟩,⟨Z2770,(R Z7180 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,⟨(R u91 Z1427 91),Z5175,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2350,Z6154,Z2350,Z2350⟩,⟨Z2898,Z7449,Z2898,Z2898⟩⟩,⟨⟨Z807,Z4216,Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5383,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2541,(R Z6886 u70 70),Z2541,Z2541⟩,⟨(R u121 Z3132 121),(R Z7773 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3433,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4585,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1970 37),Z5710,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2667,(R Z7025 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z509,Z3651,Z509,Z509⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5078,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z5857,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2805 u86 86),(R Z7230 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u94 Z713 94),Z3859,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1527 94),Z5205,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2382,Z6316,Z2382,Z2382⟩,⟨(R u121 Z2939 121),Z7522,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1761,Z5409,Z1761,Z1761⟩,⟨Z2571,(R Z6908 u70 70),Z2571,Z2571⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3489,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1180,Z4648,Z1180,Z1180⟩,⟨Z2032,Z5754,Z2032,Z2032⟩,⟨Z2685,Z7072,Z2685,Z2685⟩⟩,⟨⟨Z560,Z3713,Z560,Z560⟩,⟨(R u27 Z1377 27),(R Z5101 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),(R Z6042 u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2841,Z7279,Z2841,Z2841⟩⟩,⟨⟨Z755,Z4052,Z755,Z755⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2415,(R Z6463 u104 104),Z2415,Z2415⟩,⟨(R u57 Z2956 57),Z7649,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z913,Z4380,Z913,Z913⟩,⟨Z1824,(R Z5465 u86 86),Z1824,Z1824⟩,⟨Z2590,(R Z6932 u70 70),Z2590,Z2590⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3283 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4476,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R Z5497 u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2630,(R Z6973 u70 70),Z2630,Z2630⟩⟩,⟨⟨(R u8 Z373 8),Z3575,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1209 8),Z4716,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2147 108),Z5779,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u101 Z2732 101),(R Z7147 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3775,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z5155,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6090 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2869,(R Z7375 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,⟨Z1606,Z5356,Z1606,Z1606⟩,⟨Z2465,(R Z6612 u104 104),Z2465,Z2465⟩,⟨Z3052,(R Z7745 u104 104),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3372,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1028,Z4548,Z1028,Z1028⟩,⟨(R u37 Z1913 37),Z5634,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2655,(R Z7004 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z480,Z3620,Z480,Z480⟩,⟨(R Z1249 u86 86),Z5053,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2188,Z5832,Z2188,Z2188⟩,⟨Z2776,Z7188,Z2776,Z2776⟩⟩,⟨⟨(R Z692 u30 30),Z3822,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1446,Z5180,Z1446,Z1446⟩,⟨Z2355,Z6196,Z2355,Z2355⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7462 u104 104),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z815,Z4240,Z815,Z815⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5393,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2551,(R Z6892 u70 70),Z2551,Z2551⟩,⟨(R u121 Z3142 121),Z7794,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3441,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1111,Z4596,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z5734,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2673,(R Z7031 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u27 Z518 27),Z3666,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1331,Z5083,Z1331,Z1331⟩,⟨(R u108 Z2256 108),Z5865,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2813,(R Z7249 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z728,Z3863,Z728,Z728⟩,⟨(R u94 Z1533 94),(R Z5214 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2388,Z6332,Z2388,Z2388⟩,⟨(R u121 Z2944 121),(R Z7531 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z883,Z4308,Z883,Z883⟩,⟨Z1773,Z5414,Z1773,Z1773⟩,⟨Z2578,(R Z6914 u70 70),Z2578,Z2578⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3508,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1184,Z4659,Z1184,Z1184⟩,⟨(R u121 Z2100 121),Z5758,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2689,Z7083,Z2689,Z2689⟩⟩,⟨⟨(R Z588 u44 44),Z3719,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),Z5112,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),(R Z6054 u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2853,Z7298,Z2853,Z2853⟩⟩,⟨⟨Z760,Z4072,Z760,Z760⟩,⟨(R u27 Z1560 27),Z5309,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z6486,Z2430,Z2430⟩,⟨(R u121 Z2976 121),(R Z7662 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z925,Z4400,Z925,Z925⟩,⟨(R u4 Z1831 4),(R Z5472 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2594,(R (R Z6938 u70 70) u104 104),Z2594,Z2594⟩,(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3272 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z4428,Z933,Z933⟩,⟨(R u108 Z1852 108),(R Z5480 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2601,(R Z6944 u70 70),Z2601,Z2601⟩⟩,⟨⟨(R u8 Z362 8),Z3530,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u85 Z1190 85),Z4676,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2122,Z5768,Z2122,Z2122⟩,⟨Z2694,Z7108,Z2694,Z2694⟩⟩,⟨⟨(R u108 Z604 108),Z3743,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),Z5131,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),(R Z6068 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2858,(R Z7312 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z771,Z4100,Z771,Z771⟩,⟨(R u27 Z1572 27),(R Z5319 u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨(R u121 Z2981 121),Z7675,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3317,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z985,Z4504,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z5507 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2644,(R Z6979 u70 70),Z2644,Z2644⟩⟩,⟨⟨(R u65 Z441 65),Z3591,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1216,Z4728,Z1216,Z1216⟩,⟨(R u108 Z2155 108),Z5785,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7160,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z671,Z3786,Z671,Z671⟩,⟨(R u27 Z1404 27),Z5162,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨Z2875,(R Z7403 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z791 8),Z4175,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1643 94),Z5373,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2490 57),(R Z6622 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u108 Z3098 108),Z7759,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u68 68),Z4565,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1939 101),Z5671,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2660,(R (R Z7011 u70 70) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z488,Z3639,Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5066,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z5848,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2790,Z7198,Z2790,Z2790⟩⟩,⟨⟨(R u94 Z700 94),Z3835,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5188,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2374,Z6212,Z2374,Z2374⟩,⟨(R u57 Z2929 57),Z7474,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z825 u72 72),Z4264,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1734,Z5401,Z1734,Z1734⟩,⟨Z2560,(R Z6898 u70 70),Z2560,Z2560⟩,⟨Z3158,(R Z7808 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z272,Z3452,Z272,Z272⟩,⟨Z1154,Z4616,Z1154,Z1154⟩,⟨(R u101 Z1999 101),Z5743,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2678,Z7047,Z2678,Z2678⟩⟩,⟨⟨(R u91 Z546 91),Z3691,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1350 94),(R Z5091 u86 86),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2261 108),(R Z6029 u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2830,Z7261,Z2830,Z2830⟩⟩,⟨⟨Z745,Z3875,Z745,Z745⟩,⟨(R u94 Z1545 94),Z5233,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2401,Z6364,Z2401,Z2401⟩,⟨(R u57 Z2949 57),(R Z7543 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z898,(R Z4336 u86 86),Z898,Z898⟩,⟨Z1814,(R Z5444 u86 86),Z1814,Z1814⟩,⟨Z2583,(R Z6922 u70 70),Z2583,Z2583⟩,(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3276 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z4444,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1876 37),(R Z5487 u86 86),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2616,(R (R Z6951 u70 70) u104 104),Z2616,Z2616⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3564,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨Z1201,Z4692,Z1201,Z1201⟩,⟨Z2137,Z5772,Z2137,Z2137⟩,⟨Z2698,(R Z7129 u104 104),Z2698,Z2698⟩⟩,⟨⟨Z618,Z3749,Z618,Z618⟩,⟨(R u91 Z1391 91),Z5144,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2294 37),(R (R Z6072 u70 70) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2862,Z7358,Z2862,Z2862⟩⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,⟨(R u91 Z1586 91),(R Z5325 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u64 Z2443 64),Z6564,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z1005 4),Z4520,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1906 37),Z5550,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2648,(R Z6995 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z455,Z3596,Z455,Z455⟩,⟨(R u8 Z1220 8),Z4943,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2159 108),Z5800,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2764,Z7176,Z2764,Z2764⟩⟩,⟨⟨Z676,Z3811,Z676,Z676⟩,⟨(R u91 Z1424 91),Z5171,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,(R Z6139 u104 104),Z2345,Z2345⟩,⟨Z2886,Z7428,Z2886,Z2886⟩⟩,⟨⟨Z796,Z4188,Z796,Z796⟩,⟨(R Z1657 u128 128),Z5378,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2525 121),Z6664,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u57 Z3110 57),(R Z7770 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4576,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1961 37),Z5704,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2664,(R Z7022 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z506,Z3645,Z506,Z506⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5073 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z5852,Z2222,Z2222⟩,⟨(R Z2802 u86 86),Z7209,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u94 Z707 94),Z3841,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1483 94),Z5192,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2379,Z6296,Z2379,Z2379⟩,⟨(R u121 Z2933 121),(R Z7504 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4280,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1758,Z5405,Z1758,Z1758⟩,⟨Z2565,(R Z6903 u70 70),Z2565,Z2565⟩,⟨(R u64 Z3172 64),(R Z7813 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3463,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),Z4636,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u8 Z2029 8),Z5750,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2682,(R Z7060 u104 104),Z2682,Z2682⟩⟩,⟨⟨(R u91 Z555 91),Z3708,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1364 27),(R Z5098 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2265 108),(R Z6036 u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2837,(R Z7269 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z752,Z3890,Z752,Z752⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5276,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2407,Z6456,Z2407,Z2407⟩,⟨(R u57 Z2953 57),(R Z7644 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z907,(R Z4360 u86 86),Z907,Z907⟩,⟨Z1819,(R Z5458 u86 86),Z1819,Z1819⟩,⟨Z2587,(R Z6928 u70 70),Z2587,Z2587⟩,(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3280 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1888 37),(R Z5492 u86 86),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2623,(R Z6956 u70 70),Z2623,Z2623⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3570,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1205,Z4708,Z1205,Z1205⟩,⟨Z2142,Z5776,Z2142,Z2142⟩,⟨(R u37 Z2712 37),(R Z7137 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z643,Z3756,Z643,Z643⟩,⟨(R u27 Z1395 27),Z5151,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z6086 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2866,(R Z7372 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u8 Z779 8),Z4136,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1596 91),Z5333,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u64 Z2451 64),(R Z6606 u104 104),(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7742 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z4536,Z1019,Z1019⟩,⟨(R u37 Z1910 37),Z5576,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2652,(R Z6999 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z472,Z3616,Z472,Z472⟩,⟨Z1236,Z4990,Z1236,Z1236⟩,⟨Z2168,Z5821,Z2168,Z2168⟩,⟨Z2771,Z7182,Z2771,Z2771⟩⟩,⟨⟨Z684,Z3817,Z684,Z684⟩,⟨(R u91 Z1428 91),Z5176,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2351,Z6156,Z2351,Z2351⟩,⟨(R (R Z2906 u104 104) u128 128),Z7450,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z809,Z4220,Z809,Z809⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5388,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2544,(R Z6887 u70 70),Z2544,Z2544⟩,⟨(R u121 Z3136 121),(R Z7774 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3434,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4587,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z5712,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2668,(R Z7027 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z510,Z3661,Z510,Z510⟩,⟨Z1307,Z5079,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z5859,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨(R u94 Z716 94),Z3860,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1529 94),Z5206,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2383,(R Z6318 u104 104),Z2383,Z2383⟩,⟨(R u121 Z2940 121),(R Z7523 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4296,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1762,Z5411,Z1762,Z1762⟩,⟨Z2573,(R (R Z6909 u70 70) u104 104),Z2573,Z2573⟩,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3491,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1181,Z4652,Z1181,Z1181⟩,⟨(R u57 Z2067 57),Z5755,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2686,(R Z7074 u104 104),Z2686,Z2686⟩⟩,⟨⟨Z565,Z3715,Z565,Z565⟩,⟨(R u91 Z1378 91),Z5105,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),(R Z6044 u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2847,Z7280,Z2847,Z2847⟩⟩,⟨⟨Z757,Z4056,Z757,Z757⟩,⟨(R u27 Z1554 27),Z5297,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R Z6464 u104 104),Z2418,Z2418⟩,⟨(R u121 Z2973 121),Z7650,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z918,Z4384,Z918,Z918⟩,⟨(R u4 Z1825 4),(R Z5466 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2591,(R Z6934 u70 70),Z2591,Z2591⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3284 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R Z5501 u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2632,(R (R Z6974 u70 70) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z406,Z3577,Z406,Z406⟩,⟨(R u8 Z1211 8),Z4717,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2148,Z5780,Z2148,Z2148⟩,⟨(R u101 Z2734 101),(R Z7148 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3776,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z5156,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z6091 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 Z2870 64),Z7384,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z784,Z4152,Z784,Z784⟩,⟨(R Z1627 u30 30),Z5360,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u108 Z2468 108),(R Z6614 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u64 Z3070 64),(R Z7746 u104 104),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z1030,Z4552,Z1030,Z1030⟩,⟨(R u37 Z1914 37),Z5649,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2656,(R Z7005 u70 70),Z2656,Z2656⟩⟩,⟨⟨Z481,Z3632,Z481,Z481⟩,⟨(R (R Z1250 u72 72) u86 86),Z5057,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R Z2193 u44 44),Z5834,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2777,Z7192,Z2777,Z2777⟩⟩,⟨⟨(R Z694 u30 30),Z3823,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨Z2367,(R Z6202 u104 104),Z2367,Z2367⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z7463 u104 104),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z816,Z4244,Z816,Z816⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5394,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2553,(R (R Z6893 u70 70) u104 104),Z2553,Z2553⟩,⟨(R u121 Z3143 121),(R Z7803 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3443,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1114,Z4600,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z5735,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2674,(R Z7032 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u27 Z522 27),Z3668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1344 94),Z5084,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2257 108),Z5869,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2815,Z7251,Z2815,Z2815⟩⟩,⟨⟨Z733,Z3864,Z733,Z733⟩,⟨(R u94 Z1536 94),(R Z5215 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2389,Z6336,Z2389,Z2389⟩,⟨(R u121 Z2945 121),Z7535,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z887,Z4312,Z887,Z887⟩,⟨Z1787,Z5416,Z1787,Z1787⟩,⟨Z2579,(R Z6915 u70 70),Z2579,Z2579⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3509,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u85 Z1186 85),Z4660,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2102 121),Z5759,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2690,Z7085,Z2690,Z2690⟩⟩,⟨⟨Z592,Z3721,Z592,Z592⟩,⟨(R u91 Z1382 91),Z5113,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),(R Z6056 u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2854,(R Z7299 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z761,Z4080,Z761,Z761⟩,⟨(R u27 Z1564 27),Z5310,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,Z6536,Z2431,Z2431⟩,⟨(R u121 Z2977 121),(R Z7663 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z929,Z4408,Z929,Z929⟩,⟨(R u4 Z1834 4),(R Z5473 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2595,(R Z6940 u70 70),Z2595,Z2595⟩,(R u64 Z3268 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34802 ok34802)
