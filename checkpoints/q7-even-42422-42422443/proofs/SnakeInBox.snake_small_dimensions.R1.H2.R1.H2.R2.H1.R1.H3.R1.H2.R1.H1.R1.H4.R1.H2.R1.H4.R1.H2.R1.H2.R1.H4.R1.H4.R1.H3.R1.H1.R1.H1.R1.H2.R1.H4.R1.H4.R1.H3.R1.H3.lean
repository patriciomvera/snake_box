import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s40158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1062971572614840412) (lf 57349)) (node (lf 15503532199) (lf 131954483134528) (lf 15503532199) (lf 15503532199)) (node (lf 5436465167) (lf 8412724209487914467392) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590605) (lf 1152999579328708622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759956) (lf 1135030260728823904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 129754385678344) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 140753327194240) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 878297595452440606) (lf 10671562903) (lf 10671562903)) (node (lf 139100905971869) (lf 7379481341585722294300) (lf 139100905971869) (lf 139100905971869)) (node (lf 12839492374438441861204) (lf 135804585738334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 882808890990297108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 1035923581135798318) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 8486403086197690269736) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772459235) (lf 7674512142180183867400) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700928) (lf 129757137371228) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 101166412513416) (lf 1035937878545055816) (lf 101166412513416) (lf 101166412513416)) (node (lf 16040714383) (lf 1080987069293789256) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 990876589812842522) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722761) (lf 878307490654584856) (lf 9597722761) (lf 9597722761)) (node (lf 2023615) (lf 1117019160754192486) (lf 2023615) (lf 2023615)) (node (lf 15101255893) (lf 107764153155652) (lf 15101255893) (lf 15101255893)) (node (lf 1040503) (lf 882795696448110606) (lf 1040503) (lf 1040503))) (node (node (lf 1261038683667218440) (lf 131951999672350) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341855) (lf 9298059818845317169180) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701911) (lf 1112519962998456388) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 1062958373643272212) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12819095695) (lf 1008905281906409524) (lf 12819095695) (lf 12819095695)) (node (lf 4899512329) (lf 1080990365681238056) (lf 4899512329) (lf 4899512329)) (node (lf 1099008066820260004) (lf 129753379045384) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 1071965575582695494) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 1035944475614822484) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 114361826902096) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403111059) (lf 1134990678310223896) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 16711950537) (lf 135805659086958) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 7674728318260832927758) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 954855489308098600) (lf 12416393353) (lf 12416393353)) (node (lf 17248559295) (lf 9298275991627431346204) (lf 17248559295) (lf 17248559295)) (node (lf 140202699579551) (lf 1071977664975962163) (lf 140202699579551) (lf 140202699579551)) (node (lf 2105473) (lf 999902481704796186) (lf 2105473) (lf 2105473))) (node (node (lf 12953297049) (lf 900822189384204346) (lf 12953297049) (lf 12953297049)) (node (lf 876611) (lf 9371846805035894243374) (lf 876611) (lf 876611)) (node (lf 1108012517094375590) (lf 8781532959386884407304) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473689) (lf 8781541999571487998020) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3506547) (lf 13355835527) (lf 13355835527)) (node (lf 417811) (lf 131955758227542) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 9150621013826612281444) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 129755660779590) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 1008913529384468508) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393243) (lf 1080987066072563736) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 936847139119169562) (lf 8255135771) (lf 8255135771)) (node (lf 1711438235534573684) (lf 8781650056275731136526) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10537361549) (lf 1144006673658003496) (lf 10537361549) (lf 10537361549)) (node (lf 11953940559313576148996) (lf 9150368779262130241576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025212113) (lf 1152998479548645384) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358969585) (lf 891820489365307460) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 125906229469349) (lf 1135014320964337722) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 1080980470881746996) (lf 1925259) (lf 1925259)) (node (lf 1925227) (lf 9445723832432693313544) (lf 1925227) (lf 1925227)) (node (lf 3522869) (lf 1062963874556936262) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399416012) (lf 891794099475628052) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171595) (lf 3506559) (lf 1171595) (lf 1171595)) (node (lf 516119) (lf 1035953267949748324) (lf 516119) (lf 516119)) (node (lf 12618104419007622332438) (lf 98415821291534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 846758103335731214) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730652) (lf 1080962877084827676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103322218715) (lf 140754065784960) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 129754989756436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 8265096200508301541416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8634112179769926238370) (lf 8781316786604770230280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482761497348356702400) (lf 1071978768111616094) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 483363) (lf 1117002671837872200) (lf 483363) (lf 483363)) (node (lf 1513262256791076936) (lf 8486529204579442917448) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773485231) (lf 1153006176398475290) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026924169) (lf 963853892469833752) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361316282518) (lf 1144040758518464614) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255881) (lf 114361222922320) (lf 15101255881) (lf 15101255881)) (node (lf 2089207) (lf 999889286759956494) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1134993976845107230) (lf 10268893333) (lf 10268893333)) (node (lf 17114341567) (lf 1080987066340999196) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664186958) (lf 1071965570347876403) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985919) (lf 1062963871201493012) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 122608365592719) (lf 1035926879670681652) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490512069) (lf 1144046258022760488) (lf 13490512069) (lf 13490512069)) (node (lf 1099008066820014244) (lf 891816089439748104) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162383) (lf 1153035866433650768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 130853629116558) (lf 1117009268907638868) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430134419) (lf 9298276022413756923988) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990160) (lf 130854501318766) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1220629) (lf 878288799225069596) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 1080956279746527256) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253227720) (lf 936847138313863182) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 8117459183229922230286) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426501148690) (lf 1008898684836642856) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1153027620231151800) (lf 7379508364282998194206) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9371954918371161129118) (lf 639588122027474952) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808609) (lf 7674737332057157451802) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15101075613) (lf 963872584167505978) (lf 15101075613) (lf 15101075613)) (node (lf 1679555) (lf 9371954891426951331886) (lf 1679555) (lf 1679555)) (node (lf 6913040457) (lf 8191246156226359771144) (lf 6913040457) (lf 6913040457)) (node (lf 3195163) (lf 1062963874422718532) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 1135024766928781398) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 1135043461646352504) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 999913475881549904) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 1035935127148740636) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150620029082) (lf 8264852999531353325596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 107764153352260) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768237) (lf 738675011216424980) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 103914386186389) (lf 837765197531136046) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670172896167502018) (lf 8264952085320225423400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821471) (lf 846754804398145544) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 129755526758468) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1026919682362613922) (lf 900827140743299136) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906513101) (lf 1144046258828066868) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 1153051256106778632) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 8781641079862801956934) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 954873085252239432) (lf 2751782921) (lf 2751782921)) (node (lf 14966989007) (lf 1117024661869101120) (lf 14966989007) (lf 14966989007)) (node (lf 69826438291503) (lf 129752305336340) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1215997190170861574) (lf 878287699444989976) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515687) (lf 1117018061242564708) (lf 1515687) (lf 1515687)) (node (lf 14430134423) (lf 98416626597914) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8117234003248553295886) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 954870333990141982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592315) (lf 9150449837458353291292) (lf 4362592315) (lf 4362592315)) (node (lf 139103053717661) (lf 936856486645727300) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 7674728321559367811092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850382935736334) (lf 837768496066019380) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120453701) (lf 1080981569588084776) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681093) (lf 1062934183581794312) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227907) (lf 990899682778251332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 1144024269602144328) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1080990367828721736) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 114360216289360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1712269) (lf 1026904287253135384) (lf 1712269) (lf 1712269)) (node (lf 3825639449) (lf 138554572365948) (lf 3825639449) (lf 3825639449)) (node (lf 14430052505) (lf 120955675271260) (lf 14430052505) (lf 14430052505)) (node (lf 8658034745) (lf 882808890587643918) (lf 8658034745) (lf 8658034745))) (node (node (lf 12416393365) (lf 783718703467708456) (lf 12416393365) (lf 12416393365)) (node (lf 12819226783) (lf 8486529180390187106332) (lf 12819226783) (lf 12819226783)) (node (lf 123710025195735) (lf 999913478498795600) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824415) (lf 1062970468271357972) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15100797085) (lf 1116991672963498036) (lf 15100797085) (lf 15100797085)) (node (lf 13490512009) (lf 8265006131814288850990) (lf 13490512009) (lf 13490512009)) (node (lf 7449927751) (lf 129754989658120) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 129757271785566) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 385065) (lf 1144030866671910996) (lf 385065) (lf 385065)) (node (lf 51132995625029) (lf 1080990369439334496) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 990899679557025860) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 878300893853155356) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 7379562404179991855128) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253129368) (lf 806229005626982420) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 8117504219226196017166) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043492070650799079562) (lf 1035920282600914984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1614019) (lf 8265042151815214858270) (lf 1614019) (lf 1614019)) (node (lf 53332690051153) (lf 103363489366024) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590849) (lf 1153051257314738202) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880251736216) (lf 1026922978950807610) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1695939) (lf 9372062977818008420398) (lf 1695939) (lf 1695939)) (node (lf 6912811049) (lf 8117504215927661133832) (lf 6912811049) (lf 6912811049)) (node (lf 3359007) (lf 1062970471492583492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152083657170950) (lf 3539321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716797751741530132) (lf 1026943873429831776) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14832803989) (lf 135799082385416) (lf 14832803989) (lf 14832803989)) (node (lf 1728691) (lf 999920072951316572) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 1116999920441557020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187741) (lf 7822176177757792567324) (lf 106115557187741) (lf 106115557187741)) (node (lf 14698569883) (lf 122057804513374) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 8191048004439824875540) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 900827139535339566) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670172895966150788) (lf 9371783751342576058408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821469) (lf 1062927586511929352) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751809) (lf 999907979934023750) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1026919682362613892) (lf 963877535526600768) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758931085) (lf 1080973874617188416) (lf 13758931085) (lf 13758931085)) (node (lf 16846282987) (lf 103363623616526) (lf 16846282987) (lf 16846282987)) (node (lf 3506491) (lf 8191345275000580702288) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 9372062987713613070400) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538181550126) (lf 103364428922906) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593105864873598982) (lf 878300893584719896) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466535) (lf 1144039659006836836) (lf 1466535) (lf 1466535)) (node (lf 122609976631495) (lf 11007000695) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 1062934183984447502) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 1026907585788018718) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341791) (lf 8412616103305648078876) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811278492) (lf 129755526881348) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023726687) (lf 8781532965983954173972) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 900818890849321012) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 9371954888128416448552) (lf 44535120453641) (lf 44535120453641)) (node (lf 134706081079461) (lf 891802895300214792) (lf 134706081079461) (lf 134706081079461)) (node (lf 3416479) (lf 1153029269363884100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 1008922877850550356) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 1135039060915486792) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762097385646) (lf 130852890706030) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812111379) (lf 131951597019160) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 1135043454868357240) (lf 8120705081) (lf 8120705081)) (node (lf 15101239449) (lf 15839158412) (lf 15101239449) (lf 15101239449)) (node (lf 17249018041) (lf 999902480899489806) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 864783496760524840) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 9150620974244193681436) (lf 1581121) (lf 1581121)) (node (lf 123710025097375) (lf 1071971072536854608) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881521099734106302) (lf 936838892781961242) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1581215) (lf 1144013270727770164) (lf 1581215) (lf 1581215)) (node (lf 14027399305) (lf 8486403089496225153070) (lf 14027399305) (lf 14027399305)) (node (lf 131407143526567) (lf 7674728314962298044424) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 167130062766120) (lf 1026938375871692886) (lf 167130062766120) (lf 167130062766120)) (node (lf 64327135043605) (lf 9298276029010826690656) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007267) (lf 1153029266142658628) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 900827138327379996) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341787) (lf 8265042148516679974936) (lf 4228341787) (lf 4228341787)) (node (lf 6241869851) (lf 990873288056397844) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 1062970467868704782) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1286173) (lf 1116985075893731368) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1144046257351671838) (lf 1613893) (lf 1613893)) (node (lf 1585337444088922204) (lf 990868892963012616) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002361) (lf 120958896865372) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517145063587) (lf 131954483085370) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794243) (lf 7822320306140008218676) (lf 1794243) (lf 1794243)) (node (lf 8120770601) (lf 9445669789237164769288) (lf 8120770601) (lf 8120770601)) (node (lf 3375413) (lf 1071986466840494148) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 131956428505155) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1112496869227397128) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 129757271392350) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 1144021518205829148) (lf 2080579607) (lf 2080579607)) (node (lf 139100906021021) (lf 1080956280014962716) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 130853897535598) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 936838892379308052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684861581) (lf 1008901983371526190) (lf 12684861581) (lf 12684861581)) (node (lf 98531217785703672605851654) (lf 9150449844055423057960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843409) (lf 738671711876186120) (lf 1843409) (lf 1843409)) (node (lf 141303956250817) (lf 999913477492162640) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6912598055) (lf 1026927930309902400) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 8265096213702441074752) (lf 1695823) (lf 1695823)) (node (lf 139104127639781) (lf 990869992743075854) (lf 139104127639781) (lf 139104127639781)) (node (lf 3440961) (lf 8781650092559614853200) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 1071986468585324638) (lf 155655)) (node (lf 11745419427) (lf 1116998270033264704) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 1080987068756918336) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 90169886736404) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490266249) (lf 3383707) (lf 13490266249) (lf 13490266249)) (node (lf 9002839869819446395028) (lf 1135030264486920288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 129751499857928) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 1153052355886841966) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 810734803673841694) (lf 10268893319) (lf 10268893319)) (node (lf 864795044787683484) (lf 8264925057125391384604) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12839366271999406669852) (lf 15839232179) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527037) (lf 936852086518841364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 131953073414190) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 1080973873006575656) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 8117233999950018412552) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 1071977668599988316) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 101166412497032) (lf 131954818244680) (lf 101166412497032) (lf 101166412497032)) (node (lf 8781650092566125265038) (lf 9150593976835685220424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 999883789067599898) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171597) (lf 900803497686532120) (lf 1171597) (lf 1171597)) (node (lf 1368215) (lf 1117019164512288870) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 135802840514628) (lf 14430150857) (lf 14430150857)) (node (lf 974951) (lf 891802895702867982) (lf 974951) (lf 974951))) (node (node (lf 1261038683667202056) (lf 131954482855966) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953575611) (lf 1080980469271134236) (lf 12953575611) (lf 12953575611)) (node (lf 53332690001951) (lf 936857586157355078) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 8781541973183208931348) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14966579343) (lf 1008913530995081268) (lf 14966579343) (lf 14966579343)) (node (lf 5436416009) (lf 9150620980841263448104) (lf 5436416009) (lf 5436416009)) (node (lf 1062975421309026468) (lf 1071946880395362312) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211529) (lf 1153030368875511878) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 131955623551060) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 1080990368634028116) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347153) (lf 120958896668764) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 15101141145) (lf 140749501988992) (lf 15101141145) (lf 15101141145)) (node (lf 8389615675) (lf 8117450176030667472910) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673631771) (lf 954870334661230632) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559225) (lf 9372062967922403770396) (lf 12953559225) (lf 12953559225)) (node (lf 9371954918371161194702) (lf 129757271711838) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841401) (lf 1153024869035671578) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15100780697) (lf 900827140340645946) (lf 15100780697) (lf 15100780697)) (node (lf 876635) (lf 1080987067548958766) (lf 876635) (lf 876635)) (node (lf 1108016365720617126) (lf 9445615746041636225032) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490073) (lf 9445624786226239815748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 1117010364661170262) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 1117024664285020260) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 1071965572361470022) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190661) (lf 1026906486276390940) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001528610971) (lf 1080990364607496216) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967087323) (lf 129754385825818) (lf 14967087323) (lf 14967087323)) (node (lf 14020102025499227619420) (lf 1071986463216615438) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12684861595) (lf 1144021519011135528) (lf 12684861595) (lf 12684861595)) (node (lf 11953940565910645915652) (lf 9297942731852075089960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490653) (lf 5460875831733246869512) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969569) (lf 936856485639094340) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125905424130181) (lf 1144016569262653498) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226382986) (lf 1080987067951611956) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449960547) (lf 1062971566977695752) (lf 7449960547) (lf 7449960547)) (node (lf 3359031) (lf 8781587036667273412678) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1144019867797536832) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 9150611986836148224064) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413930598604) (lf 936830095749414932) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 1035953271707844708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248573974) (lf 135799216635918) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 7231790287708884205582) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 900806796221415454) (lf 10671546503) (lf 10671546503)) (node (lf 1135011022429913244) (lf 7379562406379015110684) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 139103053766869) (lf 891820483057057843) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 1071960075340202004) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915343) (lf 1135002772938129454) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466154191170060422) (lf 1080980470076440616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 140753327390848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 876603) (lf 1135017066589290568) (lf 876603) (lf 876603)) (node (lf 184723389923400) (lf 1080989268317077576) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773452495) (lf 12617810060) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712271) (lf 963877532842246168) (lf 1712271) (lf 1712271)) (node (lf 1515577) (lf 1144040762276560998) (lf 1515577) (lf 1515577)) (node (lf 16711950551) (lf 135803645821008) (lf 16711950551) (lf 16711950551)) (node (lf 2023655) (lf 129753379094542) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 12819325103) (lf 9150593952646429409308) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 1112519963132674118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 8781587009179482718228) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140077751713934) (lf 1035935128759353396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 9298275998224501112872) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 936852085713534984) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 999920076172542044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 130854635823246) (lf 1135023663659057236) (lf 130854635823246) (lf 130854635823246)) (node (lf 14698569875) (lf 1080987070233313366) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541456) (lf 140750105968768) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46730922074131) (lf 756690508633669660) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 7379481339386699038744) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 129754385727502) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 1062958373240619022) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 1008913530189774888) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1080962877219045406) (lf 1597507) (lf 1597507)) (node (lf 9371954918370892693662) (lf 666609719791747080) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808577) (lf 8191291202118238208026) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1581209) (lf 963877535123947578) (lf 1581209) (lf 1581209)) (node (lf 1794253) (lf 1135039059170656302) (lf 1794253) (lf 1794253)) (node (lf 6913040425) (lf 1062958372837965832) (lf 6913040425) (lf 6913040425)) (node (lf 3244315) (lf 8781587035567761784900) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 1144031962425442390) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1144050660901109880) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 129756331868240) (lf 2056371) (lf 2056371))) (node (node (lf 6641530511650192507012) (lf 131951865454620) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126003273486450842) (lf 9371657643955939688476) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070931) (lf 114361223118928) (lf 14967070931) (lf 14967070931)) (node (lf 141304224768221) (lf 7231817312605183361044) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121506572230805) (lf 864786795295408174) (lf 121506572230805) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 1080962877890134056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 7231763262812585050120) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 1071964474460454980) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1026913085091496068) (lf 954868683447631936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027432077) (lf 1080987068354265146) (lf 14027432077) (lf 14027432077)) (node (lf 15906726115) (lf 666610819571810318) (lf 15906726115) (lf 15906726115)) (node (lf 3522871) (lf 9445723866517553774662) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 963880280748900424) (lf 3825541129) (lf 3825541129)) (node (lf 16040730831) (lf 1135039060378615872) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538450182222) (lf 1071938084570775572) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1216014782356905990) (lf 756688309610414104) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515671) (lf 1117018065000661092) (lf 1515671) (lf 1515671)) (node (lf 14967038151) (lf 135800021942298) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 1062930885449515022) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 963877533244899358) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 9298023790048298139676) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976811344076) (lf 1112503470323793988) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872510601273245884) (lf 8117450179329202356244) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10551960982613777399830) (lf 878304193998700596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4899528773) (lf 1080987067146305576) (lf 4899528773) (lf 4899528773)) (node (lf 130307497681061) (lf 8781343808202534502408) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260675) (lf 999906882033008708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 385063) (lf 963886877818667092) (lf 385063) (lf 385063)) (node (lf 16174948557) (lf 9150620998433449492552) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 120957286056028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1712265) (lf 1026927927625547800) (lf 1712265) (lf 1712265)) (node (lf 8120639541) (lf 138554572824700) (lf 8120639541) (lf 8120639541)) (node (lf 16711868569) (lf 135804451127388) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 891816089842401294) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253525) (lf 810740301231980584) (lf 1253525) (lf 1253525)) (node (lf 17114325167) (lf 1080989265364287516) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862875) (lf 129756332187728) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824383) (lf 8781650059574266019860) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302681) (lf 1116999922052169780) (lf 1302681) (lf 1302681)) (node (lf 14027399365) (lf 1080969475362652206) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 1071960074534895624) (lf 7449927719) (lf 7449927719)) (node (lf 3326223) (lf 1153043563015045214) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3211631) (lf 4764852231) (lf 4764852231)) (node (lf 532527) (lf 1008923973604081750) (lf 532527) (lf 532527)) (node (lf 46734814781461) (lf 1117024664016584800) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 999906878811783236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 878304192388087836) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 8265006119719660945432) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867118911640) (lf 936830091722645524) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 8191291195521168441358) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 1035935127954047016) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 1080973872335487006) (lf 1630403) (lf 1630403)) (node (lf 70925010329693) (lf 882782501905924104) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 107764757332036) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11208532131) (lf 1026927929907249210) (lf 11208532131) (lf 11208532131)) (node (lf 1794255) (lf 9372080992216517935150) (lf 1794255) (lf 1794255)) (node (lf 8121000009) (lf 8191291192222633558024) (lf 8121000009) (lf 8121000009)) (node (lf 3440927) (lf 8781641078763290329156) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083657170948) (lf 3187075) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11363716797751741530132) (lf 1035951068926492768) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16443416773) (lf 806225706286743560) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 129757137174620) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 1134992877333479452) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 139101174472891) (lf 8264898035527627112476) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846119067) (lf 135804585541726) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 1062934184387100692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312397) (lf 954858787842981934) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 7379562412976084877352) (lf 1630279) (lf 1630279)) (node (lf 1843421) (lf 8781289765007005958152) (lf 1843421) (lf 1843421)) (node (lf 141304224686305) (lf 1071965573972082758) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368103) (lf 1008911878976176192) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 9150485886046581620800) (lf 15906611405) (lf 15906611405)) (node (lf 1126030764565946594) (lf 882783601685987342) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3350935) (lf 1062970472297889872) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 1026930675532202056) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893165199) (lf 9372081002112122585152) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735787) (lf 882790198755754010) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222791) (lf 837753102903230488) (lf 11745222791) (lf 11745222791)) (node (lf 1466519) (lf 1144039662764933220) (lf 1466519) (lf 1466519)) (node (lf 122609976631447) (lf 16577233036) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443416757) (lf 8781343811501069385742) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261021641035644936) (lf 1026927928028200990) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341883) (lf 8486403079600620503068) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 135805525327940) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023595583) (lf 7674737328758622568468) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 14966579355) (lf 900827139937992756) (lf 14966579355) (lf 14966579355)) (node (lf 4899528713) (lf 8486529186987256873000) (lf 4899528713) (lf 4899528713)) (node (lf 130307497435301) (lf 936838891574001672) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 936857586761334854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 7449468943) (lf 1026937272601968724) (lf 7449468943) (lf 7449468943)) (node (lf 16175079633) (lf 1144046260170244168) (lf 16175079633) (lf 16175079633)) (node (lf 9372022478413690945710) (lf 140748495356032) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 131954482806808) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1135043458626453624) (lf 3825541145) (lf 3825541145)) (node (lf 16711852233) (lf 16577822860) (lf 16711852233) (lf 16711852233)) (node (lf 1153058410315284664) (lf 129754989707278) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416393353) (lf 878307491728326696) (lf 12416393353) (lf 12416393353)) (node (lf 8657575993) (lf 1117024659453181980) (lf 8657575993) (lf 8657575993)) (node (lf 140202833862815) (lf 1112519963803762768) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 1071946881603321882) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1843359) (lf 1144021519816441908) (lf 1843359) (lf 1843359)) (node (lf 936859236700815496) (lf 1080973873409228846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 8117450172732132589576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 8117459212916736180292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 434227) (lf 1035945571368353878) (lf 434227) (lf 434227)) (node (lf 12544308438262509879364) (lf 9372063005305799114848) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 936857583540109382) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 954870333855924252) (lf 99516339626131) (lf 99516339626131)) (node (lf 11585104751532957909018) (lf 1080973871932833816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255168603) (lf 990873289868673044) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 8781641049076476379150) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069845) (lf 1116999921246863400) (lf 51129237069845) (lf 51129237069845)) (node (lf 55531042054213) (lf 7379481348182792060968) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585337444088922192) (lf 999876092217769992) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304359002353) (lf 122058408493150) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 125905424130211) (lf 1116994971498381370) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925315) (lf 8265042163909842763828) (lf 1925315) (lf 1925315)) (node (lf 1621361843396968520) (lf 8191345235418162102280) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3391797) (lf 1153051260133310532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 134702859460773) (lf 131956429316192) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 1112497968739041288) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131093) (lf 1071978766501003358) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 756691608145297438) (lf 5838675991) (lf 5838675991)) (node (lf 106115557138589) (lf 9150341751067296202780) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555767837) (lf 140749502185600) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 990882087907852308) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832345229) (lf 1008913530592428078) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821732469624815622) (lf 9371810772940340330536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2105569) (lf 846758102933078024) (lf 2105569) (lf 2105569)) (node (lf 141303956119745) (lf 129756332064848) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11342766243) (lf 1035933476740448320) (lf 11342766243) (lf 11342766243)) (node (lf 5436465223) (lf 1080980471687053376) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 999877191997833230) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 1071986467645800528) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548871) (lf 3260741) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 1116999922857476160) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399416036) (lf 103364026269716) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857884217955877012) (lf 1144037459983581280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 135805524836360) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 5682263785514463297550) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429659287) (lf 878300893987373086) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671898730676) (lf 9150368772665060474908) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12839492374438441861148) (lf 16577822908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 990895282047385620) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 131954482987054) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 9150485872852442087464) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15504007331) (lf 8191020976244990836744) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506746634698944) (lf 1153042461892804700) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 483375) (lf 131954818703432) (lf 483375) (lf 483375)) (node (lf 1712209) (lf 9298167929425630068808) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 129752707989530) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14026924173) (lf 900827138058944536) (lf 14026924173) (lf 14026924173)) (node (lf 2023591) (lf 1135033559263707238) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 108863664783430) (lf 16711868629) (lf 16711868629)) (node (lf 974935) (lf 936838891976654862) (lf 974935) (lf 974935))) (node (node (lf 10268893333) (lf 1116979578335592478) (lf 10268893333) (lf 10268893333)) (node (lf 12953575599) (lf 8265105201110486532124) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701855) (lf 1112503470458011718) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985967) (lf 8117504222524730900500) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14966841503) (lf 1026919680415924276) (lf 14966841503) (lf 14966841503)) (node (lf 12101424440460528091144) (lf 1117024660258488360) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1099004218327990436) (lf 1153011673688178696) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227913) (lf 990906279848018000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 104465350049934) (lf 131955624009812) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 1135039061720793172) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837136) (lf 122058408296542) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 1143997877564981272) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1080949682676662296) (lf 12416622745) (lf 12416622745)) (node (lf 16711950489) (lf 140754065391744) (lf 16711950489) (lf 16711950489)) (node (lf 8523833403) (lf 1062957273728974862) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404368998033204142098) (lf 963862688562855976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17248559293) (lf 9372080982320913285148) (lf 17248559293) (lf 17248559293)) (node (lf 8265145767599913156766) (lf 130857722372206) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841377) (lf 7674728324857902694426) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1581213) (lf 954865384912748602) (lf 1581213) (lf 1581213)) (node (lf 1486246157188972610) (lf 9150593962542034059310) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9076870067985174806694) (lf 7674737322161552801800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522841) (lf 8117504248913009967172) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 1117010368419266646) (lf 1532083) (lf 1532083)) (node (lf 14295916693) (lf 1117024664419237990) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 1153030365654286406) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 1026927927893983260) (lf 117110136316053) (lf 117110136316053)) (node (lf 855787295844221082) (lf 1144046256949018648) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853203) (lf 1071941381091909658) (lf 14832853203) (lf 14832853203)) (node (lf 1711438235534573660) (lf 1153051256509431822) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 14832345243) (lf 810743599766863918) (lf 14832345243) (lf 14832345243)) (node (lf 125908377215173) (lf 9371729708147047514152) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321437) (lf 5682236760618164142088) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969537) (lf 990899681167638596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229436549) (lf 1144021520219095098) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027432133) (lf 1080990366486544436) (lf 14027432133) (lf 14027432133)) (node (lf 8255299691) (lf 9445732839631948070920) (lf 8255299691) (lf 8255299691)) (node (lf 3408183) (lf 9445669823322025230406) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 9298185939426093072448) (lf 7449731087) (lf 7449731087)) (node (lf 1135039063399366860) (lf 990873291277959188) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 918820095354028164) (lf 3309953) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515699) (lf 131956697292900) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 98416223944724) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 7305577264003856629774) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 1135012671898681500) (lf 8265006121918684200988) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 139103322218709) (lf 891820490371940420) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 1153024868633018388) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52231030431771) (lf 1135014320159031342) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486466157489704943750) (lf 9298113868637915480104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806341) (lf 7305604282303086018568) (lf 6778806341) (lf 6778806341)) (node (lf 3187075) (lf 891820490975920196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 7181033507) (lf 1135017070347386952) (lf 7181033507) (lf 7181033507)) (node (lf 184724396580942) (lf 9150611991234194735176) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 107763146522692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155209) (lf 1008889888743620632) (lf 1155209) (lf 1155209)) (node (lf 4362543157) (lf 136355549110392) (lf 4362543157) (lf 4362543157)) (node (lf 15101255833) (lf 120955675050035) (lf 15101255833) (lf 15101255833)) (node (lf 2023639) (lf 1071946880798015502) (lf 2023639) (lf 2023639))) (node (node (lf 1253527) (lf 1144001176099864606) (lf 1253527) (lf 1253527)) (node (lf 12819325087) (lf 9298167905236374257692) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 1153057307581481030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 9445669795834234535956) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302685) (lf 131953476067380) (lf 1302685) (lf 1302685)) (node (lf 14027399367) (lf 9372080988917983051816) (lf 14027399367) (lf 14027399367)) (node (lf 7449927779) (lf 990895281242079240) (lf 7449927779) (lf 7449927779)) (node (lf 3244303) (lf 129757137567836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 1080990368768245846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663525072) (lf 891820487754694724) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 7379508360984463310872) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227672) (lf 135805524885518) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 8781541969884674048014) (lf 16980599003) (lf 16980599003))) (node (node (lf 102814874558611) (lf 1026913083346157608) (lf 102814874558611) (lf 102814874558611)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 9371950412022486253726) (lf 693631317556019208) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 1062963871604146202) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1843353) (lf 1008908580441292858) (lf 1843353) (lf 1843353)) (node (lf 1925325) (lf 1144046258425413678) (lf 1925325) (lf 1925325)) (node (lf 8121016393) (lf 8781541966586139164680) (lf 8121016393) (lf 8121016393)) (node (lf 3326235) (lf 9445669822222513602628) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1387139475112869908) (lf 1144031966183538774) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832804037) (lf 1144052859924365436) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 1071971069919608912) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 131954482839580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078618) (lf 7084306414808068325404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846151899) (lf 135803646017616) (lf 16846151899) (lf 16846151899)) (node (lf 141304224768189) (lf 7674539170375017906196) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 8264979106917989695528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248821471) (lf 7674485120582419595272) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751857) (lf 1153029267753271364) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832738501) (lf 7822320312737077985344) (lf 14832738501) (lf 14832738501)) (node (lf 16846266603) (lf 693632417336082446) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 8781650087062056714310) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 335881) (lf 963880284506996808) (lf 335881) (lf 335881)) (node (lf 14027448463) (lf 1144046259633373248) (lf 14027448463) (lf 14027448463)) (node (lf 13503516619794991923246) (lf 1153002877863591956) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430647814) (lf 878294296514854936) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023609) (lf 1135032459752079460) (lf 2023609) (lf 2023609)) (node (lf 14967038103) (lf 11007000627) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 9445399576558056931342) (lf 16980549813) (lf 16980549813))) (node (node (lf 13745439023113) (lf 1008893187278503966) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 9371810766343270563868) (lf 4362592287) (lf 4362592287)) (node (lf 8265136760400524181660) (lf 990899676335603763) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 8191237155624174780436) (lf 2089087) (lf 2089087))) (node (node (lf 10671579287) (lf 864790093830291508) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 9150593959243499175976) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 103365099978760) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 129755526955076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 385039) (lf 963886881576763476) (lf 385039) (lf 385039)) (node (lf 132506252353737) (lf 9371981927318366765128) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855513644349823500462) (lf 122056797683806) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114358739894408) (lf 1035911486507892760) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543145) (lf 139654083993726) (lf 4362543145) (lf 4362543145)) (node (lf 15101239497) (lf 122057804316766) (lf 15101239497) (lf 15101239497)) (node (lf 17249018101) (lf 936852086116188174) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 9150611967044938924060) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862871) (lf 135805525426256) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 1153051256912085012) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953313433) (lf 1135006071473012788) (lf 12953313433) (lf 12953313433)) (node (lf 114912455598217) (lf 7822320302841473335342) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1153024867827712008) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 140753327587456) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 4362461225) (lf 1008923977362178134) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045637) (lf 1135039062526099552) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023669) (lf 129755526561860) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 878307490923020316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9150449853405299277976) (lf 9150449835259330035736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1794139) (lf 936847138716516372) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 1062963870798839822) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 131952670761000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 9371846796239801221150) (lf 1728707) (lf 1728707)) (node (lf 70925010329681) (lf 891789701160681480) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 108864268959814) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235063971) (lf 1035930178205564986) (lf 15235063971) (lf 15235063971)) (node (lf 1925327) (lf 7379562419573154644020) (lf 1925327) (lf 1925327)) (node (lf 8120999977) (lf 1062963870396186632) (lf 8120999977) (lf 8120999977)) (node (lf 3490079) (lf 1062971571004227652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 103916265447589) (lf 1035951072684589152) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295802005) (lf 98417297653768) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 1071977666989375580) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916399665309) (lf 8412471988117571960860) (lf 103916399665309) (lf 103916399665309)) (node (lf 9224371956933029675162) (lf 15839158436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 103365100077076) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684861589) (lf 954870335063883822) (lf 12684861589) (lf 12684861589)) (node (lf 56630687899719) (lf 8265006128515753967656) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821469) (lf 9445372551661757775880) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 1153030367264899142) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3154452519) (lf 1008913531800387648) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 9298059838636526469184) (lf 14832738445) (lf 14832738445)) (node (lf 132507057873125) (lf 891790800940744718) (lf 132507057873125) (lf 132507057873125)) (node (lf 3375425) (lf 8781641085360360095824) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 101166412513444) (lf 1026930679290298440) (lf 101166412513444) (lf 101166412513444)) (node (lf 16040845519) (lf 1080980472223924296) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 891797398010511386) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745353871) (lf 878304192119652376) (lf 11745353871) (lf 11745353871)) (node (lf 1564839) (lf 131956831510630) (lf 1564839) (lf 1564839)) (node (lf 118211661586583) (lf 12617932940) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040562678857908) (lf 9445426598155821203470) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261038683667218452) (lf 1035914785042776094) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4228243487) (lf 1080973872201269276) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 1071964470836232243) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 69826438225983) (lf 8117459186528457113620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671546511) (lf 954870335466537012) (lf 10671546511) (lf 10671546511)) (node (lf 5436416069) (lf 1080989266169593896) (lf 5436416069) (lf 5436416069)) (node (lf 134705543946405) (lf 990882087102545928) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 990900782289879110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3342685) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 1026937276360065108) (lf 3154436111) (lf 3154436111)) (node (lf 8855446076609906966728) (lf 9372062992111659581512) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419363565) (lf 107764757135428) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 1116976279800709144) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 14295834777) (lf 130851279847475) (lf 14295834777) (lf 14295834777)) (node (lf 2056315) (lf 1071960074937548814) (lf 2056315) (lf 2056315))) (node (node (lf 1253513) (lf 900812293779554344) (lf 1253513) (lf 1253513)) (node (lf 1441222253865320504) (lf 1135039057962696732) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 140202699612375) (lf 1153035865829670992) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 882808891392950298) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15101075615) (lf 864793392365174842) (lf 15101075615) (lf 15101075615)) (node (lf 647235) (lf 9150485876150976970798) (lf 647235) (lf 647235)) (node (lf 1108016365720846534) (lf 8191237149027105013768) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408153) (lf 8191246189211708604484) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 483379) (lf 1035945575126450262) (lf 483379) (lf 483379)) (node (lf 12544308438262509879316) (lf 9372081019704308629600) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007219) (lf 990900779068653638) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 963877533110681628) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 9371846792941266337816) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 129754385776660) (lf 6376087579) (lf 6376087579)) (node (lf 70926889607261) (lf 9445723835731228196878) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 156136825397274) (lf 1134999474403246120) (lf 156136825397274) (lf 156136825397274)) (node (lf 11953940565910847266882) (lf 8264925063722461151272) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1585337444088905808) (lf 129751768432648) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304359002337) (lf 130854501515374) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229436579) (lf 1116999922454822970) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925339) (lf 9298059832039456702516) (lf 1925339) (lf 1925339)) (node (lf 1621361843396739112) (lf 1062970467466051592) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3424565) (lf 8117504250012521594950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702322458773) (lf 1117015862219309152) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1112503466297262088) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131061) (lf 1153043559793819742) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 878294296917508126) (lf 5838725143) (lf 5838725143)) (node (lf 139101174472885) (lf 9297915703657241051164) (lf 139101174472885) (lf 139101174472885)) (node (lf 68725987057693) (lf 107764757454916) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 999889287162609684) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832607389) (lf 1026916381881040942) (lf 14832607389) (lf 14832607389)) (node (lf 98531217821735768159698950) (lf 8265042157312772997160) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7231790284410349322248) (lf 6913040483) (lf 6913040483)) (node (lf 141303419248833) (lf 1071971071530221648) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745435815) (lf 1035935129564659776) (lf 11745435815) (lf 11745435815)) (node (lf 6376005711) (lf 9150539929242110165056) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 129751902683150) (lf 132507057823949) (lf 132507057823949)) (node (lf 3547567) (lf 1153051260938616912) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 1135012668542779456) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 9298167925027583557696) (lf 5302181903) (lf 5302181903)) (node (lf 1080994218402152652) (lf 882786900220870676) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 466967) (lf 1144037463741677664) (lf 466967) (lf 466967)) (node (lf 12618104422856248672278) (lf 1071931485487259656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 738671712278839310) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 864777999202385950) (lf 10671546515) (lf 10671546515)) (node (lf 9298023808194401697948) (lf 9297942725255005323292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12839492372788973043740) (lf 140750106288256) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104127525053) (lf 999902481302142996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414155484147122316) (lf 1116988374428614702) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7896134315035445444742) (lf 9371846801737359360040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442787) (lf 1062930885046861832) (lf 15772442787) (lf 15772442787)) (node (lf 9482770504547611443392) (lf 129757271588958) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 876591) (lf 1117002668079775816) (lf 876591) (lf 876591)) (node (lf 1513262256791076936) (lf 9371954905720602493000) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 131407411994799) (lf 1071941383105658906) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1171593) (lf 954870333587488792) (lf 1171593) (lf 1171593)) (node (lf 2023575) (lf 1135033563021803622) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 135802974732358) (lf 14430150809) (lf 14430150809)) (node (lf 2040055) (lf 990882087505199118) (lf 2040055) (lf 2040055))) (node (node (lf 84122774184073) (lf 1116999920575774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 1112510067527876678) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 8191291198819703324692) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218076303) (lf 1026927929504596020) (lf 122606218076303) (lf 122606218076303)) (node (lf 114912455614661) (lf 1135039058768003112) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074083391570215076) (lf 882808890184990728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 129756332261456) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 1117009265149542484) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 1144046260975550548) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541484) (lf 15839232140) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 8264898033328603856920) (lf 16711622837) (lf 16711622837)) (node (lf 16711753881) (lf 98417297702926) (lf 16711753881) (lf 16711753881)) (node (lf 8255266875) (lf 8781532962685419290638) (lf 8255266875) (lf 8255266875))) (node (node (lf 10404369013426366930962) (lf 963877533915988008) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17248559289) (lf 1080956280149180446) (lf 17248559289) (lf 17248559289)) (node (lf 9371954918371161194654) (lf 140753327513728) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841345) (lf 1062957274534281242) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1843357) (lf 954870335869190202) (lf 1843357) (lf 1843357)) (node (lf 1695949) (lf 9298167915131978907694) (lf 1695949) (lf 1695949)) (node (lf 8121016421) (lf 8117459179931387346952) (lf 8121016421) (lf 8121016421)) (node (lf 3162395) (lf 8191291225207982391364) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466531) (lf 1135024763170685014) (lf 1466531) (lf 1466531)) (node (lf 121510330785989) (lf 1144046262183510118) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056419) (lf 990906276626792528) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 1035913685531148316) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261234) (lf 7895918118056491204636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846135515) (lf 16577429668) (lf 16846135515) (lf 16846135515)) (node (lf 1711438235534524508) (lf 9445804900524521013262) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 86322065875085) (lf 878300895061114926) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 7084360464600666636328) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 738668413341253640) (lf 15101321425) (lf 15101321425)) (node (lf 141304358904033) (lf 999906880422395972) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 810740302977712260) (lf 900825487919087680) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14832771277) (lf 1135039059573309492) (lf 14832771277) (lf 14832771277)) (node (lf 909419) (lf 1071986462813962248) (lf 909419) (lf 909419)) (node (lf 3424567) (lf 8191345269503022563398) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 954873081494143048) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 1080990367291850816) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 999880490532716564) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 16107266115) (lf 1171471) (lf 1171471)) (node (lf 1564857) (lf 131956697751652) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 135799619289108) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 7674512145478718750734) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 954849991749959710) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1080969474154692636) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 1112497972765573188) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513899808129212) (lf 7305793440084505690132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882882575) (lf 1144009972192886830) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646665) (lf 8265105207707556298792) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7674539163777948139528) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 936856487249707076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 4630585349) (lf 4630585349)) (node (lf 7181131811) (lf 1144024265844047944) (lf 7181131811) (lf 7181131811)) (node (lf 184724396580936) (lf 9371972920119112007752) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773255855) (lf 108862658150470) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14026907785) (lf 1008913529116033048) (lf 14026907785) (lf 14026907785)) (node (lf 3825639465) (lf 136355549569144) (lf 3825639465) (lf 3825639465)) (node (lf 16711868617) (lf 120958292688988) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 1153011674090831886) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 1144021518340046878) (lf 10268876937) (lf 10268876937)) (node (lf 17114325179) (lf 9371954881531346681884) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 990906279244038224) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358756543) (lf 8191345242015231868948) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12953313437) (lf 131954483036212) (lf 12953313437) (lf 12953313437)) (node (lf 114912455614601) (lf 8264952088618760306734) (lf 114912455614601) (lf 114912455614601)) (node (lf 6913024071) (lf 999902480496836616) (lf 6913024071) (lf 6913024071)) (node (lf 3260687) (lf 1153042463503417436) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 1144030862913814612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 1144046261109768278) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 936856484028481604) (lf 1007733) (lf 1007733))) (node (node (lf 46731190542357) (lf 783712106397941788) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 9150395792063801491480) (lf 12416524441) (lf 12416524441)) (node (lf 1117010369560772760) (lf 1152999578523328526) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598971) (lf 9445624756539425865742) (lf 16980598971) (lf 16980598971))) (node (node (lf 6862900449933387776138) (lf 1026927928699289640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 90169349832712) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 8781587012478017601562) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1843393) (lf 1008913531397734458) (lf 1843393) (lf 1843393)) (node (lf 1679499) (lf 9298276001523035996206) (lf 1679499) (lf 1679499)) (node (lf 8121016361) (lf 9445624753240890982408) (lf 8121016361) (lf 8121016361)) (node (lf 3490077) (lf 8191345268403510935620) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460663054386) (lf 1026943869671735392) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16443482325) (lf 98415687041032) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 1153035863212425296) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 1116978478823964700) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115557187765) (lf 7379454319987958022172) (lf 106115557187765) (lf 106115557187765)) (node (lf 14967070875) (lf 135804451323996) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 8117261028144852451348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 900815592314437678) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670170696942895236) (lf 1080966176425066536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 8117206978352254140424) (lf 15101305041) (lf 15101305041)) (node (lf 141304224751841) (lf 936857585150722118) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1026919682161262724) (lf 963875882702389312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480325) (lf 8265042170506912530496) (lf 15906480325) (lf 15906480325)) (node (lf 16040943843) (lf 90169484083214) (lf 16040943843) (lf 16040943843)) (node (lf 3440955) (lf 9445732873716808532038) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 1008916277022687304) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 9298276011418640646208) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 90170289389594) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1216014783430770703) (lf 810731505138958360) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564851) (lf 1135032463510175844) (lf 1564851) (lf 1564851)) (node (lf 14430036119) (lf 12013830284) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 8117261024846317568014) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976811344028) (lf 990899682174271556) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023824991) (lf 1062957274131628052) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 10671579279) (lf 878307492533633076) (lf 10671579279) (lf 10671579279)) (node (lf 5436416071) (lf 9298167911833444024360) (lf 5436416071) (lf 5436416071)) (node (lf 134706081079493) (lf 882795696045457416) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326211) (lf 1071964476071067716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 909359) (lf 1008922874092453972) (lf 909359) (lf 909359)) (node (lf 15101206729) (lf 1117024662405972040) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762365821102) (lf 15839035532) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1204243) (lf 1035935126880305176) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 139654084452478) (lf 4362543129) (lf 4362543129)) (node (lf 16711950549) (lf 135804585345118) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 990895281644732430) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268876937) (lf 837761898996252712) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751483038) (lf 1080990364875931676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 1071971067906097203) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099734106334) (lf 882795697253416986) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15100797081) (lf 1135014320561684532) (lf 15100797081) (lf 15100797081)) (node (lf 13490495625) (lf 8265042160611307880494) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195157) (lf 1153052359108067438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 532521) (lf 1026938372113596502) (lf 532521) (lf 532521)) (node (lf 51132995510293) (lf 1144046261780856928) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 1071964472849842244) (lf 2056437) (lf 2056437))) (node (node (lf 83418980840616371454885892) (lf 900805696709787676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 9371810764144247308312) (lf 1531963) (lf 1531963)) (node (lf 6376104027) (lf 936830094340128788) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 9445669792535699652622) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539877081226) (lf 131954482937896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1859779) (lf 1080987066475216926) (lf 1859779) (lf 1859779)) (node (lf 70925010313297) (lf 936825697434468360) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680481138641207360) (lf 114361827098704) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1017911383462019235) (lf 131953878720570) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695883) (lf 8265006135112823734324) (lf 1695883) (lf 1695883)) (node (lf 6778593321) (lf 8781587002582412951560) (lf 6778593321) (lf 6778593321)) (node (lf 3309873) (lf 8781650085962545086532) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 11342520455) (lf 11342520455)) (node (lf 101716973625493) (lf 131956428857440) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 882803942382665736) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 1153042460282191964) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 1144000076588236828) (lf 1237015) (lf 1237015)) (node (lf 139100906021045) (lf 8486258964412544385052) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 16577822884) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 882795696850763796) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345237) (lf 963865987097739310) (lf 14832345237) (lf 14832345237)) (node (lf 98530627489893313900199942) (lf 1080969474959999016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248821457) (lf 5682263782215928414216) (lf 17248821457) (lf 17248821457)) (node (lf 141303956250849) (lf 990906278237405264) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 6912548903) (lf 1026926277485690944) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 9371846814931498893376) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091627) (lf 936826797214531598) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 1062971571809534032) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3178833) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 1035937874786959432) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972559) (lf 9371900862525073948744) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 936833394284298266) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574514024582) (lf 864774700667502616) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564823) (lf 131956831969382) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 16577429644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 103365100027918) (lf 991351) (lf 991351))) (node (node (lf 10330428896601853558792) (lf 1035935127282958366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341871) (lf 9150485866255372320796) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1071964475467087940) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 8191246162823429537812) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14966579351) (lf 963869285632622644) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 9150611973642008690728) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008066820260036) (lf 999889286357303304) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 129755661172806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 7449468943) (lf 1035944471856726100) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 1080987070099095636) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107217) (lf 108864268763206) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 1116999920173121560) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 16711852185) (lf 130853897338990) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 1153024868230365198) (lf 8523849851) (lf 8523849851))) (node (node (lf 1515673) (lf 900827139132686376) (lf 1515673) (lf 1515673)) (node (lf 12953575613) (lf 1144046257217454108) (lf 12953575613) (lf 12953575613)) (node (lf 122610245099679) (lf 129757137494108) (lf 122610245099679) (lf 122610245099679)) (node (lf 9408965512754617893054) (lf 936852086921494554) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286297) (lf 878307492936286266) (lf 1286297) (lf 1286297)) (node (lf 745551) (lf 9298059828740921819182) (lf 745551) (lf 745551)) (node (lf 1108016365720846502) (lf 1062957273326321672) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424537) (lf 1062958376864497732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 131955757768790) (lf 417827) (lf 417827)) (node (lf 12544308434414017740820) (lf 1080990369707769956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 999907978323411014) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 1008892087766876188) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001528627387) (lf 1080981568514342936) (lf 138001528627387) (lf 138001528627387)) (node (lf 6107586587) (lf 1071938082557026324) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025499227619420) (lf 1062971567380348942) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361557) (lf 1135014319756378152) (lf 10537361557) (lf 10537361557)) (node (lf 11953868501719538221060) (lf 1080959579355201576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101321437) (lf 1071933686255829000) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 140750106165376) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517145063557) (lf 1135009370007896122) (lf 99517145063557) (lf 99517145063557)) (node (lf 1794187) (lf 9371846808334429126708) (lf 1794187) (lf 1794187)) (node (lf 1621361843262521384) (lf 8781641045777941495816) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3506485) (lf 8191291226307494019142) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (node (lf 9002857885867424759972) (lf 1117015865977405536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 129751499300872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 130857722544238) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 783713205909569566) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472861) (lf 7084333436405832597532) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 135802840907844) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 1071946881200668692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 1026927929101942830) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 8412616109902717845544) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 1153035864823038032) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 11342766215) (lf 131954281373760) (lf 11342766215) (lf 11342766215)) (node (lf 7449747535) (lf 9371900858127027437632) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091597) (lf 1071934786035892238) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178821) (lf 9445804936808404729936) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p40158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c145424b8d4e122c1eb83cf0042007400a800d04961aec16982c7112e12dc25584c101e20dac519899f11520e1c50980851207034483a48978d4e092c35d82cd051e122c44b84af12c9225e353824b0d7624cc16982cd051e122c00a800d010a225c25289ef14a6284c3a9874d14ce297c53586c90e7218742e88a5a912f1a9c35d82c705a60a4c14783cf01160224010801d001a03c4265836b112e268451b88ad142e034407c806b1afa251448a48978d4e1aec16984cb058e0b34149828f011602248558907132a225c3a680f9137241fc4814907801a0f3c010836b003a1a9c35d82c705a603c41668293051e022c044890f13d6227c4f380d101f201ac8588906928b25640d5490f801a0f3c010836b003a1a9c35d82c705a603c4149828f011602243a6894501f242bc487907f149d251616989450ba2228a857c08b011203e406890af145e24b403590b1835635f44acc49312b142be36487390e76150448589210ba2187448e50ab803a003407883df079e022c04490730a2603e44bb90a901a242ac50389290e9a06ac2a08ac0a1571d4c27c90ab13cd42a6525875313d525de4da87531329092e245868b0d1e092c4cf89a5095e175c4cc424b803e1a3c006868b03da1a34344848b07be0f3c00e801512ee12bc25584b3010a144c078824b215242b651d85d7141d42ae0358d82a15342a445885d7114542a60688efb1af213e40358a2aa14f23143a288c09323007c00a87390e76188c30e8495210d25de34586890cae1a9c2458a5714ce25dc52987530e8a27bc52f8a6b0652172c39c861d14b525de345868d1466007c347800d03da007400a84c5098203c44548085142603440358d7892671a9c245828f059a24cc25284b712cb27bc52987530e9a297c5338a6b0d921ce4311825512ed24ce2458965059a0a3c3538933146627ac2558a370ea61d345218a4b149e1b2439c862304aa25ca4b2c2c705a60b34155828f051a1a9c0458897132a267c25784ab1332268403587530e9a26b44da89b902421b243dd82ed0e721e7c4c886230c3a1f8c12e831112ca26a40fa90a38d460a2a499c68712661a8c4a280d1214542960f385a49267122c499894501a21a1c851c2ab2143096c84ec11d13931f0c138879b0fbd251616982cd051e1a9c44f88b5115212ac4a0c8ad20e61d3445c88c50d92187439c493383ee25044998945051e0a3404589c905da1b543678a6b0e8e299a83ac06b1afa25661c98d7e928b0a3c146808b095e12ac2e88a1713821d3417686d5145d250616689ef095e17444f349338d0e096c155831105161f8c3cf87d904dd122e04589590d4e255484e8949214224e483a874d0d12258435d86c9051a0a3c15582d3058e1cec39c82ed112624cc28f86230c3a24dc12d893112a20c4435181f9091625142528541128223ec06880f92057047449ec28b20561eea245c6a301f60a2c3f4879b106e4074245894106ea12ec49e50a1a13a25244aa86a70116007c00a82cd0d76195c32e86750d161a24346868f129a25744a089330e8a096c4b083290e761ce4176851f0c46187449b8951041a1b0c351857d055203dc24a8945106710fc419901ca13b255400a800d098a1304042909ca13f082430f85c2a13b0224043843b0169426e3df886d0ff1426634486ba93c7423c39d498f931e08944f150978cd60aa2849c01d002a1254849509585521234849c19f022142463648672a11f0f7c1eb81b50a89423634c82829aef022c0448d631b0a062c6bb508b827a0212125c3cf001a00841b688ad146e29bc50b835b0495422608882a8a10f0834154508586ea3c8a841c75314ed42063cd87c2a0ff15040d5507d8962130c83dca7d07be0f5c50190490ea61aa483d506d84ca41b283dcab90d921cdc39c83350a8941e613286a90daa19ca83bc26304fd0a0e1318282a0eb257449c8753129141ce45688c10ea6227a838c137010941be55c8abd0e8e280a836c6d5203141ae1288958a0d31d4c55c50678112021c09e80b4a0cb220c41850638d921ce2830cd571aa60e446aa424b80d6365a124c249053a092a82fc1d304191ee642a87b8a0bb06640ca815504ca0b9c32f82a88e271c4c32b870ea0b7099436782ea96cf0ae41598b6696f7099417245a98d5608142c285be8b47168c32c85a896f32dec5ba874916f131a66088c690e8e31aa82cc17708f6145282bc6970b3d1dae3b583290e754156167822090a3124c1c347958f2a2142401c8651005414e164822120a30a741a4504f8d4a122a808c03f2021413643687e6a0970d4c1c45049957a29f43a68a02a08f08042e1421f843e0a441115045841215fc2df5033873640ca821c855107541061f48027003e104c81fc5e907c540f609780eaa07713ac33950398c7e17a430350378476025281ac4ef07c540ce027806ea063121c419c653106640be43d885c901321cc404502d85161f64815c8830fc540a60298094a04f21cc3d4412b82560aa2812c8730f8d408e3e488750f55408614382890679407e27c86810dc521264258848a03b10fc243501b8d5608041545019865e0bb280bc32f0daa0ba280ac421013d404e0ed81e3005140461f8836ca01f08242e2500d98ca172c5d2500b8b9230da804c2010b7d401e24f810509a5401610083810b812b3e15682b7159d) (ReplayFast.packedGroup 6 0x92e1088aad14fa0f7c1eb848104961aa42a18abd20921d142908ab905fa3402125c21114fa1a6c131848b003e003412582c111522af43a28ab912ef0bf413f828108e21c4c481c5fb03d522a6044832911521ce436a89db044a09244c348a98652188c4c388a905de08944ed48a985820d22125c48114fa098c501904920f61d4c30e8ab91542092c45e84bd0ba2289a125c623130e0c4c30e8aa103ee1b2424082b50d4a022c08980fb09a2092c09087bb0f3e1f8c80c828b04ba276a125c089010e01a421c80b48423122c1eb8021002a1a9c1258481042209cc45484bb0d1a12dc1c389990d76268414882cd0ba226544d4874d0b8626b430e89b8915309cc108824b0d4e122c45489a112061a2c35d82cd132a25dc3a689ad137217ec364870912821c2a481c27313421204010801d07be113435383e1003e269448186bb051a0a3c166899512ee1d344d689b90d9219cc39c861d0b11240e35386570d1225dc4da8745135a26e419487390c3a172c4d448a984e612041eb8021002a13041c389990ba226a436e85d713491b76353868b14260a4435d42738d4e1a3c16386ba8423092c24086a709160f5c1e78021003e007400a800d04d6084435d868b0d1a0dc40f68273098a13040788085070e42b436e88b11206286a36ec5d71146034410a8d7884e7007c135800d0d4e084435d868b03da1a3434486750cae122c12588a90dba09cc5258a3b0e8a290c52783290e7218742e58a3e84e7122c12586a704221aec33a868b0d121a3400f826b001a07b436e88a90cba195c240801504e62a543a28a8d15320ca439c873b0c3a188c847820d21260aa2139c3cf07be144c24086a70bae09cc2638a2b0e8a28bc19489e284e70abc135801d001a03c413990a706521ce445c85cb12b3187445a427384b61a9407d80d104e63bec3ec85530f3e267a36ec3cf07be144c010800d06e20abc135825b0d4a007451b8a6f150210fc2eb8a17098e03c445680d104e63bec77b87d90dba163442d48a9855e096c4548a3714de09bc3ed87990f7a175c50b84c720e603ec4a2c0d1023922a645482af0ea642a454a894520e6131c2eb8a2a928b096c07d80d12139245643d87bc91530f3c1ef8513004200341b8826b003a27ac4f989f7140e13e47b2835b13ce131c078907301a23bea108c48b055e09ac12586a50d4e0074006828d051e0b3435b82d3128a130425d80f1115224544f589f3113e1a1c06880fb12b226f44e28a0b04221b2439d851f203a2726418879f05b31eec08e421193d61a1c4f983df079e022c2898a0709f23bbc16c8210938b1a9418d821092b3022c17686cf0daa281c3a28a0a922b1204010801d07be1134147828d0d4a245407d8959146e1a1c06889c90cce27144e686cf20f22a043a38a84938b1a1c35289c49393022c17689cd138b0c44108485b8f3e216c329495981f60a3c14686a5090225624cfc8312039259683287ba92b31d344ac896521521b245274965855e26024acc3d70e9a0f7c157808b05da25642a2873b13dd25663a9826b12b2277c85483110d0e0344108495987be0f3c4ac870d035a14524acc1ad060525061ef83cf12c92456010801d07be11341f083cf003e41cc4568941133d22a61258481004200741ef89450976113426082d30d6e0b34146848b055e1a9c1f083d7079e007c00a8915071a25644549073115a267e3a688b9118a1b2433985890bf61c24385896582fa1452454c28f051a0abc12d86a5011603ec4b28a37115242a43a68121149e1eec364879f05da1f8c4e283110515259607d825b0d0e03444cf49598d4a27ac4f9889f087e1a1c06880fb023e1eec3de879f0f3220c4416901d0aa6117248ac9450976130416986b7059a0a4c148828f09160abc135825b04961a9c00f800d12ca07b44ac83b1122a27ac44f868701a203ec4cfc9c9023d25ce48787bc922b0074006826b01e20abc24083df07ae022c044894101f6267c4b98543035624543a689ef9302293a48ac3df09020f5c2a18a37150a245406885271df9267e157825b0242290c3de868701a21e643ed827292cb007c0068a130afe0ea485249598902008400e83df089a003413580f105260a3c146801f03da25644b28941133e27bc2db861d0ce61b248418ab093df0a4414787390cce16fa4cfc3df07ae022c0448543035627bc3a68a37133e24524f7ca4f125a267e0688d7692cb00841e7800d06e2007413580f10522170c1dd8965115a1d3445c89731189260634380d1214125966bc80d1148618fc6d04959803a003413580f113d6227c0688d78928b0b4c1668291051e092c35284810d4e122c1eb8021002a0e1c4a284b712b203ec4b285d1130227ec50985d713ed260603583d7002a00841c38291133e26044f78a1314e61d345544a138afe17024f7c5d715321d34537499f953a17042bf85d715192606148828f051a0abc12d808b12e629cc3a98121154a1eec364879f05da1ce43f189d50c460c444c081f5051525ce30e85c292cb279c50b87530e9a28ac5118a2f0d921ce4311825512dd256644f9073115a228c3a688b9118a1b2439c861d0ba222d24a2c24b0902005400682d3010a132c04480870af202d2499c7f7121f21ec3ed49078daa1cea454c1f703ea28fc4b9909f14850846157825b042240b413948978f3e)) (q (ReplayFast.packedGroup 6 0x7407588df13721d244568a4b134126e646289b91497033452548df91be1d2447b4a9d801a007407586a906521b2439c8a9d12b2173c475861d11cd2a764d6861d1353173c4d449598b9e292c06689591171292e0438e02946708443cf899f05e625243a4896106521b24835499f933e1d3c3a48a33003e0034525832906920b046c14a4b810e007c0068ac10e2617ec0f58e2a94670f841e78ab515621c4c364860713d71a44386499f9466273480c82c112830d24192889f844a25e23cfc3df079e1e7c28a817704221e7c1e783df0a2a227c0e289f2913f0f3c1ef85131282145444f8949153a0f3c1ef81c50a29265609088a9a10221ba44fc755113e1b240e28a0a913f007c00688a90e0207144ff85fb03d6227c142c263050922a63858695038a227e00f800d03ce27ac44f899501a23bd23cfc21108e211b42378aa902fa1e7c3798707115207444f98a4b0eaa24e44ff8a0b0d520cd439c861d133d292e10889f312922a14354833514ee1ce430e8a4a93e71d243a589f2a0e710e432648a9803e003417e82f3067e079c10890730e9222a44a45073a0d60944839507b8c460922839c0890b9e17542d18a8912fa2a64546861d049141ae49b895512c21aa439c8623044a24c2554c01f001a2aa45318d82a033007c0068d8383ce35da519c08b04ca28ca6bbc0871c552aa61368aa90e921d54505893913fe1b2438585fb1a0317544fb4aa992922a7612b89f294c7098c160828094bf17ec3854a4b8b9e29ca4cfc5cf13f5240e112896a915317542d18a6e8f3f0f7c1e7851904da1e6417d824a8f3325243a7895c891726843a789b484db09b4540875113e509b63a78755140d092e2e785d504961d3c537879f14e5092e54a879f154908462458211049626c413688a9037e15cc53e88bd0f320344523851112051e662b98a7d0f32240e55c8753038a280a3ccc8bd0ae60abc12d8511148e13343438799124a03e484e48a984da122c108824b07be0f3c47785730a2a11b4237899f117a26c406682af04b622a451384a314c603ec481811c933f09b41e783df049615cc28a846f08da084424584bd144e22a62e885d715422a443cfc57f003e0034852426d8496084424583cf004200343cf8a7d04da04f44cf84a70962289c1b588a91496296c5564a4b95721d4c50181c114be292a52dc6910bf6167c3338708933f09b4108848b04961e7c0e5904920f62ab4311906b130d1f6e1e78021001a17ec31f8371077509b6108848b04961e7c13688ef038a267a3ccc1af14b509b645e89b1055e033413687db0f321ef408e80fb01f2298c49281b914b741244bbc33512ed09b6157825b04d91e7e4d882af04b6071c47781cd117a03343cf89038f7a1e643ed826c8f3f048c08e806b01f6289c2548a628497084404580870f3e23bc52d824b030e0c0417d8ab914061d4c0e38a7c8497296c108879f11de092c13183df079e007c006857302fa144c34a8281050a0b048248aad0d92240c3854a5b84221e7c477817704221e7c4778175038e071452d4a6b8d2a1c3252dca7d140641243a98ab90d2a1b2438649ef8f3a1fea3cfc24b003a00340ac879f13c704cc076479f82b2092c1ef83cf0f3e15cc28a479f8422278c513824b148e122c52d84fb14fa130c25488bd14c60aec06780fb023a1eec3cf883113dd296e52d821113c6289c1258a4704c6122c00f801514d622f426182c5096204b454e81b520fa412455686a9066a18743119086953b298c53e83df07ae021c49285450a4639c2535c0cf042a360a52dc21113c6289c1258a470916021c034813d117a0aec06781230f761e7c4188e0d13df13ec27f8a7d157212a42b581bb14c6249435280fb203a149c55e86a90d921cec1998251130d278e108824b0916278c45e813d0422122c12589e3117a27bc099838f058a00341e7802106d6007c0df8a5f0d2a0a0c52d81ea94bf23bc00683cf00420e3c1b58a4707be021c55c851b09fe0e8472849ef858a098c2eb8a910d3227bc1408a5f05f60c045018ab90ea6070c53e4a5f801a0f3c010838f06d6175c5488a4b14b717445568aa10bf6294e2bf859e949723bc52383df079e021c55c851b09fe35624f7c00d079e00841c7836b148e175c548869907be037c47785d1155a2a842bf85a50b3e09e42fd8ab90a3613fc6d649e3801a0e3c00a8113010a044c1c784d30ae600341e7802106d601ac52385d715221a642e88aad154215fc2cf85fb157227bc4f188ef019e13fc6c14a37a13604823dfc86d0f7d27be089801d001a03b44f1c1c9133f095c501424b84c6084424583d70116008400a824b096a128451383870ba22a844cf89ef13c6276c519c32305c927be17789db13c71aac556909f1389267e108848b0496128425a8a2707ae005401083870ba22a843558a03155a427c12a89869153175c548424b8d36098c108848b14fa092c53186ad0946110451388a9140641243a98ab90d9219cc2e885d7154215fc54848a9891608441258a63094e22f415d84a3144e01ac3568aad14fa098c16088a915721d1455e832913221b544ed8977124a03e409087bb0f3e1f8c4cf873d0c4627161128986933f1b544ed8977124a0c6412e86670d5a124c24a87310b7a0aa455081f3214525de0458089021a41fa454c2c10d36098c00f800d12ed) (q (ReplayFast.packedGroup 6 0x6bc4d882f7149526c61088979138a0224165892d130e1b240d78a5f13620cd4542830294bf0be4525c225137926c649289b105961aa453e821107be0f5c1e7808b11de27cc0e882cf027a088414c829d05da1cec4de8545094e14544cf8a46938b08444bc81af05e60bfc17e89db138a072c4d888ef003a003445e80eb019a06e45254a4f83fa0912525cabd14fa0f7c1eb808b0a92249429281431de127164bc8089125a27124f9c01d001a23124e6c4d1099204dc23f492d8666188c127c1fd049d06be0d78273042206bc13182c30d2a0a041ef83cf125a1b244f9870c937b276c4de8755139924b60d7821104c60b0c34a82810116416c1ef83d705960d24099829f05420c9c1928549125a039c0bb8a4b131f19a4386492d87ae0f7c2a4898f149e24b43a4889e949f276c3a489cc925b022c53e8925125a23ba525c4d3099a127c1d8905293e711c44dcc1770a2906be10881af12f31a9c168909892831cec38787db866618d20d7c211035e122c1648aad10622582245ca77155a1d544ff42f18d22297a0d7c211035e122c178879f853a0a3c11042f184220bc436481af07be0f3c00f800d0f3e1454386869103de122c10f479f85e21b2435487390e7608440d7848b037e134c26684930fb641ca245c13d0106134a178c1af0422007c00682cb05920d2414e82f10382134c829821d077219342fd81ee85e30b2c045905b07be0f3c28a89410f3e1c4a165c2f1209106be108801f001a1a4c16585110e1a1c4c32f86c9091606bc17882c912c217ec0f78349053a08724b0ca770e922ad2245c979042106be1ef83d7003e003453e8abd209206bc55689250a9217ec29281ef1eb50b2e349808b20b6084400f800d09162584364870b13720b2c55649b98d5225e24b0c21112c241244c8c6a712f30b4435d496184220b244a089598d4e1aea4a0c2c907be0f5c0458a7d13b623bc55e8349064e24942a4892d8a4a050c7a048c5826603aa245c2110d26122c164808b20b62314364892d12822732496c2c90e920d24192898e918b1a4c245870b118a1e7e00f800d0f3e1d241658ab48f3f007c006879e918b0844456c2c910630ca41a4448b85e21b24385801f001a122c3cfc2cb14ed122e00f800d0eaa27fc165c5fb03de35da125cab11061084612588c504220b2c17886c90f3e252453b86a90b9e1754539848b14dd1f4e34a82828f3f08443aa82cb118a092c17889ff0d9225e23ccc193051641343e942f193e61e7a165c1cb05e1092e46282f1042209b43cc88ad13720b2c354832912c204b40da892d12b20aa4131824a92b3231410888ad13720bc41368329036a268435483df07ae007c00a820d12b21cf439c85450cce124c2de496186521aa4165812d12c2423c39d873d0cd625641544961879e008400684a709620daa496c6a907be0f5c32b865d0e7626442a247e1865e2a123cec79d0fc109c612d827091ef0e541cf85791e3523160e682f08e1f1aa436487368c8b21ec41642f184220bc43878645149623143a58743039e281a46fc0871a952316462896115821d4450588df149e24b406781c911ed24b60e48a4f15820f7c1e7808b0112146c47b84ff1dde3a442b581bd1e5e062c4964a4b84221c3c32282f1003a0034525896115821d4450588df15513406454811e9497084432282f10e961d0c503801d001a292c554c1c901d9292e4ae84b50bb228aa462c8c10e862312519c26305fa0b0434a82808c8b28cc38782f1042219143a58ab512c215e42ea8a9913f717ec32649a980d202d2322c2f10af215cc108893913fe340434885fb0e121b3c4de85cf0c8a27ec30f890292a31aac50948df896a1764517470f84220bc446f870f0ad61b24354873b065e0ccc4eb822513051c3e36486a90ad61dac39d8737052e0cbc30e8aa90ae615e4835801d001a406434a869101e21c3c4a885c712991c3e00f8695001a1a440f689a914961c3c0e383029497022c0438703030e292c6c15019a0d60f841ef8089010e008400f801d002a003438485fb0b1219cc22684a9203141ae0448087002a003425a9019810a02d26c1c5cf11cd2ac6441886691bf28cc46f4aa99126173c45a48df8422237c54ecab10ea227fa46fc8df12ba095c50348df85e208443a889390d52237c2e7866713f618742df829d0ad61cf2542c08b14cf099436a82ec9467073c178497781f603e453389771251267e069836589f6050c77742f184220bc44f983650f3f282c3aa8a8486cb0844178826d0f3e1abc4cf894914ee17642ea8a33142e29bc266836514b52a06436886a933f084413686c90eaa27fc4bcc93911bf1aa42e785d513f627dc245c61d0afe16fc14e873885e31e7c108899f11be26e4540874f12f222b44dc89a11316267c24588f305e208944ef4a818422237c4dc88ad0f321e7c4cf86af150217642ea8a33142e29bc266869706ca092a540c9b912f30bbc4bc4a338d5217642e785d5142e29cc537861d0afe0e042de49b993722a143a18a8093731d3c3a48ac092f322b44bc874f13be2684112898a9343022483d497981122734112907b12f1256600f80150c3a188c10648ad94ee1d3c558448b82b21e644cf801f003a00340f380eb09160c2c456895906461aa436a873891bf08443cf899f003e003417f82fd03ce28cc54e88ad801a) (ReplayFast.packedGroup 6 0x1f0e3c084b70f091ea63d488730f4109b63e1826d20d229f245ac293051e06aa451c5650a31226e151829d0355207640e83c491271aec41048838ae61462172c32d05c9220613980ea90d7022447347a590ca1e92400c245041218c20c7c741031d1fee49982708fdb134426587610fc71a344c842db84ba050c16d47dd84ba0b6a3e8c88311011f0e1368a028f3713740c581448f331eac35dc875100108ce40688650f59070e41f8873103d06460c8821113421aec3f081c30466095c49846c7884a02d2119c08904aa24dc12e879911f61e6c0a188cb037e224c15b833d0ff221b43f38233046a333c363828a8f37022c04482351d391e661ef83cf011206b40dd85191196252427e82351db91b1e07c8143112606fc46546bb92ba09544c543898ff61ff443f41918322021c0448439010602d20c8c6c70042064435482d10d761a341e7800d0d160dc41398089125a00541eb801d0f32419c32580f10c3a0e243cd87c312de228c4cc80d1046a3a523e1c7c306b622c44d280d1073a3cb23e1cfcd072e3f0a3cdca0f1476172451f479983221aa416886bb0d160034139801f016607bc10f476b90da1f72363c1910ed610e421d86a905a21aec34580b3044208043638a1714e61724537476b83221aa416886bb0d160f841e7860b0c991b1e3a98a2b152a172455241af81a209c20c8c7e1011224b40e180870322276c55c825d0d8606bc3a98a7d08761e6405a88bd0376071c03482b7124a23bc07c81430f36048213fc8830fd906be044892d130e021c010801507ae06bc11b8ee70c3a09fc05a8ed70106289c1c483971d9d09fe010801507ae022421c80b3144e0e246ba839b1d9d06be044892d046a261a0c8c2b90d3e1f84044892d038606440d78439016609fc515833d0ff221b443586b30ba619f410f8a9503c226d213fc2b90d3e19dc359823d90d621b43fc833c83870c441898968835f064415c87e1010e022483380b500d2020c0d7886b10de21b442587f90f86070c44d83110679070e8108120835f1a7c35986770c9628ac30e85cd1549064615c869f011224b419c87e1010e1d4413689df131615e43cc81bb038e097418880b5118224a4479806912ee050c09087bb11061f8c3e8828b047a06420c7c211079e02240438021001a06bc0c78979038609fc2b9856b0af21dac05a808306d6289c4f38a5b0e96286c517870f0c3a1b1a3c6c33104891dae2bc856b07c20f5c00f800d03920b2448e8a330c9619342fd81ef043a0a7415281fd04020d2431d86f10ed51b1e2e38a1e84ff06bc2b981c3001a0f3c010838f06d608440c78979035e296c13f8a4715220d6c00683cf00420e3c1b581c7148e23bc48e86c7039a033c45e46c7810e381a13fc1af039e070c00683cf00420e3c1b5818f04fe296c3c6427f835e070c0c782110e961b1c2b5838f07ae0054387861d209609fa447c08b05ee416a3ccc43b20cd1e362e989f684ff00341e78021071e0dac363827f14b606da363c00d079e00841c7836b14b6174c54c427f8d52187482341c3835e0224108818f12f212d40e781c313ce289c3a58a2f125a1f844b782251381070e0d78211031e25e428684b5094215e41eb801500420e1c4fd81c7039e0f3c006836d0386280c548827f0b922a8213fc9790d56427c129898683871a4c0db86ab04021704333866d0e1a11fc4f982c304f208720dbc5cd0ba62a220d8c2010b81063e0d783e1079e073c4ff818f096e1a4c28684b5155a1d2c55a86c90e12181c2b586c90d521cec3cc8297053a22d20c7c1af0ae6290c0d781cf13fe022c043818f036e061c0d881c30602248445c89ad056e03e44c041b7831e08440d783e1079e007400681c302ea03c4389826305861a5413f81e10c0d063e47581af039e27fc045891d031e275c13286cf05da0cac1298982831f06bc521890b0af215ac0e789ff062206dc45c82b7031e050c0dd8920831f0974447854f011602247788eed1d0a3bbc1fe84d7085a207c0dd878d124220540c783c5023a1b1c3cdc7c305b61e6c3f841b79486242c1eb83cf0116008400a800d098612b40db813d06d60e1c511892111be050c47b8eea923b007400689e29217033c0e688b891cf0c9452748b587ae008400a857f142619cc24783868f331b2435483e107ae2502111c0cd214106be1088223035e25e424541af8446084416481af0d222564556896105920f841eb80890042005435486c906521cec8318a4f0c6a08045098851076208820d7c1af0446084400682fd003e07bc16487990439227e35390988f330f841eb829d054a07f4100863520c6258484c8aac844706bc108801f001a227c16482fd0f32191c32585fb03de02cc1114799835e227c17e821105920f841ef83d70042007c00687990de21c0c2fd81ef043a0a6414e82a503fa080431d85890e7619cc24681b90a891e660d7889f05fe0bcc10882c913620f841eb864d067e02cc11081f3054a07f4100863b0d921cec28f8439039606e445a879911ce173446b48b5938217344ea4799916a1e6448e85cd12151e6612e831902861e6245ac8a30b9a22d23ccc69f057e03e43cc489f936208444bc8089059624b43f0889f1379240e2498544913f240c3aa889e94bf04f40e84a4b877208824e2c4610ce526c6108897901122714165892d130e)))) (q (q (ReplayFast.packedGroup 6 0x43462f685eb219f118c2398672825704ec09550cd90121ffa865c497022143261f785970c161a4c1b850b1807211d485850c78d261c32862c60b0a220dc285bd0b72179430e22280c6a1830ea442a50bf8e56150a85ec0b902b60512085c107021600a285dd027012542e634b847ea16f1f1c1b150b58ffe13643f35035883a40d2859c6970b4142c61db836aa15f016c01450ad89260e12855c7ab012942a68358360a14f057c83f50a58ad615121bec48106f9207626b881ca147074c014509f88d619ca84ec04306e12a760af8a9ca13716542ce867286c7115c1b150998d1615fc2d0506f808241ba849c8570c29001e81284d9028e001c3f34a4389b2290a847c5b106f1421e1bc90838c2a215c407507f817a054282ec3ed008611ec1b841318092024a092c12502620aa280ec419070d402e0249036a00f012404a4ee787121b8a76ec41b00c2027a54ec0bd01d9281e27284e70b2a19ca4fdc6d5065e0b9a4edc23b2051000e0c5879b0006024a4d8c02301d525de8138915846a40a2483c049111b08d404a487b8116417243cc089120d21d632f8a9c90e71ab4803486d87f63b9a432c3fb1db9218e210897690c310744fd4851882e21421afc34d06bd0d8e1a6836286bb0d341ae4361869a0d82243c6a5090d217e352901c8d671a7c35944898d4a1222391c6a10e451c7e350871e8e431a84390437d869e0df21bdc34f06f50de61a7837890b3171c805426f84b609ba1bbc34f06ed212e13289da902f281c1fd89148ffb10744d847c58ffa1f123f9c86d102d1f9643687e48f2f1fcc3cb47cd8fe61f323d9c7f30f65205643a88148f1f21d43c74837909620da417c84b105d1f3e42587ce90272164409485d90f62172427c87b10f1210e421888c8f2321943c8483f90ca213a406c86510191f9e43987e68f1721cc3c5481b90e620fa329c8630ca520664308652902f217c32943c590320f1240ac81707891fa640d83c48fcf20541e2428b8fd20a2a3f2c7e705151e4e3f2828a80131e4c004478f8f1e00223cbc79700111e463c880088f171e2c0045029880e40a283ec03906d9152e043854a83631aac0d850638d52418a82cc6ab213d22b63b488ac96cf0af45b350458d564112823c6ab208d054e0458152829f022c0a74155811605520abc08b02ad0e361a9838c870b0d4c1c250158112405204fc089013d1cde3548736959f0ae456742ed84ca0bb2175c26505d51cfe354873e8e731aa439c415181160542226c35508990236043808c86d70d441b5473d8d521cf2063c269018d0a0613182808b831aac2e0500f8d56403a2e2c6ab0b8916f635585bca0131aac80445bf8d5616fa2e1c6ab0b850e2e1a9838a870f0d4c1c3458986ae16221b4c35106d10dc61a8837086df0d441b7436d86a20db20ebc26703ad40163569004893f1ab424f498786a24162332c665130d40463b6897884231d04108485586a24042420c855108141be154813104ee03aa835c6bb0f4541a627489bca0b301141f684790b3a0dc24dec5731379413620c83e29b07139c6c148eb86a60ea447549bd87da26f2824c4e30aca40be20b890290af210c42b501987da0d442368370a02f1c6430b48f3883e138c2b288f29fdb00e41f6835108da0edc1b54fe3808207aa776c0571dd93cb605683ba9ddb01641544eeb883a138c2b285448f4f1fcc3d34ee7872e10aa76ec39908553a76348870a9d2b0d441f6846d008a0daa0f8c28b0ca640bc3f241e983e200440f44d8389ca19ca503ca07080610147fc47eb85161ff43f547c990ea1f226bbc03d03d9333e01180f0975b119423b867297570d441f2836a958308540384abd86aa0f8a55cc56708792ad61a8804506d92ac61329016955327d4506874914090ef601883bf077a115c283835f107720ec42a8804954b1b4c39d4aa197562e5c3a48bac85d3099419682e8953b199c2f885c10c752a1613282e894fb11043394a77842a40ca42ec85d0ca529ce00c81e68fab212c3ea4a5b8a061ede41c882080e721d43db407180e60004038492d809224b2523c0311c99290e05c81468f8f1f1c43987fe906b21b441a4a3f83fa091a173c26505cd228e27188a2945715c428c4a2787c6287e2f885ef0ce5285e1d1892c92ef068c4bb4a13801600640f54a0f894a1e0a505c35100720edc1b64a07922a3f8c2048fde922b0ffc1fe8fec905b24544164a03805a24b24bbc56d12ed27ee39a854893cf23240dc88d493bf0fb482c49db8d9e0b9a4ebc3570ce527561648348938309dc07849bd88da145241cc875107126d627185489363138c39585630a9126b60e584d293431a4c385499987960f1c4c5c6ad0d52150a4c3c2990cde16fa4c1c5ff061926060df84d292ef1cac2a4496980720212376c6ed0df219ca4aec05b0756412a4a4c2450c75250635c84d0926f04cc499c47501d924b610a806e92530d041a382a8924b0f241e7892184d2099c014490b842a2e0a483c19d202923ee3c486230f0523de35c84cc8faf210c3eb48f383461512477c01d001e0fdc04648eb80860fb423d836a833b06740d082a88a970fc404645478a960f4c2a348df87aa0f742a2461b8c42186c1f148cb8d520cbc483473b8d521cea460c2d104410b9613282e4917b41bc45e8a070e86282a45ec74b0ea22b0245cca9d1559) (q (ReplayFast.packedGroup 6 0x48d60be83088207039491a40ff820603fc014524b873e00bc0365249880202526dcd22b245a36e2923c17d248b1bfc28b5243903e10aa920c81f0859000e81290270816000a91fc63d238d48f602480531aa948ee0848028a47316dc1c652378d561aa431d52358d360a0a3cec79d0ca548ce290885ea4631f44422522f8802025a916c3a107363ee2915c39d072e0e8c6db5229880210aa913c89308554896018835ea42310ac01891f2a41b48449065223842a3682910c3dd079618f4301521f8f3a21fa59bc5cf166d48761fd842aa4370f741e992198d561aa43185217809201ba90ac04101d51e3e017878ea427446c3cdd0230f35424e02080ef01da098c8495211a4222e942eb8c62a42317642e98b9ca41f3bb4042520d970630ac2ea8c36a417127c1c084d2a413104c320843ca40f0624240852ea40b06242a2520382ea0d140e85201892e406a8ffc4d707fa20528fec4a5070d147602983788a2f145c1e5851ca3f71c6429651f980a60dda8fbc4ef0336151285ec4d9217920f641d85068f9b1f3441e51f5809e0dda8f9c89306bd47c61d8808509660e1a306c27303cd181630283cd0c1947be30f82090b7d47b60fe821ca3d704842ad87c5109947a607d82b1023a1eec3de9065121e121c3288270a3cf13bc0a942038052248410182a8a3cb03e409046cb8d961b341f151e38b4a1684896c043075244b28f0c31f0e41477e005801903dd47761a883ed07c5476e1fa817b0a29476635f8720a3af1a0415b81ae915319ec08e88a90d6547563a391d3862e0cf2619c61d0e7930b618a833c9853186c39c4b8587ca41f25c0c0f912890ba60a582e896ff30a45c28b810b8e2dfa614cc2d0baa173c6144c2d9866172c61651d187fa109c0e18528a39f0c548e6c751057208f435951cb904610aa8e4c4010856465c04a51c78bd218228e2c6c90e75470e1f4843ca383138c8dfc41d07c546f66c186ef0a2546ee1ff842aa373465c81451b78aa2109a8dac04f1f1e46ce8c58864a3630cd439f51af8aae109a8c8c571232146b62f086db0c1146ae1ea88df0a860cd439c515da2ba41fa8d4c4e32311469e1ee8606a34b05948d1c4e90a2946862b190be830300ec0c0808ca33f11842379114a13f11f484f519da32610a2096c13f025a0aa285fc41d217d42ee85d87a0a337057c0cd907ea227183430386cb22254436277910c88f317b42f5847908cf119c3395199a176207a8cbc7b3105146563f3881ea3271e9c4145185a30a0de28c8c6fb0a25463e4258156a31b4344303518b901a208a8c4c41f0a89461e26c8814a1ab068c86a51858b9640ca513c353144d460e00b8084a30317a431b509381760aa23f4d0930fd145fe2c5917d8db6182a8bdc6cf150944062029100a2f31e9c0375177a19a0d828bac57f0ce545ce27684eb22ad45c60298407012545be24b8386a2db11d48a84a278832289a8b5c23b012d45a602d83530762214281bc40d206d25de86e89770ffd459e11d90290f5a20347c75165a1ba1ffc81389daa2c70a8c12351618a32145434986cb0ce5457e36a832f0e7145761968154a1bb00c486e515b8bce18528acc4f309e2455e2c885970ce545563d088091f1d454e236915187520daa8a7c2050b0a075a8a6c55f0a2544f601c835107de41f41b5859121a244f4867514ba1a243a28a4c6910b41451e20487e6a28b0d6c4fc51438482090c154514189c644fe2af8514a27b13cc1f1513b89aa0f8a89cc1dd005144de0e982a8a26b13740a249c18ae2144a09cc139138120be24b82a889c3017402f82a889bf137c270845d103320bc40c5133a22a0f8a898c3ef216144be021912d87de11d41b5512b803207b288fc353223d41c601a9070a253049c154512780ca0aa2892c03508e204dc0765035891a11327d3c5e9011640d27abc04900d9390688087aa828f3e9c0a38e411eae448e1fb9121807a023288fc5e92099447611d911b8816062c04b5119811602f407581d90051445e075869b01d944562f691138bd619ca888c69b20ed443e30483e30db61354283510d83360542885c1e703d61664140510986f208c42d58634a20f360c33985ed07c544162e98afaa2070d441f783e2a203179c40a4933808624ca87ec3ef21f943ae20590eaa1ff008c0f550fd8b362ad27f1cfe3050143ee4bb87a081eb08cc81440ef81ea003c07750ef87e616642c990eea1f31bbc33950f7832e027a87ac4f10ce52af638086ef1b062af433950f3832e429a878c04103d6008c07650ef9b06146428a86ef138943b6195884a926f010c49b50eb8316024a80cc0450b364062874c35121cf0db41b583e30b22165c22184ed0ce54396168821ca1c71bd433950e18df6180a86fc3ef0756166c83e50dd88ae0d7a86dc2c3050143662bd8788a1af01142cd8370a1831e243c386c90e7d423e0d6809ea0d70cbc36a873ea01715fc2df4fa5811e02d27cdc7590e193e3e202908e9e7f0f1c1ea86069e0711d41b84dab8db6141a0a3ce41015a051c6d54eb5881a402a0a3c1471ead08a61a6804f072a1e5c403835e828f39047d380a31d6a01240b98f03005a058479f80b902f63e9426c8159046a051c7cd82291f1e115c3c7c215074201bc835835e8453166c8604147869e40a43d587c90f1e08a40a350d5883e1522869c2290f1d) (ReplayFast.packedGroup 6 0xfb48a94a9182e62a22546c3f523452a267da91231ebd29be1ca91f894af124c2654a3b8816024a50dc03b011927de8bc880693a3135c8a349a5872e3e3a4bec39b1f1d253607d92830496413a31cc417083a16f2319c63907aa18ca48cc3f70119238e05e814e91630d4c03290a290d712542a2436786ce167c1f9847e8c5f1cf44658329061118a6314862f07c50e2635f838923a91fd636186e2836f056c73941918322238c4fb8741011221ac4e8831111621fd43e881b715321b14390860f049208dc4be41b7836e2a540c8875b1519238e0c881b7152a1dd454648b1862206dc54a81910e820cf415c8a910eda2a32435c1b7152a022c36782ed0656094c4be41b7832206dc43589f70ed22a32435c1b7032221ac3b08a8c90d706dc3f089d10622473454841b7832215ec0c881b70db61e0c53789f715321afc3a0886b050e0adc45884bf096628ec52b901f2466419443b486b90d606dc4fb91d5153121ae0c881b70db61e0c5378a9913ee0c5c3fa886b0fa228ec98684a50a42295a435ca990d7e06443a087f70e3f213c80f41b783221c7c4be8347036d1c7e54c86bf03221d04045808910d60c944a688e30ef22a4412482450cee0af430782a30d66219c3e887210e3e0c8428f930491c70c94400c3e107ae02244008248836f2a64546831f0d7e06443a0808b01121df43bc8a6f152219dc0db894d057a1acc43387d10e46147c29285211232295c193888f821a06aa0dbc1910ef22a443be8a6f0e8208dc8f08887150220d43598287057e22c44478201036e286c25e84b1147648cc52b488f80fe08820c8c3e1001a00541eb801d0112223c108818f152a064454c87470e861d144fb8a9114de239c1648273098a130425b84ab12fa26944ac88b1143628ec0788a57070e196406881b1151218ec30890848323223c0c7821101121f844e8819111ce25f454a83df079e022c04481c50372073c471891914de14640a184fd046a3a5a0c8c88f031e27dc0c88a8c946f03e415b8a3718594c960438e4aa64712fc075532181f6047298fc27f0fb1223e0438e3b07c20f3c98f860b0c0e007c006808903de07ac1618273111e2a444e8822512fa09240fe861f044206dc0418a1aa63f021c740531d8656091298dc68304e14c6615c86770d860cf41c4c3890dc14c5e4f7833ca62b19f41375313858241de34a9076a62319f4941530f86661cf2986c74726171afc391530986560bb2983c32b0c6d4c160d5891891ff062c47f53038d661b8c4278868a59710349655301a32e446a8e6c67723994bfe3768782a5fb1bfc28c52fb8d8a1c8a4b0c96115594be6161869903c20a0a97bc2c7050144262039108a5eb1a6c0738a62a5e71c1c3044005800a0252418c2cd0eca20c2978c72f034a1522977c68b13214bb64369299103d4b6e96d80a71b7d46e611a91b8a5d74b6c0568dbea5d34b6c6df92e7815a3952972c03704ea08640f351b9a37221b2971c18522414b6e96d8e54a5c31c1433952df892e16ec15452dd911a490e8139242a5b702c496d4131881604c296dc0a31d8a4b6c0248fc90802223296dc0a31d8a409c40f80b11f92100496b52d989ba155429552d7874610aa96ac3db0c754ad63758672a327013c1cc919310c9184e0308827256a215c1e18612a15b105c85652cba596025293dc49324f54b4e7e483a31b7d4b460298f8e8f6f1edc28252cf87b600a28cad195084d4b363a68bf2a5971ec442b8616a59300642d4904aa10710148419292875f103c1d792c780b6412a962c57f0b794b0e1d192c1880201242159193a32601ba8aac04f0736455481952bf818206540a852bd84f2079a95dc175068a0c3295cc21703a6079a95bc5990b2619ca2edc6af04e617742ed820f0b1607a295ac41b104e207c42b881b0a5a14a40c48481013e0e3411885ab0c314ace0dd809ea563068c249809f071a151c11892af8b561c5430c52ad8aa20ff421652ab868a192a8d3c3cb234d4aa601c836ea35f0ffc86e8893235d4a9e0e9906ea54b108403085b7209546160178821103e208c35d88090f4a46141b052a387fe10b2950c1c722454a662039298956b0f9455a510980a6409c404910901294a7e0f581e903aa09ec339529d84d60b5c36d830aa53700bc1cf835ea5332024813805323f2024c2409204a52f0f9c2b7843ca52b0fcc1ee85f70a354a4e0278378a5230d7c41d8500a51f40b48eb528da08a0da2428c35307522142945c35310a14a2637e8604a50f138c8c8c3f3232125161588944824703f442f411b82460a1c08d52858d7e1c7a941c2b30d65449e0319126a5030fc41b551a382de468a93fc2a3044149f62078411093d49ee27184170a8549e601f8370a33b0124200806da33a01b293bc13709a549d6011801101e1333e0208ccf03dd49ce21f845c904b2094214504d86a64132938c57d03e149be030841b070d49b61d48368a4d70e7c214512b801644aa934c3ed06e1499e2009258a4cb13a42b991daa4c701040789261804607b292fc03906e1497620391f8a4b7208492cc39d0855495e24984cc8def1c1438086f71f69495627490a68263062c098525387da0da2928c18301dd1c2633d86b28a1b14343498708a49f14ec19a873c8fcb0fd40c2808c8d3f1a7c15f80f90fc9493684d804506e142ee02490bb00dd))) (q (ReplayFast.packedGroup 6 0x207c0cb8e250bce4cba065d1cb1cf20ff421588210d764a6c41187a5104e1f5c3e48573084208540388113019e032c89a809f0462096419c81d102fa391a89ac189032e44d471251cb91e612042498e6107f647d440691caa75713646a653a9814e35729d3c75f20c54e961928348a7471a9c2684cb5996e32d40ce53a1a0ee03ba9cfc2dd05514e7613c82612737008c90a503188aa1144818539984f205fc01e80ef01e6044c0118071041e09829cbc3290e793bbe2328eeea4a311c492853958b760e32777c0bf2069137e66d8cd909be3bba9c9c1d50b114e461fd936ea71f123485f4227844e09629c6c06109260e3240cc43f103249ca9c5c7310db14e1e01e9386a713162c1ae538782fe09e49c2c0f32707008c0f75381887e07c29b7c04f230b46144324135826a4dba9bfc4af0f05458e14f916281830304014537d84c6099c0f6537b8062115c98a53798aa2140a9bbc26304ce1974337859f03d94dd62d89350a6e7086410b82a8a6e3095c1298b5ca6df09dc90a536d8b6230c29b5c23717754da642b93518bce4d429b3c5410f054d6601b821926b14d9601181e6a4a309e4928536384863b729a1c41b26854d861ce83931a494d361ce934ca6bf0e4c6914617846e185a135c26b01ad49160b8857124894d760608156a6b74cbc40f535984ee079a9abc0bd02d248529aac4e902a54d4e2b8934aa6a308dc30a534f87260e846e2534d8726396a786c3f51e191c169a585150e0a360a9a5c5190a2e11bc6c153498112015401b8920a273079489c50ff801e43fa9a3c26304ce07ba2a6c6a90d5a068c2a6534587960f7430453438d561ab4030838ca683065c0a9529587e6181494a860aa67f0ffc1fd8dcc9bcb15442ab8de4a67b14ec2a084cca6771aac1c6510787e6441a99cc3f30c060f742894fe3878e3f8a99bc3ff084d4cd620291f4a6670fec998c04f23094cbe26e87e6a28f135c2f39146a65b098c132830aa65709a413281548203041c0809214a6530e4490e53278aaa10a2992c57708794c6605e8169008209e407950f589e643d298ac35f1127224c217531387964c361ee860aa60b0e3c94552fb90424ab297ac48f0ce54bce009802703cd4bc613a81e8a5c70f1c1ea860aa57b058c17652b98cae199c2d2528385da0c0a940c6ad021a0aa293cc6fd2389491e1f9870702fa228a80bc409202d48e62d8871918cd48b634885a4a3f70d844498fb4a3f309e40f443898e8e0e22114c02f045142de01890b6929b19f44a6462f8e1e18ba8f8c7512631473e02d91f091530afc4544b8185622e028dbc677239d46d61d191b494df101c53751a38ada4bc28cdc3a324590d8e018836285670acc98a5179806e4ae28b6c31726191476203851ca2cf0c6c97d5153883248e28a8c575248d40d62759034a29b010c8b64a4382b6290a0d4c41f03520ccc04f418187ea06028a5c3f525c5446617d92f4a0fb0bf49895071807e4a02162c3f124f1040e16281029fc70f543044fb7a04605227d7c39d1f5336d42154f9987e64bca7a1cfe303d13c36274904c9b6b224c1b04d4189d2059428c4d378e0e36d2694c39d06c2224c8dd4ce5873a46ea66fc4d70a5532f602d83b120e20d4c01a808b017a00a40fd87ca990f15ec26948e38aa647ea414c15f0332238c19181d08fb71a642cf47cb806a02f4097815f010a03ac161911904391ed601a812f15391e5e3ed8630800f001c65e47918afe40221e0c3b120e1098602092bc84bf155c2164009824a4852003c00719be00ec004854b011a34741f58d37190e10041a6826104be01241cf802f08561e5c41440099f32001e003802d190d001e3c88d411e861e440ac80b11a6e1004130825d04b6002468e83f1007e1f2c0b083c1069e339469480070f6a035c22791508013098412f834d1e1a1ee40044d4182f635023c8cf43016234dc2a58d1d069a1004130825f0f221eb44464f9982e6337a786c26104b6115c06b47cb84c2097c3c887cb1e19152e01f854a9e1b09740ac817b02c23c325c2c3ab20f90ed61da8b849e870124643c0ad190d3c366728a431a813afe1fd83992525392e271914c9b6b13a40b8851a9523058c16e8199029d2a260cd84ef02c60542501c05322cd1e2e208929686fb16ac1be8544845f392c11780ad1b6908be1178fb71f5108be7258a911e1a454c75f8a8902c23d0c05c914b1f5e13640ac804914063e6422b802f069a4a6c20087ff0fce40943c5822f1485454e0518e4aa297392c0bd8a88a147036401445098a120f8a7dac3fd236d3ece1f189d786aa275a1dfc3bf08513e8e88487a09407280c7da4f5f80c22142683c53b0e75280e501859b1ebd280e8518fb31a0e3e8c02783ef1e06280c7864f0380863c0a874c4ef2335428e6838fa31f6e051c3d2882310c926f6274816513794216813888c9f6f02c47254fb39a0e0e6c7d14d07a10a3ebc85181471a0e0fe420b8fb30aa2454c683841b1d7e10647db8d09903e409c75a4d07a146051c1d18e4b007e42147d790a3028e4c948a583ef06a2342468383a906d6113c868917907c643a426a8fb3104b140c1fe9043104945e672581591511452e1f78d091a0e15447d983a910a2002c8a5836aa2a70e8c21450d780162142851c3a721fa3d7a842c46d1ebe3a5e1f790d6953300e41d5836a952b) (q (ReplayFast.packedGroup 6 0x332e2f483f32381035606a80ad014e3222281c8031046496206ac0ad01aa46e465240d5873a0a640478297048a08d485783b112dd01f606a8cb900aa3464017839f084a099c13180cb199610040248235012a1eac3d686bb0f4a0d8490b858b041e35dc67a405585320a6c02a808f28be01f466e94731972516c1f8914d00cd01f6a2f807d01ab51c4640407da8be51d469f8055046a1004047807d05320a6c0348049005a02543d5883900e61f2465c945b07e2019c1d4836b089e03540ac808c81ab0994134947701aa338c0a7932b033613549bc8d4281ab02e426c90bd01aa140c0c481130a9e155c68181d1068a351aa3bc1791a0551d602a945f011e01f414c829b28e62a54033945b197151cea2f9471815a32e2a2fc07d00aa51c4a2f92d7809210044469027103e4b5aa2fcc7505320a34110945ea8e301f4a38946f815a325a02ac05528de332aa38d0fd0106517aa37cc8928ba331a02ac07d00aa51baa2fc26704c6166c0f6405584ce015414c828d04c6028c64b859b28bd51be67a807d00aa519614c828d04ce5192a36c26504d2065c0b1814ea8d70994131870702fa0c2a03ec03f008a325a02ac08900a901ee03e807b005151a62e0863aa8af0114a2b546787f62454813881f24b15196131822103cd518e0169461842a464aa2fc22103d9517601f94568067021c019545b810e0d4401f8920a8b311d48384033806642baa2bc26704c6166c0f75455807e2a52a29c3f3223d514639585690f0942be133826906a642ba02ac05526b5513e01a81372785513618081e8a76b4ed4825544b873a36f2a24c0451529160e2c185bea88f1a643395445866a3b72a21d047258a16a40f554418b360fbc78149b193620982866d0cd12f9462627781a7231150fe0629034a67342f46a6519f8ae21bec1f99339233e180a0b8c3f302e125f6027897ca87b0bb4184543ba22a507a9adc3510072248290ec5e726b517ce2c085f30cae16827c7d21d23163e3a297c1c30a5d20fe41f8822a8730e741c98fe0a65f179c997522d86ae0f241ed8609245a181aa1bc3ff07fa39ea4c7c65b131d50d635684cca86711c48c8543182ae05440b182e6a5c30cb417641718e0e05c2379c6f325c150be5868b2d0e8e2cba84bc65f212d50b60ba8279060511a623480bf01d94e1613c9384a84f30dc61885cf170526e61f989b8a70b01049c24f438b523d0aa06d17725a14fde0f490ff27ed4e161b0835f0b16113c9c2529586c20d7c2c5844f2529081e101820705514fbe0118150a057016c1d880851322134a6f2c40f28191586208856127dd0aee15d8049200e024c0fa902a9bc337946ed85551bc121ee43d8150a27f138c0bb913ea4e749cc07d942694af15ac52b542b8df615d43c2542987ba146a770c3ff1dc1240e2b3840f120540ae07c831d2055509e416811ca84b02f4a11c15f01d54d5e09b9356a84309e413080232079224e4498360a83f1c1ca0ec3f30c15506e38392948783016c1e05419865218da9e1c2692785505e0b4907ea82b0bb4182541384c6099c0f3540f881e503aa08c155018a19caa07c3ad252d50361d6843ca56b098c95a540b8ad242faa04c7d10e453766a048fe5072a3762a04c391073e373a9afc39d26bd501e27a83e2a7e3057c9f85405833640baa01c23f202d1f4e18487d30605500620587e6a7ff0e846ec53fd80b60e2a85ad0b521b94fee3548632a7f3135c28053f785ee0552008c023002203ca9fac57327714fce131826506054e86099817708e24e849e753f1817a41ba9f7c4e325312fce3a18bf2a7db1a9c3548786a5bf10643c487850d721cb4893838725be412a9f5d12725154fa625d8788a7cf43d40ab53e5889e47ce8f9842aa7c7212c4fd8784a7c304cc4d853dfa36207424e2c46f138905c627481710a314d5e13c93569a4f4d0c69353dd868a1e129edc1fd11814f660c18516a7af03bc25081d0a7ab15ec3c253d382ca4d529e8c34502c607420f8c31103e14f3e2b984710a2d4f3619182f310954f2e099857302ee145c0e8907d01dd4f2605d849ea4a304cc23892508273010409c53c7842a45529e2c35703aa00a29e1c26301e1136e2f284db0fcd2cce2ea8b32a78308242e153bf8882127a9dec723246215629ddc19d1db94ee60be8516a76f124433952b585820aa237bc6f725694ed6258838ca76711fc267500387fa400a85bc4d9216d4cbe204932e8197028c06553ad883e068c04f40cb819639aa3e6d3ad0f9a42f29d8c551275f437441d93ad89b2115c0ad8502a72309dc07740cb8146032a9b7c6ad0d52151a3f4c5e70fd1032e1ce80caa6672054429513580c244d2928c17701d943b6121887881974ea406590eca48b04cc8e5c17504f203ba876ce7321da01849c88e60a1db43b41fc83ff07f60ff473f8e611cf244d624981a30ad6151c1c6862d013d43b671b90ed1f6a208435d929b21ba113c7088133226a05d4723513581de09e472350ed9cf2107c0d1856b013e4dbc73084930a8e0e3492c862d104e39fc42b92b081974ea48e58e790196018473083fd26dd032e71b80cb1c2204cc9288e468197472c73c83fd0856208435d929b089e209c42b881f0ae60d340658e7f226a08c42f3932f202e3894740816509d24d0492290ed0a2d44d61fe834d226a3b749998e60a26b) (ReplayFast.packedGroup 6 0x174c5d14b9b973617342e88b9e97372e6c2ec8c60985730ac62f85cd18c540362e98c64973b2ce42e58afa964f17544ab4b25973a40346314aeb89fe13f451c4ae986460b9a573cae715d22c942938b2e95d314942918b2695cf2ba4573852115d5428e258904b093d038e07190a283ff07fca5f548983fa0274a4454c1872e21b48c5925c8fdb1fb42a152298c46091a902c5f107c51f9e81387e70126135490249a580a60e5c91489a4885310043ff8803204e2024411917124ba148c21454bf83f600a2a5ec6d10e6d52ee3218de4a1cf105c42883a921ce160e0328583215949de23a9276a9730d348a354b78c7e470a81fc089084240faa5ac5750df6145aa59c2151b39501e336866709e9161e01381d70cda199c2c39406a9630d4ca584b9da9662e742e38ba0a96717542e78c5ea963103c1f146e782fe1b9a10dc29d051e086a899c18b2175420e2f390829f670d448b991328bef1bbc2fb87011f6544fe238913ea95f067c0d29372a95b17a420e9102a9570fbc54c54a9a2022082a53c27309a548a68c59228a80b15ac277940480db013c03654a5882210f294bc415252d521e2378e4a9437090c80a46e787ee286a372c1fd290d193e372864f0dcd528e13182c3055152863ac870ea93f1d84a4547fb855a1fec8e94c6d882a10f2634c74b1749304e6098c6918da3052a4ec17b2245526603093ac88f70fb423d547380720eac02d8084a79f08546ca4c138e2a304a603c74b180d28ae1f98a2aa7970adc616522d86a248b289ac41722694d3e23893caa5630e749a74f0d81163c328f8c31123e144061a79100a3b715948ed426b8b2609aa94fc2cd28e5457605e915ca4271a1ca38516187ee51da86bc177279d153620f854c9a6701546994fad882e4ac2309c4090c253e7e9be929e9f2b0f748b04f938da20f8a74ac3b31d29391e05581469a07340c0a380b11c8d3d062278f0980921e3a75dc0b902b6484a6d8c2491775340e9338db11e123aec7a092671b62340c0398f9f1a0a3eb2784c0a31c8d34161d18fb49a07435c78484171f263e541a88d051a06391c04383f107522144856885506d601942bf847308c6433c27683e3144e160a86bcf091f26435c7ca4f9f9c8e3c247c994551f293c269338f9f1b62391ca4c94631e1152667c992dd1f29523e021813308ea2a727c9d2671b6210947c951db89c6476aa2dc03b1539499e0568e469f631004024919924d53eae29180729f27051c0658ebb1eb7499c7a0c04908023c1e842881e9c8b062c758407380e6391275cc39d028d36be9b4882680e702b4039949d1d7109ae0ea85b728b501ce0478daf291e02d47d58f9300e600b496e8f0680e7523c0a384011b5e012444687ad0f4a1eac0398fab1f26023c05a8fb11eb6166c74b912329324b74227815902c201bc7838f41041e02e413581e89f5736bc017948f028e0e7c04780b5009210047d8888d1eb61eac89186bb02e605ec1af8f0708ae3eaaa4ec0a31c89526e1d490fca933523c1d1814680db0fec1cc806ca10716c411b9082a92f1e5c1225495872a3e8aa49c6430aee470aa48c395221152060219480a91f02c4722516b881a45aa560c3a11581523630f9044a6630e549984c45853e09125fdcc4517f61d1c623548b8c460ccc39c4c1398d231b4609548986620932636c74b18d9304e3a18c1298db1d44636548786624a02a42c7451809301e3a18749180d520e16493a48fa70a3c19f832b0fa552061d99480a047062c85e902322e10aee024806f05763d5aa40c475175551fe032858282d713a40b585148c4f189c104858294571bec51545a188da467c2cb85911b0646422c0c5810b4151f62bf90cea8f7032c05a50e786a2002c00a90e6a27b022c89e447b88f644faa3cc00b00ca402c1b641a7834e15228bac4eb09da0f7420e872b0c7a48fc30386310dea45d2a3bc6fd247d51d60b691208b0b08142c285c0a8e71de44ac5471856206baa37c3e9087218221dac59b076951b6020827903dd517e7218e0502b63862a2dc5eb0b1147f625d91fca30b013c1fd839f230914de1c98a028a6714dc29983e2a847166c02281eaa6f300dc0f582c326e63bb406052fd87e61bec91f52dd82e6152a90ecc2116a6149461d41098892042406351b38ae24bf251dc049147536d68d98ebe99d30f341e5832906461b62648c0610836412a63bc177026632420a2c7c9028901f601a826304d204bca11405580fa01546508ce9015a31da674c06919d235de14c828d044232d26a3c1792245350e1318269118934fe01a903c992311c40774c739b6a49aa06ac707277101f606a807d00aa31cc14c828d044232446638c971a130fdc0b98a1a998f099c131804103d932466488299051a0884212866f0cba169465a80b499230a64146822104ce098c0518c970082079a639c0d500fa015414c828d0442324465a839d18e6028c63a8cc7042a4b0265ac26704c600f40f34c91873a31cc6488cbf18de46d410a8ca5258232d46444c9198e60e7414c828d044219743388c6f191a08549608c89193a51aca368caf08fe324422b93af0aae2e2c31e8cc299c70e7c68491ba996b0a6414b8061048e3b749d68cb5073e31ba65ac197069a0a641468cbf286e32d4648921d23753376200804925b931ce017803118e5035606a803728dd))))) (q (q (q (ReplayFast.packedGroup 6 0xc72a9dc68d253d0c760fc831caa732a0498842238cfa088aa9bc0f9032554d6a2f8af4aa6718c41048636aa630fbc2cd8606aa5f386c1d48e1caa5b0edc6f9552b87de0daaa94c5850b820d5c01443af87420e4c6ad83af1cbd4e8e208840f1f7930ae6158844911303ec444527d893e49f42a447e389961f8c26853018d5a4e8a95dd3012559281e37e82792575277e82e89df130e281aa93c1a303a1004613c801128d9549637887031d2e166c23594c728d9548e6298c550ea2300aa90c3b10b6e4b1aa8fc1cd0109547630e87828e0b4d2c38284610de54f9635686ab0709316e9f293f49813316c62e87511811546e16782d109a154662fc860107c543e69e18d8307e611a487c851aa2e745cca56551782fe4482a8ac4f1256d544e0008f8eaa235434986550f8dd21bd44eb550d8de21c0c4eb50a38d2a0a024d0c18528351f7636589a08fab0fd40464105820a428a0c9c3190fba064c3ea87f0aa170c4c8e646198e32405c30c83c30b5614a424093fcaa130f941b443bf900a200c8218823077e14028d6c839102a46b4282519980024662412c55109ae2092a75ceb50f62215c2f3823f081a53ac30a4f8f872e3e3a913c401073e489a83dd171232e21b2591c6c305b510ce208843307c52c2604e907a958b2c8c58480d11589541e16f83029f6f062c09884dd1f6d1e6e3cd8130a587085496141458262062c26e80b9028a1eaa3e3ca430f8e0d8aa82c41109d60f8aa81c447256d2d0e147829d0442284a597c3b321f92cae5978b430e9a2caa597c74b0eaa2cba81cc3e92071540603285bb2095109e52d8426a92b525490b54ff8092485c3d49036a9fb3ad4119897ca9f7155c21754f98de219ca598c25b062a40b49bb450f89f21d1459845098a1e1422a7bc3330d924714831870d19961c2aa7ac2bf260719dc981424b857230b2091c67b0246092c3594973857219ec5c08973035d53ce0678751239a0a2445454f1859a2562a77c32915493b9e27e8ee723a92226290916d1112413a9bbc68304dd4d7e909897312894bde2768542a59f0c04535523b81f60482444c837111140863af82fd0691046615b87bd0fee408408c517b8d1e4bda67dc14b05c933e634782c70505043e087923a99eb03ec08f496581f610fc068848912ca047a678c2f922f533aea5e870f0c1114461d191ba88f3448c1fa859b1d2e11e4288860a997f003c0a84cb58c1e1d0438c870f1876319c2e685d118d626445d44ca588020ffc6ff4bb585fe1c325b2c39525252d8e2bc8de4806732a40198d229573104455c4b61897612d43c4426785320a34110937680cf2d74337829904ce0a6c13485c100ce4b3c31a4b5d96ba0a641468d3319ea32e4a7780af04412d765da863f0cca2d7465f8c9728ae32845b083af0152329429b8c8896c32ed431f8b5d197e08dc64b864319860a3432e8959052e19ac39c8299048e0994131822118de07a410a85fb16ca2d843a18b6296bb0a3432e864312b20a5c335863f0e720a641238265015e08846bb8cf919f614ac11b8b6516c21c643a48cf10ace2d725dac0550cba0a6414b8671195233ac043803d196a448c6bb945d028e42bc3f280a1010605fc688847f1a5e0914a708cd526be115c5da54ef8cde1974133826303ce07a4022859ea9d700bc1d08eb50f561eb435d87a529d60d824dac41f0aca068c4da54ed96f22a843a387510ea6316aa75c5cb242d2f163a18745178953a614694e781060882a72c39f258134fe13182691a7d31d62e68a928a57085463a41c387fa155421681c30a55538e26e9194a9c308d46644fb38a820cd4086873b0cd2127a18ec31d01f2225a620c5971f652e26a6f8b8909fe310229ec53d1549537e62a94dd8e86315aa6dcb3b15f2176458e54d986a20d5c2d254d786aa0d441e4851908fd2cf65948b3d167553560f281dd0d32098c89c92cf16e2534a2c0c5f50b01534e36c89d6a9a30ca439d54cf8da640eaa66ce1b1b7339440ad8e06971f2e3c2938b98989300dca664b8da56236e25c4cc5909f6312257ec41707752bce1f5808c95e32bf457984fd09f22bc257ecb8d172e13ec57e4af397122bca967c3e1259d2dc61ef83d900512d965b8822516c9533610b9428a997042406384450991532673b815b1c294ef61e783e10c154c361e483db0c154b561f78370a2cf4b8ca62930d0a912e76222847e966b0f3c1e481fe96631afc292832127790b6e18c82da95ef1494190930a91af235c46c802895eb2bd45ce8b3495eb2cc457a85c715ed2cc62e785d5166144161e892d498571f448b34b198e9e1d145a14afb98562c62577caef15f530ae61585d7220930ae59a85d915e92e6e2e08b7e96332e6c58c485990b230aaa63c1d50ce52e265c484ff172d53161e383cb0a91530e11794bf80e615540a34b458e922d12596cb2b165a1d0c597539580ca10649ca4b3d8e9e2cf2a14c1d303d5509e1e483d90a2940361e694288247149c0914c658d4e1aa43bf4c6386a2167a59ccb39284e17342ec8ba0966f22c42df4b1b96762cdc57c4aef95de17342ec8af695df2bbc2e78b1a98c30d4462fc5fb0b3d30c61c3895097471aa419492b49673509c63285d117492bee58f8afb0ba22ce242cc859201a30c2593cb27155d2e7e3a18b9897372bbc2ea8b1e96ff2dfc5cd85c90bae) (ReplayFast.packedGroup 6 0xb4c59c8b55252d0ebe61085531cde1bf40a3438b907a0d8a157c00d0bf2004c30080410d22166c04c8b8b08fe110c1f18441077a079401b81e3007a002c2fd82af05a62e3493780b4855f2ce41c58c43097e2e3455c8b55075e17446338be5181e313457182af0e9a148407d806b23d50ebe5d48ba117220dd429083af27452e2e0f281e30c021a442fd91bf05a630745c58c43294213ec6574c4398a217445c94b8b988617445c554a1a9422e2c27d94a115f22dac06881bf159152862e88257181d30766108c1d09f632bc94bcb8304ae2fc28dfc037007a17ec8df8457183a0e846ab51bf807a166c7274ec78016003c247844d07a60e1a657cb5509a60704a6d4b798d56004c00685930bf2180431c83e30d96260627592b68c57540c1c3450989da4ada04cc5fb0c0218ac2b981e301322ce416986ab0dde00f42c99549138a260487742d3887a103c20992c4813315cc284862b0dde1bec1de8037007a004c015800d001e164c2cd85f90c021a442fd858b0d4e227c146829105a643bc6c192b7138a132c1f19035091e170437d8707195e104c04c822f00e62de465a83931f41026638386fb195e104c1fc809916f103d611a8ec681331bec44f82d30996120404c81ad243a08dc73d4099813203d465a936d1cbd03d67008e651ac203d45374caf87f22e3461081471f5239642aa8e528a1318ac01e8013001a17e430085fb252e32bc1f185092a92142c2c986912a06360c85ac6a7099132be2fd862b252e1bbc0f1803d0b26108420d92c52a9232bc4e28e198d4e2ce2657c42108364b142cd85fb0c564a5c01b8b8d083e0f4c37786fb03c600f4007869116721a9c95b844d095630846578e6526da3a0a657ccaf1cbe4db473d4caf996a15547364b79845e01cc65a8f968133357c73d8e631bfe012492e88110f6602640c591a51c4d288e6558ca31a523302332c4310169105620a841b077518ae007803d0c5632bc5bc82a114461992657c6ef0b261a4435384bb256e360c608c4af08992de6383803d0c561bec3328349052a288e2b981c521dd199638385fb0df60ef40f1822f0ae6199412b86719822300c3a48c148ccb32bc5bc462b8e0e32721dec59b0bf21a442fd83bd0a6700dc01e867118dd0ef6299838f0d921aa4020803703c600f4009800d0016164c2cd85f90c021a442fd858b256e18ac332875f07a613c41de8aa50f2e0a7419a8a1b14462542702c037007a166c72c82b31aa52bf601b803d1cee0acc6ac4a23806e00f41d680b4877b1b6c37e86fb045738f4a2f834d1c86386470283bd0f8e08ac85a475f87c6413420983ba8ccb1b243548041007a003ca50870f23621cfc83586fd0df64f9c511818728be2c6a315c6a9299e541457e83e28a67078c2c985fb0a6619943ae875f0eb218acaa390c08c5719943ae803d0c024824aa486010a661b2435481e30b2617e434885fb0c55199629986c90d52078c2c985f90c021a442fd873b052e18ae31592b68a671b2401e8013001a164c2fc86010d2214cc332841d0e6a1caca5b91bf2a93015465446658bf218040f185930d2217ec3328b3929431d6444f828f20c519963548013001a199431c94cf07c518ae364862b29421c3c39f954794462ce2315c041007a004c00686292a8e1bf437d8759167218ac1f184f1030e517ca6d55478d9246fc14e828f0b82227c59c4629801a002c20c8387088e447a159c6f10bf217ec0f1821503ca164c2cd86010d2219c45c182b305fe2ddc1298caf16be0ccc8df42b396d6004c0068af90c522ddc17994f116de2e9415987d904fe551c5d48329237f46fc8e255478d8a1d2416d8b93037a2d1a8dfc013001a1aa439c94cf237d18a619c825306062d7c1958caf0e7218a48e284eb20f132be5d48c690e9a13045c9467180d219c414682991aee0884a098041191a328410a8c9d1f3211fc65784571715540e35686cd2a0555168b983ef06d92ab62d4900b03d9288e14e872d0b7d06460c88a230ba62ab2aa1c05b04161702843c405210d1c2e36486890eb21c2a144c5210fa2419498582892465523617e877505824e92388c6cf0e214286345859e987b26343a88988932b4d640118134818319dc8e686b30512265202bc08b00ae03020d3c4ef083e069a416c0f9062a225a22fc43f19ea20b422f4c2f8cee1d3c3594c1f8562033434190a096ab1dc4a784adda43e09ba517c32d0297052c17641ff81f62512074c1ff187a550c5ef80e910e227bc5fb8c270eaa0ae4aa241ff97ee07fc12b8b8683ff309c5fb8add187a550c5ef80e910e227bc131875505720b0c19e93cb06262d545e086e509a103a65fb8c270eaa0ae45188a2f0e12307c3598679185e52345c392f90586078406e80e903fe0872a46c2b90d6619e461785cf187630d4a4682551781550e61e8bf72a86309aaa2cc2d03662d52aa1c67d0eaa0ae49888869121e09baaa0c0fb26bd121e2bd8272849703f4291875504960ae43fc8a81106a121a94fc68b253d2b9e271851892d30edc4b44651838a06e45734487890e1944359412181f20ac4090504fa24e0e3241bc68d29e10a2e352828b106e413a614c21521750c767c98c28803b007400680ea84470ac411141938286064a090c31d0f760482270c4e1013d54fe158931aaa6f050ca9b553d81a6033c44c431d8d46)) (q (ReplayFast.packedGroup 6 0xf401586db08ae14046ad82b300e5140626b855325210dfe15782bb00da0e3c04c83bd008200f42cd85f90c0217ec6618e59198a385473b834d21ba1ffc1698e7d09ae02ac70094011bca179c3148e8285a7004c00685f90c020b4a157c2bb007a166c1578e590b3600f4727837f0db617ec300859b007a01040f2809900da0e3c280462b8d9a5452280ce071ca639441fe84d70aaa3ed45f18a79104220e48d680d30a010abe1bf806d071e0264020803d00561b6c2c583611006208c157862b1cd2399c70584d70aa6115c948462ba9f639c429cc3fd264d0abe73e8e6f1c2a0abc73b437f8b3600f401b806d2a920eec005841709262de41c642bb8c5601b41c7858b005614e404c803d06c2200c41180370bf61a4430085f90b3614cc15d83bb002600341bf86cb0e1a0f8c26a854f00821b6c57e929108ae3854a7d8e0a8c57166c01e8041013201b401b853907760dcc00685f9002618042fd86910a660aec1bf83e30d561b2c95b84f10c5612d426181e51c0e071c562462b9b7254ba29cc5fb0d2217e42cd806d0a660aec1de8593078b0eb431485bc857701b421b806d0132010401b803d0056002c007859b0b160eec25a84a9071a0f4c20c844d057614e4a2f86f1078914e60ac806d0b3612d4254800f089a00f4015858b02aa1b3c1e2ca23256d0aee03684c103c617ec0e38b1a80db078c009800d0016164c2fc86010bf601b415d856d078a0a3414c889f167218e44a883e30a620e1a1e2c3c50de217ec0f1806d05761e6400792b716f22ce425b9034878b17ec01e81e30082026403682bb0ada1e6401b8013001a003c2c9859b0c021a44386866b0d961b3c20b84110a724f9c5c6945f030e2c7215dc62b006e00f42cd83c5107a354c650839b0576393241ec037007a0e841c98c6f057635521e2c62b078a00dc01e859b1aae0e84727462b878a01b42a78099007a00ac2cd86db107a18ac7278e671cd2115c26b9290907b0ef40208037007a00ac2cd85f90bf6162c7058e071a9632341b082bb0ffe38243148809102325f4709462b8af201b2314c4130a0b54cc4a8863081fb03f49af43c5878a01b42a78041006e00f4015859b0db614146ad8d4b1aa6135c22b839d252114161e2806d0a9e0794020803d0b361b6c1d186291ca6381c26b8fb5104220e4280850501a6033c0e68acc8c530e8c1e2806d0a9e00f4015858b06c2200c41193371a0a18a473d43c580da153c04c8037007a00ac2cd858b1ce239446ac83fd073a31ca1d7c1bb02a10b4ea8284110d964ada15dc00d001617e430094b1081e18aa157c45709ae1544948406d855e00dc2cd805505a60ebc91583c5057600f4015858b00da354c1b0880310463ed46ad406d855e015416983af078a0aec0f28041007a00ac2cd86010bf60e8c3148e531c0e393426b855107fa3ed41a7806d17b6208406691ac8f331aac70c43af801a17e430085fb209a486c1d7462987460154015858b06c2200c4118fb510ca0f1401e8cb7075e397a1e2c3bd0bf217ec5bc8b8a85a70abc15d803d0056002c2cd85fb0b160b4c1d183c51cae0d8440188231f6a39ec94588651cc50f161d191b51a5230842a88e5325163932169c2af006e00f4015859b0b16357c6948d5285770abc04c803703c600ac2cd85fb0b160aec1698dbb1a52377a169c3a312150aee157805501320ef401b81e3007a00ac2c9859b0bf21a442fd858b05a616ac3558b79075e48ac2e0953308420f141b087ff10120aec75f8e5c878b36eca308fba85a72ce43188b55083248ac94b42bb9ade371c2148dda855f02641de80370056166c2fc85fb0b160abc15d82d30c6218cc1fc84190842104c1188b8d1da23f146e883610f32401a169c2bb055e026401b802b0b3618042fd858b0b561aac1698d2f1f8a37445bc83a106c23fc43ff8809075e3f742019292875f00342fc86010c52413436692b685770abc04c83bd006e078c009802b001a002c2cd85f90c0217ec2c582bb1bca4a2c7e28dd11fea3fc41a683a106c210243ff8803204e3ad42f38ed1078a106c89d42bb8d22162c9628b3916aa0aec7e28dbb1fa63eec6368ab912fa16c41cd8ec31f9e204461a8c210f66149451d42bb857637447fa8fdd171a20f215dcc6d057635bc6e38ddf0726503215dc3a1252d0abe02080370b3618042fd82af05763c446be843d1bca0b4c2098f0f1e320e6c9b642bb855e0ebc020803703c6180434885fb057637941698b3916aa4a5c1c983a11afd0aee02080370056162c6c083a106c21ffc40390270f4e0aeca5c8f2a8577010401b8d8119aa0ef4009802b001a002c2fc86010bf60aec1f195330c62540c61842bb99ae334c1fc842105763a3a1d7c3bd008200dc015800b0b3617e430085fb0b160ebc5718cd51b023c9c1d0836125162de43ff8f1b101225f47958b8b883a18c2571c43d1bca2ae42098f1f1b0a3ccc1c9883da19a0d821d7cf1115723c52157c099077a010401b803d00260034005859b0bf2180434885fb171611fc221844107c60abc1d7883d1c9e2ae4729483d8b160d8c3ff8809107a2b8c20e8e6895c7162c1b187ff10122b8c937841f1ba63fe44be8fde95c72b8c9458e6895c7162c2118547031242dc0cd8e1e907b31b46f28ab90826397c73d92d11bf50ebe15786010d22078c01e85fb075e) (q (ReplayFast.packedGroup 6 0x12dc45b8a41035e1f7c84081ff095629721dec391188608941ab8353153e06c42e0829905220a7460e8b27193e28041a4950d039e2b12112c3bd186232dc66b83bd188630c465b8c3506a22a3c5578a010b9a0b245128d05044a0a6402a8a4b1a2134161ed83c90c11310e1ed83d12432310a112c6912a1a275ca4186cf130a08944ec4c35986a2aba65bcc1d059a2802618c3bd1a0a1a9c1398c0f183a32dc35b8c309b03172c4ab4d05877a327c66bc5c7155d327e64f8aae996f0b4460e4c9f86720e441a883550d5e1d543a58acd151e29ec55b86a90d9248b495b829700aa34442b3873a8a6b1aa436489d6877b0ef429a930d12f22c6c63ac4391989313650285c713f12f96156937697472a5c2e48a2c96372c6c63a8a1c9637172462649499422172451e48798106087a29ac3bd16ba0d440138013261a07ac29a894f0b8e256c353950d1ea514d62e585cf1526227c166825713f10ef664f8c6d0bf60e441ab8351002600941a988790c960ef42d292b90cea1a6434b85350b9e1d7c4d98a490776020445f80f101a23bda29ac5ab07220d441a9895f12b62e8449a89430e861d3c2e686b112c6252c58d83290e7614d41dd8081128e01a444a845f81a2117a43cc43908761d7c4af895b0e9e252a3afc5cf0ba228a21dec5990b56327c63685fb16ba0e441ab802706aa006c3af9105041a1aa483c92b7077a2e8461e85cf044a27721dec7330e620d541ab90790d5218fc9798b5d07b20f241a8801300360b045d181cb069202640e2887906fe0ef404680b5241e2f944a44cb389f223825f2d52d1c0e394c70d90231ca125261a883531c991d7e31f8c9f25e631b42fd839106a2008400d802506a6188c4a482c1274a0bbca6a875f1a1d25265d085cf15762f9455f475f86a2008400d802506a653546898949072e328c3af8cae993f17ec1c892ef193e18fc659859903c2335c6828cc506ae0d5483c8d75060a32dc57e4d75915a34860e2830a9a0b0e446628caf0b9a340655d8abf0e8e1d1450281cf14fd335e1a8801306a63e347268cd382f22462662c35106a6020c1dd4cb386a20d4c6598f60996f0e5c0a34cb3843e327c31f92ef0bf60e446598397010628a451687510e9e27a40e78a1899670d447b14caf945228b43a18a30993f192c646c0b11919324e1a883531a1e16c46904c3d987a25b25d0cba112bd32361a883531c9a16c472b4c7386a20d4c7c685b11f2d31b61ab8351004e004c3068c678d161692626c5c71451310e1a983570b7a0d446878d210b622a7a620d2ef03cd30d62e7895698630f241ab835106aa4bcc2d29112983b0f6c1e4889f12b21a2c3014c0f851a19744ac4b9197222a9a5f2c74714092e8649d875112b52e46551875113f92e2e55385d112bd2de65538abb0b9e257a58dc93f1452173c5104afd93d228a43a88a2c95c72adc557874b14012b365598aaf0ea22802562ca7b15661d3c55748d991c210dc46c4a79836224ea51dc39d1f85288e34a81ec936345144f6497d8b9628824a4c3db07a220f635582a1054a1aa44a4475f81420eea1c8c3530ebe20f41c8897d1362028c0568ed71d9e46146ba49b186a61d7c41e839112fa39bc7328e01014e46146b043919bb202b473783911cc925f641e875f06a20d4c51180ad077628ec4be89b094771d7c3268a2493633dfc4d88f7494471d7c1a98e6f237239924d8d1851b4920f61a88e59107a0d447ed897da24605e4117483d86a23db2408c45724211d7e41e80b306a602c4408897d0ebe3a0a4becd61278e3992485c21529fd20f61a880b11cb1204601780b11ac11d7e05983db07a20d4c05580b11c0239946b08395005e0854740863f292919ae3d28a768ccb1a442cf46398b6223a2315c41f011213b490245f987de3102299c0fb057e340435944319c3e382c0ad8e66882b0fb4236926c878b022c2749452877b05f41f986ef11050dfe020827902ea26c215dd2ef0c190ace099847102ee43e2157c02f073e47ea062c269018a4ada115c291050245e204cc19526b901b611581c5055e1bf401e8c9f055e08ac3b885fb0d2217e42cd809900da14cc00680130c020aec21883e30dfa0ef402081e3007a164c315945f056508ae2c585fb0d2217e42cd809900da0e3c299800d0026180415d843107c610dc15786fd008200f436d93ed04550aee157857b00da00dc01e8013001a166c2fc860105760f8c20a866485770dfc01b806d0b360eec2fd86910bf214cc15786e900160f4ca81838d0d564adc22182ba86ff01b42cd858b0bf61a442fc8099071e14cc15786e90dfa0ef4020803d001e1b6c3c393ed097612bc95b844d045718ac11542d388ae3c2215dc57b0ee2072c26642b3878a2c6a157c2af05760264020803d002600342cd85f90c021a442fd858b0a660acc20882d307c64dbc6598c8f194613bc0c490b719250ace2fd859b06fe0abc1de803d0566394c31c8413081e4b1472b92391c9918e6348809900da0e3c009800d0c021b2c702870c85671a4404c806d071e18e4366870d15fa01b41c7802b0b160aca31cc37f055e01b41c78099077a00dc01e8013005600342cd85f90c0217ec2c5875f29624b141598e711cea48e472e42b3a2ee0abc15d83bd008200dc01e85f90c0217ec1598d4b1bca18a44088e0885670dfc036838f006e) (ReplayFast.packedGroup 6 0x229c51a828b138d246e1ad894f151622cc52c89d305170ad40fb80fb06ea09741454911927e284450e88a5142a270c51082b503ee1a0407d86a5087e09741889270903325d40d7822510310d2e069811d035e244448d84b7069625f4260897513c525f60d7924f098225d45258a25127e287430e897c9497089430e8a4b06b62cc64a785d11515292e4a48a40869706bc97784c113c60d2c32b899093c728c454d835b14a1246e1c88753035e0d5c1a98d8512f63ecc1898a550d4a246c9778273132206c453889a30d1a29d412d82ad147207e41ad8a19098e22bc07d928e92370e44831897f1b092446069811d07221d4c4888d8520c625ec48b891b12ff25fc4ba8a7092ff252c68085cb14e9246e18983910ea606bc1ab835325de09cc4c881b114e2268c3468a7504b60ab451c86a303f20d6c50c84c713c622ba488c0d3023a0ce40d7835706a613044ba930d096e244413981b1098a246c681830512fe0d6ca1c8a510ace232a4bfc971121a28844cd88a50d4607e415680f91661246e51e897f12362a2c4d388b306261a8c0fc825b055a278e8eb80f9205924460698911023a25d426081af0026006c1a984c504e612dc04289e3149610ec9584a4b946224fc680897c93c728f448d88b31e32269a4bad2ef18d9244608e8985096e29144888a8f25de09544ab4911835e0d6c40cc4c114491b061a88353171914ee4bf835b12e9146e48d835b1221137e1ab8353193d04761c88751023a23c20ffc1ff0c3a188c5c881f9187907fe0f9839106ae0d4c2e28b9103f207dc61e8ba1066628fa08ec1c70779034e0698159002600940ff811d04e64c8a08ec1ff01920e443a8833906ae0d5456683bd188634045c886a308ee12e42509079117e29944ee82b701f60974188811d0f7609fc44b8b2303f2249c61e862314950d2e19a8d0683ff0564009802513c5034e0ac83910ea61d4419c81af07b20f241a5835301a607fc56683bd188614ec799851b149213fc3408d0119b23c7466d8b91072616bc57e84351e4a12a41fd84df14ca465436088189e670e443a883bd0ae6451425089b30972299445f80fb183d303e1ad8a70844b2a3c1ad8a4483ff034c13981591e6606bc1a98225098207fc1c983a1073a38246bf80af1e350896607827302b24284799833915d63c1418386a707220d5c1aa8d8520f21a2ca888f3083ff0e443a98a191336284426282ad263612ac45287df142a42040ff40d381a609cc1c88751067244ec8a28a49019e08940e683bca28b0d441aa869b08fd44ee1c885730779034e0ac83910ea644ec79990f9098a268c0698a38a2771d4419c83bd1366033406982250972292287cd53d133a03344534f33896e3cca866cd85141a28243a289f49fe33fc450050b7981e14d2850c3d90792146425b851aa0c72acc3a98a7aa00f448467c4aa9a00e2aa2828c4b9114114ee1ec802502aa14ec0a84c4398861d443a58ac29247248c0a189d88fb70d5c1a887daa06b0d5c1a890a09883009c0098c4103dd403e53d8755155d401e8038a870e9629fa803c7550e9a2afa7f8cab70e9a29ea7baca710eaa2a4a631c35718c53db63a48aae9e670f6434694d69447009c009869114453c9e19294189e3f0c941224dd38792004c6e94f1981f24d7a78ac8f511e21d3c470453b8a76232a787c57329993b5e009802501d612e40794d0186ae0d4c6804ecf81ea2612761c95f145a175c54b4b27964e2a3a0d7c1af1d7f0d449744e199c323afc543874315053afe3a4874f1585386655d8abf0e8a29fa702c91711c2273ca9b88ae9bb303e460f4dd3838a02326dcc69308fd36961ab83530c3e403a6c2cd8515861d345414d858ea61d1c54343bd877a2aec3aa8a8298872afc3a38aba98630cd48314a4b87220ef43a88747249e2afa07ac23701e921e602a8d10877b1d443a98a7e844b22fc3a888a0835f0d5c1a98225077a06bc5258c43186221e42ea85d3193f28840d8893e98870d5c1a98aa30b7a06c430f8c9f12b521e61de8a4b0bf62d7411283db07920d5c013801300420f441a98c310baa310c35486c9157a543453581ef10f2340630e85bc90f321e44a94c438bf62d741c88c430e961d2453c8cd712a629d46808435220a192a680c2c9004e004ca4681ef23d9335e1ab83530d561704a868cb785224142621c35706a62aac0d8896294f30d5c1a98a7913f930c62fd8b5d07220d5c1a98a8b0d5616f42e0861d2a1a0a4414e8a9b06921d2c4fc4a4b835e0ef4112839106ae0d4c5258c310b7a18746218cb70baa2a5c3a18a9a996f34041c84caf8bae17645494c43877a0d4c1ab8225035e292c61885bd0c3e310c64fc2511311310e1a98357044a0ef40d78a4b186216f430f85c10c7e187410783910bb232bc62182511879310e1a8835307760a7414882a307b20f241ab835507a20d2409e81cf037207142a48519093e133434b847f06fe1692618cc310721292e0d783bd044a0e445258c3195462e44553874f039e29d2525c35706a6292c2de4c1d86ae0d4c54581b1129d292e1ab8353036218744ad895f0e86258a0d7c3db07920d5c1a981af0b821b74148889f0c1506be35383bd16ba0d440138013035e17ec4bc950d03d63d4a0d7c225154e0ef41ed83c9035e27f494f860a835f09cc4d5868307220ab43a98a75098a)))) (q (q (ReplayFast.packedGroup 6 0x1df43b9876713d228b451882b90cee1afc18b86b310ce21c43e889ef22da1c8461e860f12e252244868527142a12b49e588a4a35b2d743b98691072214d4518874b039e27a28d5ca4922ef28a41ad8a92989b22941ad88b294f3281462689f90baa29e2630c35718c145d6131913d8d2a19ca89dc6a728693e6e36486891f35171e5248a410b8e28f2866c9f90e9a2a6a4ced3110d6619ec4ce45a786ae0d442fd85a6a01f403c50050a18d4e1aa4554508393e214845064f339e66258a83ac013004a236c076945e918b0d440098355004a231423f4f6d9eda29ea831c6890a6941463498534a05b0d5c1a98ec30b79317e3488c5ea0432adc3088a9e9e673ccc29288fc9f5b0a9414c950e9f5726cc9af88be9f2b2a4c2e78a8a9e67147c2908cd9128d3c9628f852119b2297278ec51f0a4a14844958cd914d1253e4ad85c7129d3b0e1ed80130042006c1e8802506a654cca9486309c330d5c1aa8263288d14ce4508997140a27c429989ec9c0b1a9c35487809ba72abc53088bb135e14cc5224d85955e2a7c2e38a8e9a0f032c7e44cdb852649fa299c0d10a6533661aa8353021a127a64fc3d907a2066c2a44c6d857e1aca633c2bf056e2812422c6830cee26ca2acc85f0e8227d44f684f9051221142ac4c439f820e5c7e54c419636307451085d3154530f630891e0939730f44f88a6523e2272a61ed23b114222748f888be9867034c1aa8353021a127c2b4936681a7034c42f8a08823b217c08e8ac2983f148c5364c0f86ae0d446334ba1986a2a7a5c8c3dd23552d561999228886b0ca421a42898e8a0a2257ec17d23652bde1aa9504959b0ca48104479a8ba11e2562c6a9299d2afe1fb860a94cf0edc93b4a4b8736420a4e4c3e92975269e15f932092ff1d1457b497d883254824a2c413296d24ee3448b5492371064a80491186524e9a42fc6db0369206613193788fe34fb496f47ef80c23eb23e7c3cb22e91a7e1db913c89ff0f347ca44db8812136a1b3c69706cd0c9e1ab835303610c666078a38836b057413980d302ba06d418c897513f206bc25f89ed06b6131c4f44319932e25d44fc81af11420c644f6835b13d212bcaa089f0863325d44fc868d097626444f481ff8bae24ea0dac1cf023a0f641aa83d106a606d414f8329064e0cfc543892f0a92127c7d58a6c836b05741668349038a06d20fcc35106aa1a3423f41b582ba25d498681b504e60c2a0dacdd30696310471b415d872206d43a7811d01a607e450689f502ba15ac465415d872206d43a780d303f227d40dd80d303f20e440da874f13ea071c0698909137e1b0c1c8874f13ea235416d81430fde1fc43e7815d09fe27b4828831904ba04740698a0d07222b340ff869e83f30e440da874f07b200943ec8159039e386456283290372072c48b8151115e07044e7825d0d860c645918e050fde147c34f93971866188c53a81f912f51f660e781c511c10d2e19182c105de0d220dac11d01a6281455f8329036a0b041a48dd305f623c401283d905de05544ee83c9039e06e453f8519124e13f40a18e20836b034c50289b3036a0d2c45f953f019a0714478434b81a6072c50241c18652299a0dac0d3140a047455f832907b200943ec827f069622fc0da81c1124e05444788b2314ce27721a5c11d157e0d4c1a580f901f6249c7d98a648697034c50289b3038a307c478411d81a60e4438a811d1c320d2c3a181cf14091e7617794d4886b0f6c1ec82a10646534a1a5c11d01a628241c88715039e38620e4c5d5152d047638a83910696047421a879d096e098c0e4479d8722047421a84b7148a06bc1a989af095613042628a61144a22ec11282b125de1b744ab8a9f00d60dd44b2443595661d1453d411d886a047426384c10976230c2578a8304e6293453489b70a421a8e07d80d10562272442f411d92ea10d408e8a2c886b25d45ae834b0e2a0e443a2843514e212dc0e484c512ea269c26084b70026009407884b7147a22cc06882b1143a06bc2558a590d4630741ba83a112c91a8e1a8801300360d4c107808520e910d635f83910e8a1a840d7867f0d46131c26084bb115e12bc1398a3914aa10d44d146a387221d141a586a30f3a206441b8a38903312dc1ab83530bae250c0d885c914811e7650c84b714211a8e35f83910e8a1a840d7835b0d4628620e4c6a707b60f640098025098a1a3c4eb86d905de0724076917a8d4706bc1ad867f098a09cc25588a51336285421ac43f04b616343ce921286971c5406981af0722433425b89ed12ea13044fc835b13d1034e0d783910672034c38a8747219a310c26084b712ea28b4145ca4d06b62a5a069c0d305162aec1c8833906962bf421a85d9174110d655d839115fa0d5c1a981b10b9a2e421a5c0d305162aec1c883bd06722b3456184351a022e442e78cc517410a2e4ba80d3035e0e4454b828b20c61304516835b096e2932145c0d31586340455386a304e626dc12d82ad023a28b425d8a4d0516264425784c70cae29a4461949f01f626344a2831303f224f2145ca970b96257a08eca97035e0e3c1ad8a4d0d1a264476140d387221d4c069811d06960a2c6c290632916195c4c8897e85170d2c069811d035e12dc4ba8819098236944f184ab0666188ca45924f0e7a195c35e86d50a3e13144c889110a360c5448d89431482) (q (ReplayFast.packedGroup 6 0x190c9b092b100fe2d7407087f50fee321a3cec39d0f391fde1e4835706a20d5434b847f26a615c40e287828feb1fd43738eb88feb0d4c9a647c786a2137c37183570a6a038482b87c7087626b43c147c78a6a1b8c26f835106ae415c2d183530362038413f83db06aa0f449588649019601fc10b863b099e134c2b48c45093d1e761c98f1b1fba1f1c7a4476b852e10d2174c7db06a2009c00982e88247250c4ad894712c623f45b381228e130d441a9857717191b8e13f86c182962aba33cc021003600943ce92f2854f0d5c1aa829b054e1bb229ac0e1072214d457181cf0a3514d626f80e1023a14963488c608a4723e4478874b11a9146e7b68ab689fb403c3c3839089bf09fc256c35706a632bc58d8c41183a06c42e9895a877b0ef45438c1f125d0ef61de89170a42244a1dec5250a4e29521bac23b25750cf662688a6865f1b0413f4225844a09fa190c35706aa45d2070c0e104fe052c0708aae82970d5c1a985d90b9a052c4ab42e983ce168a0a5c1b1153d039607580e509a504161a2878881cb0f6417440e184fe2d74070876910be19e46808723154e173455d40e196ba09fc070876701a6414439184df23550386190827f16ba222c1de80e5020a03840a589a285d31a5ca6b414b82964c42070c88b04fe0c8407280e1020a0ae45ae83bd095a21bc42482e911a213f41ce855c85d309fc5ae888b077a0c840728105057212b40a5c869121e2f92082cb5d077a26cc15682e9185a0cf4493831316122622070c32101ca211413f8b5d11160ef407089b3055a04144ee814b067a0ba63fc876b17c9052e19786d511160c540a58926820b0c4436186e1055a4c5c43f40e186420394422827f16ba222c1de82b90d66041419080e5108a09fc5ae888b077a1aa41ab835106aa21a4438890f109e27bc29a869720f219cc35e86e309ee2f9423f899301c20c442918898820b222c19080e5020a09fc5ae83bd05d221f43b58a8106ea475c98881bf117d0dd64d189b3057212b2174c27f16ba222c1de8321020a340432784f9106a29fa082c27f149234042e68a4081cb0c8413f8b5d11160ef408280e506ea0c6428d8a49057219dc359886910e2213c4f787f50e121b54174451b84fe45dc33d82b90d6621a4438884f13de1fd480f87090d7a0ba617a82e9185a146a3fac6c30dc11c264e3835b13a50dd61c886a906ae0d5434d80e720f219cc8a286bd0e521c9427b837505724c0a1bac0e7228a13dc013801313ba2a4c188867f0dc621fc4f78523117e040c0f58a3f04a62622072c105064209fc5ae888b077a0e443ad83d9079214641ba8a7f11e21c244ee9177152613f41888a490cfe1fd4072887f117e27bc291cc6706790dd613f84df020b0c8413f8b5d11160ef41c8875b0d520f641e48d011c321af439386d511ae14641ba810481cb03948a2437586ea47c44e743758cee0ae42568869109e1b8c27e91f111a5041653f88f113ba13f41888105117e319c19e87f7109e193a082caa306aa006c1e88353020a29941ba8fe70366148c49348d784fe2d7444583bd07221aa470c87250daa1c9c35e832111ae243406f92f91387095c4ad490d93ba0c4453f835506a622fc633833d0fee213c80f8a4901ce4be4268895b093e09548b1898891af1aa470c86bd04fe2d741de82b90cee1acc452c869109e1b82190c27f16ba222c1de83910eb60c8455d488b84fe281468085cd13f92216106812a8a6b09fc26fc5d909bd0ef61de853520a21a447ba835b14721d5452448358b9a29d2391c6910a691c26354835706aa1b5483c8e190d3646aa33cc27f195e137e6808c40895b0e443ad8c2f064317346808aa6857b2d74190427f944a2d7413f84ad04960af4190c76120c6034a15ec4ad04fe28941258287943228a44f4875507221d6c51691b72a162434584897084972d744f48a1906ae0d44518874d062e0e441438a290f060ae412588a509a61a4c19e87f926022a04a878c6d0cf2167c50e424b943228c415e8a11094e285412581b312190af615c874d0e1221c44f791d2850f1d341c8876d145a0a1c44589ef110a213c35f901f1422475415b84bf11490a1e8b6897f0a3e14844868cd9142909fe256827f050e072c5128b5d0a6a1a4c34484d2850f09fc2568a19146228943ba83910e9224ec514427f945a217c1438765145219dc3a082bd03962294636886704fe0f640138013003600940dc81c5121a235c0a88b231562270a15eca2d068a217a143ca2d10be12b4143893f057a0c8451042bd89be28b442f88351462286450a8521145a1afc42f874114521dfc15e8da5185e25c4433831f2811137e5168a310d7e217c3a08a1909be288441a8a290efe0af46d28c2f12e2219c18f87d10e4625fc28f8cd9121920d63bc902c89bf28b442f83218ebe1de45124287945a28c435f885f0e8212b450c820f059228945ae877909be28a433b82870642219c3e88c3d12fe25c4372890c864331b40e588a4850f28a433b885f0e8228542908321110e2a0441a8c2f262231b41438b1b1336229491992f901ca2842190c6bf10be1d0461e8321250a25c4486860f291112b62568a248e431dbc44f43218642149c98544ad895a24fc0e7825713d112b62568a290eee404442f8a2c895b083c26f86af095a217c51691ad163512b610784df0e82) (ReplayFast.packedGroup 6 0x17dca868f59028e0efc77a42a78a46050c15393ed05b6169ca8786f980aa051a2e2c1ad077a39ec6fd8a031cbd169e16d8d0284cb0994367884485b7148c0a182a727da0d5c1aa86fd05b50a9e1978357004e004c1aa8b5d198a149415381eb0dfa33dc37642a782860a9c2e383d907a2169c0d685488b4f0cbc0a182a702b2169c06585c700260d54010801b004a0d4c03985c5093e0a7c15195290c92091488245cb9f2a17542e58aa28b8b0a9c0a185c7035a0ef22d3ccc516ba0e3c1ec8351004e004c1e883530df6543c2fd83bb131607ac040913b089e33bc679882519d9148e0e282a689fb24ec7f842a786a20d4c1978f2d02860cbc153942709760a9c0a184fd065e171c1ec83c90b4e148c1c88afd065e171c0a185230722020ca138693004e004c01291250b8a0a5444590a303da326a291c523155117161ed83c906ae00841e88abd13ae1bac1c890730a35169e04188348a471d0428d8b5d20e60f6c1e4835700420f4455e87070a1b0a54150834889fb0bc419742a78286171c19782a7072213f40e584c7155113f6197835106a60eec0a1832f0b8e0a9c27e850d03a20f6401281510722009c0098083127620d428d8c610c9a335c0f5907d01d6231489d950d2a6914361c883d906a20f44012835303723fc45548b5d12b2211425783bb05260a3c3678543014e05540d544fd8286171c153839107b20f443448aa9037215240a185c707221a2428d8aa90d260d541a984cd093e0a4c14f83490e061932153c1430b8e0cbc009802509fa1dd43b68cc505e202040e882a70d261be45119117099a336464f884920e90a9e27e877502860cbc28682f1010207440658b5d07b20d5c1aa83d1004a148c15386ed0542262c0d5815505ee231489d452387b20094197814309fa1434388815518c233143b680130a46128c076945f11e223342ea88e48a47050c27e876d099a050c1ec85c707a2150c27e877503a20cbc286871118c223141ec802502aa33140138013019622d40f591108a1b33143b68b5d06a2009c00983530dfa1bd42fd950f03d60eec356829520ee020446284cc89fb050c2e383d907a2169c29186e90dfa1bd42e284fd03721524286950f0d5a19ee1de80728a1b004c6a1945f0a19171600986a7108a0c8402a8d43118a3354697945f08ae236a2d3c3d9004a4cac0aa81510d9e06e442284fc8a4723b4197947b010602042e3902d065e0d5c0098355004a2e8435384bb01da517c16dcd330dd9050e19784c105b600940e3832f0986004c25a80ed1466171c2d3814315c615ec1c84143804a130c00984b501da28cc34a83d9004e1dcc2608c610722148c4698cc503d60a1417b81550376171433d874b117e050c4ee467b93ca231c0a1c143019e3ba22d3c2db004a071c19784c3002612d40768a330d2a171c013867b0722130457185a718c233140f545a794661a542d38a788cf700942618013096a03b4519876f140a19ec25489f08cf7228407d88d50e8227b406788a8875f270c50242db838e0cbc26181cf05b612d446d88d111aa224434382ad28e203443ef908105e201a467a84a911b90bc61a8835307750b6e19784b5039e171c1d7832f096a43e417886cf0d7a073c2e3877309820e4446982db0376171216dc7fb140a265c4df88a10cf60b6c98f94708ff72b3c3fd874b137625cc46347fb93662774343827184e24c7c16d45c5924e24243a5892e875f43e455b89af1402291434387fb09822b8a178c3af065e004c012887f05e22d7426180eb096a143487c8cd10376248a286cb5d11d90bc6197835106a60eec0e785c7108a17141c88ae30a4621fc1d7832f07b20f24009802107a20094040808301d60bc4046830325e6517c67385f685e30094009832f010203ac04181cf0b8e21142e2839115c6148c43f850d21f20c0c178889891a72944524874b13d92266013801303da3bd22e2c5c70ee63b0c422832f06a20d4c2e282a513ae1a441dd8773065e020c59345c586a60cbc1a883bb06ae0d4c2e28773108a0cbc0418ba091171a441ab8351004e004c2cf85a50dfa442a43fc3af10fe0e44132835706aa0bb417582a10dd921fe2e38265108a073c5718523075e0cbc1e4801325c2023443f832b150a222ca8687030e0e07344628ed721f2323a445c7410c9921fe132801b07a2027c17682eb016a0a84041950d25e638da1d7c3d9004a0eba422c6a70d12275a086c35506a613340e8810d267a127a1dfc45721ba155c1df45c78d521b24190832f06a2004c01283530776331404087f9106a275c8288723144603c4422875b1a02171c3268701015a212671984571c0521161978cc50ff220d43918b26906b004c010801b004a0d4c14c8b5d2a522e823fcc6890eb242da3e3c2450c690c5618c87c71361096e18a831312010486450899712da27f4484825b02410cbe197827f06a602b49a647f787b20f4439385428feb1a9c1ed83c9004e004c010801b004a182488581e70ec20bd4a6a46838fea1a0c4dd89ab1132184451b896729122412341c68317ca487c37047f5932e228434182b115ba1b823e3c74d13c5137e1ab835109be1b8c62f853509be03841e887c729261f6c072416d82da2462072c013004a15ec3c181cb038a03923e3c7c704fe004c00d835321164ac23e3c27f0dc6137c1a985350f8e))) (q (ReplayFast.packedGroup 6 0x3de03380c901a60d441aa835303820b3418d810d16ba10e407b83bb0ad2020489d87830e561c9c95b8648821b0c6c03380c921b2034a07bc2cd02ba0b341c7835106a610e41dd8081198a019c06480d30636070407b863d06ca4b1435e810c824352e440f410d80ce0324069874103ee043433b88a505b5043606483ae81ef0434166835106a610e41dd808100d2019c06480d3063607043a083550c921f6c0e381ad0f06133447d8d01093e048412d80f7159e08f44ce8fab149108f603380c901a61d0411e4391949213e455d436580ce03240698b5d0b160d541a9863d256e44ec6558cc1194e153ca898892821b0b341a8835308720eec04080670192034c18d81c10af6019c06480d3021a1e0a18dc2cd071e019c06480d303820f641e489c10b16004c1e8802506a61ad463184c7095e130418d8365057a18f42a18817072203b408e91231cce38341dfc0311f510e4603380c906ca0af406986b506a60b34631831b198a1304257835107761ae41c787f502e60f641e8854300ce0324069863d06a6029c2e2436580ce032406986b506433414631431b859a019c06480d30d6a318c1ed946e859b019c06480d306ae0d441e884df065e1ad4a49859e83830d441ab905700ce032406983d10382524c2bb864327d107061a8835720ae1a5c227858b00ce03240698741004e004c1aa8353065e12f466283bb096a12ec25180690f061e2441a86a91a0241e431e89d703ce1af439388170382039c23f84f703ee0b3444e94f513b90b3603380c901a61d04327887d0f7e0b3216dc0670192034c3a0867718da1acc15c88a0859b272c63388bf23e222820fbc06716f10706033832f071e0324184835d1006208c215814681930b3442f81f70ef2137c06484a303821da41ec83d10a8606e41a2867a83ef0324033835706a207dc682905683ef070418a81f709760322166c1c10192019c1668abb05b612ec18ac3c907a210f419742dbaa760322166c0670382032435784df054e10e4662895f059a072421c8cc507b20d5c1a8802706aa0f441a986970b4a0eec3b5847f09464d6413083490ed206e42a1867a859b03241ec81c100ce0f2428c91190d5e137c1538439198a257c1ab835108de175454b92f30b490a9e0338ab28383032425b84b509bd06d646d90f911220344468414383fa18d208ec11d149a23d427d8a82823b2bac65988da8193047403383d90792004c01281cf0396071428980ed01920d1442f8a4d118623d454180cf09f63cc2064c1c507b200940dc81510026072c07680670792073c28980c90286137c0ae945f1e2a0e443b488ec828707141ec8025037205445588013039603b40e7876522f606d40a1411d8192019c08e415d86a20d4c0588f2c82870f6401281510792144c52688f513c22a0c495899f136d04760e283d9004a06e40a88013039603b41e481cf0a260f6c304860b0ed2070494f839102ba3c5452688c313c22a0c49580cf06c90326033811d01921dec3be84df086e33148168ba08193019c08e83c907a2032426f832f0ef210f2064c35106a6050c064826581020eea064c14300ce0f641e4851306a2004c0128353038a03b406483ba844b15248b1849e8193047419c83d9004a02b41a281c503720544a2f90750fb203244f341f98d4e0f6c1ec8013004a098c34789d70db20bbc8bd81c501d9050e03383d90792144c1c7811d07b2004c01280b103960d140e281b901da0544a2f907511922364064c8f90a1e23d2033c0c90286137c21c8067023e07de1ab83531b0a06c4593411f86ae0d4433240c992761fe40a18353059a0e440648ff1086e12dc13f82250dba4bbc54f85d112ad03261668391054e0994353814306ae0d545ae8439087640444ba86f304fe0b6c25f84a503f2032408f81f59536175c4b1411f8d420c544e789f514aa22bc4a5825d063601ac15b80fb023e1eec44b81f503ee25ec6d28a74862b43343a681fe85b70c5413f42cd854e1a9c033814306ae0d543b7876d0dda0a6414683c907a210f41a8801307720884133852b12ad0a9e132868900ce050c1e483d10e160a9c3b7876d087a318c25d84af098e2adc81686a114f627645478a451176298454f825d0d8a1a142be80fb0a4220ca153c0670e260e4438581430ade3fc48088975059a02c415342cd80ce1c4c009802524a245ea153c027002607b471540e19e4a29d2033c14300ce10dc21d84df054e0b3416880e0854f050c03384370e42137a070ca0104ae255a033c2a70ff20b6c1c882a70d52050c0708439201e0ca448880670e4654344ea8b2680cf004c1e88353053202ac059824500cd0b6e15386a902860f241e8875b0eb23eb4a87843d0772004c012801b00420d4ca94828d04422e82153c1430792004c1e882a70c861ba421e8fad05b61a9c4228321051a0ee425d84af098e23049e1888b26fa14ac4a58947126a250c44a8f330d450b6e0a182a70c863eb41e483d1087a40b41df950f051a0b6a1dfd02d07920f4421e829505b7539c5d042a782860e4415385350872146a153c3910286009c00983d106a61a9c153827f23862d74808950d0c1a0e4c7aa42a7887213f20a1c6db07b20f241a88027002600841e8802506a60cbc1c785c70286148c153839115523fc4850901112ea12ec5ae83bb04e607b404080f10c9a) (q (ReplayFast.packedGroup 6 0x3ee40d780c125d218f47e585b106ae16f45108b8d00fe22dc6898b5d2a1e2a9c1e483db0c161d0433b8c6d10d2213c7b18067035e543c55380d38e820d5495b86bd0dc1030651286c101a607240608a2500ce06bc1ed83d906a2004c00d802506a61a9c35a86b9098a12ac3b1876f13ae2e348168ec30db2021409b814b03fa5224195908881830f241e8843d0182019c0d781c10392038437186b513ae07cc39484350f0907ce1ab8353018207041e483d1087a072403381af0dc61ad44eb80c90b7a289409b8351171a006c0f9814b0e4e07d42658cd9013e3b3a0fac027003601fc44241f3818207041e483d1087a072403381af0dc61ad44eb80c906a60d445128b8d0026006c0f9812b147e02120f9c3c907a210f41a98351144a2e34009801b03fa422a0e4ca2500ce0d441a98d0d072e34420e0c6ad2169038651280e113ae211434884ac81c30d5403381af06ae543c1e483d1087a289406083d906a2004c00d83530cae1b245c6859f1d8640b407084cb010a04dc0a594890449052e8108984826f019c1a88353188503861a98351171a01fc0ae40c181822892069c067035e0f241e893248183019c1a9835101a6343406083c906ae004c00d83d10296038421e8b8d155e04f4346808513ae06c409b8a9f20ae172454740e186a6019c1a880d31a1a03041ab84b7095a1a5c82b813713ad034e1e4835107a20d4c069843d171a0e5c070413780ce06bc1ed83c901ef1ba430440c980ce03240d740e186a20f241e880d3087a019c0568e4e81a7019c2bd81ae81931c9476140c180ce06bc1a883531a1e289406093010aee0e5c68940c186a20d5432a80c108fe28941a980671a1e0f241e884b9026e10f463c83991a25030603381af0ae24fb40e5930080cf019c06480d3018203dc0e0808301c1070603380c10192034c0e0827f0e120c520e0c0f70182019c06480d303ea1e2417884bb095e07dc1ab878506aa1ad483c8425098e1d040ff8a4509f222ec0e482b7118215740f98a610382276442686a501f609743f541ff81820a9a0fbc0c114f507d607b84371989072606080c9140107061ab8355062e0c4455b907913b104668c5837881ef03dc060811904fe07042608b268383019c06480d30182381407b835706a61e243c286b502ba17042de82990e4a275a0aeca8f1b022a7a08cc0c100ce0324069838f01c30cbc2bb83148183019c06480d307920d5c1a980c10eee070408c84bb04fe0cbc90485bd1716046406084bb04fe070406482bd01ee07d40e080f706ae0d4c03380c901a603043bb811909760cbc1e492090b7a09fc59881ff0cfe038415b83888233070406480c1057a1a9c5ae80f700ce034c3a086b513ae1af40ae81190392294451e8943149a27b446d867f056a3b9a0e4c0c901c2057408c80250226004c076806701a603043bb811d16ba1a9c0e4832f0d6a275c35e83d9057a0f4425785430792144c3a0820d0d0207dc4f88a6d11ba0adc773420d958623d478e80cf1e5d07de08c8b5d01821a9c03380c901a60724197835106a61ad44eb86bd077601a425780e10eee0af43a081f7141a420c2ac41f7856e48ec38f87bc8233019c06480d301821ddc0ae811d06a20d4c0e4832f077601a425780e10e8227d451c8a8314aa2384340843f019e1174322811882bb019c1e483db01ee182c03381c9065e030425780c901a61ddc1ec82bd07a2150c0d683bd02ba39e20e4c0670192034c060877707b20f2428980f706ae0d4c21c864104fe16f40e441c180ce032406980c10eee03dc1ec83c906ae0d4c0d881c10a2631d413f81c98632072407b806704fe0a2c197835307420e4c4a484f90166371a0e4c0f714820d6c54541c186ae0d4c0d880e100ce032406980c10eee0af407b84bb094a09fc1c981c103922a9c4fe8a75111229720e4c27f0726038403380c901a603043bb80f71746172453889f9111229620e0ca9b0b922aaa070c0670192034c06080f706ae0d4c0e084390c8209fc2de80e1097e22cc2e488b681c307dc0e4835706a6019c06480d3038219042de843904fe03043bb82bd01ee0f641e889e3067a01fc46084b303fa150c29d83931b9a372430880e1077907de0e08439074209fa0e4c35706a6019c06480d3038219042de843904fe03040e484bf112a174445b41c986ae0d4c03380c901a6070432085bd087209fc07b8b3106b6175c4a141c180ce032406980c10eee0af43a0832f098e12bc25d88c3115e231c45588a70d0213e414486bf10ee1b7a060c0f706a20d4c26f8439198a0eec04081f7019203dc53c84df087233140e080c900ce034c3c18d010192319c26f835106a60eec03481c9018203dc10640c180ce032406987410181072607b8067039108362e5895a83ef22fc45985d5112907264af81c91575070606480670af6034a091c42b233247ca086c4370f1103de03380c901a603dc60790d901ee303c26f838f06ae0d442d286990d2e19d495c85a30b16019c06480d30e82004c01283530872331431e83bb00d20204078810d102e0704182830d20d61e0c2548533145e019c06480d30e82095c09141c1828e0efc77a410d804e006c07b8c0f09be10e4662835300ce032406983510b4618f496283570b4a1a5c1dd80810ad2133424a86550cba1a6416a87830e5e0aa410680a70491) (ReplayFast.packedGroup 6 0xd4c2de814b01c2008406083b927b60572072c0210036034c060806707b60f241ab835106a6180c7df84bb0b7a16c4553868114810086010801b0cea0c82070c01b0cea034c35380c100ce06bc1a8887913ae03845478c630dd212ec55986811489038600d80d301821a1425d8a448037034c03381af003603843b8876d1401038606980c100ce06bc070810d0ef61d9425d81f9038a0392086c01b1412043406986a70182019c0d783d907920d5c1a8835506a612ec26086b5095e144c4f689f50f0a27c421f84f920f21a9422d8fbb1a2e34544df882b13ae1b0c42d80c90b5e16f44fe410d81a6030403381af07b20f241a883d109821de43b089f5141212ec257851313da420c2a184f91f9d038606984c70181006e06980c100360ad415b80e118ea131c45d40e181a603042638894803707dc00d402181a61a2408f8c628037034c35380c100ce06bc1ed83d907920d5c1a883530036098c34789d7004213043b086d90976144c974863d0b7a4c346078025804a09e417a912105c2047407094cd0c723eea012c3d901a6030425784bb098e0f6c13186a70d1e275c36c8013004a45ec07683d907a2150c67d867a8043006c13180d30d4e1a3c4eb86bd0672030403381af06ae0d5426084af0f0a1fdc06490790182034c25d84c1095e0084352835706a616f41ec83c90a26019c1a8810d1fa63f0468e8fd70906121409b85511f9602c472b413794ea273c2da85af03e1043606080d30976130425780210d4a0d5c1a985bd07b20f2428984c700ce0d4454f85b10b5a16cc6858fbd1f7604344e788af14720c4407d9380821b019c1a883530aa232347dc402186ae0d4c2de83d90792144c033835114d228d452a8a5d09f23eec2d88fd28037006c08680d3018212bc530401b8042034c03381af06a20d4c06080690d6a0eec21c8d0518c6006c055815d01820d441a983bb01a610e400d806707b60f449ed86351d9d0086010810d8182034c033835107b60f2463a92f3181e182c97440e5804a004c07883d90792144c0338351026d008606980c10976131c03388bb135e117c522401b81a61a9c03381af06ae004c010801b004a0d4c81695290b7a0a6439280e481a703040f981f703ea019c0d781ff0f0212a41a88353086e034c1e483db0392180c25a810d0d564b1439289d70cea130c1dd80690e8238646e941ff81a6072403381af06ae0d4c31e85bc83e7034c0fb81f500ce06bc3c48d010f05034e0fb81f501a6030403381af0e820d441a98aa3154e27f433b82b903e61e2421c83bb0d6601a4040886f116e42048f2923b123e30cc52e41f381a62a8c0fa89fd03ee2a9c06084c3116e12d452094f303e504360fb81f50182019c0d7835116ba043443c41f7823e07220fac1c900ce06bc1a981f50eea3eb40fb832712a22c9a0fbc067035e07d43ba80d3153d07d60e48067035e0f6c1e481f50ed218220fac0c106a20d4c0fa826506a607240698067035e1d041ab8d050c7a1df42de8aa3154e2aac45b8a750cee31b443387d112fe06e448f41f58182019c0d78439086e1dfa09bc137023a3c4a0f9c1c711d107260338ebe836b03cc25e80ea826f43e40da40e180ce0d4472b40d381a616ac0608d850b9631d44a740d380ce06bc1ed83d907920d5c1a880d3041e038409b81c90c120ebc3be8a7f03e6169434b919107223d920f9c3db0792182403381af0ed248fc649867918e50726069820f0a4a30d209bc5cf01a5047e03381af0dfa0d4467e8cff2a1d034e0608067035e1d041ab835106a6038408f8b5d087231d4292863d0776257c4ad8c93010219dc44a8c6d057e21a4487884f01a6169434b8699128624d4068931a81a7019c06981ae823f019c0d783db07920d441e88c350c121bf408f921919fa543a08fc067035e3eb40608c9329d2543a070c5ab0182019c0d783db06a20f441a9811f05d231d40418cc50aee1e24164822103fa18d47df85b11fb1030603381af06a20304070864325d1039635a89d681c3030403381af01c204dc07287790eee092a072c0c106ae0d4c0e481b1041e310429281c9041e0d5c1a981b1188207cc09b806701ca06ba09bc0e10182019c0d787690ec21d9c14340e181820d5c1a981c90362083c0708067035e0d441aa8b8d072e01fc09b87690ec21d9c3ad8c4109a61a5c0f99079060a3e3209bc06706a24ba409b8067035e03040fa876d261904de03381af018207d43b683db07b22d741a8835301c20e5c68786b513ae1b6435e877903922e3403f919b06ae06c43a090350c7a07cc09b8f8d0d060b7c5048a3f04a626320fac35106a6019c07083971a1e03041ab81c90362083c5ae81af188207d4a87811e83eb0724107835706a606c46208067035e03940f9c69903c253620e4c3510026006c1a981f30392030403381af0e820d4c49f8a290ebe17545108a1d1b4a340496289711462183c31e831f023e1f6c516899b23b254e444341f38182019c0d78779057a1ddc12583510026006c1a981c9a1162e32070c35100ce0d4c7dc80c1035e0d5c974863d1f9616f42d88a2101c2254c2ec825715461de44fe40e186a6019c1a88fb906ae06bc06092e90c7a16f47e585b11442466c5c68d1316ba543c55383c907b6182c3a0807f01c22a8c3bc82bd181e2aac0f086bf0d0503861a9806706a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18cc3b28c528c5718e431e83970aa215ec315808318411916564808315b518e61cb821307f638e42d88daf237508966fd8df9044a3802315c63d0af62e4a30dd15706d1184619e818f1c951836271841d0aca4bb22fbc3ef141514ae2ba817082d70fcc238816b0a5517c631e92888bdf455c78145e1841e08422eccd591f6a135ca5445d7825642222e8c17d0e090df61be86348b971c548c045c9819637f22e3d1ff25f50ba64e882e88b8b1ba43c045a3814e357a290c0a71ab5130e87b8189267112e635784ce84270e5c06b416f99a606ec65f40d7815a028c06b83f50b4605bc25c91230a4246e427483fb0426130c28a844f24223b12261c57301ad084e06b84f709863a2c1098d62897302b40518521237212e22d6c2151b45148606b85a302de41a228dc80d0a42497222dc45b1db1035e05683970a3616b406b84f982c2448a06bc5c501ae13e47e845c5872e146c2d7c1610a95035e05685ad072e035c26180a302c2448c8dc85ae8b7b135c2a887b7255916ce75090dd1d0d12e625c8ea08b5f35c4a318e928b5b46e426180a3015a3a1ca318d668b4f17bc38245a38a3605ec2a5851b02f602b42d185a7007a1f522d3d2e9230a36822d1c51b02f6448c2d185a7230a00b453b87a10146409c48a8ea08b4f146c0bd9123015a028c6b394671b2d168e28d80ad02f6448c2618d79230a3bda2d0c6fd0c95146e05680d70a36035c1329463014635ba2b1c02d0ab32454299c66b0f59146e261826501463a4206bc5330ab2035c28d855d8b3e340a28dd4632372146c6df453390da207c813855928c614cc05680a3122a3592299c55d10da20842ac946301ae0fec1a78563015a028c299459f82f2152a2b1c4d91072461c2f085628abb15642ae80ad28c636822aec55901ae02b42ae803f28c615f66698d948abb518c6cb4559898646e42ac80a31d0915668dc855901ae15744368821107213641a783fb230e17842b184c301463a4a2b1d1231d2e166c0ac844f1b562afa2aec4c301463a2a2acd1b90986028c743427f84fe3ed2283c5e908ba107430582f106021c0c27594c703dd035e8c280d7014602b4a338d6e81af46142ac84c307f6157406b88111de5035e26c85630062437422b80b902b61ffc4028d03204a1ee482181791486035c94e85068ac7130c0568d868abb130c8918179015a0fec4088d7a8ab346140519467015a359a29dc4692791084e017804f07f621948c991f31f52207c41182130d0a20243d291f524e6492a29ac4811dd514ce1328d6a8a5744fc9a788b5274114960b0910c8a471ffc86e44c3872e148c261826525ba13f40518ec48a47099468480a31d55146e0508ec489fb05cc89144fba2e63c0a261c0ad098513e68c28ddc8987130c8dc918509bf10940658d70898f4e44849423d883a08f2261d1b902e6028c89184b9a30a359a256ca6b01dd117620e845c890713b4178447984a22ec222fc02f2581117627685f105e1116e0658fd0887f353421dc5e7230d10e6044833c886f385c92a8e02886b17a487044338df631948cf442789c6107c17843e38776132a1edc8210d760f421ecc701290d0f4638387e5030a00ac94a43c987ea1c1c0c28ae6877f107490d898a877b003c8c143af883a0c641d3c41d24320e4681d82f0858b014c1624057aa4a182a009c01300ad0e16009862a86f3004ca8c431d80260c721b2c0130fb90d8e00984328217004c08542078026081a087c013021d0d5e00994f680f7004c03d40ff802603fa071c01301c50d56009903e86a7004c7d343518026206219ec01319950cbe0099138864f004c9a443218026441a18fc0130f950c6e00989208633004c365431780264702101c01304050c56009910e8623004c30d42f58026404a178c01307c500a6009802885d3207c95642db876e43f20f8c0130c161b2c0f842d9806a5082166c0c3256d0b1611f85e7210d0af62c2863a8573135c21342b5938a1452153c23b23910a2e22b8031073a47ca144c457069a20e435d88150a0e0d8c2f0917e850f44043d54283a32e3ed213fc003103d09961fd92431229097636b82ea8467013c27187fd0ac642fc0c48481012608cc8fa425b8d564fea125c3f1231a0b1211ec72b0a09089627191a0841b18f42d042058cb613d20ffd46d029609820fcc6e921c507de269811909a107d600991231d2e166c23c83f1010e01142f494ad0c562afc3e790cf259e07ce0ea81ee83e307ac0f481d50d3619ca0e4c5e7046e4ccc80b41af93f61e1a0aec69b05860a0a0a5c20112a104de34d8a62823f022c2798a26823b111c224911f166d046634b8a7c821b0e74a7d40e580260814105802881c3004c199820681a7004c5528f930e75032615b882d05b103061d1842e80cf0fec08c886c804f1a2c23992a8804b48344a88b38804354743c4401b881e0f941d3838728f20e12009c3530026009c1a883c907b20f6c03381af0182034c353801b0cea00845ae8c7509821db43b089d70db212ec28980c9206a303c31e9443004a079a064c01b01922a5c3428a4c8193006c340867f147900860698067035e038401087591d850086070801b0cea034c353806707b60f241a880210c06346406489d681c3034c3538067035e0f6c1e4835101c23f6468f950f0042180a070c0e501a6019c0d7875906ae) (ReplayFast.packedGroup 6 0x16642c986c90db61bf43398e010a0237ec0c78af68cd737dc0568d6c8ccb0dcc2f080a9014a31bc2108d4b1aba354c31f83e9207217a422b80310a0a471c1aa85990b261b6c37e84d5158a358494885531ab5195665483271aed178600880a70146355a2ecce6b0be239ba2d0c5e92a61130e09984c28a73166c13245358bda2712103c20709c111f6061832e88ab09e40ba9214886b0b7c36c442982fa0cfc0e843fb88c60daa02bce9708fa11ac88a83ef0b36015a1bbc3771e7d0e660ba946d04f204bc9cd439796562c321bbc5a125c50996383860484670fcc69b41838e0e060c13c830b061a0c8c17642138e6221d2106c58f08aa0d720c6d0fd096a3a5a033d0cf0e624bda008c39704ca019c21282130a6a1784008820d0bb20634044833d230a394a0c6c0670022109410985350bc20fcc02a820d0bb215cc1aa84e709ca109403483730776147c1cc818d0426461410a8ca3256e08cc72c85550a722df44118cdb0f4a127c03881130fc508ce1f9863d0869019e033839710da207c40480110ae6109410985350bc20fec0538df3046610a41bb423390da208409e8573031a084c24082330c5715cc86b8c7708e21bec380827712b21332119c6bb1bd608cc9124429800247cc119c44f01aa37c2033c3730022084c0c6820d0ae6109429a85e107e617a402a83fb085231c46a98d49011210841aa84e709ca4adc31593930b5608cc033462b98e20fcc55e89c527ea3542119c001046647ca29ac425042618ac04789a90a69193e94c86398f4229da233c987008a49a49c984668a6b0044315820d04263fb44de8d4d20f6062c0c494c10a6a356a315c05500220634109862b203232ec2b989df28c63842315d019275237f2306c55127f114ce0168532802346e400845e18b923952261c475239512e60a5954312d100460c68213084a00446fe85c9072e21b40538e55104635743d29463042a01c4708811308ea472c681401180aa004410984c30bb212e48c28e508bb346146f944b980aa084ca3185d902661094034837307760e640c6821307f60d3c10a886d230a36d44108827103e328c2d587d70f2a20248fa84810c1a17842c592b70bbe119425c45e1994611ec5d685e08c1b183470d9187044e38f419c827902ea185e378830c8c1b13cc87945e18266132c2678487199d17668c28e06898700440c6821307de166c78184c328c637aa261c18d1d2e11cc23183ef0b363c0c10685e904260d54a318c8f1b6a16ac23d86730d9a182a008c213098600442ec80a71bf1176609e818d0426029c6f9839710da208435d90dd1bd637c42dac27902ea48540778023089e4e24a364011898608341b9818d04260fec21284291ab235246a983bb18e221b4410881f0d76202486e8d4b0266004403383770b5612042da82411aa20dfc13c8175044248541648023017e50b4186946d0d9e4ada2dac133084217a431a863d1aa20dfc13c81750fc6485400b92b2802300047d491f30b16113c6a881750021130e106818d04260fbc87e859b1d2e0e3c1db844f08c611d42398d591a9231c46a5886d06aa20843e484c300ce16ac23d8673070a13cc6ad8d4d09f7056c41244c387de43f41db842101123a5c23a8d4b18e2166c2f480470986181c305861f063211ec86744c38842130c80a420d841a084c27d8e7e8a3b058c170815289f708344d284fb042637f227dc0a7236a084c6ae420d8426083427d91b91bfd13ee10691b509f60e5c10983fb0b62280c6f98daf19c913ee0c6821321fa166c2fb838f14063522242c00f24c1120e2f6848288f717ac9c9420d841a46d40c68213230a518c72b94411c2510de2f3861688530e3c87e9060841b08340538397031a084c6af90191aa633942b98f8f1042000435d835f0467113c06a8d50841b0834053839704260fec6af8d5b0b6246ec7c78827008e215c9d6823122b508360538397042617646af418d842638dc10984291a9e13ec6f784851c720634719839707f64614716820d1c6a107419e823309c6159423d8e3b2532380c3d0802d0bc2485a106c2130852353c8c28e2d09f637bc2428e39031a38cc64d8c97072e08344de8e3b1c2e14e48cb81308853084c27d8def090a38e40c68e33072e10a43068e348853084c27d8def00a6063471983f3072e15cc7f68e2d265210a440f902722e243ac0c48e17086e4694227922489f7084c0538d4f090a38e40c68e3301120cf471a83f306aa13942738c9b192e0e5c8c28e2d08da08348ab8e3b25aa14e4015866b104512161098485134a37ba242c213014e46d46a7418d842618e40c68e35090a13ec242806904261b1a27dcc9b192e02248c294631c5a380c1f784fa890b084c28e8d4e831b084c0c6851d04ab08546a7418d8426095471d83971f6a208c3d2881f10362024413879509ae154464a8c9907f614746a79331252647d481980711c5a16d4242802b005a044c1f78e0308ea3c0c2c585df0d622a744d38e170f76225c0c6871b0a59173e07295288a3b084c05391b91bdd095612a821504260fec1cb8fb504aa4cc471683ef103e20248fa848110461e944138795206601c401681131c0611d4781858b0af6133435785de84ab18e431e82131a9e18ac1098d4f072e3ed440f8809204e154410980a71bde40a428e823104aa16ac2e7857b1806)) (q (ReplayFast.packedGroup 6 0x1afc73e826d014b029482646bf8aa2135c52d92ac8d7b015c71746b380720edc231952a8d6317a42f8863d0dfa141418683050e4a4af2308c3f30c211abe0be92948c1b208441c860c8d474d3472746a19dda030c014466b87de0a1434d859724bd17be18c8a6a8a7718148d3918e88df1d2c59f4149888211fa02bc46f0292448c0bd8056869f04cc34641498292004402b8171a48e051a0a4c057002205c4734814906e617ba0b8c0111cd205242378057025e01041b9853a8293004423785e900ae382c2b9834f1bee05240b88e1e869f0fcc0088ca9195611bc2f4835509ca139c95b941f028d05260298011069e137405c818b21d61eac3e481470292507c2cd8e4f0062434a256d0c7095911be02b846f002219ac0518ea488df0044237862b8ae605c60b881468b4b113c119446f811e0fcc2f486a108de0c5c28dc087016911be0088f7906e61a842f78573002202bc10f83f30bd218ac335854b171a0eec5be92fd028e1c1c7cc941f01aa146495c846f07a616942bf851b16b618ec12994d116e5146e02984070462522c04a8b870a361eb2350c0110d3302b4718462b82b205ec6ab8e1f028a382a29dc17724a214ec315468f8ae6435c63b813308e21beca5345ef8ae60fcc23890d718ee04cc4dc913b0dde1bec13184e504e6134c2f783ba8cf319e484e468d88aa008ca364683832e074233dc1a510c119e618c909e88b3114c22c885c874f11741d346778aa639ba2e5c421031202742e5852c8bc327ec8c040a987de17a486486070c1618f405441ff8b0a07fa299c14706af00fc669405786ae00442f083570cee015c0568053080e00446cd8ef90a6622321abc35700ad19de33b8679002219ea33cc0570cee023c16d80b48cef015c1ab867700ae0044056814700220dcc5c680530dce19e46cd4677807a0044669814683e30fbc21080890b3617a430583191d2e118c02290cf0cee07c2340c08300fe1f8a314d2b90c5119fe12b8c17290a30622efc2590bbe0ce43a88755180e31722c3c4f50b0e112c014466f8d26431c373847e8ccb18d40fe82048c53501c27a865b0b4916d60c791c68a0302fc05e84f4876b44242914357811e02d41ab801105b638c21abc01106e6393c9a683571aae085401790fb242d0d5e00881470022399c7278373269a25dc7058053080e38c409785b5210a1ffa102d4970c6907d632a8aa482ff0c64102870c8273022c8ac82f0825302fc8ab40e18886111c26440af842a366a054c3190e1902962c380a18052112c0634057814200440548057014a520476a40a5a90218a202bc057014a38dc070854a814b015c05283f12a2e340a052c0570022520473540578022015c05786e7014a051a057c01106e60ed202bc0430bd243241f784210112166ca9881f528ae182c31e92dd06321c3465580568153028400880a9015e37f476a803b15e603860bf8d02815f0284054801106e617a431484130c7e0fa481c92190a0a471c34880af0b4a19bc2bf863501c2021c01d86e712320bc41ab81670f9e501a070c0a1015237bc057c0110c5240e41f4863f238e1a441b984130bd2141436486552432010428080870dce02bc1788f9b0e1a51943ae92b7017e110c2238139099a04a415480e101ca18d2280c0110c5240e42c58373082617a431f86551be60e4c2808d491be209e48bc89510f8d18a66fb85e18dce051a054c0110bc2341c05480a51c6d02a600885e11a0e029472a8d0304f20e4c05486291ab9178605185e10cd6199481c804f0b1638b410a867e8cd7004471845e1815600441b98e4f269a051c13c85e100d218a602785010f1e162c227946d03d249d40e9905482db0d541c28980814300440b680a10c5237bc0588ea48c5318a4008866b014a3dea335ce370c5300441b980a3076b17a41f78421011238c431f90392432471c3148655192e45cc93c8e2a814305b400880a1076a3aac008804f0cd640e42c58215009e3a8433fc39506c300bc4fb8360876b0ed40528e33009e0854701802d1c5a0e544fb90dc8cf308547bb8ef9005a01bc3d186bb21ba3d8a050c0a11d4a37bc0578d668143028405286658152353a050ce310142366a0b6c01102da199433c867f03ea02c46fe467f9bee19ee2cf81468cf302ac0348011014610840448045195639ac654859b1d2e0fbc2f490c92206182c221814706323e7c339867799b61e7c0ea85890b72528c0f7466582da013c00886650cd602c46f98deb062a37e2335ced11d820c54747466581560ed232ac29d12a21e5a1dac04f0022028c1da4501805e42a453b43b59c9e382c733831588ae1e3a0b6c011062a05b428083b503ea35c21dac3b5015e37f2280cdf71ada3b540a3854b21fa166c2f48083289a2afa0b6c16d014a02a46ae81f58b3640e20b6c0450caa051c2808d571baa31f40fa83f10b363a5c2f490c902da0d5455f8463280e53e2280c2db014239aa18ac0110a020c543328ed11bf202bc6b746658cca02940548d588ccb37440508e668a03391c0a38df1015e35a218ac011062a0dcc1c985011be635ac0578ec08a03140405280a91aa514065c680a11c9d0c5600883730cca19ac2098501010e0fac05791211ad635c46b1815921ba115c31f85e910760c52280c4131be637ac6448c8b1bfa115c018863f07d240e42f48505238e) (q (ReplayFast.packedGroup 6 0x12c3af80bb0552450c2dd86348ebf022402088b1033a1d7a0a1ccdb028608823dbc7b7028d04d60208135042e08643bd82a904d240f23bdc05b0ef504d6020937d03da008c0e980eb026a44a23dbc04b008209ac02a87b70f7e04bc90a8023017e07b4041812f01de07e602d901d0bd21064198828f053e48640fc8477094219cc52f8733274a18da3dfc28f053a010411087bda7c207b2198c335066218da004c02303a600223dbc04b00aa10642f49219008204cc90a80ef002e008c05d80bf03da4dcc3db87a98f52074425a84a120391ea620c91fd0f511ee625a83868f6f48644ea83471252050e80d81428f53015420c85e92432012c13580b5037206ec04e81a323021e1c3d1c0730f1208bc2aa95228f0f1a4c848477d8f122cf4117477b8176125c0938101022119de73386771cd11de687a81508eef02fc23280f08eeb119495b477387460e746d34771a24e0e3c48d882f20391dae300806d13d60c6400f81e68ed306b48654767838e30823b2cc5718a61d2c601476395f22ccc59d475d80824e0c3ae475f808222c41549127092e0494088475d808248548ef80f3094e06d41c345df87460e746e1445f9cfa396473b8d61005e47ea064c0c90aaa154473b40c99ce2155c73e40a5a502449c80e404b8192015c7b7804b014a021c1fb911f09ce17a4786845f0dce0614383941f0b8f04341768587821a0a3c191908d06190436185830905824232052c0c9014a366c064804b08be1b9c7bb8ef90b8e3a946698049007e043222fc0c9028d043618a8f62812b012420592170f520252064c0c90096021c086833d014a015c2f48d991ee20e8c1fe845f0fca0614a0f854b0056162c7d48f6088bf015c7aa80c9809604342f48f0d010e0cf405285870fca507c015803f0b1603241d180a3042a117c1fe8fa91e6e44cc75040c981923ebc6cb4587814a36542e385870bbd117e7b3845f1d5116ce251838c8b0f012ca2a810d8096161c37380a50b8e04346ce8d671af21004669803f0516365a086c5c70096161c8b086e7014a334c015803f021a52cc75394e51ec904361d185b30eba200c411810d0856100475745b387464b0c2d945cb8e06182a2c3c0570b0e3d52173c6d705cd161e0528d950b8e012c2c3808707ee447c02a84eb08ba10642f4883d0b96177e74f8f5b1ea5172e043803f22ae02a22c3c0a51b2a3d642c3804b007e152c0438419015202942e3821f1a12071c0e282150b96154477e802d0ebd172e2c583a301822dd45c9882726e2094c31e85fb0fae1e5411786230bbd161e7ac804b0746161c68487628b0f01542c38f53074600bc2e5855100e5172e98a84571de9161e030804b010e0fdc88f84190bd200ec2e585868ec71d74017875f1f6a208496186bb0b651d7e9618ea88ebb3bdc7508759805a4b0a306c60d1f691ca64fd930705cd1c6e0308c9109520e322e5c1670b9519e60d287350a8d089e1138b748b974d0c03084190b9643d495291530962128ca2d45cb89e613bc280803b222e2dc48a793b48b8f028c025c04b1c6114b619a91c4887343d488f4227972e1d1c5cc41c387de19e4301407180c243da025c0571c5e012c0528d4f038638b405a8c9b07e601541aa84e709ca01c20e1c3a30bd200bc9618def01120cf471a83fd1f52162ca0f8e2a81930ff42008d9f0872359a038d1570829012e0528d4f1c66029405a80571c5e02941d187290aa2087c10a804b0e3638b2025c0571c5e0e8c394855109ae08547da88230f4a01c440f881b104e1e543eb88210d76029410f83fd00c2106464a8c99069a00bc86e806f009601342e382270c7a38ec29682310c3e09641c680c90902070a113c0571c5e325464c85cb013a2d1c06482268e53015c71791351c691c8e2a0838c8e43123c24b81f88b97172c76e471f890214a2365c3810c5a2e3a296c63d00c210642f48edd25661b2c0c481b90bfe14b45ba8747172d1c6e1d4871380c210646488b8316fa187c959471190a20ea400580152a891b2e28f8421011240549598189034206e429680d316ea18ec3a586ca8e17062c2a88fb08e130b0c10e40a5814e0292382c3b1203918a61d892c68b0f18a430583190b0d1b7e2b887f08d7b129c80e40a5815a02922c3c58709ea111c9ca40a5814a38c21c5c457071502966f786bd0dbe0fcc02a80a50de705f420c8573076225f49f28704814b1af436f83c500b6029497e9169076240742408e3d08020e74215881f1036385c71d8e3503164b62370d39505511b7e02a86bd00b602948b483b112fa40742408497091e07e436f8def1c66385c71d86e11c691b8e6f98e511cb2386c72986e189b2062c0e146df997a38b47198e3b1c060e742ab937a83f310649f2891b0c7a15ec49481f90fe1075e0eb83cf00511b2e2d585dc8c23113c30846c3880215540019240814b3fb405246c192a218ca052c6bd0756016c94586bd0d820fbc54c83ab00b640745c285910b2e10649f2891b12ba00e42f484a728e6439410e8293051a0a3c16484a1027204640d591e303a2061c37880a5004209b473746c187de2e142c885971532113c20c83ab27ca246c02d901d12ba00e42f48055027204648b491e323fa04f424b89690942087416488b503a205640c386f10042029413686c11f09029620c85e901491b0601084190bd2) (ReplayFast.packedGroup 6 0x1b0c58b45dd81b220bca2f87d1014e012c302863d16ba106402d85c521be1fec10c8083042e4b1c2d5861f0c3a20e40e89169203a153c240820f0bb920e60dd80a5034a08bca61942e905f1f44025860516ba106402d85c50ff608640418217106620ba41acbdb16a22c5c6128dd915b120ce0cc80a4905f00dc98993ef03dd20b619b93728ff7016c02580370ff520ae3ec8bd4904b1064458815713f61ca431b82e30489206602587d10bc300dc02d87fa8217106402d85c5006e17a495f85e1090a4dcc198810b02a5178620c815102aa22c43c685e0902f10641989362901b27ec9838b7a8ff70ec404247d1816a18143fb863d00c2036420c87fb22f620143e8908f0c3e188c9c687fc900b0b040dc93a51db91f4606c917b016a18143fb863d03a2068c0d0819728be08bc3e8873b100a195c86d47d18fa250ba402c61d15e91fee05a86050fee18f403084190ff60714847861f0c4632441c6938d100712bc3fed4c30fb51fee05a86050fee18f402580d90ff2414c0f447f983a2068c04e819728be530c581825316191fde03084192566187c38d47f5a98631523f5d4c318060e2462b450f97ce2d2c5f08be90a1e2f8a3eccad1169a3c645f6446588ca2f723cac5df27fe3f32232cbdf16922f6c2878bd885cb530c594427d8c5a304a09ac6b90339036609980d881bf02d40d9936281b3036409a80df0bfe106431e8a6b0632063c11740e7871a12a482540df81b218f409a804b04ee09f402080df01b6039c0e3902b038507b65b68b75172a47c45cb41c3835a2d7420c80b500c24d0c0e140df81b204d40f680df009609dc5ae841900b6171462493130bd2182c13e863d008209ac17281d1069233a42324769978e2f145e4475f95422e7c5ca42e5809609dc5ae841900b617143af827d008209ac2f486e305ca1b64232c673017e1194076475f817a21ea371c4190c3a18a206fc04b01b22d740f6841900b6171405390df0c7a04d413e826b039e06ec06f91690a9e106402d83b107824b1c80e820f0b56187c30e84810bbb051c117807307fa10b441387950dc61772361c073045e051c1ce8eb10d863cf22eec5dd0a5e1d2c3a18bf48a5f2f041298bf685d72c041298b0a83db02d49a180610112012c09a827701b22d7402081ed05d6037445890ed0ebd0bae06c8135262643cc2f4804b268618f4139827704fa2d74020826b01da133487880bb017e12043cf90532946450c3398b7b03a2246ca4c86d903120e3c38a94c3028e01cc21783fd0a5d07b69a18061083206ec95993630c3e09042d984c6826b1f643b48135009601040f6812f284a036431e8419010607140d681c7258e187c30e833704ba416c17585490cae26443ed822f028e1f762aa85571ce11f6e3c3822e8fb3012c02081ed025e4e0c90a47d5965a1f4658c8b4516811f2e1178337034a12843e54769878207b209ac04b03da17a414680d916ba04d41e09373017604bc02d87688f7b13b49c541ed83da012c06c8419016a06fc030908f0c3e1ef229ec4190c3a14f41c647238832187439147bd8b66333a0f6c04b008207b43cf87bc83db1f442f4804b00820a3406c863d16ba00240f69053016a04965ae841900c23b7430f8241071a04949eb47d18fa2068405a47d1809604042f48041051a03645ae87c703dd1f3e31e8419045e02d40dd80890346034c3e5d4bf0f0d1f1e01192a68f7f010404580bd11624fc23c3cc09180e31643a38c048b8b1ab499d428d88324d0c41e40df817a1de206cc04b01be17a402d80d900821e1c06f805b051a020c80e87c70882012c86f80d90bd210642e283311436071c0af9219052e09ac8b4872108ee19cc39987bf243a01ca3e3c0df025e333c02547bf828e01cc117839d0aaa2d5c7228f3c8f0f036c3df45c58096010420c85e92432037c02d828d042e0864041901d092e0aa4857944f094a0642146c3c101bd049e03988251c85037e20c85e9024e037a085c2e30e51037e025828d01b210642f492190f0e042c13b80db01be449c20c85e9243202d40e1c7cb211d042e025828d083217a402081330f9e070c460810b24c5070e025828d01b2070c3c387c70b891f3e14881d3028607b2031c06321951f1e22784190bd202d40e38061211e16cc3168607298a1f1a3e5d0cb22851f1e30286db028e1dcc039860d1c8516ce03085b319211716025804101b20a3409980f124c6005c05d80bf0bd210640a182c9009609ac05a81c7211e13342e286312416401452b45c5883217a490c804b04d61714316938d238a1e5a146c29905191edea9982450c6d1e5e3d181468f0f06b406c4645a41613322e2c7890e4a438a146c28d0442331a085c8c1225647f206cc4190bd24864025826b0f6e098c13e810b0f2e0cc42d593630f0e437c02d87c7017a02fc06c86730e6618dc19281d10a9e121c2e283c1041e020c80e8481028e45a403983fd085a209c3ca86450dc70e74371464580d22fc45a98c3b0c8a17743a58a368f8f012c3db85e90f0e016c02087bf8782076401483cf0c0d1e1e08585e908d71064093c33126c602d2085c04b0f6e10642f492190f7e0f0413b8263224e01040ec9373024e181c1e780bb0216432a0e1c4190bd2486413583ef1d2e070c301846b0f0e200431b47bf80961edc13b8263016a16ee20c85e92432)))) (q (q (ReplayFast.packedGroup 6 0x3748a1830e81bf012c06c809916ba17f405a835500124d0c2fd863d026a1e7c97787cf0249002605a934300c20224020832f16e2485406f8008813303ac0e28098833b117c737414d893a0442093ce6f0bbe117a06dc5df1cdd026607584190bd2486402580d90b3209ac05a81c70112018406d9549030e43d41bc809922f60cbc0a680c50f7a1e5a04cc0d9016a022420c804b04d617a490c80db2a921664075818721ea0de421c881700c2423c0e381ad02b2166c0a385e1013227ec39493e3298a19a429d812706ce256428787f505561a1c3f540998b3243d42f493e70132031409a91430f7a0b443d140db816a018404480eb01b2012c0ce80db065d067602580b501d60104a328089037e03640ce804b008210642f492190b3209ac3008379075e0c64280877501e106760a385e90832012c05a80eb02be20340209465102e06fc0e3921901b2067493a80f103ce02fc0a182d1256e1ef43d1419d809603642cd85e10bd21064075815f101a0104a3281592432113c3ba87bd024d04d6007936482171e7c164814281d703ac02580d9016a5524149945f0bd2106404492190b3209ac08581cb026a18041bc83af12760c642e9817e826b073c20c85e92432012c2cc9345026a08bca788b3c826b06e476e8241039e018420c8863125201cc24b838d0c5a1942085c0eb0096036405a95490526517c2f48419102e022490c859b04d6178458e9135021618041bc831902fe4adc2bd848f272a04b42e9813503a1042e05a913500c21064085822f05ca130438d827d2565042e05a810b0af61df40e886b9095e4e540ce4293811210642f492190b3209ac87a819726820de495f815113f60b8c00780230a7e45ec53182928a7f079c16882c90527304c3c0822e81d717a405a88170096018420c92190082350c2dd8133052609dc07580ef0f8e02fc0f382c90f52051a29dc22f29861fd4a6e8c528873022c21c435391824e54257891a867717fc2f781e885c71ca436a82e32a66425a052c91b0149036606c833b027a04de5ae80b501be06cc9a181368677036409e85e90832486406c80b501be55240d981379dba0904096410b883202d40e681b300c23b743c287890c5a12cc1c640d981b204dc36d810b02b2061c19d85ff06a6191219dc0d90216061c04581ad026e012c2f4833b006e029c3fd8219234e428c0f7802310490cee20c85e92432036408581ad030e04dc02580b500e2205c120884b0676336ca51853b0a63003c9c1433b8096552420c85e9243209ac19d869521fe4f9a19dc1e90095042e09b80d90832012c19d810b0c7a17fc80885dd006e086404190a303de007c18c90c70a62073c26945318bd204dc08585ff00960cec2ee803701b2086485181ef003e413402d8083203a106431e865b02fe14fc29881d08cb7042c31e81370bfe1064025833b0bba00dc06c8219214607bc00f8319218e016c04192c70c3a187c2e2821721be40445ae8833028e08bc32d869b873a38f232dc83b105519160a380730b7a390a2eec5ff0c7a106405a905301121fdc1aa81d10346065c0bf410b867604dc2ee86450106196c025803701b20864851869b28be022c85791a702151a6e025803701b2086485190df0bd2181c8d39347079e042c58e91690d85196e02d8083203a1064963804b043217a419388172401191609b833b0bba25e406c80b50f3e414c322945f045e2c3c59d874b226a471459f46458f3e212c8d393408bc31dcc0a345dd867604dc025826b083217a437a86e90bba016c0418217258e40742f086451f3624ec3b786370f1a0742322c04b006e016c80e826b032242bc39045e18432106490c8327102e19cc24e901a8bbb04dc37486f5083217a490c833b01b2012c13580b50f3e212c2f0945f2a62469c37c88630ce6050c0a38773024e0b442ee4127824e051a2f0c645032e09a40a7433b826e1064025833b0c7a17fc0f48a6b0632003400f81ea8677012c2f0833a8c8b17a490c86f50dd243d43949410867710642f49219026e0364025826b016a205c425833b28be07a48bd87628bbb15ec247844f0999174e37a86f90ce615ec1a8c4470886133219dc1972682053c27886cd04d244f4242413781b2106402587d100b61714302863d026e061c0e281ad038e1fec04192c7203a187c30e916706a21ff44c884a50cea08bca61833b0a5f2f5c5a78bf91e322b4a19dc25306762f1c1c48bc886b72fbc1298bb686a3022c01b81d906a200a40a68336826f1f4402580d90bba04dc3fd805b006e076404193bd203a0d2e0848028850320bc57f825115d904de06c85dd22f6181431e84190bd20a040e781b9026e0b04531834b06924e9432d91e7053e0ca4187c6450c750a0604580d90bba45ec302863d16ba10643e8805b0b8a012c86f881905860764041821705020d44963901d0d360c3c30f861d045e20e4419835b0a9e07421adc14722d2120403983fd085a209c40f884310362114424835b181a1d5c2e98bf486b714bc3a1835a909314a456b8bff09ae033c782435b95aa302c5fe80cf06b63c02297cbf30a5d21161298845179e1d2c5e94845a39a1d1c5e8483b84a614bc3a58bbc907320bc58a8b130e862c42417c253160a1d4458345dd8c0a18f43e8804b21be0364053882f28be17740e781b91032020c45691672986) (q (ReplayFast.packedGroup 6 0x9063cf8cdb0442406c0fe863a844f0024025830d01b618f42fe81e906a6477c06c83f7083202d4847861f19220e3c0fcc3f7061a0c14465816305ae050c0b4c5d902d206d621583fd1cf905a641087c91cee38a45218e1482871e1c07fc7dd0ced036e06c83cb079e012c004826b083217a490c86050b32036c131827503ba079407f82ef05f63c9c0e591270052050c0b494d129e219a41b381cf099a061e08481b902a5050e2f492192a661b6416682a881ff012c004860501b607940ee827504c6162c20c85e924320fbc1fb83cf028603fc0b4c7250e5a4adc89380290186112437040ff8bd2002402583f707de0364302858b01b609d40ee81e50286098c13588cb04e60c240b181c70832486423583cf224e1cec014866902120d9c06380ff0999050e0a18785090e1e020a1c27301d504dea648e2881b70024302858b083217a41f783f72a92036c085879f02860c1416880eb21b2232a075c781026d036e0258009026a0fdcaa485e901b60cfc1a1834501d6232c69040eb88324864a9986310552449c0758381025a06e408840eb8832037a06dc04b001204d43028599079609ac18280db01d62d842bd87850f12304483c40eb87de036c1c7800900960c1430285990b1610642f4921907ee232ca998637033a304c4ac84c12a920c14195812d11960e3c18686050b160aac16a84bb033a03ac064c0c90ced03ae0d680f281b700241868163060a036c83693d481b7246c004804b061a058c18283f701b218142cc858b083217a490c83ef119618dc19580eb01b6256409bcc13024d03ae85c866905d9036e18681c705560c1419588cb061a5524302858b025a036c0d680ea8203315c62a87471805036e0d680db01e6040433b40f38a1e2fec343826f0fbe4204079410187461554a2540f396ae2e0457040eb88ca06743ec8c210ea630e206fd12722de0aa206cc00902ea012c00483cf0796036413c80eb06160c3419180df0bfa47e4a3682ed19b60b240e9909681bf037c075c009009609e420c86010eb9037e20c85e90012012c13c932d061a042c06f40d984f2010420c80bd02d2505c8ae88b1036a4cac08093e520dd002600480ad00120fdc043911f009617a406c86f9051a03ac27580f281d7036407585fb0c7a012c2f4800907ee021c88f91230b320a3437c81bf01464a840e2813725de2564148828f045e530c1228aa502ff089c12b8478826f012c88f8351256e1b4c3fe41258bc2530c3ed862306b503ae02585e900120fdc043911f224603640b9828d0df206fc95084190c120c6495b8447088603ac8bd84cc81d7012c2f4800907ee021c88f91230146106401e817301b2166c37c8599051a182418c92b7089622c41028443088e09ac1d381bf035a4a840e284cd1f36230431b81e700320e1c1c78231028e01cc07585511e0a36b475b8f910062085404a40eb96ae1b2c12b8c0281c7188ca228aa481b300241fb8087223e012c01e9123083217a455f8607063218f419d90c714d60d4c0f781d320aa0584950925702fd00ce3a492cc8013038c025800901b2166c01980eb253e072c0e7809881d700cc0258009006e036420c85e91e4e072c09288310c6e0ec440090af01d50496071804b01b2002401981cb039e166c04cc05b0762134c80e8441217100ce07180090096036404c803281e7117495b4099883200dc31e80f304d616642fe80990bf6016c1d8813d258e4074042861d0212076c01488bd045d03ce97791ce8067002409e84190012016c2e2804b006e03641358057076240740428497091e00cc3909373256e4bbc399822f182618040c783188067015401940f1825603ae20c805b0b8a00dc042901d03b6043c9b940e38012012c06c80eb01c6002402580d90b3603c431e85fb038a04bc0e781b922d20ec40a394c30d3620d2078c0e30832002402d85c5009617a479381cb038a1dec90a83c104d24dca071c0e30012012c06c80eb83c20f02071c0e300120364075863d0bf6071c07892ef078103c637187db22d2530a075c0e30012012c06c8419025e071c07580f10c021dac4f592ef0632122c11740f188320024025803701b2166402d9169205647f43cb40eb801204bc025841900b6171406c80eb0dd203c464e92b681e300dc3bb40eb81c6071c004812f0832016c2e2804b006e03648e387850f12249439292b7017e47f407840e38012012c06c859901c618f42fe85fb132a2564025877b0832016c2e28b5d132a45e4154826b087218f409780ef003a1b8c88f83b104ba4b1c80e861f0f95038e004804b22f2265437c804b0ef6106402d85c504d617a41548331025e485407781d1017e12d40fc40998832016c2e2808b215e10e2004c04b01b2166413585e901322d742fe8009051a10e40c3945f01c618f494f804b0bfa2d742fd80b5039e06e4030835502da286c29e822f29862cb2050c08900c202841aa40e38012026431e80b5026e1fdc3fc4009813218f4004804b038a414c07140df826a037a071c0b50396201409a92148013036404c80090bf617f431e8b5d0096106405a81c700c24d0c847816d0c3e188c64888030719037e02080f3036a485448d905503ce006435e400981b202642fe863d16ba012c20c85e9016a022403093430fee0d540b68009004602fc05d85010da6037c13b827301c6) (ReplayFast.packedGroup 6 0xa34149c7030de24bd2146c6050c3a1e1a13ec09d009609bc10c80370832016c00480ad01324d1c62485f121be09cc44f818723fa0c3418283b1027a037c33a88cb06560cb496381c70b5609f407f804b0be2176472c839d0bb620fc0da427d8a5e094c5d78bc717920ab41c4426f80960274131c03701c503c660085d51809038e02d83b12115026604e9169009600240788419013a098c04c804b0832029c19f80e316ba09bc10b80df80b617141d880de84df0cfc025803728260ec413740e38bd2038c30440998096002420c809d00b6171401b8099076204f480e81c7010a125c24793f303c24dcca8392b684df106402d85c5123604ac0424099809600240789477013a166420c826312b2016c2e2803721be09ac1d8813d2056026480e827902ea34fc30b811884c700dc10c91cf0277086413a834302760b52113d4df18a503c6025809d001203c401b805b124a18041e584190b8a17a41d8891b01be407424792b70e6610d2078c09d01e2012a0cecc0304ae2e4a078c28f052200dc02d8925079e10642e283b101e104762f492190c0a1c0ca7c409d823a15ac04e411d813a012c004826b0bd204740ce86070c162d7438186f1044e0a343394227883212642758545209a150c00a8722833b00240258d47023a02742f4954904c6089c146804b03c619ec0ce4227809610642f49219044d098e0258295044f05b405a41e389d614220cbc2c925e104761fb809d079604740cb80b4833b106489384930a8a1c8c2a14197a1aa188ca4c411d8096002408e83f72a9202744cc83cb04d6106430287030de219cc24c8545034602d208ec04b00120fdcaa4809d13320f2c20c811d0e6a1cc495b8499272a15140cf82a906860024025809d07ee552408e873513321cc495b8499272a10641e58545033e0aa413a91f70c02505208ec5fd079610642f49533298a18dc86a878c81930b84062409d813a073c06440fd805e00c46a540d98832246c9f280de8193012c0048d47013a012c00480d928ee10642f495490192182c37882fd29a202840f440c980960024aa4809d01b251dc13584190bd21664a7880c90de201b42fd82fd29a24864793810b03ce54cc31886730f6e007c08e8355088604b426640c98012552406c809d238e02d49a18419067e0d0c0dc8edd0c3e450c24b904e81430b24120409d809603642f4809d254202840cb860681430274025800901b251dc0c692a10b16049c02585990012027406c92a12a92028413584190bd2032437885fb031e486488f8673089602d403081c7102e0cbc94140c98096027406c92a1032e471a04ec0d90142012c0049477083217a404e86070c162d7438186f1030e032427a8663088e4e541a8905525e207a45098301071a448c30f93bb01690276004804b1a8e012c00480d901420274a3b859b0f2a162c0ce40c98bd241341aa851a8143012c004826b0bd2022ca3a911f051a13c4279954921ea4adc2e5409d8096002406c9477083217a404e86070c161c0c37881870142447c27a8447272a0d4482a81e914260c041c691230c3e02d40d98edc8143003400f82cb03d61e7c8e2409d8096002406c9477083217a405086f100da17eca3292190b6a4adc88f844b088e110c45881e300c2205c19792790c6e5194669812d013a032407e41e3809601b466980b481c749e43db40a18096002411380d900960024a3b91c70386447c2cc826301c609a412e81e303b6336c050426984e62564182828f0dae0bb2131c1df0095089e13c81750619077e6a380b48387003400f82bb04d9053670f8e671c163aec6fb40fd98962b845ab8be301fa30fa06cc04b001210642f480d90de218042ff86fd029a0bf4a6881e92a660b24110414d8012036437e85ff07ee17a40a6846b2389053620c85e901b217fc90c80090c021bc438183f70796012c13595332a9219cc0a6848f0386336c3cf94a323be0e1c25a85310899070e1e590ff14261ee4226418784e626440f4414d8012036438184190bd217fc90c86f1009609ac1fb95490ce618dc30083cb029a09040f490ff14260c042478387089a12f40e8809d016905a63b281371651053606c86010096002413a84190bd217fca9992f120aa1bf44bc870324321bc413583f72a9219cc318863707de015c05a809d029a123ca8d84cd071e113c07f85d91bc206d441086bb253639620a6c76516ae1e5461090051896315c6298ae117c6149c4a640db88621f7409b40d981b20f2c1e7804b001209ac20c85e901b62d742fe822704f609d40b482ef05f60a340a686230c3a0ca40e1904f224e07640ef8187005105362f480db00960024113816905de0a3413a827b0bfa2d741fb83cb04d6106412086d921fe284c3398b5d039602d40dc8edd029a450a0b4c0db0c7a089c004804b04ea09ec2fe8b5d01b209ac20c81690d52188c30e88cb0612070c0ef879f0442413c59a81630211070e35484191426417c1c68497091e0aa4399867282d3036c1fb8169032f1fdc05a41698096002406d863d044e09cc2f4841916ba09d4120825d0bfa284c2e290ff01b20fdc1e581c306120b5c05a82630ee205a40cb815084c70cb49b1425d8f0e53b433f8257180e1d3c60d41c3837e070a113c0db0bfa18f45ae804b083217a40f48227059209044658d74844f002418681c7044d))) (q (ReplayFast.packedGroup 6 0x38fc8e380570012162c025859b194e16642c985e904c20c2415d82f107f2189414080c905990aee36b844b0ce50ab66539179026a0b5408e830d01de1de42eb945f06560a02135c5050c661084122424380ae0024025859912b20a44147814104e612ec07080831cca1304a788081014e091471f830d035a03fc9b8852e82830aec025800901c205042cd803700ae090c0ed81e100fe0b8c71f830d038e09ac732424380ae002402582bb194e03840a08037055a0bbc0e781cb0582483c19f8e65028e01cc2aa824285df015c0048e3f009603840048141055a077402b858b0b360aec65385990b2600dc2f4813b04c2399413581bb038e073418483bd010a483c19587792a8618ec1fc82cd16162c843a88b1e859b3c3c2188fa9148e382215dc0570012012c2cd80e1028216642c98037059a076c0f0807f05760b8e0e281cf0fc6134c9df87e309a6043c248801d21710aee03b807f03c20aec45e82f505c63ae47c642e588920262171c30d02c605d40e381090fc50b36165858b006e0ab40ee82cd03960b04907833f05c50b3616582bb006e09740dd81c7039a0ef404287792a860b34171c147073a3932166c26106120b5c577879d1e1d0b2e9b08d0e857728ec7f242ad806e079c00c908a83f317a41e385fd0a0905062cc803704e64bbc4ac814114e60212070c5e901c20ab40fc941c855b527402541f9809600240708057016a16642c983f3036b0d54092cca71b0503860048125077603842f483ef0c15065e72f85551cb50496092804b0bd2038455f80b50372065c04fc3290d5210843028623013e13841648a12832f049402585e901c22afc0dc80b5036a18140cb905303d2284c1608a1b0691065e0dc80b50842012c00485e9032e0904509829b202904960fc88cb0d52012c2f480e1157e02d421090fd036a0024302861d0c460ab40928b7f0f3e0b0c27081bb1f6606cc3f141258842477c9598124855b0c1413a8309035a423c5a184e083f3012c2f480e1157e02d421081b50012049c0fc82ad05670b0c12042ad8c0a012c21085e9157e002402b8a131cca09ac959829ba0b22dfa0fcc1f90bd2038455f800900ae38fa14cc49f276507e602585e901c206d40048127061a05d430581c703f10a4e25d8e96836b03840da804b04e6061c0f486570f3e1cea0dac04b0bd2038455f80b5084209cc0c381e90d6e0902093c38f21fa2e32070c04b024e448c0e2804b024e4a841fb91c7010e015c004858b0b36050c0da8b8d077609ac35483110da6038495b426b81d2090c60392cc824f09ac2fe80570012162c025859b028606d45c683bb016a0d5409394ef039e03fc121cc27184a1d0c61141278012015c0938e3e82873f947f58dcf1f860abc7f741278bd200240258593016a09ac2fe83550b32015c2c5859b194e43d40a181b5061206fc0e381270da60d4495b41438842232c36b82ed053a090ca344127838e050c093426b8012012c2cd81b5077617a405a84210caa141439d86690526042c0128cb70b360eec0e781cb06fe42e41354293801217a47f186550a0a1cec33488cb00ae012c2cd81b5077638fca168309217206fc0e3826b90e613320dac0090096166c2c58057036a00f46698269828e3e740398f8d055e36a20dac1b50bfa012c2cc94f10d4e00242c98057016a0d5487a82691c7d06d62f481b507ee18220dac04b0b3253c4139800900ae17a47f18505119604761828e3e8133043c24f4009801245a404c40098096026401b8009078a047414d82970532015419390af1a62338466494e10356091447f411d8832026402d85c5009600241f9826b0bd204740da87010dde2af46c18673003e016c01b83f3038a072c0e7851508d2110451983870106079a146c1c5039e14620dac00907e6012c20c809900b6171408e826b038a073c9a5411d8832026402d85c500120474380804b04d61bbc0da86fb006e15cc83389c5205504760048099023a18f413ec3b10dbd047600483f30bd20474305426f810e022411a8e00823b012c2cc81b5023a0264004841900b600dc2b9813d205647f4136822e836b012c04c841900b6171400483f30bd209ac55e904d09ce139495b860a823b026400483f30de5039e073825704a624c2073c93904a225aa04ecf270f6d026604c804b001217a404e83f304d61064303860b16ba2af4044851a813b0a8407340998132027400482a1009609ac2cc82971b06514c00f800d051e0acc3cf910a813b0274073c4190bd20a949a18245246d027604c804b001202746bb8c9c813b15cc025859907e609ac6c190ef06aa05ec05a409980960024a35914b0b3209ac2b9817d0e0e0fcc28c8d83268602d2004c09d22d2012c004809d013200dc9a38c49083209bc10c80e7067e037a073c09d009609bc10c8037001202649a38c490832016c2e2826b04fa06d407383b101be06ec80e84a1091e047430f861d066e0b7c339827b84f61c0c34e41b58096002404e809904fa0e6405685f121be0a341d8813d09a6113c07f82ad0bb206d441086bb1cb2489470a428d8096027401b8099001209bc9a3841900b617141358083203a0a4c20c809d04de020c963804b013200242f8828d21be181430f80ad06b60ab62ec839d1cb10a3604e804b0012026401b841900b61714137827d268e09ac04192c7203a) (q (ReplayFast.packedGroup 6 0x17f405682431cca020c10840798096016420e85e9243200242828731256e078c08e809b238e0f3c0258009091a10742f485050ad604f4073854504e64cf42228079065d047608e812b814e026a08ec04b0136002402b812b0bfa02b4732824303864bbc0f088bd0fc204720e1c12b0bfa012c04d800900ae39940e182438096016420e800900ae17a41788ca703c5070e01b80152a3e070a0b6c5e9010e0fdc1d3412b8096016420e85e9243200242828731256e195404d816d0223086410b9373295e3bb4095849b018604420b6c0090136012c02c841d0bd248642828731256e078c32a91c701ce0f3c1398243006e3bb4907832f039a06cc22485448137002402585e901360eec1f7859b0c15026e0b6825d0136082c02c81a30f3e10742f493130a9a098415982c30c461382130d3130096477c9d686230269097602c816d0416026c025800903d2284c139829b275905b604d8604826b15ac86a409b809643f402c820b01120cf4004812700ae162c04d85fd024b05b463d8d0f1a4a349c696802f0aae224a04dc04b0b32164c02c820b01120cf40048127083a17a490c83a70a0a19540f183f70e624adc092814b0c6a07840d1808901360bd422480c5017e151417681c7060a517c58e4125841617a40258593011201642cc83a707ee107490c80090a0a1cc495b81e30caa015c0d1813504e600242f486552432012c092824385220092092c089024a138209ac13528620bb408e420b8bd2082c55f80b48417082c2fe804b00b210742f480b5010e0bc441e81e28417471c087c3f7016903c6097920e81c30a7419483250d81016602c863d0012012c2f48605247e3f8c90c8655021e038407883cf03f21c9495b8599014e0d1c0738eed14c602fc19740f181c2012c02c863d0c0a48fc1e785e91fc64864004865503f21c9495b810f014e039c07890d883db00dc01281cd0522483a073d17901cd038602580590c7a181491f83cf0bd23f8c90c80090caa07e439292b7021e07741a280e083cb124408841dd806e08640ed86a126e50386025810f006e016431e85e91fc648643028009247e07e4392865507ee0f3c97e8057014e038435881dd04ea3bb401480c5036a0564a1e41b59cbe396c72e8df504fe3872070c38f0af604f40708788821f002402c923f07ee015c71f8059068a0164004863d0c0a17a491f81f90e4a3f8c32a83f7079e043c02582750c0a07942f48fe324324adc00481250c6a254410580e5018a0bb4184908f0169049605a809b08fa450a087c0090c7a18142f48fe30caa1ac2078d17b058e02fc776832e81c31ae4907405981c202b402c40dd827a134202cc05907e6002402580570bd2182c2c98599036a016406e804b07e617a430585990b260a341e9883d1b0503762f4805907e6182c06e854f2986012c2cc859307e6002402b817d024a146206ec5e900ae002402c83f30096182c73285990b26471c07080dd0ae609b43c386a91b060c4206ec5e900ae00241f9804b0c1639942cc8593238e1a9c13992ef1b0645e408e82110ae60c4498e817e80b3038405680588193121490a405981c2029c02c40759cba38240ad8e1c80b301649de86050096038401b800900ae01d438a86a91196188c06481cf0372072c19480dd1aea4dcc0ec810f0d0103767328c49006e07a487f8a13010a0b042eb838f090203fc72f8e5b1cba135c8e840c9a77a00dc0648077023a076401482e51c7e0c240e38680819338fc0f482731cca0c240e380ff03da4dc4078407580ae012c00480e100b239949718c49277a00dc03a81cf019201dc06981d900520b9434040d38bd207bc47382bc819317a487f8a130b9e3c7c31d407581c2012c01b805918920324971800900ae17a406980dd0cb2170431d8243065601d2121cc490489037602585e90c16002402b8e3f00ee01fc04183ef277a00dc1cc80dd03b2050601482e5173a133a06ec605130603fc0e3878681a7015c00485e925c6012c13981ef0b0a18ec122832b023903262f492e3277a0024025805703d243fc50982730b9e18ec122832b1cca01d607f80dd0f0d016607080a700ae012c00485990192232c0a086a901c201640e294ef065253440e781cb0cd2034c040807900ea471c7328211062101d62c98037079e039c15181d322f2127c01480750999039e4a8824281a7078418589d4810300dc9078085058229ca02cc057009600242cc80c911961aa42c980e1006e04740f0805900f2020407391c71cca188410880d306220cbc14f873321ea112c28080c681cf012c02b8009119604740ee85990282164c2f483c7079e17f432a832f0e760b943348075099a03760e383091c7d01d606e836680b3012c02b80090192232c0708599028204740ee81e10d52164c01b8059238e188c31080e701a60c443998673089600a403a825c80b3012c2c9803721160164aa1824284bb1aa436982518ce6111c22184ce848717a41e385fd0409050613994f10239032607080a70486015c004804b0b36050465380e10102020c03c85990b2600dc73280c9042207140dc81cf04a2077419782e5099a037422290b884a31f548bc8135242a1de406d945f0ebe0cfc12282510ed1032602b8009009607e4732824302820e3c0708081010601e42cc859304ba22f425481bb038e12d415681dd065e) (ReplayFast.packedGroup 6 0xf40ac80c51d2e43142278cd300e6051c35f8f9c818b012c019912302f6012c019912302b2015c004807900b2031436d8141025602b4019412ba54200f44bc8cd30f3e471409541419fca3fbc2de8fea82570eec09394c303f100ce0258033018a01ec09582db0842012c02b800900f201642f4879f03e2471414a82408067015c004803300f20164074c7071c7d00ce02b80091c7e00cc0538057001201e402c86f10e06012c0198e65084203144bc807b0bd20eec66d879f238a09041598295059e477c07485ff06aa05049599059272609420a0c3bb024e03fc0fc40e980120eec025805700f2016438189790bd218c40d881ff0cda0a62019c057001238fc02b800900f20164019804b018a076413c8703016a00dc4bc8e65027a063c04cc07701060502019c0570012012c0628099016a00dc03d81ef004600cc1cc80e907a6189404181c70376054403a81dd05d503a62f480570096002403c8059018a02642ff80b5027a01ec01b81ef03aa007c378870312f220f417886730886111c0b440338096026405a803700f607bc0ea801f00ae002403c80590de21c0c2ff80c512f239940fa86210106082c074803303f1082e03f8083059619cc340844109a507e66118bef0e9603a20fac057001201e42f4883d05e219cc09e83508133031403d8057001201e402c804b0bd23cfc30383cf016a00dc10b814301321a5438686670d9217043184099809603140ec8057001201e402c80b5042e00dc4bc85e90e0609e410281b10cda026423f813d02d3020c26741439e7e17a40f785850409031603d8057001201e402c804b0bd203140f48169008a508c00f858503ea050c89192a1060202a431281ec83eb1bbc383905d08ce0a5485141438096015c004807900b203140b49423003e43f474b807b03d217fc0a1842106aa0c6422192cf09ea063425e868282db01ec09541698096002403d81e904e605a401e942921fe284c04393c502d907b6a61937108f22dd20b6c0ad07762e6a0b4c14300f6015c00480c51c7e012c2108057001201e402c81e904e6284c2f4941f23f20c0405383bb16fe2bec82c90f700e9050e02b80091c7e012c004805700f2016403d80b5006e07ac2c281e904e643fc2f4941f23f20c0417b81430376053c03a8af48287002402b804b00f601e402c80b51cca07a4180803703d61614624827314be1e3429685e9283e03fc02581e9060247e42f4941f0012015c31d839707a64fdc03a40c580f617a407380c50b42012a095c5f70169039e1fb8606818b01ec00480c501ce029c1dd920c81cf01ec004804b016a039601b85e91e7e181c87f8a13079e31242e78204818b01ec025827303d101ee0258057001201e402c85e90bf618042c9859900f60e9c0b6818f1cc901ee0048057025602b471f8057001201e402c85fb0c02070c025812b015a03940ed85e90e0e1bc465381250caa0f5c0a180c500f62a4422a80e6818b01e465392b7018a02fc073414380ae002403c80590bf617a4025812b01ca1bc40568ca7024a19541eb814b03c225e42c9838f0286232c18181c702d107769a68e4c82d304f4269811901b9050e14f81e10c660cac03b942d06060bd40e38163299504962fd85e9238a04941eb8504824b077495b40e58bd2012c004805700f201642fd8125025618040e180e5071e04f407880ad1c7d03c62cc859300f21c1c37880ad02760dfc65380e702c643d406292bf1522055415482f722f1039e03a81b481cb17a4004805700f201642fd8125028603942f4804b0012015c03c805900da17ec092812b0b321e64012829101e208aa072c5e90012015c03c80590bf604940a18057001201e402c85fb025602b402585e900da049409d86f10e0e471428283d7194e009459c81ed241e07fc07281bf01ce03140b4412b8012015c03c80590bf618040e1812b0f3e052c8e28a4f0c6504ae2f4804b0012015c03c80590bf60494300812b038717a4210835503ea1412095c59b077617ec2c5812b238a050e14e802482570eec09380b522464a840bd80e902861d9c3a68bf0824b227c36e8291051e471413540e7832e399204fc5570aaa3f9a03cc0551a45016600485e900b2107403c809f0c7a1cac79385052442218c3db409f8bd2027c073860a813f027c05380e7013e01e402c841d0012015c2f480ad0486399441e804b0b32164c00485e90422043e20e82170296239c109863b0e6a0442073c0e7013e01e402c83cb083a012c2b589990cf60494a57810e824b15ac62481e9256a06e4435410f90d64dca073c3cf0096027c03c8059001216640fc94f10d521cd439892b7021e029c073410f8582072c776832f039e111422484cc813f012c004812700b217a404f820b0c16022419e80090096015c2c5859b0249027e08783cb00f20164025812b0bfa068c2b5809f21a904ae08780590c0a17a420e921900120f2c02585050e624adc246809b8346429203cc05900f218f4a2840798256097404d80830bd201e40e1860a8223044433941c38386012c04d825d00b20f2c20e813d0ad6266433d87ed092a4dca12ec0790bd2182c004804b013600dc03c8c49079617a402c841d107a015c55f813d0ad619ec12282131c7e284c87f92f1212a3e7a0e1c0790c09047672d85571cb901e604d80a70012047404d805700f2))))) (q (q (q (ReplayFast.packedGroup 6 0x76607e91f283ab30dc61d81cf0e9230820e1cbf1186e1d2c61d41bd8e0e0024387857329861d920dac1e9164a1a547a141b184f250b490a80ef284a0bb422282a1256d055695f81b105ee05540a980170332171415441b1a3be0c0c2e2939e80c70c0417c81bf035a477c19b85c502de0aa40ea8063001e07ba0bfcff50aa63fe20b7c5bf0b8a4bd41c6416d967611bc587407b87e60f7427384e5256e180a009c07b0026073c0b68009272e14ea0b6d4f10b3218120b4c0111cc901ee009800900f60fdc9508ceb02d101ee03d80131c7e00440a3407b8026002403d83f722464a8467581c502d31814124879725de08bca61817e81d71cf439b828f0cae2562061c29321f901ee0048fe30c0a164c05a8263201218a2009c07b0026351c65380111955004e302859300263e640be85352019004e03d8d47016a03ac19f81cb01864dcc0b4801301e505a605d8454802703ac19f8d4700f602d406193730012092401b860503b6004c0f0859929e2166c19f8009272e18140e2830b05da19a485c81cf02d1030e07583431a8e01ec05a833f1dda00249cb86050b3253c4962859b268a05b40dc81cf038a092482f82a901864afc85c80f302d3002459e807501b62e2400887691da208ec7fa40eb9a8e01ec3028599001203ac4c881e1060a457c0b440eb9a8e01ec05a80090c0a16642cd80eb053e0a3c4ac816d01e6304c39b862f0cd2127c85c81bf038e13320b6c17505b103ae6a3807b00121cf40758169982603ce73280111cdd03ae6a380b5006e18142cc813d12b20b1c15592e5061a00640ac8163010a22d40e3838f097606d40088e6f01fe03ca03dcd4700f63f8c2e2805b03bd01ee3028599268a01ec1f98f9902fa40341f091150bda146422280eb06860cfc0de9431224e0bb4197830a81d70c34197805b016901ee075833f0686449c7f180b50762037c825820100f503ae30285931fc60024075829d0b7e05a4314879e81d718142cc85930b36162c7f180090e7a05a480489910c5203aa0b4c2630169050e2b4938e8137123404d40c3818604b40f2409f813e3f742a98fde828305840b7412b8ae210ca04dc41f0135049600782e48233166413d41118d5a0462087c41b0e35042e1f983d8804f0edc01340e985822b32072c577139103862c9847a81a711c49ec40a988121862050c51f196901e638890e680b31a9481840578ad61fba025c2b112c900ce15282a1048a096a00fc08b21ea0bc2004c057001201e402c801f0bd218f402580e70065012e02580a10bd2002400f863d047a015c03c80590dfa1bec056859b0b1609a2050c057001201e402c801f00671bf471f401f809600cc00f81c52245007e02b80090096007c2cd803300f201642fb859b008a510451981e903de0b240b48cdb0f3e44da00fc057001201e402c80e9003d02062b9813d138a134a03fc57301b9007e00f80a70096015c004807900b2007c044807f010200cc210893b0bd20eec05485ff01a60d541c2816919b61e7c0d884eb028101fe00f80a70012015c03c8059003e01fc02580330842022449d85e9077602a42ff835529de0284069c1e905fa0cea054c10b241901fe2fd86010385007e0198057001201e402c804b00fe107405a8037003e038410b80a9021e0bf406986a901c9043ea4188ad10ea29ac06940e5806e1c0c37882fd067e07cc08840e1803e00dc07285ff03b1007e01b841d0bd2164c2cc85fb0a0a020490c8731003e27ac17e810f03cd02062f485930b3217ec30083a680ff015c0048e3f00ae012c004807900b200cc05a807f010200dc38186f105fa0cfc0f7802303aa329c0dc8077042e0b242eb93b726e502a616485e902863cfc17e8f270691020603f804b00ae002403c8059006607a417e8e3e80ff015c025800900f2016401980b50bf60384653807f05920494378834880ff015c004807900b217ec01980e1194e012c05a807b071e072c05a893b01e238fa03dc1cb010100ce02b800900f20164025807b0066107403f808707ee448c19e8483259e07a409590fd0152020c0b4412b80fe02b4025807f007a01ec0198087067a015c004807900b20fdc20e848322464b3c2f482f109d619bc0f781d303d225e41dd90552542134a03fc07b00fe04ac2fb804b00ae002403c8ca703e104ae0b6807e815301141f7841d0a0e02a203fc057001201e402c80e90256029c03f4135964a16140f5407f809604ac01b803300f6015c004807900b204d42ff81d90106015c004807900b2012c03d8033025600dc09a85ff03b225e473281dd031e01fa0eec41d0bd220f203fc5ff0096015c0048079006e07642ff841d0906012c01b8057001201e403f94af0ad6297c2698507218d076620e85e903d207ac34a883d003e07542418390826b01ec09581350066012c2f491a7083a486402b800900f21074a57856b10d621849b941358096002403d80e5025700cc20e807b00ae002403c8059009617a41dd80b50112031409585ff09060bc4275813519b61e7c0b4814103631c0c71f4169852a0a9411041418ce64e4c2dc90592946477c9d6413587762dfc5099059275904ae0258057001201e402c807b0066031420e85e92432483442c8cdb0f3e0804a5191a723be4eb43168134818b09cc4bc81e8806701ec02b8009009617a401983f72246) (q (ReplayFast.packedGroup 6 0x1c64413881f0c26215c40d85ab202e0e341e1871e818b031403d80810e82002404c873d0e1e4c3c05381a11dba03242aa8011254604846e340db846e2f0a064c409005e0e7c7d4858b0c090266062807b0aaa1c6404080c9014e1c642aa8c570132028c0088d548133026495140c998ae1024034839f24d630ec04c83ba818b02043a08009018a1cf498781a11dba00440518e4c818b01ec04085550e32315c00880a32546393404cc6130b56043a03dc07b010200240518e6c80f70204004807b0146392203dc08101460154004809907e61c1c0be8e39198201ea04cc009010202640518e391cea168c1fe802f073e0abc8f9858b08ae0d3c70940998146395a03dc07b1105020604080990e8234c40098f788133020404c80db018a05ec89180c9028d031638c81470e8200246a380c50aa63dda06dc0810e82002469c80131ef9026604087411c6232a400940818e82015400980810132036c064807281b702643a0805500263aa4004874100aa004c04080991f123d9c05683ff01b6097c8dd839f1bb5036e40f90271d6a367a064c17b07ee1c1c3738f99268a18142f685190282171a04cc0990e321554040874100aa004c00480c91d3e03161fb80c519d6315c0e782531829032638c83fd0aaa1d0411d80c5085a207c8138eb5015a3652062c3f70dce05e46758c57179a073c3e98c15049e095c5d440bb82424ab204cc0810e82015400980091d5a002405683fd0aaa3dac6d1839f00923c1c21740818e8201540098e3500121d0402a80131c720ff42aa8def016a08ec2168011104e207c717885710360202041c5e705d102061d880a880ff15cc0b5406396ee31a45d440278026002401383f70dce05e4302934519d60434477854b0b0e4ae403182ed182606e40a84027801201fc9cb8081016a009c0e281cf0372072c3ea822714ce17dc1db80db0b224c048ac851d03ed009e01394f080ff00240408013013e03ac0418011016a00e404c800901d605fc013895905220a3c126823700fd027e0048c13117202d439e94bd0e6e00e414e828f0da608740f091028107002407580b50072020c04cc101096e1304a954083813e04f4013899128e5020600980810012020c9cb81cf01fe089a041c00918261cf439b829d051e199c95c85bf043a2c92040c01300c501fe5e58bcd0e8e2eca031c2730c0a4ae4345895929e20a3c18292bd0619004e0318d47045e018c6a3801322460fdc004824902f6263c0e292a10e1e0554353868922264bbc0f640638026020438086ef07e6018c05a8037027a15cc07983b101c640ac98089790a16118433992b7222a01fc9c9838303220bc2040c063016a004c0408083045e04bc01b80f102a5020e031822f002602d4031808101063cfc624808102761c0c0048249006e1c3c16d813d01e60ec406f80dd25920cfc0dd81ef03ba0cda041c0091cde05a404186f1045d020e2cc8037027a038c1d880990f220f5c9634081818a00dc97780e301e501de62b8b570a4e312a031c0b500c601dc04080830d1d0206031807702ee02d401b812f08d2004c38087070dde00240408cb70a1a445495b8673272600dc07185c28103018c09a80130e02264413980ba80ef004c03187070dde02d4004870f01920524041807702de4f340e781c5037214344ea935512c20a7c01b808129964f120b7c57302a9052603180130e021c1c37783f3016a00dc0048149039e071465b850d14662ab40708d83056905563b286710eaa1d34635414980c6032409ac1bd00250326009870722f625e405dc0b500261a9c38080370012227c148818f01c62ab421180e11b06061a031c0b50026002403181cf038a072c05d893b01e2032404184ad0e1e199c804814703aa1f74088cc530b9a3142064c0090e1e24ec4b0893b00120f04211819d019209dc0da40f1839607140e787030de209e4346837f08aa03bc2cd8593010602fc08889cc8177018c0e581cf002602d405d898f127603c404190fd1b72134a078c93b00121c3c4b0803701c604d205dc0630026072c0e780b50e060d0c44f80bb010643f406ec4d30292037205dc063002628cc0f48343113e03c2031c01300121c3c05a8063025e00dc0a9816f049206c410c8217010601dc18f905b017605540dd83371e7e037c0ed40bb80ee0024387818f006e04bc0a989eb05ea055432f80bb037620b20d8c00902de063c01b83c1026b108c09a819d8c020c644f5416f8d121c340c786cd0d1200244bc83c10846061a0a9c1750de206c43464063816a004c0ce803700c6054c0b782190106428c00481ef0b5221620b7c153006e05ba0a9c0090e1e27ac0aa86cf0d9a06ec0e3815328be05b2031c0b50012004c387819d027a063c12480370e061bc409d81e5042e020c03b809906ee469c03181dba08e21620aac0ff0ec9018e03181548133020c10b82db006e164c80581db01324ff435692f483cb02d4004819d006e038ca218b2501e302d401b800901c6510c009813d01e20e3c59c40f1806e0024a21870f01e200447368a0324723b4a0f0c0e3084506760098689016a00dc004897901c6063c211819d0e1a1b340c3c379030d067605a8037002625e444f813d25ca006404284c101fe06720b7c0e3026905560aa816f070e04249e241df82c6054a0eec6cf05ee1c320a6c14d1cd1) (ReplayFast.packedGroup 6 0x2d8423887f10f86401c06a40fb80e2032c76a840b1cd602b46ea80fb1e9a062c08740fb819602840388ffd1cd602b46ea817b07ea15d476a840b09d22a346a08afd01f60624087c02f074230a207dc6eb0aea4f4c07d93cd097e074207dcae9035d030610b857502ca13a495f93731252066452f40a180d601c40508fdb01824b6c76240c19f923f442a892e71a6615ec06040c38476018a060cdbf00223efc68d821501824b0c0618b93103e00b466d879f204e3c5c3df81311e8d028603580a108b63fcc07d8f5b1bb903ee0568e72814301c4087855107fa032c088947b014203ec6b8839f24d6208441186bb0f4a437494d8e93089e04969cc8d0281f703ec092412980022232092c5511bd200bc1cf870b244e46741af8f5121ba044c227945b1e6903ee2bd855107fa3d6c008839d24b203c441086bb21ba08346c3813315c2046c3dd87c520ca21c46368c53097612bc61f8c4b08a203ec24440a18aa202840614111815a01c408781030aa20ec4078857b1d01043e03880cb1daa39ac0568dd5021300bc082c235042a0e8404a40ed80223932035c105015a041403580ed25ba028c0088dcb1e421d64765410580d603b4081c0111cc1030e10f9223172501ae2ae806b1fda01ac54a846d082a0ea42b98045016a32442bf90992292134c0df851680d701ac0768d3300e239cc956881f204e15440538dfd0756340c740857b027a2b8465d8069068a030c6018e7f146e45aa061c05b203a25f424780c2814315ec7c5406b9a0602d4076807107fa01ac216881f1036209c42b8d33075239cc64885ab26a249bc240934309ae14a438a8e7f1d0202842bd93dc80d703b403885511ce500ce54c8b85075600cc03540ff82223082076ce6b015a01c47358dd50a96028c0ac817302c23b5479481451e990356835830681871bb43f840a1a4de4a9424786ec813f15d437f81048133066416e81de80ef040c0ae80848047008c09240719fee01dc04c8fd500e2378a04cce790b3e01ca03bc0ad1cf101c6065802f25863b7a035d09b00b61a5c80e811f00b6129c08482f528e5018e1248bc2804f018c025807b07de0d643a08009031a01dc38c80270e1e01c403480390bee0edc09e85910b2e0dac61d8ae5096e12846358c4f057e48ec3e08813074a02841b984b8804f012c0a380090e82018c03d818d009601ac39e939701d60a5c14e828f004e087405380af028101ae03b871900c601ec0c6804b07de01c401c83b706d612dc035407780c601ec0c6804b00123df2038c21f015e2ea2031c063009601ec23680d5028d018e004804b00c61c6404c807b0a661d0407f40638012012c0bf8e6d001234e43a0809e809701ec061804b038e152a025c0c3002200243a080770e1e01ec1f7807101da1c640e381cd03762cfc5728b5901f2063403190b1009619ac635822317d1018e00487410e1e073c03d83ef031a087c02593cf00c503b603880cd80123922038c0c3002200243a080770e1e1b6c03d83ef0e0e1bc40c680710e32012c63581cf038e07340dd816d182a2b945ac80f904462fa41298257179a018c0fe870880e3004402a83ef001203b4094807102020edc35686ab27fa34aa038c0b51cc6043c030841b075201c41c3904509420da2061c0090e82155402a80990e32030c04fc009014602b4009821f013d030e004807b0aaa01dc3a0870f01321c5c38c8e4900aa1d0437880cd0d4e030c080c6b322ae17da066cc5302aa0bfc17e82f30372072c5948be317d62d5c57080cd056219f413840c3818625e404fc5ad172501de004855500ee1c6404c80110202027c03d800902760fbc3a08ceb00d505065bb8ba50ea22e9a04fc07b07de1d04004818d009601ac9cb930f249e027c76e8e3e82030044004855500ee1c6404c83fd00f60fbc3a0818d009601ac39e906b297a4e5c1478603038e0c1c846912f071e10bc413808190ae10da03bc00900f61554040807702024a840048f5c827712dc260907082030024724808180f60d5c040807b0aaa00242b98076810300442aa805500f60fbc3a08009004e022403b8e63075249bc20d84ab01ba01aa03bc3ef0e82315404c80810e861c540dc8c5300ee20dca7884af0b2e0da204cc741013101ae0e78c12809703ac13984c5096e130408084ab17d22b946238c3b25de313c5d4806b0095040625b84c106d102063a08081020104a609d85bd1ce903b61f7804308ea44b40ba813301da427469581288277384c73a815b1c4d04d62d59368824300bc1cf8fa881e7208467240f1873a308206ed4bd0e6e1b4c17840a9904e207c42b881b0151032620d80610e320ff42aa881f0192184c40d82310b563b74903838c8133315c9cb870f010303aca91407b810201ec078809900f602040048073014650dc7298521005e0e7c7d4858b04c9026603d808101e2020406e807b01e6028c0048e7b1ce2155ca1b809909aa43cc70791af073e1482079c0a31ca5037603d808101ba03c60518e6881bb01ec0408009014639c471194371ca639ec2ab84d901330d342f3839d232901ee03d80dd013218aa03dc0f1069a01ec04c80810146387c26e80c481e3026404080a31c9d037604c807b0102028c7338e4f01b7135c1a680c58812072204cc07b0e8200242aa80c501324c3c2b980da8193106c03085550812))) (q (ReplayFast.packedGroup 6 0xcc6fe840105163842010c34500b610642e2803716ba0ec44be80d701c64b1c8f7848f092e4dcc30e8020804f2d7420c83b1258e187430f8026806b02a40198035002604bc06f800902ea018c08892ab0af603640e84035815205d409780350066004c5ae8e3708aa4d5c0318649017e0d142bd81d10206038c8b483b1083225f406b82190dca223c98080c3258d037e503806281b332f48b488b5020d030e39680208153340c004812f006a00cc009806900c61d0407d80e30762083c652839d24b2209c40f87d7204e09246f8823504b248bc51b8aca814324a43c14033815a004c019874100c71934004864a8067393c053834d1cd6002409e8e6f1cce37dc736857b0476103406191691cd2051c26b8e31140e39046fb814d0142025a010c57b0dda008435a867305be0cdc0d68308804f016c1d8901d0d5a125c48d89290af6123c20c904b12fa1bb401086b50d7219cc06f821d05be0f0419b8cf9035a0c1a009c0a91fda009c054803300c60fbc5c285970012004c3a083ab295602b401c916901c6012c4c8879127fa1284738855701fd009e05480630066004c7f690df22d2009a054c0630066004c8b4807a8133078c1bc407da1fa0e3c16240638066018c16d807d015a044203ec03300c60b6c34c4027804e3de2031c033002601ec031807d002202b49238e3e80fb004c019807b02e2018e03e80a7002202b46fa80330012004c03d80a700fa00440568e63023a08ec2b5806280fb02b40538df7006602b40538009013201f47274099806602b4009807b001243a47338e5b1cda387c4ed84d9050d00ce0788fed002603dc078813b1a6602b471b83ab014e45a40a08e731bfa04ac73c842d103e206c05480ad22d239e40538dfd0072038c10c83ab00b6407406c8481091e337c0c58e25011632f46818099079600ca054c0a91cfd05062ab8555200104ee056810301ed04ae20083fd1bf503c60568e5501ee004c06580111bfa39842009169076239e42aa839d24b203c4410857303761aec7398b5321ba062c7088cbd1c4902a611d80a88223004471740f7815a39aa009c0ad01ee004c088916902d1044600980f70222015409583b707de00e41b685912a5615b409e9301219e1c9c374877f0f0a12940dc85468257004c8b480f7022200240088e4d0026029c652812b1c124d34908844f08ae4a1c72e412b81ee04440088e2f140e38fa091c343067e0aa2088c01301ee00448b48e60821f0e1c964834a81ef02b40098e6f0ada39ac6558ca9028e1bf41a287850e4e04040098e6b014e45a4061cdf71cb6002473686a3140501ae0a18a1e802702b4009402988023b82009c00700260b6c71d83b707de42c40538fed027a00242bd93010052108c035805500221a7c72e8df51c12397c7318e1d017b08ec75d406b87de42c47f680091bee32a4736823b0d3e0532014c3b7027a15ec98085f70b2e164435983ef28e6016c3c892c707aa0f5c9ad80f70ce5004e01480071986004c71d40298052001c0358055027a15ec00480c3017a04ac087844f1c7a0024a1b858b073a140c1ae40c380d615ec00480a70222394472b8e53018637ca088c3b10222048ca1b813b1ce20a2c707413b87620e740788551027637e2061c5510185048e1d880a7197a048c7288e571ca6386c1ba8df2824750dc08881231bf60e7409dc23b1b61048e07892590aa2207c6fc8e21204e4472088ce7b1cea1544078410f8df60fcc1d893010a26134c1e983df09ca1ad4963857f064101ae2bd805b001239a47278e6d08120d340a383450dfa01ac3c28e670e2a135c2f39333086d041e1a2857b027a0f045038175014e32f410e889b03a100a608381690051041e01480ed000e00a407d86fd0af60d14004878520d604f405e81070612058c9a680111c12397472f93b11c39041e37e834502ea0c2207dc0111c7d00a600380291a7a3dfc009c0a7002500a609e80090052051c05ec3f30af62bf41a2817d09ce4f7ca154029805202f407d8fc71f723f147a28f11014e408c76040fb8012029c03e40bd8af600240a3834502c61bf43c2906b061102161c9916480fb4d347368e5b1bee399c8b28e0a805332ac0148175028d00a6014857b027a34fc05380350012051c1a286fd140e07443c288b523620cd477686670bda4ae40d586030546041c0eb4029995601f42bd813d10521ed405e8035284a022c00480fb0372065486082c709763bb4154808503f600a207dc829017a057c0a7907f27a20b9a06bc05b0e0903560ba938481830ea40ba914d008604cc2618475126e0f1c1b784d3002e4264825406ba2a201ac04f402382ea04bc2bd83b708ea24cc48e8023099502860c493d080d747f41e383d315f9001e03580a1000e3f6c72a8d03030a3f2469980ad0aea45441a2809f25a6035c06a8fbe800f032c00380a10b92024e0678eaa800f03ec00380a101260304067d14b1a0503067ad8da081273d6c6ae4007800e032c0568dfc800f01c405080fb1a66043c0568e8107fa02b40818575006e01a409e83b101c64c0410c80c1022204ec1ce9259103e409c049916b00a2001c6a28adb16a6048c0d681b929122c745f88bbb019e0adc189811b047224f209dc0ad03163892088c3b10aea04f4980805b12fa407406c848f06821bdc13e410f815a38da06ac6ff07ea) (q (ReplayFast.packedGroup 6 0x3340268425001250dc383802f073e316a06ad343009a015421280d4819b028c06640d58012041a066c0cd00970134017839f084a0ffc09091f30b16113c02580d5134202d206ac04d01aa52740258ce31d3d03560258ce31be1012e1ff81210b1601341cf802f23e6113c025817d2835012e030841b073e46ec4138857104200bc1ff91f3089e01342128009069a179c9a888150b5613541c691910926192c025404d884a002402680ef022a0544669803d1f061b9c212800901a90456077804d19c604546fc8cd3007a3a9a08ac3ff073e00bc8f98ce301de013422b81150dce334c01e8e86822b0e7c1ff802f23e6115c22791bb1042338c077804d069a37ac08a9319087637b208acce3009a37ba077c04d084a002402b8153084a00241cf80cd1a123af491390dd1e1503561cf8ead1dfe489c86e4057805e0e7c1ff8ce323e6015c22b8eb680af37c46848e88809b1094004804d029e028c017804d029a0e7c21280091c7203547098457262a015c0ec40d5884a03ba02bd4370a9e155c0d18e830dfa04f2026c0a302ba0e7c8dd88210d7600bc0a6815f01aa38341cf802f07fe47cc6568cb12376208c3d2882710ae048440f834d00ae39c42c68ac1142e045408b804d09b611643c9871d086d057e719815d873e46ec413885707fe207c410802f23e6053420d834d08ae057437383f702be51d42f39351228e461c2d5938d1de1057e1cf802f07fe47cc22b91bb104e215c40f841b069a4d448a385ab271a3bf20aec39f005e46ec41086bb029a057406a839f005e0ffc8f98457104e215c40f80572972383a0aec39f07fe46ec40f882710ae015ca5c8e34829b053405180cd884a03320a6c0a31c860e7c8dd881f029a52e403941539eb63b6a0a8c02f084a00249618dfe829f028c73a414d873e46ec413885707fe015a0a4c1fd09c103be20d800902ea04cc13c939d069e03bc3c885b2828b0e3c2c193048277138c1f98101209250cc238813a827b107c0048493293240bc9c68547079608245aa813c8287109473281971c3a179ca71413da016189c301406b87ea05ec45191db0d2615942718087083a0c5c4c5806b06c904ee6188e4a8273202c8fa410f893213fa03cc079021d04c60be9140825f00446e5407d8bce500a033c03f07e210641d4807d10aa4f94033412b805a3bda08ec02d1df5041e1f9841b0112138c24182f10bd6157c24989c5250e2e42080c55f24f503fe1ff900281ef11b454a83a9082a3b1c2b980f18b22165c23683ef038246f48ab40e3808a493484d84a306d9037e413885700ad0366031861d0d724bfa06bc3ef0bda434430d40c3850604c2060c0111b99019e84d859d023d0196033806480b7183c02d40bfa55a207c002d027047e00148a34079a7ca01e2054c3ef251901e61f7859700f101f61d483fa80cb0ea420b8851092615ac85693e50016019480585bf06da199c1e5902f0a86069439c93eb025a250203bc3ef075201da03cd115027101de20b93e500f1012e212822f009601ca033c41d00ce0ea49f240678752246c20c856b092642b433c85b7025a019c52b4075841e4e7202dc3a910a221548568065201500e61d4907110aa0fc404390ad08ba51f2019ce9b00123a62018cecd00123b2a013c56b205d008e8cb85108043182c37e8062802700c47f680210046004c031803300620edc01390fd00f9009e01091690275008601380310756016c01180330026018c1a280390af6038c01080090dfa437ca5585f700ee1e4405f83048043004c031803300421922013c13b0012008c013801300c600c4056803916ba04f405383b70af64c04211952b0d3e113c0088e5f1cba01d435f4023804645a401891310275008e019801300c600c41db857b004644bc060407d8ada1bf41a2803916ba04f41db9301020254ac3938783094a33e42a381ad0619009e0098031015a01f472d80a90c92437c71840218042009a05fd06b141e4ff203ec0a7006202b40548e6d0b62004c3248df700fa38c2054c0ad001239aa04bd2c50b86173c96a82a3218500d62a882b8806700c4056926705b638aa018c031015a025c019801300c602a432480351c7902a604b800925d1025e05380a9006600c4056801300c6025c01a86490042040a04bc01300c61d040548033006e02b405f80c3194a09246f8823500d204f41d880e3041e0e7492c8acb104e207c3eb902704b228dc04b40c38012340a05fc0a9015a03ea054c031015a00cc0098063028e39ac01ac009006900a61fe8028806b0fcc37d857516ba491c9558afd246a41ac27384e526261e0c35392b6806702b47168031015a004c0538e310066018c32486fb1bde38e41ce8ce5054e208471580010d761aba019c0091c6d00c605680a7006239440098033006237cc01a8e5700c608ec0088e4d027a15ec8b48e53255a4aec40f8e1b204e45ac0c493d11c7900d601880091ca900c60548035006638340098df9027a100405f8e750476004472e91691ce200c41d88cad19620d34031857b073a49646949211103e16342c7844f08a6409c26d84d322d61fcc3b0876d0492221c5e08bb712fe2efa05fc0091ce502a601a803301520024652801300c602fc061828b1bd5030e652828b1c2608ec1ce9169076215ec70782490aa22eda05fc0111c124d3440840a9806a) (ReplayFast.packedGroup 6 0xce028949b0056014402b8055075244b403b83a3084a002442a821f042a00fc6698b830c9617d42bd85af0a96012c0ac81bf0065015e363802b81460144015944900e500ae02880610056016402b841b2686015421283a9192249bc952891b091e020c11088c105920294031857b01250296212800702820e8c61081c30c5a4aca041c051075249bc24784970056246c9528c9100ae01649a18055084a020c00380630c3e15ec4948edd03420294049c0d91a05020e1d4814107460854389407380b238da015c05900ae014401594491c6d00ae2128649000e03fc0a0802b085901660288055084a002402c803f00e5016602884250012015402c8079808a01ca02cc05100aa016407b8e3280b3087c10a805700a21094004806108364d0c02a83a9192249bc247805909420e8c5be85511c6901ce1d4926f091e44b41f780610836022403c836c80b30fbc04480a906d2423c959915706322bc202bcf5f00a30164000805100ae4ba401e8cd3000210940048f970002144440f90271d6a3ac202cc0a300af109405a80011caa000421280091cae015c1d18001046e0ffc030841b1ca608548dd882701921f5c42b8e5904b24d4421b83390b561c5471e8c91071a1bf4254937e80af0ffc030930501be10aa028c00100a238b47b48001084a002407a8ea1009249243d687a5142e3424095405181460004716404d9f024ab47c3404b8096013408e94ff1f05013602480c3054e3cea025cf891dfa00d601694fe80671094004802921920a147548ea7006a15445b48ac701a23a22015ce79084a192473f80c9000d00060258001006600ac0678da0800300ac0198ddd00960e74026802b000200cc6f192ad103e409c2008da1025200ac019804d0002378c95688210d7643746c384011f5247cc2c5844f270e340a000c39d006600ac02680111b9600046f38c85190210042b58493272a19e409692591b42208440f86bb204e43746c38173098e113c094835e809b00ac26f8033805e4b0c0158425019600041ac803308b6024c6fe404b80561094a3d4033884a032c0088031073e00cca028edf1f6a208435d929b21ba113c749813328b637f2019c42501963b8c0088031073e00cc0258edf1f6a15444108823275e1aec3d28e93253637f422781251d55012e21280cb199a34cc28f8dfd0ad6124c9ca8679025a3aac10a804b22420f2c85f902f1dca018c0c4819f0aae2e4c3e682a918962b8416191e917c5012e0bc8d02800300ac0268425019635c4025844f073a0002025c04d0056015c6c8805124ca012a02bc04d005610940658d7104760ffc1a680571bc61374720911a80af012c02883f5009a00ac21280cb0022372c20b808709c60bc46b8860f23b6113c0a2800187fe0a9c00091f280a300ac026834d1bba01440418de280a3013401580111b9650141ce804d005610940658d910a3e00446e58d7118fe320c1ff860f069a46ec15388210002014435d91871f5247cc86e85e30bca1a142288d8700b2194c09984930f8a192408d8ade809b012c015839f005e0ffc8f991bb1042109440f8ce3089e032c1ac804d08b6476c76f805724ca3a6202bc34d265d0136227834d08ae3a4c099945b08763a62025c02b1aba338c21285c880571094004804b0056030402680730176015a039c011009600ac026805707ee01cc6c694751b3101ce02580110056371c02680570dce35fc1fb842500124cfc26c815b051203ca02bc02b0022012c6aa404d802200ac0258da88057012c01584250012013403983f700ae51d46d140578056012c21280091b26015c01584250012012c039804d2296368a02bc02b00961094004804d00e61b9c6c480571ae610041fb8ddf02b61364144925a80e700ac2128009009636ca015c04d005601cc05dc39d07b63392039c04d005605ec891804b1b2900ae015804d00e6012c6a38d9c80e7012c6d6802b809a01cc0158cd3007a02ec0258d9e80e700ac1a6808300e5015e051804c8057013402b804b1a8e367402b804d19a600ac0058d470dce0ffc025928b071e47cc22b8d7880af013402580a300ae0e3c856928b0b56011c1ff8d69206e4da43d840578096015c6d683ff0856208435d804b21ba35ea02bc04d009613f46ca404d884a0024026804b1abd01361ce804b009a015c9238d5b07fe46ec40f9027019a352411d82a7223600046a685a523e503368dd804b009a015c9238d5b07e60ffc0648d6122a22bf4295844f09ce07640c18d4e80af012c6a8404d8096356402680bb1ab501361ce804b069a35648dd882107fe1aec86e8d4b21d210fa025c04b009a00441cf84250012015c0668fa107a2028c9138ecc819b05ec8918011005e0e7c1ff812123e6162c22789a11ea9015e008802f073e1094004834d1cc60ffc8f9844f01f608cc8a892470286397a026c04d00960044017839f014603341ff8ce300ae47cc76486e708ae3a32066c04d009600441cf842500123b347f4922721ba3c8c27e8f7280af01340518056809b00440258e5d073e10940048e6307fe00bc8f984571c1204842c58e3f069e38ba025c42500120334077802901aa012c026839f02f6448c215881f204e241c75640ef81aa013402a842500120fcc043841709c60bc42f5848302f615945158b911316043a06ac0cd00960542066c0a301aa)))) (q (q (ReplayFast.packedGroup 6 0x47c1f48de5028638f20a8c06b008201d42bc80b30162104c0a8811f07d237940a1811f0bd235440178e3f292218e20a1c34f140e050a0a8c0b3016204cc73c8d5d081600bc10a83a12176062c7128f411539051e00480fa80eb00240a280c3020601ac009800901aa002406c83a100e905160098fa482030d3440e406b80d600241f4811f0af202c40928de5071e051c0a2806b0012104c08f85e91c0e39340168100828f05140358009016605720a2c06b02a205140a380090ace0fa408f8de5005e02c47048107820e29da0a3c06b028a0544024800907d2047c2b38ab91bca0e3c05881470012047c058856707d2379427192471c7e00242b3802f082604120a2c14502a200bc035800907d2104c08f85e90af202c40928de51c120e3c080414582a200bc024806b00120fa408f8579016204946f2838f028a051e0a383151cb9051e017815e828b00241f484130bd205140af8e5f1c3a102c0a3415f8012104c08f85e9020105460a8806b001202cc0588d4a82a301ac004811f0bd2054400483e90826047c2f480b30af202c46f281251ab235541c783b482a302cc0588f991aa101ae0358e5500d64baa083c7a1010f1074043815f07ba0592082c39b0c9d04067d18a7680d701ac08080b11c210406082806b02a202c401783a102020b4c7394101820202c473085610c7104160358151016200bc0828e7880d70544067816901f634cc083806b05a603220b4c151021201c2043c56708264a641c7815e80d715ac1fa817b00d6169c0434165871e44220afc56708262ae41e583cd00a6101c813880922e240a40c4823106f904061d6928b002a0f9ca07810109c60c420aec0b11aa505460a88153816602c46ae4151802603620a7c95504ae27fa0a6d465256d021e04383f5062d01d60b9802f270a201c3d38f5700ea485a0a3c2152265051604584e905e1050e0048413023e17a408a85050caa47120a0c02d1c0504f62f9836c825f1eac81b400588220012095d09b1569044ea5c87fe80eb044c03a40e38d5a038a08ec669023904a62029374813713ac04d4115822a471a093d039001104964a2800882434104004411f8c7e002208ec65f023d046e75a8050822f02cc009411587d20022057c3a11215000600080ae82230004218410f80023fea083c0011a69040e000814681ff000473640fb800239aa07bc0011a7103d60008d5681e7000470f40ef800239ba076c0011a75037e000855a81b300046ea40d580023dea068c0011fc1033e0008f28819b000473340c980023fca062c0011cd1030e0008fc88183000479540bf8002382a05ec0011ff102ee0008dd6815300047ff40a580023d3204bc0011e9d024e0008f38810700047a540798002363a03bc0011b8901ce0008e5a80b700047b1405780023de202ac0011efd01460008d9a809b00047bb404b80023be201ec0011c6100e60008f7c806b0004727403180023a92015c0011ad900a60008ed48047105c27182f080231b140c94003a98a000a000c001084a004a001c5490a8e13ac00140078c92001a001c4ed01c500060018023025e00440018023084a002499f8055000236dc6e68c7b005200ac2cd8e9721fa0e3c8dd82370bce209c42b86150b5600e2015c02300063662014c02300063552011c0110006109401480230746028c66e80308047004401180031cc100a600880030046040c288881f204e3ad40518eca804700a40118011000600ac01f949d0fca3d52015c001002252747b040298046000c01490190221008e21280090002004400180550056008c7e08d2b007e00d42cd8e97288600e60708038806b0044001842500123dcc011c02b006a008a01cd0cf0496434432586e9157d00d62128003024e00f400891bb103e409c75a80a319a63aca011c02b0022000c05180231d4500ae0018035005200ac87e838f1d2e113c2cd83ef0022015472e8ca71cbe43448be860c806b109400480110006398c014802b21fa0e3c74b804507de1094004801100060154a20818d0946329c70482150a2200b496088231bea1e94044841f2312285c2418047219e025c070402380463ad2015c003022100a6001800101d9001627782f08007000401580291b7e000ca2a8034800700040258029005635c46df80551bba00d402680391bc64ab440f80051bce0ea4a2c80671b0e36440ad8002800b012c014802b1bba00e46f192ad103e35c4200800480730004014802b1b7e00d4642805500a200e46f34051800200ac0148dbf00b600d2026c02b0052368201ac02900563572014c02b005200d4a4e9455009900a62128009009600ac02a80350052448c27e816100a2526c0008d6b1b8236ec6de8d7d017a362a028c03d19a601dc0008da6805300d40158029007e15f2014c04b084a002402a802b00a200a40008d6b1b8236ec05f8dbc80a301dc026403580560144a4d803480a300ac6a7404b8146012a026c0011b2d012e01580551aba00d46a78425001201e201ac0011aa500ae0288057007e2a540154033842a00d2015c051005600cc02b804b25ae013202cc4d7018901361d49071089e516402a8425199a3b6474983a3009a019c01c8e9909f63b7a026c2490c924dac771404b80a2015c019802b0752215483890b30afe42b47558401120e409c40f804c80670144019945500ad) (q (ReplayFast.packedGroup 6 0x523c2f38eb5010e030a003c007001e001401fc07109fa015a003c03f014a019c01f851f001a011c3d78841081a062c0698006808f08ec75a911b002601e201fc00f0dce040a007c103008e003411d803f019e02940078ebb00e100fe0bc8d470a96003c01f40478026011c006840d01b2003c2f38eb500e21ecc080859f0185011e6a3808d0b5e00fe00980570067003420685e70236021c02d400d80ce00e403380ff001a025c27c810e801b019c006803300ce03fc0b99123021d00ce0338038801b030405c815b001a02f407f80ad0f3602ea006c067001e03fa002c00f001a001403380ff006603cc87480bf280a02140394033801a003c002803f01ea45a40398053006500fe006800f000a0124019c06701fe10341a6823f0bce461c855401d882e4f949f5400f800a0074169800d00ce007400283a1001d007600e9405022e0034002834d00ce147c05d8083081a10ec033800d022e02ec11d840d003a124c20b856b0f56214c81b916b008e06241c692af0a8d007608b800d000a019c00e80bb00ee014c09780bb006601e404680d880671364880401d86b22e34169800f805e242c0608173021e448c01c400d81620034002802f015e0014006804900ce0e8410a8f0906c2115c71c858b1c260d3c724400d8166019c002834d001e50149d5800c801f357c29b8d54801b019c6af823b081a0eb485685ab0fd1001600e8033016602c40028d5d165e353a002c067003a00cc00283b3016202cc0838b5d00ca48f42b5809907ca520420884f7007e003c0c481a5036606e40d680b701a215040488bab2a12134c00680450d161604178409180ce023c2528249046a2d741f2948100ce13dc04887ab0f92035c597810b0cce191c3c186ed0632517c46740d79c2e42f470140d180ce023c26885430ec209243f1831d042204dc13788ce816f118c24684ca807f041c5ae83b32902019c276803e801f041c5ae80650ad60ecc04c80b10822019c2a4800f020e2d741d994810c8e1c9c01fc0b71c7208540a091551c5d003e0838b5d0ad60ecc04c80b10822019c597800f1c7100160838b5d0ad60ecc04c83e50822022c277819b01a20bc406b800480670074019856b00ce00fc07f80f701da043c01c8e9721fa166c89190d10946039c55f81ad0a8e1d6c031403f807e552403294fd00e500fe2a58179020500ce00e801301ea00fc06c8cd302050076019801d006a0fdc061412b809208ec9654033803a0fac1f48e54803b04ac094801d1c0e02cc6a9802d00ce395c20693c71d6a00cc72687b1071e04d4856412b816204a601a80c30076016a046c16111de149201dcd47020500760998eef003a00d401d81730119007620880b11942328c71e8e2d1caa05d413c801d0d1a120c95b411d93b61ec442b8128804715bc01140d389ae238a011c70701a5005694580150045042e1d980b6820f0f941d98ab880870ecc021410582164452041c07922d2020a068c463287d008e856928b28fe008a007c06921fa087c033808f0a8a123412480d7220608ec10a8930800b0f9455c8b5d00ca15e404c8411011647dc2778005091a125493e86d1016e191c8d180d1001e50c2068c3e5027902de022812b08c62eaa021c78b09c60f9c2368e9524a62eac725800d0d2216041b1403b808600ec01a406b8112081a033c06b00ce0ecc2bc812502a201ac03383b3008a2eac2318ab50b2a16741f28579082610f45ae80b1024a02cca408e1119763574339802d046a02dc73c806509da041473040b780d6019c1d98579024a520420980b11c2202cc6ae802d042a02dc1f2843d16ba3aec04a8e250736047473040b780ce01ac1d98579016e02c40928e36816f019c0358579076602c40928e951ce5026698081b326dd019e035800900ce026406740678012004c06c802d00d60024699806700ca0344009855901b1019e004806b00ce026696e80fa80cf002406780fb00ce002405280b900e201ac00980d9016e026406440b782f6152a05ac0130169019e0358009016e34cc07d80d100ce035205bc06b291e002407d80cf015a158c06c409982b61e6a043c7b3020101d661580de80d701ac0998075082615e40a18eef010e0eb49f28a57215a16dc23b8099079613b4a528b5d0ce502661d6928b0016005c099857909261344481940b035a2202043c09900ea050c2bc80b3016202dc08f8125071e09540838d4f005e485c3d080871c5d041e03a80b1013238b205bc07502a202660a180750af201ac0998099023e190405b83ad0926295c856928b09a21f8c23b8a5304e644aa05bc099023e340c03a8099023e01ac0a18579016602c42098d5d1caa04cc22a80b7248a113c91e834d005e39841ca822906be1ffc4048a6f0902101c8139029045a1f9a04cc06b0082050c03a8579016604cc1df8099075a124c52b90ad024a4a2c33c84d108ee294c13393eb05a2284a04cc14300ea15e41df806b016602c42098107013235440a9802f1c79054e05880b31aa238fc2bc8125071e021c3d0892c813301040ba8279069e350c08a89f30131041e03a81430162395405881531cc200bc083414380ea02c40a18e2d028601d405980b104aa15e4209815d0bd2047c1f481251bca0e3c6a7802f242e1e84a488e2e82bb050c03a8151816238da0a1c0750af201ac05881511caa) (ReplayFast.packedGroup 6 0xa340828b5d0f1100ee00b803b014611dc0538003001a00c407f803500e603f49e34033800600ca01dc493003d000e00b801f0062128c87e8473092611040d1856d26de107c69980030e4e1cbc071909b0ce60f349c993c10b860a442704017834615b49b7841f002e3a5c04d8d3300061c9c92683f101f5005e0518017006f032c01a4017a50e029c01b8061002e007c240856d006200fc01a800d0076033201fc1a309de069c0ab8a8913f500ee07f80f300e6101426c8395220204e201bc0370062028c01a80cb01364eb40d1856d26de107c01f83cb298a468c393803b048d00fe00f8031014600d406584950926026c9d681a30ada4dbc04480210076091c19985c301c219cc35a86f5014100ee10480e10ce61ad408c8102803f068c2b6936f0062029c20f91f7235215142a383cb09da13ac397801f0072493401d80a3275a02ac01f80410222091c104838d171a0eec26584c9037e527c58e403f834615b420f80a726de15141e585470e5e007c8fb803909d613b4926803b01564eb4044803f05460a441048203071a031c09983e2807f00c40d1856d083e4dbc2a3872f003e00e401d8247275900ee00b800b00be0174035812d11ed00e605580378146552200fc56d0346107c2a284eb2352022401b801f0cba0c6c022804108fd007e01881a30ada00dc05580a7275a028c20f854509d613b41e588df26de040c00f947b006a426c8678f5f27824e4a00fd2b7003d00de2b681a3083e15141e580a3001613ac27688df26de029c055803701f6053400f40378156040a019c0cb014600d2018c0a30156051a015c0ab001e0132014c0ab01620012010c41f0905007e0108606803b028c007c0b1005200ec01840058086003c0288127001e01442f480b508260fa401c802b0092164c2cc801f001e014408f8115007202d41f4800f00a2104c01b85e9023e01b4002812105e2079c0a780e901390016002805b003a011c02b84d90b161b6c0198065007201b4024802b0d9a4adc223803f04f2015201fc039016a003c0288413006e17a408f81e70032074c1028951075a407201bc00f00a202d4209811f0bd219941f48b630296049a019c15b0715007605a8b2f0071003e05a8039165e011c307800500b600ac007804d074200cc02983ad01ca012c10a8249046e2d6c3cf80db007e159c249951b003900ce0078a4b0099003e05a8039165e011c01b83b9001e014c2d883930c1e00e411b824928862ee2007c0b50072001402d8b2f008e0d348b480e5007e01640254005808602d4059804d007202d400280511d2a011c1d083e70066190c025804f00a6103c00783ad007e1c64124823712de03745e0404f800a292c0284033800a014405a940f1496014a002c4f7007202d4034805300de01341cd804f1d2a011c0178a770f42010c40480330b562d941bd840309021e3c01f8611000900ce01c80b5008601241f3802b01c200cc02a406f816a15bc1dc8125008501a605a940f023e010a033c089084d0016002822480cb00146f5405b800a37e202bc0051bd901560028df080a700146fa4051800a37fa026c0051a91012e0028e00809300146454047800a37ca021c0051bf900fe0028dfa806300140184039800a37ba015c005191100a6002802880471b5c984400d801a03d200ac569034604cc901400d800a028c0154005802a003401180fb000a03248a58102806715cc2e840238076051200ac00d016200540028e731d2a39540338e7f29d602cc6ae4015800a2cbc00a8e5100ce001473a94eb0166356200ac0b3002a15bc1f48c7118de35442e8801b8cda19642c9943a802b2cbc03380151cae0e8401783e90092019c10a806f0f42409c11a8915012a398c0078e7a802b01a459785e7002a53ac5258e5300a603947264015965e019c1f4800f29d6292c726400f875a0052006c005001a003c00d8e3300ce010c71c8e2d004653ac6a7402380ce38e48b4811d1c5d006e058800f801a035401e8005009a157c1e48102801b00140068067007a00e406a8057009a15cc0bd80ad00a2046c3d888570302012c007809309d228ac03e8054801f0fd405c81031f6e1c1c16b8519021a4c4a006c0b11c6e0014719808f001a008c03f400d8166353c0a080671c720014719856f192e0854485915529d60e3c7178e2d082a006c24780f0800f0e840074005800a02c40034005800e02cc002800d00ce39fc6ae94eb1ca90016002800d1aba001c01983e5081e019c73f8eb50f621f5c11d808b197232ec10a8259067238dc08583191a06058c1708308806700340338e7f000e5204708802d278e3982002c00d1aba001ca408e1109ee389405c81b7000a1e6c73c400d80ce003400281171ab600340028033000e53ac7298b2f1c69003601f8007008e2cbc08b80330bce135c029834d29d600346b040539cb2354c38c812a807f001c0238b2f022e00cc072803f1c9a292c6a94047800e045c019808f0476011c321821f04aa09245af4047800e15e408b851f006638ec38c8553043e09545cc80eb0e1e4e5c5ca8b970ea22dd201fc11709ae00cc00380e5247a0d342068e41206d00ce00380331cae2cbc71c4033800a39ec08b81091abd003ea5c8522801b10342f3933300f9001e0a28007001e004c002803f001a059c891948f00650036006840d01b2))) (q (ReplayFast.packedGroup 5 0x64008800500c60fcc37d8575000a2d74081803d27722bf400a800a80330064016802900050066002811f0052003e07f93c700e50016014800f0032007400080ef000a00f2007c00900321c1c1f9801b0002027c8a88afd0aea12fc2738785001e1cfa00dc345003300a40814017803a00a407d400d822e003200ac6610035003e0078428800702fc0018013803a03ea001c01d002a000c89680728007007401e8003248a040a001c44f003a000c009800d0002002401a80ff018a033401783a102260d7a001c003002a00740394003803a23ac23880350006002409d8177296a018c03d80ee802b005c09480150986040a00bc013001a0d64001802f002e000c00a8a070205005e0048013001a0004031807b278e02a200ac01d0079000e065800280234d0c001400f8342000a006c02b0019002e6c186972625001629c807a8007003c00240018002001400780018156028c001800b002e00c4053800d00021c540d1803501fe01cc1ca8405069a179c21b88530d7644048c390dd09aa03cc85380be800700c4000800303460042005c41f0002002c368808909da440c05180fa801700c47af80010146026c2b580030d5200e40d1841f01121ce414e81a90016006400f801507de03ea00ac5c3002a17e407d4015802a0dc200fc3cd11be038c01e401780021aa40018031083e022400b801f09c6477436887390352002c1f684e3083e02248ee80390006026c2368e4b020a0dc40988e9c802f005c00fc0a30199005e00087150062029c05188f301fe03d401a8481002e01cc2028395266a020440740178002000c018808900c206a4065873907e60082008c06103521ce427680268003000c03180a7002e00040084017814615ac86a84ed0346151c04d94c50072038c01b856b21aa068ca62803907ba4dbc0f186068023068c2b58547092a124c00f8159002e004414e8023096212cc012402382b2068c2b58547092a4dbc01c95270246040a008c01f006626d40d1856b0a8e12540ac8017034e43549b78039083e147c2708023014604440998ac9168e2ea45b780f9002100ce0ac856b027e549c1a18102802f068c2b5936f0072029c20f821b002e04fc1649526803f26d40d1856b0a8e125486a84ed034e4dbc05380390006107c28f801f0436005c16882c901460554077401f968e2e4c57c8ba9003e2e9c9678b6b0066037c03a884716de2a046789311051e227c5d240338e921d345d28b770d122ed200fc74512fe48c406f401782920aa200ac589219d000e05180ab007a02ac019801f002e000c01d8441094a00fc23f8015020500fe0d1856d26de138c1f986fb00ce) (q (ReplayFast.packedGroup 1 0xf2001c005002600740018009001a00b400780ff0002031406683a9000e00d2005c005003a00d400480ff019a03140038002800b005c00e800d0052) (ReplayFast.packedGroup 0 0xa4009801d001a0004001800b21fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40158 : (runProg 6 (evenMask 217) (s40158,get4 s40158 0) p40158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h52 h56 h72 h80 h85 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7834 u54 54),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R Z4540 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1962 37),Z5732,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2796,(R Z6900 u6 6),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z185 72),Z3880,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1356,Z4666,Z1356,Z1356⟩,⟨Z2170,(R Z6018 u54 54),Z2170,Z2170⟩,⟨(R u57 Z2952 57),(R (R Z7035 u6 6) u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4200,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1545,Z5105,Z1545,Z1545⟩,⟨(R Z2350 u38 38),(R Z6516 u30 30),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R Z7238 u30 30),Z3201,Z3201⟩⟩,⟨⟨Z715,Z4402,Z715,Z715⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u121 Z2519 121),Z6756,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3312,(R (R Z7554 u18 18) u54 54),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4572,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z2000 101),(R Z5770 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2840,(R Z6926 u6 6),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z380 72),Z4080,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1389 91),Z4698,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2250 108),(R Z6062 u6 6),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7085 u18 18),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4238 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1572 27),Z5155,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2388,Z6564,Z2388,Z2388⟩,⟨Z3233,(R Z7262 u54 54),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z758 80),Z4442,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u52 Z1834 52),(R Z5408 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2589 u116 116),(R (R Z6803 u18 18) u54 54),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,(R Z7703 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z5799,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2893,(R (R Z6984 u6 6) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2266 108),(R Z6096 u6 6),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3110 57),Z7129,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4278,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u80 Z1642 80),Z5190,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2427,Z6665,Z2427,Z2427⟩,⟨Z3264,(R Z7348 u30 30),Z3264,Z3264⟩⟩,⟨⟨(R u80 Z815 80),Z4474,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1883 37),Z5550,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2644 u116 116),Z6846,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3436,Z7739,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3840,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4636 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2144 108),Z5854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2936 121),(R (R Z7006 u6 6) u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,⟨Z1483,(R Z5038 u56 56),Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z6262,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3180 u30 30) u54 54),Z7165,(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨(R u80 Z699 80),Z4310,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1735 u38 38),Z5337,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2463,(R Z6730 u6 6),Z2463,Z2463⟩,⟨Z3295,(R Z7522 u18 18),Z3295,Z3295⟩⟩,⟨⟨Z924,Z4508,Z924,Z924⟩,⟨(R u101 Z1903 101),(R Z5621 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2700,Z6873,Z2700,Z2700⟩,⟨Z3570,(R Z7773 u54 54),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z980 91),Z4548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z5737,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2803 u86 86),(R Z6908 u6 6),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3885,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1372 27),Z4674,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2194 u44 44),(R Z6030 u6 6),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7042 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1550 u86 86),(R Z5123 u56 56),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2358,(R Z6532 u30 30),Z2358,Z2358⟩,⟨Z3205,(R (R Z7245 u30 30) u54 54),Z3205,Z3205⟩⟩,⟨⟨Z724,Z4412,Z724,Z724⟩,⟨Z1814,Z5383,Z1814,Z1814⟩,⟨Z2537,Z6762,Z2537,Z2537⟩,⟨Z3316,(R Z7559 u18 18),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z4580,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5774,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2847,(R Z6931 u6 6),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z386 72),Z4090,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1393 91),Z4706,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2254 108),(R Z6070 u6 6),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7090 u18 18),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4246,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1586 91),(R Z5174 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2403,Z6593,Z2403,Z2403⟩,⟨Z3241,(R Z7269 u54 54),Z3241,Z3241⟩⟩,⟨⟨Z770,Z4450,Z770,Z770⟩,⟨(R u108 Z1846 108),(R Z5414 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2593 u116 116),(R Z6830 u30 30),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3382,(R Z7711 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4612,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z5814,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z6990 u6 6) u30 30),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,⟨(R u91 Z1425 91),(R Z4948 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2270 108),Z6138,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),Z7139,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4286,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1654 u88 88),Z5237,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2432,(R Z6713 u6 6),Z2432,Z2432⟩,⟨Z3270,Z7362,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z819 80),Z4482,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1890 101),Z5571,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u52 Z2650 52),Z6851,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3443,(R Z7745 u54 54),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4644,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2150,(R Z5869 u56 56),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R Z7011 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z505,Z4172,Z505,Z505⟩,⟨Z1496,Z5066,Z1496,Z1496⟩,⟨(R u101 Z2311 101),(R Z6362 u18 18),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3186,(R Z7174 u18 18),Z3186,Z3186⟩⟩,⟨⟨Z703,Z4374,Z703,Z703⟩,⟨Z1759,Z5345,Z1759,Z1759⟩,⟨(R u108 Z2467 108),(R Z6737 u30 30),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3299,(R (R Z7528 u18 18) u54 54),Z3299,Z3299⟩⟩,⟨⟨(R Z931 u86 86),Z4516,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1934 101),(R Z5649 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2729 101),(R Z6882 u54 54),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3578,Z7785,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z999 52),Z4556,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1986 101),(R Z5747 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2824,(R (R Z6914 u6 6) u54 54),Z2824,Z2824⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4052,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),Z4682,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2200 108),(R Z6038 u6 6),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),Z7047,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,Z4220,Z560,Z560⟩,⟨(R u27 Z1554 27),Z5145,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2374,Z6538,Z2374,Z2374⟩,⟨Z3209,Z7249,Z3209,Z3209⟩⟩,⟨⟨(R Z745 u16 16),Z4422,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1819,(R Z5393 u56 56),Z1819,Z1819⟩,⟨Z2573,(R Z6776 u54 54),Z2573,Z2573⟩,⟨Z3321,(R Z7691 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z4588,Z1148,Z1148⟩,⟨(R u72 Z2044 72),(R Z5779 u56 56),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2853,(R (R Z6951 u6 6) u18 18),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4098,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1397 27),(R Z4714 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2258 108),(R Z6079 u6 6),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u52 Z3070 52),(R Z7118 u30 30),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u80 Z603 80),Z4258,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1596 91),Z5178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2409,Z6610,Z2409,Z2409⟩,⟨Z3251,(R Z7280 u54 54),Z3251,Z3251⟩⟩,⟨⟨(R u80 Z807 80),Z4458,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u108 Z1853 108),Z5535,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2600 52),(R (R Z6836 u30 30) u54 54),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3388,(R (R Z7724 u30 30) u54 54),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u22 Z1202 22) 24),Z4620,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2122,(R Z5843 u56 56),Z2122,Z2122⟩,⟨(R u57 Z2917 57),(R Z6995 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z475,Z4140,Z475,Z475⟩,⟨(R u91 Z1429 91),Z5002,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2274 108),Z6170,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),Z7146,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z666,Z4294,Z666,Z666⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5270,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2437,(R (R Z6720 u6 6) u30 30),Z2437,Z2437⟩,⟨Z3277,(R Z7396 u54 54),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z826 80),Z4490,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 Z1894 101),Z5585,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2657 52),Z6857,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3460,(R Z7756 u54 54),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3864,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1330 u30 30),Z4652,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2156 108),(R Z5956 u6 6),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2944 121),(R Z7022 u6 6),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z509,Z4180,Z509,Z509⟩,⟨Z1529,Z5079,Z1529,Z1529⟩,⟨(R u101 Z2320 101),(R Z6382 u18 18),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z7183,Z3193,Z3193⟩⟩,⟨⟨Z707,Z4384,Z707,Z707⟩,⟨Z1763,Z5362,Z1763,Z1763⟩,⟨(R u108 Z2473 108),(R Z6745 u54 54),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3303,(R Z7534 u18 18),Z3303,Z3303⟩⟩,⟨⟨(R Z935 u86 86),Z4524,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1938 101),(R Z5713 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u101 Z2740 101),(R (R Z6890 u6 6) u30 30),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3595,Z7803,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z4564,Z1029,Z1029⟩,⟨(R u101 Z1996 101),Z5751,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2831 u56 56),(R (R Z6921 u6 6) u30 30),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z326 u5 5),Z4072,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1384 91),Z4690,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,(R (R Z6047 u6 6) u18 18),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R Z7065 u54 54),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4230,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1565 27),Z5151,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2379,(R Z6558 u54 54),Z2379,Z2379⟩,⟨Z3219,Z7255,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z753 80),Z4430,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1825,Z5402,Z1825,Z1825⟩,⟨Z2585,(R Z6797 u18 18),Z2585,Z2585⟩,⟨Z3331,(R Z7696 u30 30),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z4596,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u72 Z2056 72),(R Z5784 u56 56),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2857,(R (R Z6957 u6 6) u18 18),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z411 1),(R Z4106 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1401 27),Z4722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2262 108),(R (R Z6090 u6 6) u54 54),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3097 108),(R Z7123 u30 30),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4270,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨Z2417,Z6622,Z2417,Z2417⟩,⟨Z3259,(R Z7312 u18 18),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4466,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u108 Z1862 108),Z5546,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2633,Z6840,Z2633,Z2633⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4628,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2137,Z5850,Z2137,Z2137⟩,⟨(R u121 Z2932 121),(R Z7000 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,⟨(R u21 Z1461 21),Z5014,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2285 37),Z6209,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,(R Z7160 u54 54),Z3155,Z3155⟩⟩,⟨⟨Z671,Z4302,Z671,Z671⟩,⟨Z1712,(R Z5309 u56 56),Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6725 u6 6),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3291,(R (R Z7516 u18 18) u30 30),Z3291,Z3291⟩⟩,⟨⟨Z911,(R Z4500 u56 56),Z911,Z911⟩,⟨(R u101 Z1898 101),Z5608,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u52 Z2667 52),Z6862,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3563,(R Z7766 u54 54),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3874,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1350,(R Z4659 u56 56),Z1350,Z1350⟩,⟨Z2160,Z5992,Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R (R Z7028 u6 6) u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4188,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1536,(R Z5084 u56 56),Z1536,Z1536⟩,⟨Z2341,(R Z6394 u18 18),Z2341,Z2341⟩,⟨Z3197,(R Z7207 u18 18),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z711 80),Z4394,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1788,Z5370,Z1788,Z1788⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z6750 u18 18),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3308,(R Z7541 u18 18),Z3308,Z3308⟩⟩,⟨⟨(R u27 Z954 27),Z4532,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,Z5718,Z1958,Z1958⟩,⟨Z2784,(R Z6895 u6 6),Z2784,Z2784⟩,⟨Z3616,Z7810,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R Z7846 u54 54),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z4542,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),(R Z5734 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,(R (R Z6903 u6 6) u18 18),Z2800,Z2800⟩⟩,⟨⟨(R u72 Z186 72),Z3881,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1357,Z4668,Z1357,Z1357⟩,⟨Z2181,(R Z6019 u54 54),Z2181,Z2181⟩,⟨(R u57 Z2953 57),(R Z7036 u6 6),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4202,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1547 u86 86),Z5108,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2351 u38 38),(R (R Z6522 u30 30) u54 54),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3202,(R Z7240 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z716,(R Z4406 u56 56),Z716,Z716⟩,⟨Z1808,(R Z5378 u56 56),Z1808,Z1808⟩,⟨(R u121 Z2525 121),Z6758,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,(R Z7555 u18 18),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4574 u56 56),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2009,Z5771,Z2009,Z2009⟩,⟨Z2841,(R Z6927 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4082,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1390 91),Z4700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R Z6064 u6 6),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7086 u18 18),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4240 u56 56),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1580 91),(R Z5161 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2389,Z6570,Z2389,Z2389⟩,⟨Z3234,Z7263,Z3234,Z3234⟩⟩,⟨⟨(R u80 Z759 80),Z4444,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u52 Z1837 52),Z5409,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2590 u116 116),(R Z6804 u18 18),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3352,(R Z7704 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,(R Z4606 u56 56),Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z5807 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2899,(R (R Z6986 u6 6) u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2267 108),(R Z6098 u6 6),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3112 57),Z7131,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z621,Z4280,Z621,Z621⟩,⟨(R u80 Z1644 80),Z5191,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2429,(R Z6678 u54 54),Z2429,Z2429⟩,⟨Z3265,(R Z7352 u30 30),Z3265,Z3265⟩⟩,⟨⟨(R u80 Z816 80),Z4476,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 Z1885 37),(R Z5568 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2645 u116 116),Z6847,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3437,Z7740,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4638,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),(R Z5857 u56 56),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2937 121),(R Z7007 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z499,Z4166,Z499,Z499⟩,⟨Z1489,(R Z5047 u56 56),Z1489,Z1489⟩,⟨(R u101 Z2304 101),(R Z6282 u54 54),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3181 u30 30),(R Z7170 u54 54),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u80 Z700 80),Z4312,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1737 u38 38),Z5338,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2464,Z6731,Z2464,Z2464⟩,⟨Z3296,(R Z7523 u18 18),Z3296,Z3296⟩⟩,⟨⟨Z925,Z4510,Z925,Z925⟩,⟨(R u101 Z1904 101),(R Z5634 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2712 37),(R Z6875 u54 54),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3572,Z7774,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z4550,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),Z5740,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2804 u86 86),(R Z6909 u6 6),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3886,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),Z4676,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2195 u44 44),(R Z6032 u6 6),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),Z7043,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4214,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1551 u86 86),Z5138,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2361,Z6533,Z2361,Z2361⟩,⟨Z3206,(R Z7246 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z739,Z4414,Z739,Z739⟩,⟨Z1815,(R Z5386 u56 56),Z1815,Z1815⟩,⟨Z2541,Z6769,Z2541,Z2541⟩,⟨Z3317,(R (R Z7565 u18 18) u54 54),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨(R u22 (R u21 Z1051 21) 22),Z4582,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5775 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2849,(R (R (R Z6948 u6 6) u18 18) u30 30),Z2849,Z2849⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4092,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨(R u108 Z2255 108),(R Z6072 u6 6),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7092 u18 18) u54 54),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4248,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1590 91),Z5175,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,Z6596,Z2404,Z2404⟩,⟨Z3245,Z7270,Z3245,Z3245⟩⟩,⟨⟨Z776,Z4452,Z776,Z776⟩,⟨Z1848,Z5415,Z1848,Z1848⟩,⟨Z2594,(R Z6831 u30 30),Z2594,Z2594⟩,⟨Z3384,(R Z7718 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4614,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2109 121),(R Z5819 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6991 u6 6) u30 30),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z463,Z4126,Z463,Z463⟩,⟨(R u91 Z1426 91),Z4969,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),(R Z6158 u54 54),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),(R Z7142 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,Z4288,Z647,Z647⟩,⟨Z1659,(R Z5243 u56 56),Z1659,Z1659⟩,⟨Z2433,(R Z6714 u6 6),Z2433,Z2433⟩,⟨Z3271,Z7372,Z3271,Z3271⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4484,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1891 101),(R Z5582 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u52 Z2651 52),(R Z6853 u54 54),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3445,Z7746,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1307,Z4646,Z1307,Z1307⟩,⟨Z2152,(R Z5870 u56 56),Z2152,Z2152⟩,⟨(R u121 Z2941 121),(R (R Z7013 u6 6) u54 54),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z506,(R Z4174 u56 56),Z506,Z506⟩,⟨(R Z1498 u85 85),Z5072,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6370 u18 18),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3187,Z7178,Z3187,Z3187⟩⟩,⟨⟨Z704,Z4378,Z704,Z704⟩,⟨Z1760,(R Z5348 u56 56),Z1760,Z1760⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6738,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3300,(R Z7529 u18 18),Z3300,Z3300⟩⟩,⟨⟨(R Z932 u86 86),Z4518,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1935 101),(R Z5689 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2732 101),(R Z6884 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3579,Z7786,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),Z4558,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1987 101),(R Z5748 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2827 u56 56),(R Z6915 u6 6),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4058,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),Z4684,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2201 108),(R Z6040 u6 6),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R Z7050 u54 54),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨(R u27 Z1558 27),Z5146,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2376,Z6540,Z2376,Z2376⟩,⟨Z3210,Z7251,Z3210,Z3210⟩⟩,⟨⟨(R Z747 u16 16),Z4424,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u52 Z1821 52),(R Z5399 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2574,Z6777,Z2574,Z2574⟩,⟨Z3323,(R Z7692 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4590,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u72 Z2053 72),Z5780,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2854,(R (R Z6953 u6 6) u18 18),Z2854,Z2854⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4100,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1398 27),(R Z4716 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2259 108),(R Z6080 u6 6),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3075 u44 44),(R Z7119 u30 30),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4262,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1597 91),(R Z5179 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2411,(R Z6618 u54 54),Z2411,Z2411⟩,⟨Z3252,Z7285,Z3252,Z3252⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4460,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u108 Z1855 108),(R Z5538 u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2601 52),(R Z6837 u30 30),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3390,(R Z7726 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3820,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u22 Z1203 22) 24),Z4622,(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z2126,(R Z5847 u56 56),Z2126,Z2126⟩,⟨(R u57 Z2929 57),(R Z6996 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,Z4144,Z478,Z478⟩,⟨(R u91 Z1430 91),Z5005,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2275 108),Z6201,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),Z7147,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,Z4296,Z668,Z668⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5273 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2438,(R Z6721 u6 6),Z2438,Z2438⟩,⟨Z3280,(R (R Z7512 u18 18) u30 30),Z3280,Z3280⟩⟩,⟨⟨(R u65 Z859 65),Z4492,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1895 101),Z5586,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2661 52),Z6858,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3463,Z7757,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3866,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1331 u18 18),Z4654,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2157 108),Z5962,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2945 121),(R (R Z7024 u6 6) u54 54),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z510,Z4182,Z510,Z510⟩,⟨Z1530,Z5081,Z1530,Z1530⟩,⟨(R u101 Z2322 101),(R Z6384 u18 18),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,(R Z7185 u54 54),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z708 80),Z4386,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1765,Z5363,Z1765,Z1765⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6746,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3304,(R Z7537 u18 18),Z3304,Z3304⟩⟩,⟨⟨Z936,Z4526,Z936,Z936⟩,⟨(R u101 Z1939 101),Z5714,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2748 u85 85),(R Z6891 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3613,(R Z7805 u54 54),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),Z4566,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1997 101),Z5752,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2834,(R Z6922 u6 6),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z332 72),Z4074,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1385 91),Z4692,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2209,(R (R Z6048 u6 6) u18 18),Z2209,Z2209⟩,⟨(R u121 Z2982 121),Z7066,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4232,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1566 27),Z5152,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2380,(R Z6560 u54 54),Z2380,Z2380⟩,⟨Z3221,Z7257,Z3221,Z3221⟩⟩,⟨⟨(R u80 Z754 80),Z4432,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u52 Z1828 52),Z5403,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2586,(R Z6798 u18 18),Z2586,Z2586⟩,⟨Z3337,(R Z7697 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),Z4598,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u72 Z2057 72),(R Z5785 u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2858,(R (R Z6958 u6 6) u18 18),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1402 27),Z4724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2263 108),(R (R Z6092 u6 6) u54 54),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3100 u116 116),(R (R Z7125 u30 30) u54 54),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z608 80),Z4272,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u24 Z1624 24),(R Z5187 u56 56),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2418,Z6624,Z2418,Z2418⟩,⟨Z3260,(R Z7318 u18 18),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4468,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1867 u116 116),(R Z5547 u56 56),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2639,Z6842,Z2639,Z2639⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4630,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2138 u44 44),Z5851,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7001 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,⟨(R Z1470 u30 30),(R Z5017 u56 56),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u37 Z2290 37),Z6211,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,Z7161,Z3158,Z3158⟩⟩,⟨⟨Z678,Z4304,Z678,Z678⟩,⟨Z1726,Z5330,Z1726,Z1726⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6726 u6 6),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3292,(R (R Z7517 u18 18) u30 30),Z3292,Z3292⟩⟩,⟨⟨Z913,Z4502,Z913,Z913⟩,⟨(R u101 Z1899 101),Z5610,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6869,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3564,(R Z7767 u54 54),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨Z1351,(R Z4660 u56 56),Z1351,Z1351⟩,⟨Z2161,Z5996,Z2161,Z2161⟩,⟨(R u57 Z2949 57),(R Z7029 u6 6),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4190,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1538,Z5085,Z1538,Z1538⟩,⟨Z2342,(R Z6398 u18 18),Z2342,Z2342⟩,⟨Z3198,(R Z7209 u18 18),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z712 80),Z4396,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1789,Z5372,Z1789,Z1789⟩,⟨(R u108 (R u80 Z2480 80) 108),(R Z6753 u30 30),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3309,(R (R Z7543 u18 18) u54 54),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z964 91),Z4534,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1959 37),(R Z5721 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R Z6896 u6 6),Z2790,Z2790⟩,⟨Z3619,(R Z7815 u54 54),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),Z4544,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z5735,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2801 u86 86),(R (R Z6906 u6 6) u30 30),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨Z1358,Z4670,Z1358,Z1358⟩,⟨Z2188,(R Z6020 u54 54),Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z7037,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4204,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1548 u86 86),Z5112,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2353 u38 38),(R (R Z6524 u30 30) u54 54),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3203,(R Z7242 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z717,(R Z4408 u56 56),Z717,Z717⟩,⟨Z1812,Z5379,Z1812,Z1812⟩,⟨(R u121 Z2529 121),Z6759,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3314,(R Z7556 u18 18),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R Z4576 u56 56),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨Z2011,Z5772,Z2011,Z2011⟩,⟨Z2842,(R (R Z6929 u6 6) u54 54),Z2842,Z2842⟩⟩,⟨⟨(R u72 Z383 72),Z4084,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1391 91),Z4702,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R Z6066 u6 6),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7087 u18 18),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4242,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1584 91),Z5165,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2392,Z6572,Z2392,Z2392⟩,⟨Z3239,Z7266,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z760 80),Z4446,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1840 u44 44),(R Z5412 u56 56),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2591 u116 116),(R Z6805 u18 18),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3353,(R Z7706 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4608 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5812 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2906 u116 116),(R (R Z6987 u6 6) u30 30),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1423 91),(R Z4917 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2268 108),(R Z6100 u6 6),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3118 57),(R Z7134 u54 54),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4282,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u80 Z1648 80),Z5192,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2430,(R Z6703 u54 54),Z2430,Z2430⟩,⟨Z3267,Z7354,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4478,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5569,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2646,Z6848,Z2646,Z2646⟩,⟨Z3439,Z7742,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4640,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2147 108),(R Z5863 u56 56),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2938 121),(R Z7008 u6 6),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z501,Z4168,Z501,Z501⟩,⟨(R Z1494 u85 85),(R Z5053 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2307 101),Z6285,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3182 u30 30) u54 54),(R Z7171 u54 54),(R (R Z3182 u30 30) u54 54),(R (R Z3182 u30 30) u54 54)⟩⟩,⟨⟨(R u80 Z701 80),Z4370,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1752,Z5339,Z1752,Z1752⟩,⟨(R u80 Z2465 80),Z6732,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3297,(R Z7525 u18 18),Z3297,Z3297⟩⟩,⟨⟨Z929,Z4512,Z929,Z929⟩,⟨(R u101 Z1932 101),(R Z5643 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u37 Z2714 37),Z6877,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3574,Z7775,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,Z4552,Z985,Z985⟩,⟨(R u37 Z1974 37),Z5741,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2805 u86 86),(R Z6911 u6 6),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z298 u86 86),Z3891,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1378 91),(R Z4678 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),(R Z6034 u6 6),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z7044,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1552 u86 86),Z5141,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,⟨Z3207,(R Z7247 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z740,Z4416,Z740,Z740⟩,⟨Z1817,Z5388,Z1817,Z1817⟩,⟨(R u52 Z2544 52),Z6770,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3318,(R Z7688 u30 30),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1055 21),Z4584,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5776,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2850,(R (R Z6949 u6 6) u18 18),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4094,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1395 27),(R Z4710 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2256 108),(R Z6077 u6 6),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7093 u18 18),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4250,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1591 91),Z5176,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2406,Z6600,Z2406,Z2406⟩,⟨Z3246,Z7271,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4454 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u108 Z1849 108),Z5417,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2595 52),(R Z6833 u30 30),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3385,(R (R Z7720 u30 30) u54 54),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z4616,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2112,(R Z5828 u56 56),Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6992 u6 6),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨(R u91 Z1427 91),Z4981,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2272 108),(R Z6160 u54 54),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3137 121),Z7143,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z650,Z4290,Z650,Z650⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5258,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2434,(R Z6715 u6 6),Z2434,Z2434⟩,⟨Z3274,(R Z7374 u54 54),Z3274,Z3274⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4486,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1892 101),(R Z5583 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u52 Z2655 52),Z6854,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3449,Z7747,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3861,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1328 u18 18) u30 30),Z4648,(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R u108 Z2154 108),(R Z5871 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2942 121),(R Z7014 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z507,(R Z4176 u56 56),Z507,Z507⟩,⟨(R Z1499 u85 85),Z5077,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2316 101),(R Z6372 u18 18),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3188,Z7180,Z3188,Z3188⟩⟩,⟨⟨Z705,Z4380,Z705,Z705⟩,⟨Z1761,Z5356,Z1761,Z1761⟩,⟨(R u80 Z2471 80),Z6740,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3301,(R Z7530 u18 18),Z3301,Z3301⟩⟩,⟨⟨Z933,Z4520,Z933,Z933⟩,⟨(R u101 Z1936 101),Z5708,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u101 Z2734 101),(R Z6885 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3589,Z7789,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u24 Z1008 24) 52),Z4560,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u101 Z1988 101),(R Z5749 u56 56),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2829 u56 56),(R Z6916 u6 6),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4060,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),Z4686,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2203 108),(R (R Z6045 u6 6) u18 18),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),Z7052,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z567,Z4226,Z567,Z567⟩,⟨(R u27 Z1559 27),Z5147,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2377,Z6545,Z2377,Z2377⟩,⟨Z3211,Z7252,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z751 80),Z4426,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1822,Z5400,Z1822,Z1822⟩,⟨Z2577,(R (R Z6795 u18 18) u30 30),Z2577,Z2577⟩,⟨Z3326,(R (R Z7694 u30 30) u54 54),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4592,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2054,Z5782,Z2054,Z2054⟩,⟨Z2855,(R (R Z6954 u6 6) u18 18),Z2855,Z2855⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4102,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1399 27),(R Z4718 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2260 108),(R Z6082 u6 6),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u108 Z3090 108),(R Z7120 u30 30),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨(R u91 Z1598 91),Z5180,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2414,(R Z6620 u54 54),Z2414,Z2414⟩,⟨Z3257,(R Z7291 u54 54),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z809 80),Z4462,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1857,Z5542,Z1857,Z1857⟩,⟨(R u52 Z2604 52),(R Z6838 u30 30),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3412,(R (R Z7731 u30 30) u54 54),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1206 24),Z4624,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2134,(R Z5848 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2930 121),(R (R Z6998 u6 6) u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z481,Z4148,Z481,Z481⟩,⟨Z1446,Z5009,Z1446,Z1446⟩,⟨Z2276,Z6202,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R Z7149 u54 54),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,(R Z4298 u56 56),Z669,Z669⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5276,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2443,(R Z6722 u6 6),Z2443,Z2443⟩,⟨Z3283,(R (R Z7513 u18 18) u30 30),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z866 65),Z4494,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1896 101),Z5598,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u52 Z2662 52),(R Z6860 u54 54),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3465,(R Z7760 u54 54),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1344,Z4656,Z1344,Z1344⟩,⟨(R u108 Z2158 108),(R Z5974 u18 18),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2946,(R Z7025 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z511,Z4184,Z511,Z511⟩,⟨Z1532,Z5082,Z1532,Z1532⟩,⟨Z2325,(R (R Z6390 u18 18) u54 54),Z2325,Z2325⟩,⟨Z3195,(R (R Z7204 u18 18) u30 30),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z709 80),Z4388,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨(R u80 Z2477 80),Z6747,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,(R Z7538 u18 18),Z3305,Z3305⟩⟩,⟨⟨(R u27 Z941 27),Z4528,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),Z5715,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2780,(R Z6892 u6 6),Z2780,Z2780⟩,⟨Z3614,Z7806,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4568,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1998 101),(R Z5757 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R Z6923 u6 6),Z2837,Z2837⟩⟩,⟨⟨(R u72 Z334 72),Z4076,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1387 91),(R Z4694 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2211,(R (R Z6058 u6 6) u30 30),Z2211,Z2211⟩,⟨Z2998,Z7067,Z2998,Z2998⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4234,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1570 27),(R Z5153 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2381,Z6561,Z2381,Z2381⟩,⟨Z3231,Z7259,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z755 80),Z4436,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u52 Z1830 52),(R Z5404 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2587,(R Z6800 u18 18),Z2587,Z2587⟩,⟨Z3339,(R Z7699 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1160 21),Z4600,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2058,Z5787,Z2058,Z2058⟩,⟨Z2887,(R (R Z6982 u6 6) u30 30),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2264 108),(R Z6093 u6 6),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3105,(R Z7126 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4274,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5188 u56 56),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨Z2420,Z6626,Z2420,Z2420⟩,⟨Z3262,(R Z7343 u30 30),Z3262,Z3262⟩⟩,⟨⟨(R u80 Z813 80),Z4470,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u37 Z1878 37),Z5548,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2641 u116 116),Z6843,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3433,Z7736,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4632,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2140 u44 44),Z5852,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2934 121),(R Z7003 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,⟨Z1476,Z5020,Z1476,Z1476⟩,⟨(R u37 Z2291 37),(R Z6222 u54 54),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3161,Z7162,Z3161,Z3161⟩⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z4306,(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R Z1733 u38 38),Z5333,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6728 u6 6) u54 54),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3293,(R (R Z7520 u18 18) u30 30),Z3293,Z3293⟩⟩,⟨⟨Z918,Z4504,Z918,Z918⟩,⟨(R u101 Z1901 101),Z5615,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z6871 u54 54),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3566,Z7770,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z181,Z3876,Z181,Z181⟩,⟨Z1353,Z4662,Z1353,Z1353⟩,⟨Z2163,Z6000,Z2163,Z2163⟩,⟨(R u57 Z2950 57),(R Z7030 u6 6),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4192,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1539,Z5086,Z1539,Z1539⟩,⟨Z2345,(R Z6494 u30 30),Z2345,Z2345⟩,⟨Z3199,(R Z7210 u18 18),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z713 80),Z4398,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1791,Z5375,Z1791,Z1791⟩,⟨(R u57 Z2490 57),Z6754,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3310,(R Z7544 u18 18),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z967 91),Z4536,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1960 37),Z5722,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R (R Z6898 u6 6) u54 54),Z2791,Z2791⟩,⟨Z3620,(R Z7816 u54 54),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z4546,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z5736,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2802 u86 86),(R Z6907 u6 6),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3883,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1365 27),Z4672,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2193 u44 44),Z6021,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),(R Z7039 u18 18),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4210,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1549,Z5113,Z1549,Z1549⟩,⟨(R Z2354 u38 38),(R Z6530 u30 30),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3204,(R Z7243 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z722,Z4410,Z722,Z722⟩,⟨Z1813,Z5381,Z1813,Z1813⟩,⟨(R u121 Z2532 121),(R Z6761 u54 54),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3315,(R (R Z7558 u18 18) u54 54),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 (R u21 Z1046 21) 22),Z4578,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5773,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2845,(R Z6930 u6 6),Z2845,Z2845⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4088,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1392 91),Z4704,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),(R Z6068 u6 6),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7089 u18 18),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z593,Z4244,Z593,Z593⟩,⟨(R u91 Z1585 91),Z5171,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3240,Z7267,Z3240,Z3240⟩⟩,⟨⟨Z765,Z4448,Z765,Z765⟩,⟨Z1845,(R Z5413 u56 56),Z1845,Z1845⟩,⟨Z2592,(R Z6829 u30 30),Z2592,Z2592⟩,⟨Z3359,(R (R Z7709 u30 30) u54 54),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),Z4610,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5813 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z6989 u6 6) u30 30) u54 54),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨(R u91 Z1424 91),Z4945,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2269 108),(R Z6114 u18 18),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3123 57),Z7135,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4284,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u80 Z1651 80),(R Z5204 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2431,(R Z6706 u54 54),Z2431,Z2431⟩,⟨Z3268,(R Z7359 u54 54),Z3268,Z3268⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4480,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1889 101),Z5570,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2649 52),Z6850,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3441,Z7743,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4642,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2148,(R Z5865 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2939 121),(R Z7010 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z504,Z4170,Z504,Z504⟩,⟨(R Z1495 u85 85),Z5065,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6360 u18 18) u30 30),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3184 u30 30) u54 54),Z7172,(R (R Z3184 u30 30) u54 54),(R (R Z3184 u30 30) u54 54)⟩⟩,⟨⟨Z702,Z4372,Z702,Z702⟩,⟨Z1755,Z5341,Z1755,Z1755⟩,⟨(R u108 Z2466 108),(R Z6734 u18 18),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3298,(R Z7526 u18 18),Z3298,Z3298⟩⟩,⟨⟨(R Z930 u86 86),Z4514,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1933 101),(R Z5648 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6881 u54 54),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3575,Z7782,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z4554,Z989,Z989⟩,⟨(R u101 Z1985 101),(R Z5743 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2806,(R Z6912 u6 6),Z2806,Z2806⟩⟩,⟨⟨Z300,(R Z3959 u56 56),Z300,Z300⟩,⟨(R u91 Z1379 91),(R Z4680 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),(R Z6036 u6 6),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),Z7045,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4218,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1553,(R Z5144 u56 56),Z1553,Z1553⟩,⟨Z2369,Z6536,Z2369,Z2369⟩,⟨Z3208,Z7248,Z3208,Z3208⟩⟩,⟨⟨Z742,Z4418,Z742,Z742⟩,⟨Z1818,Z5390,Z1818,Z1818⟩,⟨(R u52 Z2555 52),Z6771,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3319,(R Z7689 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1060 21),Z4586,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5778,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2852,(R (R Z6950 u6 6) u18 18),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z392 72),Z4096,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1396 27),(R Z4712 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2257 108),(R Z6078 u6 6),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3052,(R Z7094 u18 18),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z602 80),Z4252,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1592 91),Z5177,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,Z6606,Z2407,Z2407⟩,⟨Z3247,Z7278,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z806 80),(R Z4456 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1851,Z5514,Z1851,Z1851⟩,⟨(R u52 Z2597 52),(R Z6834 u30 30),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3386,(R Z7722 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1200 u85 85),Z4618,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2117,(R Z5834 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z6993 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,⟨(R u91 Z1428 91),Z4988,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2273 108),Z6167,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3138 121),Z7144,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z665,Z4292,Z665,Z665⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5261,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2435,(R (R Z6717 u6 6) u18 18),Z2435,Z2435⟩,⟨Z3276,Z7375,Z3276,Z3276⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4488,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 Z1893 101),Z5584,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u52 Z2656 52),Z6855,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3456,Z7754,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3863,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1329 u18 18) u30 30),Z4650,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2155 108),(R Z5954 u6 6),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2943 121),(R Z7015 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z508,Z4178,Z508,Z508⟩,⟨Z1527,Z5078,Z1527,Z1527⟩,⟨(R u101 Z2317 101),(R Z6380 u18 18),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,Z7182,Z3192,Z3192⟩⟩,⟨⟨Z706,Z4382,Z706,Z706⟩,⟨Z1762,(R Z5359 u56 56),Z1762,Z1762⟩,⟨(R u108 Z2472 108),Z6742,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3302,(R Z7531 u18 18),Z3302,Z3302⟩⟩,⟨⟨(R Z934 u86 86),Z4522,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1937 101),Z5710,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2738 101),(R (R Z6887 u6 6) u18 18),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3593,Z7790,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z4562,Z1018,Z1018⟩,⟨(R u101 Z1995 101),Z5750,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2830 u56 56),(R (R Z6918 u6 6) u18 18),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4070,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),Z4688,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2205 108),(R (R Z6046 u6 6) u18 18),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),Z7062,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z579,Z4228,Z579,Z579⟩,⟨(R u27 Z1560 27),Z5150,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2378,Z6546,Z2378,Z2378⟩,⟨Z3214,(R Z7254 u54 54),Z3214,Z3214⟩⟩,⟨⟨(R u80 Z752 80),Z4428,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u52 Z1824 52),Z5401,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2584,(R Z6796 u18 18),Z2584,Z2584⟩,⟨Z3327,(R Z7695 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4594,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u72 Z2055 72),(R Z5783 u56 56),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2856,(R (R (R Z6956 u6 6) u18 18) u54 54),Z2856,Z2856⟩⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,⟨(R u27 Z1400 27),(R Z4720 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2261 108),(R Z6084 u6 6),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3094 108),(R Z7122 u30 30),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4266,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1603,(R Z5183 u56 56),Z1603,Z1603⟩,⟨Z2416,Z6621,Z2416,Z2416⟩,⟨Z3258,(R Z7310 u18 18),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z810 80),Z4464,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u108 Z1859 108),Z5544,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2632,Z6839,Z2632,Z2632⟩,⟨Z3413,(R Z7732 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z4626,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2135,(R Z5849 u56 56),Z2135,Z2135⟩,⟨(R u121 Z2931 121),(R Z6999 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z484,Z4150,Z484,Z484⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨(R u37 Z2278 37),Z6203,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),Z7151,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z670,(R Z4300 u56 56),Z670,Z670⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5294 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2449,(R Z6723 u6 6),Z2449,Z2449⟩,⟨(R Z3290 u56 56),(R (R Z7514 u18 18) u30 30),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4498 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1897 101),Z5601,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u52 Z2663 52),Z6861,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3550,Z7761,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3873,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1347,(R Z4658 u56 56),Z1347,Z1347⟩,⟨(R u108 Z2159 108),Z5990,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2947 57),(R Z7026 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1533,Z5083,Z1533,Z1533⟩,⟨Z2329,(R (R Z6392 u18 18) u54 54),Z2329,Z2329⟩,⟨Z3196,(R Z7205 u18 18),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z710 80),Z4390,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1787,(R Z5369 u56 56),Z1787,Z1787⟩,⟨(R u108 Z2478 108),Z6748,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3307,(R Z7540 u18 18),Z3307,Z3307⟩⟩,⟨⟨(R u27 Z945 27),Z4530,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),Z5716,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2781,(R Z6893 u6 6),Z2781,Z2781⟩,⟨Z3615,(R Z7809 u54 54),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3689,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4570,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1999 101),Z5760,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,(R Z6924 u6 6),Z2839,Z2839⟩⟩,⟨⟨Z352,Z4078,Z352,Z352⟩,⟨(R u91 Z1388 91),(R Z4696 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R (R Z6060 u6 6) u30 30),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7084 u18 18) u30 30),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4236,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1571 27),Z5154,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,Z6562,Z2382,Z2382⟩,⟨Z3232,Z7260,Z3232,Z3232⟩⟩,⟨⟨(R u80 Z757 80),Z4438,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1831,Z5405,Z1831,Z1831⟩,⟨(R Z2588 u116 116),(R Z6801 u18 18),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,(R (R Z7702 u30 30) u54 54),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1164 21),Z4602,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),(R Z5798 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2888,(R (R Z6983 u6 6) u30 30),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2265 108),(R Z6094 u6 6),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R Z7127 u30 30),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4276,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u80 Z1635 80),(R Z5189 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2421,(R Z6662 u54 54),Z2421,Z2421⟩,⟨Z3263,(R Z7345 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4472,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1879 37),Z5549,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2642 u116 116),(R Z6845 u54 54),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3434,(R Z7738 u54 54),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4634 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2141 u44 44),(R Z5853 u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2935 121),(R Z7004 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,⟨Z1477,(R Z5032 u56 56),Z1477,Z1477⟩,⟨(R u37 Z2294 37),Z6225,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3179 u54 54),(R Z7164 u54 54),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u80 Z698 80),Z4308,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1734 u38 38),(R Z5336 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2462 108),(R Z6729 u6 6),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3294,(R (R Z7521 u18 18) u30 30),Z3294,Z3294⟩⟩,⟨⟨Z923,Z4506,Z923,Z923⟩,⟨(R u101 Z1902 101),Z5616,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6872,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3569,Z7771,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3879,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1355,Z4664,Z1355,Z1355⟩,⟨Z2168,(R Z6017 u54 54),Z2168,Z2168⟩,⟨(R u57 Z2951 57),(R (R Z7034 u6 6) u54 54),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4198,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1542,Z5104,Z1542,Z1542⟩,⟨Z2348,(R Z6496 u30 30),Z2348,Z2348⟩,⟨Z3200,(R Z7213 u18 18),Z3200,Z3200⟩⟩,⟨⟨Z714,Z4400,Z714,Z714⟩,⟨Z1797,Z5376,Z1797,Z1797⟩,⟨(R u121 Z2516 121),Z6755,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,(R Z7545 u18 18),Z3311,Z3311⟩⟩,⟨⟨(R u91 Z970 91),(R Z4538 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1961 37),Z5724,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2793,(R Z6899 u6 6),Z2793,Z2793⟩,⟨Z3632,Z7817,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40158 ok40158)
