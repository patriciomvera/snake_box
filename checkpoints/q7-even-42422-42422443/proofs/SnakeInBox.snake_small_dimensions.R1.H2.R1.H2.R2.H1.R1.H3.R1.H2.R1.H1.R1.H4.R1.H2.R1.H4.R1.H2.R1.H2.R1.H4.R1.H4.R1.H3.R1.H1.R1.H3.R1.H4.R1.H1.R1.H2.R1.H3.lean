import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420169582758764707864) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 98418102820912) (lf 57727649128485) (lf 57727649128485)) (node (lf 630851) (lf 6493992581253686394892) (lf 630851) (lf 630851)) (lf 110620845065368920025317422)) (node (node (lf 221195) (lf 1143997876692451352) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1112510063769780238) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553853078) (lf 8781316789903305113614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315186360)) (node (node (lf 14429659287) (lf 7379535391378320605224) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 630578720528236552) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 9445795893325266255886) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743041)) (node (node (lf 990878240020267148) (lf 9150485886046581620800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341791) (lf 8117414143935113560072) (lf 4228341791) (lf 4228341791)) (node (lf 66527500754985) (lf 1071953475720118320) (lf 66527500754985) (lf 66527500754985)) (lf 3277117))) (node (node (node (lf 1204359) (lf 711652311524687896) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 999897532694511624) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302181903) (lf 8707655913298387664908) (lf 5302181903) (lf 5302181903)) (lf 62129722695729)) (node (node (lf 927837191354310790) (lf 7084324429206577840156) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221903) (lf 999897533902471194) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287234073) (lf 8117306060842591354894) (lf 53332287234073) (lf 53332287234073)) (lf 70926889492573)) (node (node (lf 101165338640520) (lf 8265105207707556298792) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711622809) (lf 8559928836122088685576) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 8560027925209495666714) (lf 8657838173) (lf 8657838173)) (lf 141304358772929)) (node (node (lf 999903581552459926) (lf 9372062987713613070400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575985) (lf 1062924286098604040) (lf 8657575985) (lf 8657575985)) (node (lf 136904835916005) (lf 9445804919216218685488) (lf 136904835916005) (lf 136904835916005)) (lf 3178841))) (node (node (node (lf 11074117765) (lf 7379562404179991855128) (lf 11074117765) (lf 11074117765)) (node (lf 102266259734690) (lf 806234502648332300) (lf 102266259734690) (lf 102266259734690)) (node (lf 15034073288) (lf 8781541968785162420236) (lf 15034073288) (lf 15034073288)) (lf 2056371)) (node (node (lf 14161191059) (lf 9150548916650155622428) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 1071953475719815216) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967070875) (lf 846754801177296910) (lf 14967070875) (lf 14967070875)) (lf 139104664395965)) (node (node (lf 1286173) (lf 6862999537914772619308) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 6051225685288554807304) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681061) (lf 8191147092427720228900) (lf 130307497681061) (lf 130307497681061)) (lf 3227913)) (node (node (lf 29139809902627) (lf 1117002666804641864) (lf 29139809902627) (lf 29139809902627)) (node (lf 15302557896) (lf 9445795890026731372552) (lf 15302557896) (lf 15302557896)) (lf 15906726115) (lf 3342687))) (node (node (node (lf 13355901063) (lf 8486466127796380549144) (lf 13355901063) (lf 13355901063)) (node (lf 11879686309) (lf 1112516660705427468) (lf 11879686309) (lf 11879686309)) (node (lf 14832804051) (lf 9445732841830971326476) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 117108525703317) (lf 8265042151815214858270) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661720085) (lf 999920075568562268) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 1062927584633487374) (lf 123709890928797) (lf 123709890928797)) (lf 141304358756543)) (node (node (lf 6241624093) (lf 8486367063997741006900) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899516968988) (lf 8191093033839028895752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143526599) (lf 8191201142220318539824) (lf 131407143526599) (lf 131407143526599)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 1135030259722092640) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575865442438) (lf 6493920523659648335884) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104127639781) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 7895909108658213191704) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 1112467182413004808) (lf 57728185999369) (lf 57728185999369)) (node (lf 876635) (lf 8117306059743079727116) (lf 876635) (lf 876635)) (lf 1144045712696983726)) (node (node (lf 10470137988) (lf 8486213928416270598172) (lf 10470137988) (lf 10470137988)) (node (lf 1433647) (lf 1112516660839645198) (lf 1433647) (lf 1433647)) (node (lf 48934106603545) (lf 7305604285601620901902) (lf 48934106603545) (lf 48934106603545)) (lf 17114833147)) (node (node (lf 14429708439) (lf 864783494948585512) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 8707493781512778776584) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 6936768486617095995412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889525345)) (node (node (lf 990895282651824268) (lf 9150548936441364922432) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 8781496930589865377800) (lf 12953575599) (lf 12953575599)) (node (lf 62129454227497) (lf 8707854091473201627184) (lf 62129454227497) (lf 62129454227497)) (lf 3162439))) (node (node (node (lf 1089541) (lf 7895963151853741735960) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 1062947927477813256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695943) (lf 846753701665669132) (lf 1695943) (lf 1695943)) (lf 111830139851395718072385586)) (node (node (lf 122889) (lf 7896017197248293535772) (lf 122889) (lf 122889)) (node (lf 16040452239) (lf 1112516662316040228) (lf 16040452239) (lf 16040452239)) (node (lf 103972048137830297584074776) (lf 8781388847497343172622) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 68726792364093)) (node (node (lf 85232590831888008332066826) (lf 8486511172588747358248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341499) (lf 5682263782215928414216) (lf 12819341499) (lf 12819341499)) (node (lf 17248821469) (lf 8117360110635189665818) (lf 17248821469) (lf 17248821469)) (lf 141303956119745)) (node (node (lf 2080612377) (lf 963880278936961096) (lf 2080612377) (lf 2080612377)) (node (lf 141300197728433) (lf 8560280116893024223240) (lf 141300197728433) (lf 141300197728433)) (node (lf 136904835899561) (lf 8560280145480326545468) (lf 136904835899561) (lf 136904835899561)) (lf 3342681))) (node (node (node (lf 1351813) (lf 9371810764144247308312) (lf 1351813) (lf 1351813)) (node (lf 128655344124066) (lf 1112485874379390988) (lf 128655344124066) (lf 128655344124066)) (node (lf 1728595) (lf 1044912086343942156) (lf 1728595) (lf 1728595)) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 1026906484464451612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1112510066856788028) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810525) (lf 8781496933888400261134) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 6241361947) (lf 9297996777246626889772) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 693629115311538184) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 9445525689442251440164) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 88255274414894044227608610) (lf 9150548947436481200212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15302557828) (lf 6051171644292049518604) (lf 15302557828) (lf 15302557828)) (lf 16846282987) (lf 3195245))) (node (node (node (lf 2751668233) (lf 1008889886931681304) (lf 2751668233) (lf 2751668233)) (node (lf 12684992677) (lf 1153019920293822476) (lf 12684992677) (lf 12684992677)) (node (lf 14832803989) (lf 8781713105571002810380) (lf 14832803989) (lf 14832803989)) (lf 2040055)) (node (node (lf 117110136348821) (lf 963857189192777758) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 1153057309192093790) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008927827197329564) (lf 8560280120191559106574) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445881521099734106302)) (node (node (lf 51131384569869) (lf 8265105214304626065460) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 9445471630853560107016) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076843046387410583718) (lf 9445579739234849751088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326235)) (node (node (lf 11342766243) (lf 9372081019704308629600) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 8117234002149041668108) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233580) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 702645112269930520) (lf 286731) (lf 286731)) (node (lf 128104447402121) (lf 792708304630841352) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 8781388846397831544844) (lf 1925339) (lf 1925339)) (lf 9372022478413690945710)) (node (node (lf 1171471) (lf 7379454319987958022172) (lf 1171471) (lf 1171471)) (node (lf 11142112670088899641358) (lf 1112518859862933518) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 66526426882121) (lf 8559982882616152113166) (lf 66526426882121) (lf 66526426882121)) (lf 17114816747)) (node (node (lf 5972893717) (lf 8412616109902717845544) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 5682236760618164142088) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051161) (lf 8560081965106489327636) (lf 53332690051161) (lf 53332690051161)) (lf 70926621089857)) (node (node (lf 6375596047) (lf 9150593972437638709312) (lf 6375596047) (lf 6375596047)) (node (lf 12819325087) (lf 8191246156226359771144) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642313) (lf 8707863098672456384560) (lf 66528037642313) (lf 66528037642313)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 9150341748868272947224) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034107016) (lf 1071931486091722760) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966972615) (lf 8707709956493916209164) (lf 14966972615) (lf 14966972615)) (lf 2007251)) (node (node (lf 3288440841) (lf 864776897878818844) (lf 3288440841) (lf 3288440841)) (node (lf 1450033) (lf 891811144321777712) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 792711605648752654) (lf 6241869851) (lf 6241869851)) (lf 141304224768189)) (node (node (lf 120409073885339) (lf 8486529186987256873000) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 7305577260705321746440) (lf 12819325083) (lf 12819325083)) (node (lf 15369789603) (lf 9445525683944693301274) (lf 15369789603) (lf 15369789603)) (lf 1157564758855778496)) (node (node (lf 532505) (lf 9150593976835685220424) (lf 532505) (lf 532505)) (node (lf 1153027620231151792) (lf 8560289124092278980616) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1049465172316979368) (lf 8781713149551467921500) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277149))) (node (node (node (lf 4764852231) (lf 900803495874592792) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 1112497969007476748) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 8191345237617185357836) (lf 14698602707) (lf 14698602707)) (lf 16712114389)) (node (node (lf 83418980840616371656237074) (lf 9371981903129110954012) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 434227) (lf 1112518862949941308) (lf 434227) (lf 434227)) (node (lf 105181121531399715726917660) (lf 8191246159524894654478) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 2089087)) (node (node (lf 33537051025421) (lf 1008900882047959084) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 8707556831907562078216) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676901) (lf 1044925280483475492) (lf 15906676901) (lf 15906676901)) (lf 3211535)) (node (node (lf 125905424130211) (lf 9150593984532266614870) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 639588118806249484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941613) (lf 3342701))) (node (node (node (lf 756688309476966532) (lf 1026904285441196056) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906349229) (lf 1112479277443743758) (lf 15906349229) (lf 15906349229)) (node (lf 52232775721031) (lf 6051198666989325418510) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 7822230218758660702340) (lf 8412490009113151242280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123072213014) (lf 1112519965682810988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 8560289127390813863950) (lf 69825498701911) (lf 69825498701911)) (lf 2105473)) (node (node (lf 103914386186381) (lf 9371909858729212428340) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472885) (lf 8117360100739585015816) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129454243941) (lf 8560181059691454447664) (lf 62129454243941) (lf 62129454243941)) (lf 3260709)) (node (node (lf 11745419427) (lf 1135032458745348196) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 6493947545257412608012) (lf 13490512009) (lf 13490512009)) (lf 1957999) (lf 3211649)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641539518842936737816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 891811141637423112) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315496973) (lf 792710506137124876) (lf 7315496973) (lf 7315496973)) (lf 70926084202601)) (node (node (lf 95668115988614) (lf 756690506821730332) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040468655) (lf 1153057303823384590) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 6493992582353198022670) (lf 66526963769429) (lf 66526963769429)) (lf 16846119099)) (node (node (lf 101715094446217) (lf 9298059825442386935848) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 7305550239107557474312) (lf 12953526425) (lf 12953526425)) (node (lf 6510338137) (lf 1062930883168370708) (lf 6510338137) (lf 6510338137)) (lf 116061638501487749844697152)) (node (node (lf 122606218076303) (lf 1116998268758130752) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9445624753240890982408) (lf 17114325151) (lf 17114325151)) (node (lf 108807751488355205487820872) (lf 8781695110963702595632) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 7896017195049270280216) (lf 10000343173) (lf 10000343173)) (node (lf 15772115117) (lf 806222408020246540) (lf 15772115117) (lf 15772115117)) (node (lf 14966972559) (lf 8117459182130410602508) (lf 14966972559) (lf 14966972559)) (lf 2023635)) (node (node (lf 1812111379) (lf 8486403079600620503068) (lf 1812111379) (lf 1812111379)) (node (lf 7583834161) (lf 999897535378866224) (lf 7583834161) (lf 7583834161)) (node (lf 16846135515) (lf 8707655914397899292686) (lf 16846135515) (lf 16846135515)) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 9150620980841263448104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 8559955857719852957704) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 6936768495413189017636) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 15235063971) (lf 1026930673720262728) (lf 15235063971) (lf 15235063971)) (node (lf 15369674953) (lf 8707908112678497615880) (lf 15369674953) (lf 15369674953)) (lf 7449976939) (lf 3211615))) (node (node (node (lf 13355786375) (lf 954846691403137048) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1112510063635562508) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 9445723834631716569100) (lf 1744981) (lf 1744981)) (lf 16980549813)) (node (node (lf 117108257235091) (lf 9371702681051725103134) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482931) (lf 990900781685899334) (lf 1482931) (lf 1482931)) (node (lf 139103322218715) (lf 9445624756539425865742) (lf 139103322218715) (lf 139103322218715)) (lf 141304358985967)) (node (node (lf 4093878293) (lf 8486466139891008454702) (lf 4093878293) (lf 4093878293)) (node (lf 68723570810925) (lf 6936714436824497684488) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616135) (lf 8781695104366632828964) (lf 61029942616135) (lf 61029942616135)) (lf 3227925)) (node (node (lf 125905424130181) (lf 1117010363386036310) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865450695) (lf 8707502790911056789516) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 110016382146554406048989228) (lf 3408241))) (node (node (node (lf 900812294652502150) (lf 1035911484695953432) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577765) (lf 1112497969141694478) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 8117234003248553295886) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284712)) (node (node (lf 84023517438318590189256710) (lf 9371720700947792756776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515671) (lf 6051162634893771505672) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 8707908115977032499214) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023808625)) (node (node (lf 121506572181645) (lf 9298023806540972556346) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905906333) (lf 8781442887394336833544) (lf 139100905906333) (lf 139100905906333)) (node (lf 66528037642343) (lf 990888681219489840) (lf 66528037642343) (lf 66528037642343)) (lf 3326257)) (node (node (lf 15503515783) (lf 1135043453861691504) (lf 15503515783) (lf 15503515783)) (node (lf 1908937) (lf 8117261023746805940236) (lf 1908937) (lf 1908937)) (lf 69826572574767) (lf 123152819290179))))) (node (node (node (node (node (lf 90117) (lf 7084252369413516525592) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 806221308240166920) (lf 31338833158153) (lf 31338833158153)) (node (lf 745549) (lf 6936714439023520940044) (lf 745549) (lf 745549)) (lf 110621361574202983892762670)) (node (node (lf 1155085) (lf 9372062965723380514840) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 999897533097164814) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798001593970114710) (lf 9445399576558056931342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523849851)) (node (node (lf 10671546515) (lf 837761897184313384) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 8117197971152999383048) (lf 1564839) (lf 1564839)) (node (lf 140202833862863) (lf 6493947549655459119124) (lf 140202833862863) (lf 140202833862863)) (lf 70927023611969)) (node (node (lf 990895282651873428) (lf 9298059838636526469184) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 8191201120230085984264) (lf 8523341871) (lf 8523341871)) (node (lf 57731273269289) (lf 1153018270220746800) (lf 57731273269289) (lf 57731273269289)) (lf 3309885))) (node (node (node (lf 1335431) (lf 9150296712871999160344) (lf 1335431) (lf 1335431)) (node (lf 128104984289417) (lf 1112511162878771208) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449862223) (lf 8781442889593360089100) (lf 7449862223) (lf 7449862223)) (lf 70926084186161)) (node (node (lf 1006739465) (lf 6862999529118679597084) (lf 1006739465) (lf 1006739465)) (node (lf 11745419407) (lf 1071941381091909658) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769369) (lf 8191093037137563779086) (lf 66526963769369) (lf 66526963769369)) (lf 70926889492541)) (node (node (lf 101165338624136) (lf 8486466136592473571368) (lf 101165338624136) (lf 101165338624136)) (node (lf 9150449853405299277976) (lf 8707502788712033533960) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838169) (lf 6936768489915630878746) (lf 8657838169) (lf 8657838169)) (lf 141304224751841)) (node (node (lf 999903581552459918) (lf 9372081002112122585152) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691421873) (lf 1071931485487562760) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608659657) (lf 891816086218522684) (lf 128108608659657) (lf 128108608659657)) (lf 3211609))) (node (node (node (lf 1155205) (lf 7896071238244798824472) (lf 1155205) (lf 1155205)) (node (lf 128654538801314) (lf 792710503654096908) (lf 128654538801314) (lf 128654538801314)) (node (lf 1687752) (lf 9445624755439914237964) (lf 1687752) (lf 1687752)) (lf 1859795)) (node (node (lf 10403111059) (lf 9371909845535072895004) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 1071955129416925232) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 8191201123528620867598) (lf 14698569883) (lf 14698569883)) (lf 139104127525053)) (node (node (lf 1946378261) (lf 7084360466799689891884) (lf 1946378261) (lf 1946378261)) (node (lf 33539064504365) (lf 6493947543058389352456) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789605) (lf 8560081973902582349860) (lf 15369789605) (lf 15369789605)) (lf 3293449)) (node (node (lf 55528894308389) (lf 1144024264971518024) (lf 55528894308389) (lf 55528894308389)) (node (lf 14228717700) (lf 9445804897225986129928) (lf 14228717700) (lf 14228717700)) (lf 16846266603) (lf 3309929))) (node (node (node (lf 13356032135) (lf 963853890657894424) (lf 13356032135) (lf 13356032135)) (node (lf 12685025453) (lf 1062947927746248716) (lf 12685025453) (lf 12685025453)) (node (lf 121510330785941) (lf 8707908114877520871436) (lf 121510330785941) (lf 121510330785941)) (lf 1040503)) (node (node (lf 99516071190661) (lf 9150485867354883948574) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 1112518865097424988) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 1071934784022446094) (lf 139103322218653) (lf 139103322218653)) (lf 140204578824415)) (node (node (lf 33537050976269) (lf 9298023803242437673012) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187765) (lf 8560027915313891016712) (lf 106115557187765) (lf 106115557187765)) (node (lf 131407143297191) (lf 8560136023695180660784) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 8412526040113556504708) (lf 1144037459111051360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 6936642381429482881036) (lf 1646665) (lf 1646665)) (lf 130307900350637) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 8264843990133075312664) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 806225706286743560) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291233317385855844362) (lf 8191093036038052151308) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 1076488969238724782)) (node (node (lf 11543879812) (lf 711654510547943452) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 1062927584633184270) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348809) (lf 693632413846421518) (lf 53332287348809) (lf 53332287348809)) (lf 16980599019)) (node (node (lf 14429642887) (lf 9298023796645367906344) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 8781280757807751200776) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161129118) (lf 7305703368091958116372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889525313)) (node (node (lf 1302559) (lf 9298122889031309770816) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9445579717244617195528) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738633) (lf 8781641067768174051376) (lf 66527500738633) (lf 66527500738633)) (lf 3211591))) (node (node (node (lf 872488965) (lf 8412471985918548705304) (lf 872488965) (lf 872488965)) (node (lf 8560081976655523119240) (lf 1112518859460280328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1827023) (lf 8117414146134136815628) (lf 1827023) (lf 1827023)) (lf 2023669)) (node (node (lf 3288457225) (lf 8486313007608072929308) (lf 3288457225) (lf 3288457225)) (node (lf 131403384938639) (lf 1071946878650048548) (lf 131403384938639) (lf 131403384938639)) (node (lf 103972048137830297449857048) (lf 9445471634152094990350) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 114852675792889672658419772)) (node (node (lf 85232590957989897477251082) (lf 9150593959243499175976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107355) (lf 6051198663690790535176) (lf 12685107355) (lf 12685107355)) (node (lf 140752589668572) (lf 8560081968405024210970) (lf 140752589668572) (lf 140752589668572)) (lf 1157564759124410560)) (node (node (lf 253981) (lf 9150548940839411433544) (lf 253981) (lf 253981)) (node (lf 141300197695665) (lf 8707854069482969071624) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835670185) (lf 999907975236354118) (lf 136904835670185) (lf 136904835670185)) (lf 3178845))) (node (node (node (lf 1105927) (lf 7896107267041817853976) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 846775145632071692) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1062926485121859596) (lf 14430150867) (lf 14430150867)) (lf 8389566517)) (node (node (lf 1220629) (lf 9150611967044938924060) (lf 1220629) (lf 1220629)) (node (lf 105564995961000) (lf 999902483382517820) (lf 105564995961000) (lf 105564995961000)) (node (lf 105181121531399715726983244) (lf 9445579720543152078862) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9445872513899808129212)) (node (node (lf 15944730714125) (lf 864785693971841068) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 8117261021547782684680) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241445) (lf 846766895805202468) (lf 15638241445) (lf 15638241445)) (lf 3260685)) (node (node (lf 88255274378863047984037892) (lf 9150593983432754987092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 6493893502061884063756) (lf 1630279) (lf 1630279)) (lf 1958123) (lf 3244397))) (node (node (node (lf 79791760605869319544422404) (lf 9150593950447406153752) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 1153057303689166860) (lf 11611185293) (lf 11611185293)) (node (lf 16443416725) (lf 9445795892225754628108) (lf 16443416725) (lf 16443416725)) (lf 2089207)) (node (node (lf 6641530511650192507012) (lf 9371909846634584522782) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759972) (lf 1071984262045827123) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520860) (lf 8707854072781503954958) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445881521099733975230)) (node (node (lf 86322065875085) (lf 8486466143189543338036) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021045) (lf 6936768480020026228744) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266164902) (lf 891809489148756016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789)) (node (node (lf 11745435815) (lf 1035953266137808996) (lf 11745435815) (lf 11745435815)) (node (lf 57730333745161) (lf 8559955859918876213260) (lf 57730333745161) (lf 57730333745161)) (lf 138554371817644) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 9150287705672744402968) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 806241099449761800) (lf 101716705222821) (lf 101716705222821)) (node (lf 15705260238) (lf 9445471633052583362572) (lf 15705260238) (lf 15705260238)) (lf 62129856946281)) (node (node (lf 3154370575) (lf 7895963154052764991516) (lf 3154370575) (lf 3154370575)) (node (lf 11879702695) (lf 1071934784022142990) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 8707556835206096961550) (lf 48934106505241) (lf 48934106505241)) (lf 17114816731)) (node (node (lf 48929945329673) (lf 8486403086197690269736) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 6051171642093026263048) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 8707655917696434176020) (lf 70925010329693) (lf 70925010329693)) (lf 70926620958785)) (node (node (lf 52228882915343) (lf 9298167925027583557696) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 8560181037701221892104) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 8781650074967428808752) (lf 66528037642281) (lf 66528037642281)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 9371702677753190219800) (lf 2483134469) (lf 2483134469)) (node (lf 12550791341) (lf 1112519958971924488) (lf 12550791341) (lf 12550791341)) (node (lf 16040714439) (lf 8781496932788888633356) (lf 16040714439) (lf 16040714439)) (lf 2007219)) (node (node (lf 401421) (lf 9371810766343270563868) (lf 401421) (lf 401421)) (node (lf 3288719401) (lf 98418102566960) (lf 3288719401) (lf 3288719401)) (node (lf 6376087579) (lf 8117360104038119899150) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 102815008776339) (lf 1026913081534218280) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845889723) (lf 666607517547266056) (lf 16845889723) (lf 16845889723)) (node (lf 15772475619) (lf 8117414153830718210074) (lf 15772475619) (lf 15772475619)) (lf 1157563659344150720)) (node (node (lf 794649) (lf 9298167929425630068808) (lf 794649) (lf 794649)) (node (lf 1153027620231119024) (lf 8707863076682223829000) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1117020816129196200) (lf 3293533))) (node (node (node (lf 9597689991) (lf 9150485864056349065240) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 98415686647820) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 8560280119092047478796) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 83418980840616371454885892) (lf 1116978477548830748) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 483379) (lf 1071960072789655603) (lf 483379) (lf 483379)) (node (lf 105181121517887267174711324) (lf 8560181040999756775438) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70927023726687)) (node (node (lf 51129237069837) (lf 1026915280557473836) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 8781343808202534502408) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443547813) (lf 8560280132286187012132) (lf 16443547813) (lf 16443547813)) (lf 3326223)) (node (node (lf 99517413531813) (lf 9150611998930776129622) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 8117206980551277395980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68727060930605) (lf 3211631))) (node (node (node (lf 900803497552822404) (lf 9150611964845915668504) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 806241099852414990) (lf 15906218125) (lf 15906218125)) (node (lf 48934106488855) (lf 6493920524759159963662) (lf 48934106488855) (lf 48934106488855)) (lf 70926621024345)) (node (node (lf 7822230220957683957892) (lf 8486276985408123666472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515699) (lf 5239505895649074839560) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 8707863079980758712334) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841401)) (node (node (lf 121506572230797) (lf 1035926877858742324) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557073053) (lf 8191147077034557440008) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500755045) (lf 8707755012281399296048) (lf 66527500755045) (lf 66527500755045)) (lf 3309861)) (node (node (lf 15503515811) (lf 1117019159479058534) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 6936669403027247153164) (lf 15638012103) (lf 15638012103)) (lf 69826572574827) (lf 3309953)))) (node (node (node (node (lf 1106053) (lf 7084261376612771282968) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 1112497968739041288) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 8117360102938608271372) (lf 1695823) (lf 1695823)) (lf 62129856913457)) (node (node (lf 113260302033030) (lf 9150341751067296202780) (lf 113260302033030) (lf 113260302033030)) (node (lf 97318524477583) (lf 806229005626982420) (lf 97318524477583) (lf 97318524477583)) (node (lf 53332287332377) (lf 6936714440123032567822) (lf 53332287332377) (lf 53332287332377)) (lf 9372081034554964132026)) (node (node (lf 828746454143238280) (lf 7896161319033439420456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711688377) (lf 639585919782993928) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 1071938082557329428) (lf 8657838175) (lf 8657838175)) (lf 141304359002337)) (node (node (lf 122606218043535) (lf 1135012667536048192) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 990866690986934280) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 9445777897618454413360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 8412526029114077249560) (lf 11074084997) (lf 11074084997)) (node (lf 12550791331) (lf 1112467182681440268) (lf 12550791331) (lf 12550791331)) (node (lf 16040714383) (lf 8191246158425383026700) (lf 16040714383) (lf 16040714383)) (lf 2023603)) (node (node (lf 1812127763) (lf 9150485866255372320796) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191848) (lf 1044933531652653104) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832853147) (lf 8781442890692871716878) (lf 14832853147) (lf 14832853147)) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 1116985074618597416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 8707529810309797806088) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430971941) (lf 7305703376888051138596) (lf 59930430971941) (lf 59930430971941)) (lf 3383707)) (node (node (lf 1368227) (lf 9150611991234194735176) (lf 1368227) (lf 1368227)) (node (lf 14295834757) (lf 8781695088973470040072) (lf 14295834757) (lf 14295834757)) (lf 7315742819) (lf 3244383))) (node (node (node (lf 10134610055) (lf 9150539907251877609496) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 999897532962947084) (lf 59927477723173) (lf 59927477723173)) (node (lf 51133264076883) (lf 8560289126291302236172) (lf 51133264076883) (lf 51133264076883)) (lf 16443547861)) (node (node (lf 117108525670547) (lf 7896017198347805163550) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532083) (lf 1071965570347876403) (lf 1532083) (lf 1532083)) (node (lf 123709890977949) (lf 990869989521817614) (lf 123709890977949) (lf 123709890977949)) (lf 141304358985919)) (node (node (lf 6241361941) (lf 7084387492795500675124) (lf 6241361941) (lf 6241361941)) (node (lf 95507501207548606221221916) (lf 7305649318299359805448) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 61029808365639) (lf 7305757426680649449520) (lf 61029808365639) (lf 61029808365639)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 1144031961552912470) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583378350214) (lf 8781289767206029213708) (lf 963883583378350214) (lf 963883583378350214)) (lf 110016824881924623630434348) (lf 3359091))) (node (node (node (lf 900812294652502148) (lf 9150620972045170425880) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511117) (lf 98415820865550) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568553951430) (lf 8191020979543525720078) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445854497302812360888)) (node (node (lf 10268893331) (lf 7379508369780556333096) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 6493884492663606050824) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 8781695092272004923406) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808609)) (node (node (lf 121508719730837) (lf 7896107285733515526202) (lf 121508719730837) (lf 121508719730837)) (node (lf 7084401006900703232156) (lf 9445525674049088651272) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129454243913) (lf 999895880608448560) (lf 62129454243913) (lf 62129454243913)) (lf 3408183)) (node (node (lf 1384489) (lf 1144050653250650224) (lf 1384489) (lf 1384489)) (node (lf 1646729) (lf 8191048000041778364428) (lf 1646729) (lf 1646729)) (lf 69826438324327) (lf 126451354222603))))) (node (node (node (node (node (lf 155653) (lf 7379400274593406222360) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 1112466082901360648) (lf 57727112224777) (lf 57727112224777)) (node (lf 876621) (lf 7305649320498383061004) (lf 876621) (lf 876621)) (lf 140203773485231)) (node (node (lf 81000834017453136196747268) (lf 7895918118056491204636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 1112511163281424398) (lf 130304812884109) (lf 130304812884109)) (node (lf 53332287348821) (lf 6051225688587089690638) (lf 53332287348821) (lf 53332287348821)) (lf 8389615675)) (node (node (lf 14429642899) (lf 9297996775047603634216) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 8190984947447971807240) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 8117261028144852451348) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590897)) (node (node (lf 990895282651873420) (lf 9371846814931498893376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 8560136001704948105224) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642341) (lf 8191345257408394657840) (lf 66528037642341) (lf 66528037642341)) (lf 3326269))) (node (node (node (lf 1335443) (lf 9297870665461944008728) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 1044933528968298504) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 9445525676248111906828) (lf 6375989263) (lf 6375989263)) (lf 70926084153393)) (node (node (lf 122893) (lf 7084360458003596869660) (lf 122893) (lf 122893)) (node (lf 16040452263) (lf 806241101328810020) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 8560027918612425900046) (lf 66526426767385) (lf 66526426767385)) (lf 70926889361469)) (node (node (lf 1269787) (lf 963862686750916648) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8781289765007005958152) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 7305703371390492999706) (lf 15101321437) (lf 15101321437)) (lf 141304224751809)) (node (node (lf 999903581552427150) (lf 8265105225299742343240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744817) (lf 1152996279988191240) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 1044938474623008828) (lf 128108608659625) (lf 128108608659625)) (lf 3227993))) (node (node (node (lf 11074183301) (lf 864774698855563288) (lf 11074183301) (lf 11074183301)) (node (lf 128655344124076) (lf 806241099718197260) (lf 128655344124076) (lf 128655344124076)) (node (lf 1835214) (lf 990868890010189836) (lf 1835214) (lf 1835214)) (lf 1859763)) (node (node (lf 14161207443) (lf 1008892085954936860) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544936) (lf 1153019922709741616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8560136005003482988558) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131228)) (node (node (lf 1946378253) (lf 9297969755648862617644) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 6936669400828223897608) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 8707655926492527198244) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 55528894341157) (lf 9298276015816687157320) (lf 55528894341157) (lf 55528894341157)) (node (lf 15302459524) (lf 5460875833932270125068) (lf 15302459524) (lf 15302459524)) (lf 1941739) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 9150548914451132366872) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686285) (lf 1071933684510515212) (lf 11879686285) (lf 11879686285)) (node (lf 14295916693) (lf 8781695091172493295628) (lf 14295916693) (lf 14295916693)) (lf 974951)) (node (node (lf 117108257235077) (lf 8265105202209998159902) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 1071977664975962163) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053717661) (lf 1152999578523074574) (lf 139103053717661) (lf 139103053717661)) (lf 140203773386943)) (node (node (lf 51129237020685) (lf 7896107282434980642868) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 8707601867903835865096) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870068535266394310) (lf 8707709976285125509168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244315)) (node (node (lf 8412526040113757855876) (lf 9298276029010826690656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57730333745223) (lf 7305577262904345001996) (lf 57730333745223) (lf 57730333745223)) (lf 139104127590573) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 8412417942723020161048) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 806229004821676040) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 8560027917512914272268) (lf 1794255) (lf 1794255)) (lf 1144045712696787118)) (node (node (lf 11544002701) (lf 9371657643955939688476) (lf 11544002701) (lf 11544002701)) (node (lf 61026049777679) (lf 1062947927880466446) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769431) (lf 8117261024846317568014) (lf 66526963769431) (lf 66526963769431)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 9371810772940340330536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 9445363544462503018504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 792714904183635988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889394241)) (node (node (lf 2080595983) (lf 9371909865326282195008) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 891787498916200456) (lf 17114341567) (lf 17114341567)) (node (lf 66527500738601) (lf 9445723854422925869104) (lf 66527500738601) (lf 66527500738601)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 8486258962213521129496) (lf 1409359877) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 1071931485487259656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1958095) (lf 8191201122429109239820) (lf 1958095) (lf 1958095)) (lf 2056437)) (node (node (lf 401423) (lf 7084387479601361141788) (lf 401423) (lf 401423)) (node (lf 131404458745999) (lf 846775148047990832) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 6936768483318561112078) (lf 1794139) (lf 1794139)) (lf 141304224768237)) (node (node (lf 85232590957988797898440714) (lf 9298167911833444024360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845873339) (lf 6493920521460625080328) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 8707655920994969059354) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 253977) (lf 8486511190180933402696) (lf 253977) (lf 253977)) (node (lf 869299194305118384) (lf 8781641045777941495816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1117020816129425608) (lf 8707908158857985982556) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195229))) (node (node (node (lf 1006706695) (lf 8265042148516679974936) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 1112492471449255948) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 1071933684510818316) (lf 14698586323) (lf 14698586323)) (lf 16980582645)) (node (node (lf 83417800140907063963435012) (lf 1035913683719208988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944616) (lf 1112511166368432188) (lf 105564995944616) (lf 105564995944616)) (node (lf 105180088500219139439820828) (lf 891790797451083790) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 9335178535360133824700)) (node (node (lf 33537051025429) (lf 9298023798844391161900) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 8191047997842755108872) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443613413) (lf 8560136017098110894116) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 8486511197877514797142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 6936615359831718608908) (lf 56630687899719) (lf 56630687899719)) (lf 1925347) (lf 3260781))) (node (node (node (lf 92919001325703) (lf 9298167903037351002136) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218149) (lf 806229005224329230) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364884) (lf 9445804899425009385484) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023655)) (node (node (lf 7822122132367603810436) (lf 1008893185466564638) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1153057309863182440) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135028616763703452) (lf 8781641049076476379150) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445881518900173848766)) (node (node (lf 103914386186389) (lf 963869283820683316) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 7305703361494888349704) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870067985174806694) (lf 8117459201921619902512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)) (node (node (lf 11342766215) (lf 9150621013826612281444) (lf 11342766215) (lf 11342766215)) (node (lf 1646791) (lf 8707529812508821061644) (lf 1646791) (lf 1646791)) (lf 1135037413930598572) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 9297861658262689251352) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 792708309194244104) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315628109) (lf 6936768482219049484300) (lf 7315628109) (lf 7315628109)) (lf 70926084202605)) (node (node (lf 81605370723245044522893318) (lf 8412471988117571960860) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819243183) (lf 1071955127135223822) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 8781343811501069385742) (lf 66526426882073) (lf 66526426882073)) (lf 17114816699)) (node (node (lf 5972893705) (lf 900812291967615016) (lf 5972893705) (lf 5972893705)) (node (lf 16711622837) (lf 6493893499862860808200) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 8781442893991406600212) (lf 6510338141) (lf 6510338141)) (lf 70926084087873)) (node (node (lf 87421577519247) (lf 9371954901322555981888) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 8707754990291166740488) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 9445732861622180626480) (lf 62129453998121) (lf 62129453998121)) (lf 3162443))) (node (node (node (lf 2483200005) (lf 7895981166252251250712) (lf 2483200005) (lf 2483200005)) (node (lf 15772016813) (lf 1153019920025387016) (lf 15772016813) (lf 15772016813)) (node (lf 13893165199) (lf 9445579719443640451084) (lf 13893165199) (lf 13893165199)) (lf 2056439)) (node (node (lf 401417) (lf 7896107269240841109532) (lf 401417) (lf 401417)) (node (lf 4362477609) (lf 990890336124108848) (lf 4362477609) (lf 4362477609)) (node (lf 14967087323) (lf 8191147080333092323342) (lf 14967087323) (lf 14967087323)) (lf 139105067049149)) (node (node (lf 120409073901723) (lf 9150611973642008690728) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 8117233999950018412552) (lf 16845856923) (lf 16845856923)) (node (lf 15504007331) (lf 8560136011600552755226) (lf 15504007331) (lf 15504007331)) (lf 3162371)) (node (node (lf 794689) (lf 9371954905720602493000) (lf 794689) (lf 794689)) (node (lf 1153027620096901296) (lf 8781650052977196253192) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1117020815994978472) (lf 3342685))) (node (node (node (lf 10134560903) (lf 7896161310237346398232) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 135799081992204) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 8707854071681992327180) (lf 14698569875) (lf 14698569875)) (lf 16980549861)) (node (node (lf 83418980840616371656237060) (lf 1134992876326748188) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 417827) (lf 1153024870713393212) (lf 417827) (lf 417827)) (node (lf 105181121531399715324264476) (lf 8707754993589701623822) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 115457138711704186634747966)) (node (node (lf 51131384569883) (lf 1135001672419770412) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 9445426594857286320136) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074085041039229092) (lf 8560289139485441769508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178773)) (node (node (lf 125905692598437) (lf 1035945569556414550) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 8190993956846249820172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 110016824881924623630630988) (lf 3285391))) (node (node (node (lf 900812293645844612) (lf 9298185917435860516888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915728511141) (lf 1112485874513608718) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609976631495) (lf 7305577264003856629774) (lf 122609976631495) (lf 122609976631495)) (lf 66527500640313)) (node (node (lf 7822230220957885309060) (lf 774711502401011752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564857) (lf 5460866824533992112136) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 8781650056275731136526) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841393)) (node (node (lf 121508719730843) (lf 1144013269855240244) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472877) (lf 8560081958509419560968) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731273498697) (lf 8781541988576371720240) (lf 57731273498697) (lf 57731273498697)) (lf 3326245)) (node (node (lf 11745419399) (lf 1135033558256975974) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 7305604284502109274124) (lf 13490512009) (lf 13490512009)) (lf 69826572574823) (lf 963880277192015883)))) (node (node (node (node (lf 1204357) (lf 7379409281792660979736) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 98415418212360) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 8191147079233580695564) (lf 6375989319) (lf 6375989319)) (lf 70926084202545)) (node (node (lf 113261375774854) (lf 6641602571436743295004) (lf 113261375774854) (lf 113261375774854)) (node (lf 105015240155279) (lf 1071938082557026324) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526426865689) (lf 7305649321597894688782) (lf 66526426865689) (lf 66526426865689)) (lf 2072701)) (node (node (lf 84122707067016) (lf 8265096200508301541416) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416524441) (lf 8117206978352254140424) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313305) (lf 1153002877057957908) (lf 70925010313305) (lf 70925010313305)) (lf 141304359002305)) (node (node (lf 122608365592719) (lf 1144019866925006912) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575921) (lf 999873890375893000) (lf 4362575921) (lf 4362575921)) (node (lf 108807751488355205487591464) (lf 8781713125362212110384) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293515))) (node (node (node (lf 1122437) (lf 8486313005409049673752) (lf 1122437) (lf 1122437)) (node (lf 15772115119) (lf 806229005090111500) (lf 15772115119) (lf 15772115119)) (node (lf 15101190345) (lf 8560181039900245147660) (lf 15101190345) (lf 15101190345)) (lf 2056419)) (node (node (lf 10134659219) (lf 8265105201110486532124) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 1062947930162167856) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 9445525677347623534606) (lf 14967070931) (lf 14967070931)) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 1134999473396514856) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 8781316786604770230280) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241507) (lf 792723700276658212) (lf 15638241507) (lf 15638241507)) (lf 3178761)) (node (node (lf 1859747) (lf 1035937872975020104) (lf 1859747) (lf 1859747)) (node (lf 15369576581) (lf 9445777875628221857800) (lf 15369576581) (lf 15369576581)) (lf 8255283307) (lf 3277151))) (node (node (node (lf 11208351879) (lf 9298113859841822457880) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1112511163147206668) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672078421) (lf 8707863078881247084556) (lf 64327672078421) (lf 64327672078421)) (lf 16443547829)) (node (node (lf 86321931657349) (lf 7896071241543333707806) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466531) (lf 120958292295768) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 999877188910776334) (lf 121510733455517) (lf 121510733455517)) (lf 141304358887647)) (node (node (lf 4093878285) (lf 9297996781644673400884) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899919622172) (lf 738665111585325064) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108608643271) (lf 846773492874969136) (lf 128108608643271) (lf 128108608643271)) (lf 3326229)) (node (node (lf 8412526040113757855906) (lf 9372081014206750490710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035941177416278150) (lf 9445372553860781031436) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 110016824868412175078228012) (lf 3424627))) (node (node (node (lf 106507) (lf 1116976278525575192) (lf 106507) (lf 106507)) (node (lf 130304812916909) (lf 135799216209934) (lf 130304812916909) (lf 130304812916909)) (node (lf 1108007568553951382) (lf 8559955861018387841038) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284664)) (node (node (lf 10671562903) (lf 810740299420041256) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 6936606350433440595976) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 9445777878926756741134) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808577)) (node (node (lf 121508719730829) (lf 7896107289032050409536) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697964) (lf 7305757404690416893960) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129454243881) (lf 1044931877553242160) (lf 62129454243881) (lf 62129454243881)) (lf 3424567)) (node (node (lf 22542605918217) (lf 1144052852273938544) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 8559982881516640485388) (lf 15638012041) (lf 15638012041)) (lf 69826438291503) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 286725) (lf 7822122132363240767512) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 806222407751811080) (lf 57727649128457) (lf 57727649128457)) (node (lf 876611) (lf 738667310608580620) (lf 876611) (lf 876611)) (lf 1144045712696983758)) (node (node (lf 94568470126724) (lf 8264852999531353325596) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 1044933529370951694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 6493947546356924235790) (lf 66526426882133) (lf 66526426882133)) (lf 8523833403)) (node (node (lf 10671546503) (lf 8265006128515753967656) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 8559919828922833928200) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 8560027921910960783380) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849)) (node (node (lf 8117414155484147122316) (lf 8265105220901695832128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575611) (lf 8707709954294892953608) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227529) (lf 8560280138883256778800) (lf 62129454227529) (lf 62129454227529)) (lf 3350935))) (node (node (node (lf 89070240841860) (lf 6641584554839210524696) (lf 89070240841860) (lf 89070240841860)) (node (lf 6789194545579406164104) (lf 1112516660436992008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 7305757406889440149516) (lf 7449731087) (lf 7449731087)) (lf 13577380161132323242032)) (node (node (lf 3288457229) (lf 7379508363183486566428) (lf 3288457229) (lf 3288457229)) (node (lf 12819226767) (lf 1044933530847346724) (lf 12819226767) (lf 12819226767)) (node (lf 103971162662587912732344344) (lf 8707601871202370748430) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 68727329235005)) (node (node (lf 32437673615379) (lf 9150548923247225389096) (lf 32437673615379) (lf 32437673615379)) (node (lf 11585104751532957909018) (lf 9445372551661757775880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821471) (lf 792718202718519322) (lf 17248821471) (lf 17248821471)) (lf 141304224555201)) (node (node (lf 8191210140077751713934) (lf 8486466154184659615816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 8191345235418162102280) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608430249) (lf 1071960072789884988) (lf 128108608430249) (lf 128108608430249)) (lf 3277145))) (node (node (node (lf 1220741) (lf 9298023787849274884120) (lf 1220741) (lf 1220741)) (node (lf 128655344107682) (lf 792710508217499660) (lf 128655344107682) (lf 128655344107682)) (node (lf 1835208) (lf 999876089399148556) (lf 1835208) (lf 1835208)) (lf 1728691)) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 1153057306105086000) (lf 97318457409704) (lf 97318457409704)) (node (lf 9224371956933029675162) (lf 8707709957593427836942) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196)) (node (node (lf 4093878299) (lf 7084387488397454164012) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 7305604282303086018568) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 8781442902787499622436) (lf 130307766132901) (lf 130307766132901)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 8265105231896812109908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358554284164) (lf 5682236762817187397644) (lf 125358554284164) (lf 125358554284164)) (lf 16040943843) (lf 3178861))) (node (node (node (lf 1122313) (lf 9371909843336049639448) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 1071955127001006092) (lf 15906250925) (lf 15906250925)) (node (lf 16443482325) (lf 9445777877827245113356) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 117110136316053) (lf 8486466131094915432478) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1071977669606621276) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520916) (lf 8191345238716696985614) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099734106334)) (node (node (lf 51131384569877) (lf 8486403092794760036404) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 8781388844198808289288) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266394278) (lf 8781496952580097933360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293467)) (node (node (lf 3154452519) (lf 9372063005305799114848) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964745) (lf 666609716570521612) (lf 48933166964745) (lf 48933166964745)) (lf 138554371817700) (lf 3375485)))) (node (node (node (node (lf 155659) (lf 8486204919017992585240) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 1112473779482869768) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925327) (lf 8707601870102859120652) (lf 1925327) (lf 1925327)) (lf 1144045712428351662)) (node (node (lf 94568470126724) (lf 7084306414808068325404) (lf 94568470126724) (lf 94568470126724)) (node (lf 61027123585039) (lf 1062927585371848718) (lf 61027123585039) (lf 61027123585039)) (node (lf 53332287348761) (lf 8191048001141289992206) (lf 53332287348761) (lf 53332287348761)) (lf 16980598971)) (node (node (lf 1677893641) (lf 7896107275837910876200) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 5460875831733246869512) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8117360107336654782484) (lf 1843297) (lf 1843297)) (lf 70926621089889)) (node (node (lf 6375596059) (lf 1008911877164236864) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 8117459179931387346952) (lf 12819325103) (lf 12819325103)) (node (lf 57731139051561) (lf 8560289146082511536176) (lf 57731139051561) (lf 57731139051561)) (lf 3260743))) (node (node (node (lf 2483101701) (lf 756688307798474776) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123400) (lf 1071955126732570632) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695887) (lf 8560136003903971360780) (lf 1695887) (lf 1695887)) (lf 2007267)) (node (node (lf 106505) (lf 7896071240443822080028) (lf 106505) (lf 106505)) (node (lf 8781505959783715618958) (lf 1112492473865175088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376104027) (lf 7305703364793423233038) (lf 6376104027) (lf 6376104027)) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 9371954888128416448552) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 6936642379230459625480) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772459235) (lf 8781442897289941483546) (lf 15772459235) (lf 15772459235)) (lf 1157564759124213952)) (node (node (lf 532511) (lf 1008916275210747976) (lf 532511) (lf 532511)) (node (lf 1153027620231151800) (lf 9445723832432693313544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117020816129425576) (lf 8781695135152958406748) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244381))) (node (node (node (lf 4764803079) (lf 8486403077401597247512) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 891811141905858572) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1152998479011446796) (lf 14295916691) (lf 14295916691)) (lf 16712114405)) (node (node (lf 83418980732527781374738436) (lf 9150620974244193681436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 1062952878165819452) (lf 1466419) (lf 1466419)) (node (lf 105181121531399715726983196) (lf 8117459183229922230286) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872510601273245884)) (node (node (lf 51129237069845) (lf 8412616112101741101100) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 8559982879317617229832) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 8560181053094384680996) (lf 134706081079461) (lf 134706081079461)) (lf 3326221)) (node (node (lf 88255274414894044227608580) (lf 1008923971792142422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848834) (lf 7305550241306580729868) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2056427) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 8486529178191163850776) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 806234502782550030) (lf 12684992653) (lf 12684992653)) (node (lf 1761367) (lf 5682263785514463297550) (lf 1761367) (lf 1761367)) (lf 2023639)) (node (node (lf 7822230220957885309074) (lf 1035914783230836766) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 1071986461069115443) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 9445723835731228196878) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 121506572230805) (lf 9298122882434240004148) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557138589) (lf 792708307113869320) (lf 106115557138589) (lf 106115557138589)) (node (lf 1908841) (lf 8191246178216592326704) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 15503532199) (lf 1117018059967430756) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 8781316788803793485836) (lf 15638012103) (lf 15638012103)) (lf 138554371768492) (lf 3178881)))) (node (node (node (node (lf 548899) (lf 9371648634557661675544) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 1112485874110955528) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241755149) (lf 7305703363693911605260) (lf 6241755149) (lf 6241755149)) (lf 62129856946225)) (node (node (lf 96217938911367) (lf 8486258964412544385052) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702671) (lf 1112519959374577678) (lf 11879702671) (lf 11879702671)) (node (lf 53332287332425) (lf 9445426598155821203470) (lf 53332287332425) (lf 53332287332425)) (lf 16846250171)) (node (node (lf 84122774184073) (lf 9150485872852442087464) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 6936615357632695353352) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329689) (lf 9445525680646158417940) (lf 70925010329689) (lf 70925010329689)) (lf 116061638510497148659695712)) (node (node (lf 105014032031887) (lf 1035933474928508992) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 8781541966586139164680) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 8707908134668730171440) (lf 66527500509225) (lf 66527500509225)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 783709905562746904) (lf 9463472261) (lf 9463472261)) (node (lf 12550774947) (lf 1153057303420731400) (lf 12550774947) (lf 12550774947)) (node (lf 16040845519) (lf 891789697939456012) (lf 16040845519) (lf 16040845519)) (lf 2023651)) (node (node (lf 1204243) (lf 8265042150715703230492) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 1112510066051481648) (lf 7583703081) (lf 7583703081)) (node (lf 14832853203) (lf 8560081961807954444302) (lf 14832853203) (lf 14832853203)) (lf 141304224719037)) (node (node (lf 837756402579759250) (lf 1035920280788975656) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 8191020976244990836744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1053968771944571042) (lf 8560280126788628873242) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3318163)) (node (node (lf 1351843) (lf 8486529204579442917448) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 9445732839631948070920) (lf 581699) (lf 581699)) (lf 1925227) (lf 3162463))) (node (node (node (lf 11208302727) (lf 8265096191712208519192) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 990890333708189708) (lf 59926672416781) (lf 59926672416781)) (node (lf 981902380739747986) (lf 8781641047976964751372) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549845)) (node (node (lf 86321931657363) (lf 756691606333358110) (lf 86321931657363) (lf 86321931657363)) (node (lf 417811) (lf 1153057306910392380) (lf 417811) (lf 417811)) (node (lf 123709890978005) (lf 8781541969884674048014) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634616894)) (node (node (lf 1946329101) (lf 1144008871808729132) (lf 1946329101) (lf 1946329101)) (node (lf 33538661785629) (lf 6493992579054663139336) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892455) (lf 8707908128071660404772) (lf 1892455) (lf 1892455)) (lf 3195157)) (node (node (lf 125906229469349) (lf 9150621006130030886998) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 8559928838321111941132) (lf 127008023044231) (lf 127008023044231)) (lf 110016824881924623630630956) (lf 3309935))) (node (node (node (lf 7379454317793297612932) (lf 9371972893730832941080) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 891811142040076302) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631447) (lf 666610816082149390) (lf 122609976631447) (lf 122609976631447)) (lf 141303956185273)) (node (node (lf 2080563219) (lf 9150359772062875484200) (lf 2080563219) (lf 2080563219)) (node (lf 1515687) (lf 5682227753418909384712) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 9445732842930482954254) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 103914386137229) (lf 9372062981116543303732) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 8707655911099364409352) (lf 139101174472861) (lf 139101174472861)) (node (lf 57731273498665) (lf 9445624775231123537968) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 15503581351) (lf 1144040757645934694) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 693631314334793740) (lf 128106595147913) (lf 128106595147913)) (lf 62129856897071) (lf 117655261069323)))) (node (node (node (node (lf 1335429) (lf 8264852997332330070040) (lf 1335429) (lf 1335429)) (node (lf 101716705222793) (lf 990890333439754248) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731143) (lf 8560081960708442816524) (lf 7449731143) (lf 7449731143)) (lf 70926084186217)) (node (node (lf 113261375897743) (lf 6862963500321660567580) (lf 113261375897743) (lf 113261375897743)) (node (lf 131404458762415) (lf 990890334647713818) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526963769417) (lf 738668410120208398) (lf 66526963769417) (lf 66526963769417)) (lf 68727731888189)) (node (node (lf 101165338640532) (lf 9150539916047970631720) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622825) (lf 8190993954647226564616) (lf 16711622825) (lf 16711622825)) (node (lf 6510321753) (lf 8560280123490093989908) (lf 6510321753) (lf 6510321753)) (lf 141304358969569)) (node (node (lf 999886538786652302) (lf 9298276011418640646208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575997) (lf 1044909887320686600) (lf 8657575997) (lf 8657575997)) (node (lf 108807751488355205353373736) (lf 9445795912016963928112) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 810731503327019032) (lf 10000375941) (lf 10000375941)) (node (lf 15772115107) (lf 1112473779751305228) (lf 15772115107) (lf 15772115107)) (node (lf 15034073288) (lf 8707754992490189996044) (lf 15034073288) (lf 15034073288)) (lf 2056403)) (node (node (lf 10403094675) (lf 8486466129995403804700) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 1112518862144634928) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846151899) (lf 7305757407988951777294) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 981886983952621714) (lf 1144006672785473576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 9445399573259522048008) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676963) (lf 8117360116132747804708) (lf 15906676963) (lf 15906676963)) (lf 3211529)) (node (node (lf 1351717) (lf 9150620998433449492552) (lf 1351717) (lf 1351717)) (node (lf 15369674885) (lf 8781713103371979554824) (lf 15369674885) (lf 15369674885)) (lf 16040960235) (lf 3318163))) (node (node (node (lf 13355835527) (lf 8265105198911463276568) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 1044933529236733964) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076821) (lf 8781650055176219508748) (lf 51133264076821) (lf 51133264076821)) (lf 16443416757)) (node (node (lf 99516339658901) (lf 7896107270340352737310) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466515) (lf 135805256138840) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 1044913185855569934) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615)) (node (node (lf 6241361933) (lf 7896071253637961613364) (lf 6241361933) (lf 6241361933)) (node (lf 95509714816837451367415836) (lf 8117306057544056471560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407277777095) (lf 8117414165925346115632) (lf 131407277777095) (lf 131407277777095)) (lf 3326231)) (node (node (lf 8412490009117514285188) (lf 1117015860944175200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789254) (lf 5682263784414951669772) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 110016824881924623227781164) (lf 3252619))) (node (node (node (lf 122891) (lf 1134990677303492632) (lf 122891) (lf 122891)) (node (lf 130304007577741) (lf 990890333842407438) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 8707529813608332689422) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 9297969753449839362088) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 7305541231908302716936) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 8781713106670514438158) (lf 140202833862871) (lf 140202833862871)) (lf 70927023743073)) (node (node (lf 846763051944411276) (lf 8265042170506912530496) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 846751502642413576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500755017) (lf 1062946276331159600) (lf 66527500755017) (lf 66527500755017)) (lf 3391803)) (node (node (lf 26940786647049) (lf 9372081032898448162936) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 8707556834106585333772) (lf 15638012041) (lf 15638012041)) (lf 110621361578709332567834702) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p26118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a4706485b8cd2216a701c66d1c0508c633682308dcf19ac37346ef8cd61bba374c66b0dd119fe334867e8cf719a433d46798cd219e2376c66b0dd9032616f80c885db0b6417645698cda15a26dbc66d1b6d15b6336856c8acb19b42b24db38cda36ca2b3c66d0acd15ae336856a8ccf19bc333447b8cde11ea241c66f090511f6337847c890319bc24042ab88760aaa31dc63b1cc538ae2178e6a8ccb09b471845a98b5238aa330c6610cc93c2e02f84351bb11ef63ea87bc9e13009411b813c9e0f09847174f058092119c781c55307913c0621984129dff1b4c4fd4ee189723b8277ec29506623a4277dc03b036e009a77cc47108160f443cb87e50f150a6e14d830c8faf1efc3eb4ef78a7a15243244e618876398277ac2951de7015402b830c8b3315642cc4ef184ca0232777c03701111d163c3874480f7088c03cc079003601ea776c6550d8d3bae2e5829904853ba6294844483cb1aa426841dd83ca007c0ee42ab80ba0aac04e4ee7862203aa772c44d098d3b8e0ca830c9dc312dc3244edf9cb61772112c22506191d8e3f287629dbb0aa47594e918b9a3a4276dc5b50b6614b42b64eaf898206647574d339a662fcc0a48c2a9a6705140af8d329db307541154ed7816a2e1a76ac0490789076616d81d89da712d42744eaf9d5e04e2768c6930dd53b3e35485da9d9b0a9c1864ecb80a600e40384ec9988e19cc62d433785b60e4419b4ec782ba051c0b08bf89d8b008c6de491d8cd22472761c63d0b9215a43084ec18a42134275fc2db066d1d8615485cb04851d563b080cf0fc61d5275ec0b316153aee2e786489d7309ac75bc1b7048d11fe337847e8ef31e1c3bc4eb588961922759c5cb0c193ac609f8eaf8042026a749c2a90b963a4a756c3fd1ca53aae74e86489d5303f47284e678332399a3abc7e50ead3a9e1fc843e9d4b0c141d64ea389ce119c750c4611d2d1d663ef87589d3f06dc0f04e9d8b9a104a74dc5cf0b9a192274cc811075622c274bce95082538fe3378e3e9d2b17242e386489d27092401180a09d2306f41244e8f8dba1832746c0b5015a2c62745c04104d6023a743c5cb1d0d3a262e584129d0f09ac7174e85836e076a741c51309a13a060298dbc9cff0fec7294e1184d6384273bc041036e39da73ec52708891e063ea87808e9f1e1c3a74e7b8552027273cc6d90c191eb63f287ac9cef09ac0ed4e75896a142a739c2a90b9638ba738c16109a139be021854b078939b605f86ce9cd7014c04d4e698b960922733c0bf098204e2732c66f0cd6141a731c2ff0c8a159a730c2a10139397e0db82868d6f00f403b46b18d621adc3244e5d8bb6396e3e787b29cb30b7c16e80269caf37042ed4e558abe0fbc1ee4e53808e11a41e14e5180ea01cc18e811e9c9f106401880851b8217623e7c7bf0f9d393618e81209c97103c20885089c93041423e46eb8cd61baa3cfc79f081519f6334867c8b5719a42d547418fbe1d02340c6690d011f263f287c89bc319a46f04e4786423782722c15f1a510c7e334831f0cf5390e25981930251390618283b29c0b1e243e345ab8b56381271fc44b08fd38f60528cbc9c770e5c3054e398cd61a2437342ef85b20dc4187865905d9068e16c82ee833f067c18281a29c6f34dc0a28c528fb719a432983150cf51cee39d87db0c5138d6296856885d70b641754e338d121ba2718c5c51c5f06dc121475b8faa1d6a367c4bb02711b2e367862d0d9538b63378101089611f2715c6690c9e216a714c6550d9a389e31e85549c4719a47114e258cae1b3248dc66912350ed633681f30a6a159a091c62d0c7e11b208ec12305f204721d8c3b505ea0ec2711c31f0ca219fa710c99513c61c444f34e1f863a0484183822c9c3b0bd4181822c9c3726644fc86f713f5386605f81389c2f010c0444e15863a08ba709c0e10f8700fc04443ab863204821d2c3ab074a0c3239bc7370f853846020808a9c1f00fc0bc80889c1b0c6c3404e0b80860f123bbc2f10eee1f843be4e098cd23812703c0430115381618f8680923f247c18286ec84ef09dc04549218202048248fc66b08fa18fc373423183de15aa115c22b05ee08c242dc31f0cfd215e42b885b10ca1214435491d86421a0248dc3210cfd126624c89271256121448f449989322484243891c8933123424c891a90af215442f848710ad2156246849910a9380e0fb852d0acd380632786789bff0a643054dfd861e0eba6fdc74b0f631f543d84df98caa19226fbc5c5082537d62df84129be7143c22247738f7e1dca6f8c4bd0c9137be2df85e89bdb09fc0454deb8852110a6f4c42f0885379e26084129b8f111c22184e11b8d379635485dc9bc7007c6ed4de18c9a19f26efc273011537762178dd89bb709940454dd9852e02726ebc023003e375611180749ba70c7411447898fc61e226e8c023003e01d26e7c6170bb1373610a80749b97007c1e24dc9885a110a06ec3990d1203726e3c42b0a5537163f187609b871d8c3f287509b831f3c3df874c9b7f1d243b7c7df0edd36f6217809c81bb19ac282871b0dd5035e06b80dd004d36ee21b860e83b30e4c34a833683a307440ec80269b730c6408f4db783ee15b26dacdb513e6162449c4db58ae215dc49d45758ae215d44e04db383de159a333c10108f9083e110820f06191996332866713ad) (q (ReplayFast.packedGroup 6 0xcac09e41f1804e39640f8830c8d171a2c3468412a0a7006c01181e2a0a30fdc02c8854878f16a471183c68e631cc4397864d10b5413e2e58f06a09b0e1c75f436f86de0eba7bac05f1ee91b5634186d485d719643478ebf05ea0e3c33282eaa09716fc2f546898d121baa741c4af1d05412625a9047886e104a3cac3b70f2941162ac90429b771b746dd401980321e4a821c59b0e6e1e42820c68f048d40fe13081b7082212ec25c8e2f048e0a5475f503d87321bba81dc69d09cd09de02082769feb3fd470c5039882217a281bc4bb09d140d602d83a49e4711ac7915033897604f2265c7b109953e4e2f785e90d163e4a818cf3d095e3aa2817c0490a960f22816c289013d40ae2e185c108ce118432450298eea1f423cacedd0b721e52284c4390a11409e258877c9f333e6432450258a6214b401383df07ba10c471a5023886238b2810c43107b9407e26081a49e1302fc7844f3b8b963cea7c2c5cb1f0940763b781ca9e233c443bd4f839f0613d280dc68f1d7d40660cd809aa02f008c1215015897e404e2e78412a02312fc25e8fe8a01f1f3c3bd47958f1a1e527d0c3fd1f4140360b58e16a01700fc1f88f531c260f0a735c439033a39aa804c4331d2d3c267848026a00f00dc802c1730111400e350852109a9400601b8dda9de305cc7784fff89ea1e5c3d54ffd887206647924ffb8da6205a7fcc4eb09d2195c34586489fef02e47dd43938d2a0e4c3744ff5872204f27f9c4151b9e3fc672d8f609fdf1e6c3c74fed8f623d827f5c4c509863fa629f854d0c913aa63d8840a892f3aa40394485892e12141e84fe782e6385a7f1c053053608347f14fe58e9e02127f1c1191d953f8608484809b9f16e46e7422580a63762108c21104493f7e2588fbb0a2a37147964fdd8caa15527edc4230ebd3f660a284b3031e13d43dc87bb0ec61e34094800b07a10a6e04d829b01393f5e18982ec9fab09840ed4fd3819e1d763ae87b49fa306dc13681de9d9b0a8c7664fcf83360674186429b872a0a6a7e6c45308fd3f2e0c5809a9ec314547b04fc98016033a7e3c16f1f8b02fc09e4fc3896a139a23bc47708ad3f06060847508ad3efe38588149f7b0bd40d04fbb831e12cc0944fb980b601741864edd883e3b72771c1971dc53ede7ca84129f6b119478c4fb382323bca05bc0b7019d3ec601181e09f57117c7d54faf80c60c327d6c0b9019d3eae08880ce9e2706dc7894fa98b7e3cea7d3c1bd0a6d215621988549f4b144c2654fa38eb21d927c0c6531f013e862a28e489f3f11c41e74f9d8ab2269a7cdc29304853e66075865f01d93e5e2388f3d1f160f3e20f8559079d3e562e18f938b82192277fc6731dfd3e4607580ed0cbe0baa7c7c65d03453e3635c85ea9f171e343d74f8988e20f427c3c2670bd13e1615482489f071df43dc4f81862a19f207ac5511da903be07a801d01dd3dfe25c84bb1d7d3df62e2826704853dee29f854d07723b8427685e108253de626186489e93052c7a44f558b8a099c7aa4f77806e377a7bac435013939ee21d8e7a9ea700f47a94f738622197c1764f7184fe381a7b7c0490aa20f227b6c3930d2a1bba7b5c52d0acd3da620785e89ecf112c23e4f65806e022a7b1c2970cc93d8625784cc9e7b12bc79e4f5f8a8e17a27aec38f1d7d3d6e27a8f598f7a1e3a7abc6570d911cf63c4873c9eab15142f44f5387e201640394f518172053c0944f4f8d320cda7a6c30d1e97040c08380269e9302e40944f47882a1a8431185de9e8b00840394f4384ca3baa7a0c55f07b13cfe29d859a9e7b14442664f3b886e379a79ccebf1d213cde1e18f358cb61552799c035039e034c29c845907913cc623888389e5f1e643d74f2d8f561332795cef300e13ca63ae87d09e4f09947034f25852e027a791c4650c913c860b2803101093c7e02383c89e3b176c78dc40909a13c662a185530c91168632785a10a5a155278bc01303953c562ab83d49e2709840ef4f118fae1802787c03d1e1b01641f880749df737142588129002a1d7a096c0b902593b762ac83d29d870f4c757c6011d271f5c3c84e8f807608540384e79808e11a41e44e63841e0b2a72fc3ef1ca5395614b82ca9c9f103c1214e43886a017c050491f8b9639a472f824490ab157c1ee420d841a087c18647f3886a017c04d47eb80b23bea3f4c32508763a4a3f2c6351d851f8e03e8e4e8fc310dc73e47df8b9239e23eec4371d1d1f560408e428f7f19ac48f46d789462152193c2d3064d198e33186d68dab198c36a43d5876e0f52096c081025904ae040812a879f0edc1e743d3876e0f4a2bac5730ae904a60408128812b01fc04a43d1876e0f42042c07d01091ede21d8edc8f4f10e4757478788663952314c7e10c510bc63f082f081f31e1c07c40198f0e00623c2c7870f091dd63c387748ed31e1c3b4475d8f0e1d723a9c7870ea51df63f2877c8edb1f943b647a58fd61fa23bfc7eb0efd1e763df87f28f071efc3c1479b8faa1e9a3ccc7df0f491e363ef878c8ebf1f8c3af47358fc61cd23cbc7e30f6d18a63ee862888171e6c20547958f32102a3bec79708151dee3ce840a8ebf1e5420542f18efa0bc239cc77b05e103e63af80f880331ce400c47358e6a0062724c03d0789391e3348e469c6b114c7244e338cd638ca718c66d1c6938063348e009c1b) (ReplayFast.packedGroup 6 0x376c6b44ad5a1722e2c01b8ad715aa0462867c42907b5416601b805908524162866c4310825136626c8412a17342e40578c34a19712bc26850b9815202d485c4fcb80963f2a7fbc1431fed43262e582449f5b050c7d650c78ca219e274bc46109ae3a5a862c3f9218937fe2e58dfea18b152c76a50c3876e12bc20e875ea1830fe46e450bf8c1618241cc85c90a0a1baa85ec3e90f2942ee29c83c0a173332c7278d68a16f0fe42a283c4a16b10a41f68442a16717141214f4f807a0fc41e14135826a3d3a047c03f011d42c603f805107ca1e52857c44b08f5413e1fd84429fb712bc7ed4ebf87d23b72715c5b90c2617623f2c3fb1b911f563f28ebe8233014c71581191d01183e05c87d48c13183c20786089f1302fc09b4ec7883a3e22699c101023d1c9614c904e89c73b1c699437b89c60dea18dc725063637826dfc64d0cf11a0e1cb86ec8cc71a0c33146539b7e073218ac653062942b61c583ae862b0c5433f50ab8d7617aa854c6c30bd5429e20c808482330e540398075020e125c08c81eb0619370e328891a8fab064c3ea8dc312210dce1b983b085c700ec171821903b51a3625d868ca14b1b0432450a1897605d4850505582da4152851c05f004d4286195813aa13f05c404640418082427a140c0410502022a84fc281011d427621a805f0fe60f6c0c5846f09e9426e02c8074a1330cc4120509780a23b7284ac45f094d424e1508f74a12309640424e4f84ca393a847c7031301423601183b507b90f4e20f83d29d5f107c75783d2a11700ec789508988520fd402c83dca10f14b42b2473d8e7a01aa012c241004a04f2842c2e903b538be1348e2ea10705b4733508185061714834507f8a9e1504324507d8d5216e4690507b8656091283cc26d1d6d393e14b808b0036007c727809ca0ef014c24b8e2aa0eb0f9c02784711eb60f42839c4b1029204a2838c1610a2a12bc20a81e4a0df00dc137808aa0db0ff4724506b87da0f02834c1b70656091a1e9c04f07a5419e29f854d1dc2139a832c5250881418e0db8240a0c3151c2f7505d87da0f0a82cc3f500e60f6c0808e50a0af031c22b50378a4e10fa606cc0d0109195e32b846ca0431aec2f7500b874e084c1664faf896a37da030c0611f5d350e1cf8d429fff05cc81b4fb1885210ac2414f4180860f226f6c1b703c5350e1d08d649553017c21a83da929b10cc7a0494986320eba4a3c30505ea0482038cfb100e1251621784449287108455440ef82f603ba4a0c4df0cae1b12489c50511430e64376489d82fa023a1abc47f204211f2072c0e501b2009a1a9cf19069f01241e4434986a60d5c1a4895a868b0d3c19f889d0676228219fc34f067e0d144a148e39bda245c2bc8912913f11f41f0434f913e25041a7894691c328f452d819314710d466a18c1686830d044a68945067625221a0c341128e0d1c4a1434186820d444a045df91c2238c24688de8baf03fc07d8026880b175c20285de9fc7080417081ce9ea308040ff8b389d9701340288afe909b041401344a38cda19ac30844a1872a0e44734448f8942128c247884d091a214a247c495091e26c2251c4a1134a212c25189aa89433b2c250885f093e2192250c4a509422742765c48b0922124c4354e6b85e619fa488c051084202522c7c58f1221395e103820116c938662c088cc9bdb164c2be89be939715ec2c8859512712726208840d138f19b4335860690af01841ee46d78602126e0328e588913215c36b849b091e12244e5449b9392126c4e846d7893a1b5c24a89c69a9f168c718458f9a9e163c2ca85871269163e6a7893b0b1e27ba6a7c5910b2e162c49949119222353c4dc858d1381353e2c485931375244648a89170b0a24426a1cc1d08e23062652c42d087d30366fd84cc96c7104409a8248820f041c07e80728337066c6528d43016a02cc0568b631a9e3032652cf271949356601b8dec994b303405780a516c608946524d57885e11026aac6d309ed354e21584449aa305f413d808c9a9f00dc65280531c560fec24b4d4d863a08b2690c4191cae0212683c471155301441e84aa788e201f420b8f3d0a2212bc3d587890f2e1d7c1ea85fb09e51f0e2588f508ef3171412342bb84e6381a13fc45f1e79066e7ff803f0336377c6ab419b9ffe00fc0cd8ca5011602b482b419b9ffe383c6a984151a0e2d8c13f8d55007e2aa45538053087239ac04e809b0512066c7f18d4301161f0c12581771a9a1aa41ce82a91d9a356408c86170b723b2c2ed81fb0fa21de415d4d079ffe00fc683427f9aa23ffc01f827f16c6341e05a8ddb1a8509fe1fd827f1ffe1f0c0b58d21031e383c6a98511095e00fc68383c3201611646a784cd083a386213fcfff007e022c7078d53082a355c13f8d43015a110c2178ca49fff2aa45538c0d015e02940598b63194a350c01c80531c5610bc04e839505423f8c82c8d59032a066c1f183f51a4235546a88d4f084614642388fd89c3311c47ff4d079a0e05045548aa720ba2d8c8308c0d028a02940af80b31a4232946a98d43097638642178197032a3f8a830cd0702821f0a82ecd07028202bc3e18c0c9a0f0504683905d181a05646a6808d011209ec01b8d43016a2d8a82fc26f011941760ab8d06a0b7013c1e84225885e089282cc07300ea03f4106505784ca350a82ac0bf0d1b))) (q (q (ReplayFast.packedGroup 6 0x7d60058ec683e307c40fa830ca08310ac2214025865600926dbd0411eb90c6e2f785e91bde0b3416385c1063636dc2d7518f84ce17aa873c16921ce1a94741502184fa40828c6c41109d9193e22385b30a5237243278edaa31706ec1244f998d4a1352769c5251da53cae0de80fd1f31045e08b8f2a8bdb1b0c2f64fb3807201d47d98078a3130c8408f43f784460fda8c3c157010916ce33686690b6546161d482cca3070b6416e81da87470a541d182c29dd70a5c775468d82ea1a328c0c26320f545fe2958444a2fb0e9c165517b874a0b2a8a0c2d9228145e614c8e689d670a64759507ba0aa104483d4eeb84c20b1a19bc3371dd50d86351839f06c1447631586350cd6447219bc2a11cd21edc1318695066d45de16d82dd049145d62af894d10ae181c168847d0c7e1baa84dc6a1213545ce1318eeaa2e3008c00f80729faf19747eb440b88161ec426943df80b20f7a845c215211528965138a25061945be2dc86150ba945b63358608a2d710342215169895e2e0a8b3c261048d459630a85b922c71a8c88fc1631a41426e30a911e9f4f058c04246df88e2299233bc4330abe19dc42b86df041d0fde1fb909a90ab05a47d346778866157c42a85b310ae018c33b830d0dbf0a7c36f8608a2c314a4652515f80be0f6a8aec15f1d831a84760515b897605d427551598072046287dc16f21f53aee1248e911d753f0e2928fc2a26f44dc23e5157884613d28aac5192225432e28a90caa2a70cac7e3515182de399a8a7c1650d4234828a6cee31c8506e60dc8026a2970cac14348c98b1a23228a4c1f70ad5451e25d813e9f7705147dd51458be613ca8a1c5cf04854506187830ca27f1cf4763513d8226053c067513b8b723c4289cce5b080944de22580eca26b095435484049c671aa40aa84d08e3b1c7471947338d7a1cca899c04f1d8d44c62dc8fdaa25f0034035512d8b72107c3af512b8b72107c3be5129871a1bb2893c05b0341448e31185212245021e01f817704de021a892c18f096613da891c3a10d421c62490ca9301e603b41898920a24306e429b511f8b72176a78ec2550d52058478e4fc582d63f1288ec6cd0e55446e21d866b0cda0aa42e58610a23312bc86a40c38186009a88bc2d905ba078288ac16d0279444e23884f49d9b03f41864133836e444a05ec027017a3b32086c117017a043204cc09d081e10e401382490132040c099511384d20b52888c17b09d1443e1348e72a1f300ec10c90f89bdb09a46f643e1886a0f8236ec6dd0f6d443612a8ece9d6310e40cc8eb0a2172a4c0135109826a0922881c4b122051e163c287d0a20f0ba41be51058026034a881c1490999440607e80c30d9d43fe86190fd8f5641c287dc4bb09d943e617381daa1ef043c3aacff7028602e43aa44f5831e12cc27a4e5da0e21aa472e509f84de427a87ac6d3133943ce25d813a9f0712bc28a8f82a0f3130483c50f195261faa877c175027504ce1c8813303413f1e25d8fc6a1db014c01d8e58a1d70a7404f838b059134160ab814502be3412874cdb707e6159a873cdfb0109406602d9018a1cb12c40a984d0a1c7008409f429b80ba0a6a870c29d013d0f86336866f00be0f8286fc15102c62ca286ec4b1095e2d327c3c5c51f0d436e0af8f60a0b7107c82d50d98966063c09550d785be0b6c09e50d3836e3d72858c0bf02da011417480f29ef313147bc4f5d848e3d7412142eb83c60bac2f64ded808a0ba46f650858ce612aa83ec5591d5d41e605f813ea0eb0b1c1648317045941a62ac86190da627da812c3a705993f8e1ff84429fbf03f408f4fd9883e42c27d3c25f20f93d7e01a8fe29e4318dc8124f09883a3f6277dc0811df50d2620e9074867f0d2419f4d0782923f7a4e5c4211a0d238e4e588e28daf0bfc36b436f861e0dba736c2791ebd0876136821c9baf0ffc6eb4e47885640da1b5c26920d10bae1b582ea9c77105c7904e358b8a41e26e6c7231c8d355602183c295df17347d34a938cde38d2053c0a715252bae20785ea95cb01641fa8dcc95b70fcc6f54ad387fe3722560c42b21a52aae1c482ae95470c3c1d94a9d87fe111a532c4af09e91dae214873587ea110a1afc5131aa90d6e14c907a85a338ec30340a7814e0b4216bc52d0b4a36ca16ac0452109029e0538e0685a705bc736426587e23922053c0a715820994168c0a514c902ae1fd8e48814f092c16a82d1014e09bc139826b15a62bbc55580ab145a00dc86b82d7006a2a747078ae50d52436c0e4820115d60ff41e1845921b21aa420a82d305a20d7c3c187810f661f3426984090bb90b5e053827315de09ac555824b04de2b4c0558a2d21ae00dc03f82d705a60b541688adb039a1dac3b887350f02012c86d86a915ca0e741ad814102b2051c54e8aa309763c2286dc7710f020b4c168835f21b3050477750d78a7214ec8368aea95b70edc85a8adaa17314a421f40a7814e2992740c4bb02ea13b261ac26306520a541204b8b850a022a56ac25d010919f656a8c35171619f26b4c5bf0c152e2e56a8c3521722e2c74080b3052e35a286ac51908e2107427a50d38a4a1112868c50f1aad373601d8dcc843b00ec10e81b70a8e077a665c3ff1bd519f60528cca8c9f19f4317864f0ada16c26eac03d15af0ff46ea4ad5a1722e2c1fd90b9171600dc56a8ccb015a) (ReplayFast.packedGroup 6 0x27a3a1c7370e852b3e5c38d65159e3b5a568c3e722652b3e5c38d6515a22b3c08c80ad198d2e1e9248b87015e3c9c618473d805e1cf2924cad1159e0464663803d014a376c618512d88ca3bda84ac4711f3b0f947ce50358cb611b27c8c5112129074e03c801d1f22074c0754fb58a4e2b2a737c3b72259330e1fe8e6e910f06344434c2d81823c625c1cfb5078519de1f78676959b39841559034959730b45c18c2d159a2b2c08c80ad1985491e1fd8446a48b1054807c5b9201e373a921c6430aa92e0e05a8b82a48309440e5523f8c0e0b44768523b808642da7a2c3a10cf9358620785e6985b35847a2923b185948f62168444a47740047278b830152330a91cc3ed1bd148de321862f08d948d61fc8442a46738048638f1ea4630fe46524135885e39ec2e582a90046104c04f81351cd148be234922d808e4172915c3f91ca53d160528f45198548a61fd8440a44f13846aa4f45815e02cc7a252258a52111a911c109027d48861ec8f6790ae3d9a7a2cd61044a2e0a1adc26306b5007600e8f449d6f09a475b521f892a214290ec1692121486e84b8e939d26486630985590b72107c3004f9787ca3e5a90bc48d1359484e00e802100e927fe4fe8e1b0df327f44ff46f58dea386c4fe92128deb1be438086f5133d4856321866693ff1c2c4ff49fd8e221bf44fe52138df21bcc4cd49fd8e0e27f288ac6f30df6264a4abc3010c8e11f24a5c94b12aa1bdc4ab44e9897605bc2744f21898a4452456c26507e2016479088aca4233b1c7ac90d4a41f14e47a0520d84be058c3f145cd807a39241e1865b0b99433626090cca41710c4904c05907ba0b5c03a51118a4a4442903c64908ca115a902c01b00c63dac1e2520387f64192900c5c50b9b17342aa51ff887206647588233013d44362dc84150c2e4432832c42b20c947f6328867ea3f7066428550e58116007c7ae4f5b8a723c7a78dc2850d76412a5c5c0371715250e2938ca4915b099479a8f4e914b1fcc6ab85011551228e20b90e48a6b07cc29a85688e2b3c6c2ee40bd836e02f2212c42508e23d6c4a1470f8ca2112c23643458aa202aa19fc345067e1c3c451833d11491c3e1a6834311591bfe38786ff13221c044f346ff8dfe1c544d0470f8e221c3c37c899481ff03f407f809aa3f330bc3398c28a3ef10bc7744d1f813a0e5404d45038a06314c0ab8d1e8a07056c0af8bea88a7140c27d84128193114c08280c8a3eb0b7416d8261048147ce16d8e34a3e3017c21a83dca3df08141008a12a1470b7416f90a2a3db16fc82441e185fe0bcc8ed81e104f208ba8f5c24b0ef1078616e82d90aa20782520c2b105fe0bcc16e82d904960944520804903c6076c2a5822ea3d30b7416d8f84947b28e40c68a3c80df01bc0368026a3cf15142f3477985ba0b6c3bc51e584d647828f1c26f1c0d478617f82fd05ba0b6c12082470b960aba8a3c2db05be451a0e6c0350399477e13d8182a3bb0484075517985ba0b6c8bc4a3d83160b6c16f8a39147a064409f84c114b5407e17e830105b60b7c09b901f21ad476e16e82d90aa2078a8ecc2dd05b6099c3bc51bd87de471a6b4c2a1087635a2758c4c11d61014e02991bca2d30bcc1808120a2bf03b418980f28d8709d43619060858b0b1417b8303075d442e02f843522152e068b48b80a217457c846910aa22b02fc1979114a38705848e1510784ea441a81dc7cf2075475e2998566a3ab0a5c012c263004908c61189087076a077a8e9c2972301468e8d18790a3a303040794f7b82f61b0c72984691cf23dec20684ec847f08fc209431b842e151c18d51cf83320282284c4c10332142281dcf0500920f2429c85430baa3b8481d473387521cca8e6c6b90bdd3afe0278ebea3970a5c131832b0481469e0c78ff70966469a1b0c15905c2096c3518360a393063c1a451c78a8a0f02871d0e30141471620f847122661b4c8b7c78f0f7a13ca85ec19920f1426e027841f21793f967f287d0a087105484d47858d4245ba1e9c5590c260fa4102853b20860f4a39ec3e9009e081439e8edc86c30d843c284049c0b3b7470285d8a3871aa426a4025897605d40124f2d9df63cb28e0c4af0691196632c81a2a30f00c48c35029a052176227ac4f51fed46fe0b28e3b1bf609fa8dec03d1cb146ee20f86d30a2e11c427c47c59c2e00e403980e11aa91dd62cd87750f8942460199090a373146423889cc89e313c42ff51b7932e06c443c51b58ce626fa27ac4f50f831da43e051b39df61eaa8d8c2e112d13e7e1f28f9e879f11c486a8f59079d046601e83fb0231467e29d919ea35f00d40ac82e1019940960808480839b0b840e6465384fa40920fac16305c2194c042414788e2063c27a84b3028e04a63dc87bb0ec61e340fa8128a35b1ec413f50198872406251fca3f147a0c328d5c2971ef9248e49189d50b26275a8d4c5590ce618644f951a78ec61ee427b477188e23e0a3adc75b0ee1469607e8f90913f191c31d889ea30b09f48c251a38fae17fa8d0c0fd0341467e12e85b90c261f8a8adc6bd22b542962dc87e28d6b1ad4852519d84c6090a8cdc5271aa5466623180c101d9465e0af81451695437e47189c1137a160448a414ba1be2d140a58b2ea32b407c09e51938a3a4212105c21304160c3284cc2952131433e02c83f5219d464618382f7023d)) (q (ReplayFast.packedGroup 6 0x15ec4f5859113d915ee2bf857b13dd162e4dd89b70af226e22c3c5870b1627ca09bd195026d24c62c68db513de24c44f640998376017404c4a4d955e29640b08a4c955f057c0ae8ac8955b00c442a41ed88321e520f4c1ed03d1292e016845f227927161f28673138910861e5855908e20f942b59025134d064e21081930a22494a0e9c079003a3b9c0e94119823235720c3d20b149504660c38c15155e2ab40578b6b023235a20c3c1871abe383c70b80431a1205cc6918ac11596063c2598ff70ec61ee486a8d5b08521a3e1f6905d09c211020c3c68f07f6061c7138cac9ac71054801468f8d1e4104565468f8d1e37ac6ad468f9aba1a3c5b58187195a0644257807f076e43546fa87b9159e10546e4912b1acd1a3e3478187830e37a45658e1b07f62daa302c4110a1a392c30283970a4e1ba269cc5c90825061e0c38c15155e3f040578b6a830f04d46b38e111a72020c21784c9155e2ab470b80431c0e3f040c39015028247fc5b58d5d159e348c0c1851f082a02042588d6308b211ac23280db099a19243d581bd1cde009c02f8d5a9ac7010c6aa905d07f2356c1e98d629e03149c7534e838d423a0a71ec3d907b614b40fc86491ed613142e48f009c4f02a45b54e1b9c360fb46ad4e1b895e14541f18d5d022a2b4423880af06921e3c60a818f0f36348c7c8900d1a1137d60528f7718291a3e0548cac8a9f146425345418b8a09b471a81b70bd217ac2a785411b6e1a3c32484c3082535a60528cac8253146409440dd8b7e0aac1508d691a9e027c30680dd0bcd376e33c8e010c9a179a6e3c299219107a60f480268d231a44373400785c2001a3bbc1eb055d0a463bb8290839f10ec6fa41c98fe6026c02d8480800f073c00381c89b3f1a647ae4d9b9b3634fc8b38b5e9b37366c6c381ff1751366e100820516e1365601f8dda828f10740a34d8d9c2635526c1c3f91bd104a625981289aef38748934129831e0f9420e8129222535263168e269a633b7c2684d178a023f8265ec6430c7a131a38ac7ad0f921c5249ac7290a5524c62be89348b1b24c42c689330ae624da2c6c58d0b0227aa498c5930af216144984b7b8852104a1ebca93004e0f5c0858480811f05dc0474825807e377a3a0d0111f6d0d663a083e306b241046ca474186b236542158741209e2dea3a0c8251a2e371c71e8d8d1b06147c01f81150116403470b80871a62050433e84b11c3635241398d9f082a1aa426887af0f3202a43a08cbd07da0fe409a8d7723f2366a70dce111b8d1d064128d171b06371c08a8e3d1b1a147c1ac8d9508563554705845908ca11ac253846f0e82386c6bb4f9388ca11ac7c95047a02240e271ec359249536862df904690db011c21583fb01560f0c32d901108ca3eda363c60d0c0e07dc2b445e1896a39e4234842b22223f0c20986550d161784363435989de0d64295886d1aee30ae21483ed08812b1e0238fe907892b161f98dc892b7251c8d04359904a345c92f8ac7158a209468b8359015e2dec8ac8e3c86b321b46bb83f516f630ac412835890db209468b886d184a497492c88251a2e21b4612925b1b4200fc045900d010e34c433e808112b612bc73790fca4b3209468b886d184a383c6c684151b3e48ec6c18d9b07ca496292fce0f184949767078d8ca4b737241f18d8324b314644368c25083a209468b900d010e34c40a3867ca4a711c4929525795a249567c5827ea4a71f0c3e08a64904b20946e3cc2510db2b1456380a5197a02bc08c8b7a904b385c70383730086032c6c181111b8e2dec08e90b51aee494c92a8d3102e209cc33e8d831b1a147c6cf86cb0d5221b442380a90a5606bc65e8199104949566c180431b8e2dec85a8d7724a6385c70380cb024a3aea929d005158234c46ca92518a32063c25983489b8f385c1fd8dc71aa93c5e78b80cea49f156443c524d84ba1f8a925cac11b2947e639e8da0a1cb0f8c6f44fc582223eb27abc5c521a53cb6227844d0279023e142808e9d7709bc0c1474187ce013c08a8ac5158e00bc75d84ad098212fc8088d311dee367c0a48d9b082a133410287af0e8201aa75dcac5158e104c2db8f951d2a14bc6cf8da10c921054057841f0d221a5c612850d1f8a062c69884b102923cb270dcaa9015232f2615c0af1849256e1398d9e86b3383c68b431185b20c44186434b86b20d2c4ad4965866a3aea4aec3e708e2259200cc3b7009e00645684721881a103c34d434d8e421bb219ec33d06aa0d344ae49fd8dea386c4fe899c949701641f8803d1ea601d471682d707bd22b601e88ac830f171421c9015082613040c3827321c9061e2e284390826292c52690111f0e305452685c50872104c525901101562bf42608bf3185640549248e7d0d9219f47ab864d1e3e0d3c1e08be3030e300c1fc814f03fe08ac8fc889a9cfb10e473e52498b8a179a8edc03d07e2016403b5133a26646fe0ff9167840e066a899cb8504022d6237ac6d10de9445637e911483c301240f04785882a1e1287bc417237d0e8e13183a2a1d300b487b500b84ea402a86dc1f721d1418620b90da9ff310b47444ff5817e3fd27e6c04923b53f0602981189daf12f47e04d65836e459a086c05502190d6e2e5835a998f09e48304105820a3f32553c423154d1e5620f8794986310447fc4b878d22104a341c9130d06) (ReplayFast.packedGroup 6 0x18cc17f82f306020b7c33f90b50ad201940d383e30b0e15d40e8822c834f0bfc18090b500ca089c72c41278032080c09381a7054201ec7ba82ce834f10ec15086450ade0bfc1e585690c12069c50f8a1d088a36f41f2809f0096062c2828a2105bb12bc9084127840615bc00c807b0c660bcc32383010c7610bc85a84451bd245a433f847f07c6049c72c804b059e02bc50f8a2f143a156476e878b0f5a0b744eb89f308e21864510852714690b763398a350a4e28842389061093a2182167c0af14310af656e847115c10abe339861f08e22762101c0190406069c50e42039582255c2b7807b0406069c50c8a2108e20f9431982f30ade19fc18082db085e47dc2228121146a143c7848673141a21947e381111415089e322856f05fe15a431982f30cfe0124116812721bd080e180805f086a398444f41a7815e01ee31982f30c8e0c04793807b07f20fec1f68a5f0cfe280c529847f149e069c10191f7158204845348a5b022a19cc238886484073c9c0d3842f088a143c03d83ed149e0fec501804f0602191c23f8a530c660bcc1fc867f14be191417f856907c6295c1018a5b095e3b1c23883490f22062c3eb809f05120a8453385592432248c531822d057a3f32101cf2714ae069c217844500f6294c1fd8a030c660bcc1fc867f14be19141f682ff0ad20bf418082db1d62149c51f812114d204540a4867310fa21ec409857d0c3e06144188a6304fa3f3411641a79e4e01ec1fc8a5f024e0fb418083fb05fe126a093c3fb07f20bfc1798049077a08b439a407b9e4e37a403d906514b6191432082ff05fa191c18090b51b92293c2418a670ada1bbc0d28a53147a11c40f0407b9e4e28f4793807b078600f45018a57216a110c2238a4f0856143c52d84af1acd01ee79386450c820bfc17e8647060242d46e4844322d6293c533856d1f6210ac2178a5b0dde01ec86b81a711c2049c0f041fd8da6469a0f0c8e911d617d4473407b9e4e110c2158a5b085e0c043238fb1216a0bfc3228dc90ada299c527863314a611b423880e11f3a011c52f8e5900f601920e0c29723e9049e2388a5280a7156423889228033006455290c500a6078417982ff045e0b741258abd1a12284c55d804905b609ac1348a45024e247c15490b50dad049e00c8aa5158616e430980a30bb229ca029c019154a431455d86450c660bfc17982df21da02ac1fd91e10fd607544794019824e006417f82fd00a60abc1fd8443081e45da093c7e5003103de37a89ff134500661a38abb00322b6c5584019893200648208ab880330c0432383cb08fe2acc50983e709320d1c55d802f05fe06fc179822714020b3c16d82d915a2257420e84710f1e1fd44bd890f0f7a07f410181c10032165455a8511095e29942798381024e03dc34387390efe0c9a2cac3cb05fe0bcc3274499868e0fe455d434785fe06fc17982270b2a19143198647060215bc8f788f10aaa17942f1834707da353c1dc8ab30cfe11fc5588499087a189c1ac86731272249c69b84710c0e114c55c46279566284c17983010a4e048455c811508e220a21a3c56f0c6619142aa85d105fe0bcc1138a1305b60b6447b85870c7617c455983eb11f6240448a8919122e192c34283470e0a189c35587a50fb123de3198e6a91e715a447b48f18ade0bfc0df82f3044e18cc39a867f0b1d1cd62b786450c660bfc17983ed0cfe15a44984595837e191431982ff05e635a455d82290e6a2af42aa853b0b2a47bc4998613182a2b0a2cacd6915761cd455e853b037e18cc322855505e60bfc1148f6511e629142b4825d07ea254c4788595129d23ce31982f31ad206fc17f82290c8a1cd42aa8abb0cfe24c239ac2f3037e0bfc6b4822911e61cd455d863305e60fec47bc67f0b0d1cd632282ff0c7615a4216873491e706fc8f582f305fe35a41148abb0c8a47bc47b88f3216a15a247bc8f50c660bcc2bc867f11ed35a67038a4523c210bc22183ff015e284a16ec2dd05b201240ed4d678692294a6afc3ed23e1176656191f3157a10642ec87c700921e248518ebf1561342629c82ff05e62aec29d8aa5015608bc6844d5ba0de046269bcac30ab22ac2691c3ed1c1534260249116982b47a48f047879dde48a41fd92268b931e1c00d83ef129a17241e183c508963bda3a0c54d0e812b2660a8ac91835341602b807497f3480412249bb860608a2071c313023e0c4c07183fb0241038e07189bb0785233e467811e97d30e343754bdf9a0a2f7c5fc814317d1309661286a1184118e631c846c910f05244434bdf82b605245ef4cad83d208a260ac083159202bc5b84b6b814a02bc58e4ac9816a02cc5814aaf9802029464c49ed816629624dcce371372057c5fe49bb8626039c08f49b9829238da14dc309053526de57d8c1f040a3002468c05d013517de05980ad17a5162e2fc85f711a1046e2c5811a8af712ec27345758aea15ea471c38b0341037e18980de82ab2ff4617815518a505460a881691a6d233e09088bb841a3eca44bc26120c522461ef83db08660ed22cbc5470b69161e2c390df11c615fc2cb89368b23164444888970af22262448c5931c31164644d88d30afa233a2c5c58b0afe165c44b458b9122160445c4587a1be238c4f985831275046e45d889b0b06233a06fc0df023515d62ba8587137e16144de457b8b16)))) (q (q (ReplayFast.packedGroup 6 0x368e3d7875901a135a613781348c9717143254d4b9a963cec0ec4d678cda45b26aec4b708c2415a0f2c16903c9352e21b8eb28b4b07bc2d28e309a731d648824d379e6e39224c4c65b1d6925fe86790890156248c16b8e2d23b51c5620a8714893f0b8488281cc81ab035424f89910916262224fc49f0922261a06ac98112fe12344be40d181aa001406841f991c246940d241f383e607e40134d199da22e1c37545878b1e38c42c347e983161fa2684c3b7095e3be2618cbbb04022d9a505c4b51415305605588ab12452b9e215852508263a747328c3095c305147224add883238aa56cc42907da0f6c90283d895873b4c1d6c42b13ed0dd61ba83ac8d0b096c3424abd957a36b46c4861b1b612af655e8d870c26362a55ec6170c4236ba55dc2f91d492ae60878d1893770c5c45481d513752aae17c8307045d11fe23f81090a152a861c78e3483d707ac5554425895e064421241f5806a07d24abc25f154120a620a88289123057c4ab470184fa42aa151c05911210266151809886ab1054741434b86aa0d2a37cc7010df12ad620e9154948329040934a678062299a559c42b1e010bae14182ea871b0c647ef434d871a0d32558c0a31ab9248e1fd892280c710cc031471d871a1c72553c43322e92a9620a8f1c879f0f941e741f584b207d2550c03122c52a7e018914e9537105472e4a738b663b6a520c257148129b60ad8faa94d310548e14a6784be4592532c6692239297e20a915c949f10547604a4b876e44aa522c24d1ebd28fe28081a086c70c3c1c38363075d0dc61b88dfc947b07bc2b64a358cbe068a517c0b506b1071e00981c6944b10e450fc4bf1a71287602c805508fd286617c8e4094273fbc2534a0b807a12f472490350785080e101820c9403066c12e825b185d27fe0b1909093ef12d4233846112a51f5614c87d4828f14640a349e981522c1a4f3c0ad183d275e23e90cd08fd270e0fb8e310c0d269e2b49087085a07da078c3151c4603c24d1c4151aaa382c22c85392272134a4a6c3ef12990c4e20f8ec2843306dc13482e283b7086401d80791ba20c4c0ed40c380aa030a4cac4c1087247ea4c2cd7d19be08945cf45a38b46421a1c4c38b0712027a455d2371e6906d64c281b513690e462728e2485fb04bc1c882fc83a700e40e948a9862e0b041d643cd91560f34454497b9f7202820fbc60703ee18324aec5510bd1255e0ad816117c5254e80a8eaa929f14847cc40fd81fa238a49cc54b1bd924ce027811300d5248e01e83c28fab172c734919d03b21f52490c1570282465c0ae8b29168a283c50684691ca6011c91783f91ef63b4c5a38b4f16a22d245a6892108e2029458891f716aa246430f867313b103ce73c80f31e3113b625c868b09d9247e4ef89e10e0e263a48cce01218e0f2248bc03d07fa41b41e1853d0a92118477086b509d5245684389a692033a4c7cf48fb8ab2468c75f48f78b8a09c485448f38cde19b41ec455d8ce6145c2544537896e12e477b83c108ce10342088ee10aba14dc01183dc91e3279c4f48707132915862b0912091cf3b8475048e185f20bd40d2489fa0223682020c17700812276137889c911f10a41fa920890cb0e1c1c48e68909b10242ea4829895e1a847d247f582fa417a3f5c1bb054642ca175c5c506d60baa3ecc30305ea08ba3d2c5bf1bb51dfe08884aa8e7302e452542b995b60ae2051c0a316fe1ce48008c288e73028c5bf8225014a3302051c0a31a9609dc0578c288147028c6608d832472368c6d287391b4e0f4c1ca8ace8e73028c09a8cc08147028c7938c288e6b082c16546b788b242ea343c16f09760b4c7fa81a4830f00f40c3468584a20462325cdb70bd519162e7832d1d6d03ce060804502f60ba423180f28c7710ac25e841285d7171471a81b70aa20124175462787da03d2304c6731381158e339893a80c7018c2b183dc8bcb113423644cb895e10547a386a10a26132c3e645d989c2111a2ebc5d7023d165627084dd09ca3a8a2c1ce0723be385a2bac5b90c260f94702449b88ce3a5a24ccde31e850e660d083990c12120e30685330ad10e568d582971d89037621689451bd20a847ba80dc845b10b4116431b87f20f1215cc27906350ade04e805b058e43ac10542b585720adc15a88b08573226415c888e817b011405e4367870e1c9c1b383ae82770ebc856838702750e061ca8f4c868f0e5476641e9807a07a435b432782162132071c5d701c50c7e225835685fb0db480d42cf8d2238e42f542bd88b2483a116c3e3088503b607680f105d20612113c56f0be21bc430c86d31c72270c4fb857f0b0627ec18f893e834f145c0d34127803201ec09382250fca42d41168227014a2a52116c0a514ed089e11287e5040642d41fd8e53088610ac03d803d0786116472c804b044e08b415e83b7014a2a9c53d42bd814a2a0a113c30105fa069432086ef0c8e11fc17f86450ada2b9c56c82bd044e0782101c03d01560fec85a83c30406191431982f30602047c03c821523b21552101c63305fe0bcc32382230c9e11b20d3c3e72389049e00c8127034e080c03d422d8282057c0ab8145203e2a7c7298a9a844f089c0c8818f14fe451c536422795062b840c691471541069e03d82ff05fa0bcc1808de907f202bc5124127824e069a101c0a5015e281a0d3c56f0c8a) (q (ReplayFast.packedGroup 6 0x368c53448658a1e37aa13fc7ab02b609fa1b5c36b082241523afc69908250e2e1c3838b20f11ace22f8f968d4711c48d8431f87e201641ef831f1e9d07d601881f484a71a8c3528d8882c7094c12b8ace819b0b840b180cc894b1acc2f54071923a3e047048e0100e1124e339853b13dd0f6e252849313f903261ed908d0191121635483b7096221943af878b0f56121278bc3e5243530b601e8fa107e23d3c132854d185a11b2784d0870aca48dc1e44f038ab211c44ea4f018066093c04246e58dca3f42766c47109e93b060b881189d2716143bf4e33822a2dbc0878d0c9c4300c47d34de19d8e3e2c0f24dd38c2621525fccbf905a536de0c78b1097f312ec022816f1fea2fe23e0c149224a1f0486c4da987b2215c54991369b3f232472d91349a732cec0888ba08c7318ac31c4d35964214ec5894c31840214ec9204aa78b922a9a0e4cfe103911d6e8df875a985b0164227844b0546009a481c8fd12060cec48447c38f861ce2573c04918592a8601e8d55246e34da51ec6312485061e2ac893680c73d3c1328e071e1e018c0c349fd892221f2031c1d500c527968228f9e9377292c3c58f9e936b38c42d28d049367138470b454f822a153a4d3c41524ad2686017815b021e3d843d987af0ee61d6478b45b588763a222d6c5ad147a16d24cec2e112dd264e472885f132323847ef41f582c607d2252c9a910c612944ec498f81ce175a2b0ce950ac126262968f3492f30fbc2af84331ece25324b2c1230cdd24ce00991ae89a73a6c20944858e121214269491f87c63b7247dc6cd1c4a3c0a12cc41704b11c4e13281871e9d1bfe2a685e68deb1bc44f191291c7219ec37a46918d221b9c34984128df70ec46d7898e84b300cc12c90e686871bfc1a186fb0e261c0c4fd46fb86861bfc4ce86fb13311b963328aa10eed19ee37686e705ea18b433d42ad88760ab437243e187c24532478c40d247d1dfe28f877e919712fc74948c9882a36da0f2c41503c922568df8c308e2312d4573470b883e23ea19bd11b066d0b0616089ba8c0b18fc302445585b6115237cce010df11bde20886f68e131054719466f8cde262223bc4111b3d0afe1f3847685370bfc14d41eb857e07aa062c4bd018910862f8842081db0114076422789de089a31ac52d134d181631a89648a6f0fbc29b4477805a24ca0f4c05703d1061e1dc818685370c1c14d421b881e1812062c0c508ed07767c08de104360772382c62f0c7a1b2237ec2fb061208ba22ac69908aa19220dac1b50dfa445484746fd936a26cc37989b08df31f6c70481dc8def1a6486940c98192009a37ac91f0dea279438889928deb1c2c384870513210d2e478911513ca1bdc4c84155836e09b40f1415182aa054469a81531b510d0e37f8e2113be1bf44c74341912a0d042c988c88683234c2c488ca867b0cf41a0834b12c60d0c4bc40f78dea03dc4fe86f90e0a2682030c21300c2074219ec39b067a0d02606c11905c231ca031d05100c52916019845f03e9045e08b830c894f0444253410d8072041c08649ff9de63b32031c3f11ea63c3c0318dd2918301440c89210884b147c212475b9d822c1a314c169212237ec79e445d9eb23b1a22dc45d08b618a2180c673118107d617089ff03ea34e43a440d3806a0b84522875b01a50b7e20b84b102a6303208bc039022d0b6616f82d906020bcc8ee4ef9864e1202773c2111f653b7e19581889db749544e545e98b7e154413685e89da30e84290898e9d833b041008af88db31b8c36c852a9d9b02fc01341c78eae1db40e34ec59fd6104a761c2051a891f0e7d187c2913744cc08c4895913222542c2889a9d8346fc4db4eb785e60bfc11791829d6b0c0c71882d09c972bbc79141b9817e0ac4093804904ea0ba472581b90a86414a4bdc25f04ae04620f8c1f112f507ce0f9856c8b0f246c2c34e4b9e423c8c85845ed820a1222079c46909da03ca25bc4b720fd0a0e14185ec985b06dc3228ded185a009a719c4b11c65170e2e18e4a949f05242588a4e88a3114423d477f88be1dfa2cec6730b393aae25d8e889d4b2d9c1128ca89d47336c1128b9a9d43328c1128b6097f33d2c0d2433384ce0ccc5fc4e9785c2058c0684e93897a3bdc83649c1a43e2702741c4df23cd1b96372860c9ce30cbc09e4dada13e36b2735c5cb2091071e01a8167049a0b840e3824d05c23cca32ec65d1e8139766748225175139663928b24943f10dc50f4e4b897e104a722c0870231390621c91ce835306a4253438187020c9c0864e378b960daa15ec2bd14d138b622c8f409c5732040b58c949c4f0cac758484d8d5221346db4e1b821e2f9a70cc10f18ed381664f822516b936be6d78359073e04626fecfa119bd37d67d08cfa9be312d421c84129b5b3cec56541cd8b9610dc80a8dac82b300d412681588027004c0e64deb8d52010c6aa83c51bc7116429c8edf14d136de3548e70893f0474088881082b3056424f4db585c2117c08880d0929f05844a74db1806a3f126d7c39d1e8936b621b89c71be2104a432c081204d0a7e14f88650595091619682449b4f0ca41538244880f119c2a48f40802f005c20390290395367e6cf824697d3080479f4695844245f219bc2a10876027c73080230942172c124805b041e3acc19b82cb0d2a06645668be89b4b398401191730269) (ReplayFast.packedGroup 6 0x2c1458385f1161a1efc33986d31106380443b432f894e2b04197922b0c1f02a408e8b0915fe2c1457a847103221464088860f0c2a2c34294881f1fc2217a307c8631fc2208219ac84b1fc22072197c4a7065e02a42458ecb15fe06945828471066a064428c852911da3f844e744a781522c02245c48b15fe0fac61e448b87ce0f9458343ad805e129a19acb0716122c3476e853b0ce60c82197c0a915f1069658386131611024e049848b1f42122c2f88eff034a2f2c5ec8617179228ec5e88a39091617c45e7841f2456248c0558bc508c214e40888ef7066a2f54857851908e213d45e3835117ba1b4c1b08bcd02ea0cbc48b90f3122623847ef886686a314a44e74335947628e41d641a589163e84056848b0be23bfc60c8c2109160ffc915892317c204440d2861520ca0d6460e8351215e14a40c8851913250696055848b0a92292400c853d1dc2248c2308ef7202602ac24585491492006429e8ee11246118477b922b17c2306421385f1081e10ac60e8351215e064428c84f517e20cd41ff81a5088e23a434d85291225122e2f8860f09150eb61d689228c1f183c327c0ad1831183e2cf85f10202177e0568c168b3f0f2c2f883fb124602ac90190af210e279c1e58f9d015a0d42049c5f10562049c0498a3b0b320ffc3b5822300f2028c18382f70606233a2ccc5f109172f5c3b58bcf0ab21fb2049ce7f0125116e90a8db286431e4439b8598812717c4049814387fe1dac11180792322028e53983210c9d024e04980a281ab0f9484b40a397ce028c3b58c36814731242f883cb01462b041738f870ebe167c6238c4f210e1afc11340a3980e312462580d50146098c1fd803d2406173469b8c47037a091c8ce832b05122fdc0a1860e81ab184c29d8361189e14a492340938be2024c47b80d5020223dc1318be50222301401a83fb007a248c90185cd1a6e116461d81bd048e0cac3aa8bf481ab0f2c13185f107f600f449180ab2406173469b89b5215e35240de8c35233a091c3778289065603540cf81910a3211c447588e51f3a1b4c2948c66812717c4049845b15820b9c1338f870ed630ec6218e01059e3e3c61e8c0517ca309c33986d305c225da22dc76b187a30fc6028be5184e184c29d836107f64894621409381260c663af81a587f6248c26f844681270f2c1fd803d124602ac9018d37136a119c29c8d49215e0b0c04980d5032211c44888f9d0ea22fac6178c6314021d5c3b6845a81ab316c78b8c5c812706f431b83cb215e0ac409385f10512024c7488f6d091612ec06183311ca208340d280211de601e409c83190642139427085df01aa1cb41f28c66891717c47488f6d079642bc0cf85b1209a0c1417a811f0cfe123c29484df03c203dc2388c608587066c84a8c0a822f06dc13090f905860a541498116858706dc13082c2869718642cc41b59366111a06ac1b506960354245870d0e0627724d9c9b31aa9371e6ca80370446371c56b4eff87f241944bf4ed387f2088c6ea8dc780f2015c02a918914e534ce25981a681af01cc84680d684cb10a40218ad907da41748468461064e419423e4101a11239fc7a7826505ae14b408091da8deb1b4c37a4aa18df227be30c8efe88c73b4c231871092cb348c56c804320ba24ce91b89648d1f10a4021868f1c2d129e33984a6922b3bbc49183fb0bb11fb65eb8bd107ca480c2d1847117a91d0e23885a28e33384427545a392460fec05590af1229167e2f88c4705ce3e1c1338c4f0b460b3c83444eb87f62a82253c2050a7601ac3a1859e84a70464129835882e712ec0b9445b822224ca0b9c17309d510d610a803b211609847eb8e8487e3116c3f640f382f603ca1efc45f094d0ca613183291b8d0c7e3ce87188547117c170811113dd04061f8803d05460f7c699810105ee159c18f43df87be3d7c7b540c9886a032488542a3a11a408c1514333852a0cca64bcc8b0ce6325a331c7ed0cc53d7e17b85d6876b0ed47cd8f6a9eb71b8c3374f598cb6254a720c04701c20f0a064d1f10192380c7204f5388b23d6a069c0b901a5346e08a810f1a353d360a289209e9738d43328df7071e3dfa0aac26d1c6a19947e881550fd60e3c1884f478f2e3d1a3eac4a10fa90b0e8a18897209a0b0a7a3c4af228a3f6a7a2d1ab004637627a1cb0d05cf1ae43af414d82962bdc0a68af4817b0114332815505ce02f279fc1a102122aa279cc7f50269209e17088268a6f0ec46d7884487df11841f788f30a6e134a79bc4b32421388612f8e209b6f46f426f8db69e67287c2af85608cbb068c233865c9e533ca40684e19822a3862509cad108e2284a78ecf6d06f93b5e549922308f9040e850868d052a040a6dbc545237a0fbc8f38d6111e640aa081c103034913a623484e88ac30d4c78c846b0ac23c8a573c6551e3d2ae608a8d7e954f06446db495da08e37da4a6c69d0ebf17148c746e38862405234bc6970ebd19de08a8ab8886f153421b45c988ca11f22d8c63d1e71157e2328ed685ab099c2e2895c80c306dc61a82631bda2b9c16a802100c110de7ca8ec488671a2c1c88e291e810b46168843307de23cc33b42d1886e0fbc4a6855f11e611e423a85c90c0e0b44371820f1dee16c233bc3ef0cee2a9a6d1cf6f0aa23e4a3aed1030eba3eb24fec3ef1c1614f46aa894d12f2287c33749ef82b6))) (q (q (ReplayFast.packedGroup 6 0x354201c4710f1e1e6c7c843dd882e48721d7cdfb06ff135420184ce814700e456b822307fe1dac02b80a300f10df606386b480273a5c35b8012819b185436987028027004c01980cc86f7106471043718f1203521b7c0210d190db6575904e86cf097c8534365812606d40694363a1720d621a1c11502222caa0dac3f9036907761fe81b481a7384479381dd01a5040608a8111161d034e0698101196e02d4590410181a6040465880b5163504062f880d304ca08ac0808343040202d47078e17161e04740be8111162e19744134343962a32bc19ec1150e7904060698b13016a3262069c5f101a6066c66f8eef020239fc90183fb124605f4669865d18fa42bc67889b3198a146435140d38be20cf41a18cb11dde401c73f8923015605040be8c8b18ee116429c80d319810d0e2f8833d00860d0c30d82011dde401c0808e7f24060fec49180ab028205f432e84590a7226d41b283e506c50d9663a8cbf01a632221b1c55913ca259c56582e118f50d0e77790070202480c0a08c87195e04a465a433d993e3bbc8038101240605046428c9d0252328a197c0ad01522dba0eecf270086377c48a85f104ca0774056832181522dd20eec32103ba02b46bf8b6f07a635aa0eec0ad1c1e0c8408e85f10152478c5bb8b2d16da197408c853b03b90c8605480ad16ad0b9e08882e110310b1e0548ba0843b02a45ae41dd82220b842ac883b210e20f2049c09317a6077417382c70152087458142e781260c840ee90c5012631545e982e70126314c30981dd17a6311410b842b15ca0fec0558441187214e429380c50ce631620eec09303ba0c862fb8c1a83bb024c5e981dd058e3e8410b42fd885648d2163c09317a60b1c173c21718a2314c62285f107f600f449180ab12fe26d4857909518710b1e215904f042d07760498bd303ba0b1c0498bd3216a0b9a176c42907ba488400d905c85cf295c6228a590be230e41fc82e707ce2c0c1118dd5124602ac7698443088e45ac909805700aa11ac857853d1f6614ac1d28a73240e0b2c38f8723071e1c82173c3f918a2311461c847100a214640c88427139602a43c7879316061ef43a98dd7007a13e404a8ef90bf226a2163c217058b10ac7f141dd83ba085c4568c5118a631142f88c3905270f942ac874283bb077410bc0a9160507766048c5518a631140ee88ad18710776215853b0c2603143398c5907f640da062c3e506420352049c093065e085c5798293018a17c413c81dd018a09e410b8bd10be22f5c5608bd505ce2f741678aa0842f0cbc38680c50be209e416381dd842e151c6638e6d0d8647340ee85c10b2e16bc1f982c4858f2b04062832f05ce129c13c80a9160a2c1c2f882cf0df227bc58642c5a1b60b142b64293816a2f2a062d0c5018a2b045ea8bd9065e17c45eb829301c62f3a149c61315e62f441f585190b7204540278edd0e161e3c36987bd17ba2ad42948bc710d213a408e423f8a464212062c0c515b617c40628ac101c5084e25d8bf9047e3f1a071c42907da3b540248ad920ba150c225847d060e159c42b40c5a18a02b419784a7065e031483280e283af02a457f40e39ca6183a062c32f024e031406fc0a915f5031619784a7018a012478285f104c208c406f84450a52246434880e304260a4c0f582c703ae0bb42e7823d05fa0dec1be42fd9dda03dc19e867c85db098420984d9207e136c1bf42c7836e01247828e79069e2bbc0f182ed08c2137c322864901ee29aa149c0e3042606dc1308049112e3c1c164838706c60ebc1b381e306ca0ee48c640e384c201247898e85058e0b341dc829506e20d8c1b7918d1ac9037e02481b71df20f8c2f8840f087a35947838f6d0512037c42d81eb0e620d0c6338c6b2436310a06fc1b704c201247898e8507720c540718488818b0cbc2f88525085612d473280491e0a09840db895313ee2b0c062834f1f860bf414a8293041601947428027062a037c2f642fd8856405429284b51cca225c17e836d1cea3bb4370871d0e690cbe862832e886b14a48ad432f8b320cbc21a864e8b3f06443aa44358ed60cbc2cf85de865f085401d83fb1cfe086603c8dd10bae086421a409381260cba3f6c3f90886111c2a2876d09be3582197c32f0f7f1c345e580b515e51c3605486bf815a2bea197c32f0d7e2f445e48af30f7e2f3c21487ed07e61c3421f47ed8d7e0cbc5e88bc915e61efc5e78429022a2b041738bd517922bcc5eb820517a217c45ee86190ce61b4c3818e1f123a24ea3dfc11507ce1cf45eb8ac117aa11c4568878f0f36153c22c876d87f2471a35fc4a701521afa3aac18d17f51c3603d8db68d7f0cbc35f8adb0d7e2b04214870d1dd22c1c58285f1161a186433986d30e06251c48e86ed13f51c36088922f15e91afe0548f5515fe3b2c2458b071dba1e3c3de8ac1160a06448dd8f42865f17c41978bd117922bcc5ec811515822f5428c86bf08521c341f990b917ba185436987031cbe0472386c32f17922f645e88af3022a2b045ea85190d7e2f5c1f5861307da48bc08e88508d7f2f54579802f17a217c45e783e708e20f4c0278ad117ae1e3c3c9879b0e8a12a4035867103f60fe49158a73023a0c1c240884a865f0cbc56d86be8e071a4444046bf894e0cbc56080a9160e2c2457c853b085217c41f6922f15b2047457a81112172) (ReplayFast.packedGroup 6 0x123c20782290aaa0bd43bb85b0881f02ac2d2851f0992018400c80911fc610ac0cf852b04322afc6968d731b223bdc108818d03c311c436d81e0843316e420a8218877f3d94055892307f6075470980788663147c0548061084e2ddc2dc8415201a2d0c0a4818d1df61eac3848e448407024419883bf00c2006405485f1014a292457d886d008e42dc3898c1d183e080c60b43cd8856379a1dfc091077e0cc6052809283f3454c1698fc7017e05bc198846303f10efe03080190152109c28f80a51842292457d85b9082a02ac49181bb08b21194215811b17e213047ac41bb80c202a457d84270be230744bf81bb182d059e20a81190d0a1aa40b382e11e521772185c4151b9d091e559835880c30294030413787da11d408b410382f6118a063c263065641540b68411203e091c00f8136804b05d43468025018e1c42012c103004904de13180bf20aa4604790816d065610442618295026e3e24123830b1e55091613182448747370456e41db842a374403c803b04c23a140ed898e8017002c53640e584460ac409380e51e1e3b4a0a1d19100f1028e0518142870309f425243718222203a193c56f077e48dc3878db30b1d087e1f6905d12660f12106d0c5009210a41f680e320ba23cc4fb4061815201820dccf8f0346197c7a041179e323b52037cfb50cf9018603790c500c1041e10a804504c206dc0998117213243e44ff40e784f2368a030c06f04ee041c0738a0500f617c413081b70372038c0308431098211da0dcc09100de09dc049810701ce0b545848415034a06dc130851f160e281403d80450be22bfc11880d51e2e3f643c5828909621eb43e4914315ee1ad40dc85390e022bf2073c045042a248c1fd80791ba2039c7ea406f820e20640378d950992109c2f8804700f60fe418d83c3216e11940728b090b7210545028ef703a62c140dd8adb15fd074e215901483770edc03f81910ee103961fc80470786119418d853d0a9248d41118ad70ed645ac223842b00f2484c2d9805700aa2874903852b1f6629cc36d83a51b9a0e8c390406f820e20646ca806f15f236545838a0500f617c40728b090b8a3e1c1da8151160a064425783cf05da2bfa0a8c42b0c761d02072cb07140a011c28f84270be216e420a80e515fe0fb42148ad920ba4234193845908ca11ac74d89d715ee046e0a4818d2366440a072c53b082a014478b8fd90aea0a24258824b04b62bdc83d8afc81b315641f288b880df0fec2f88713008e02ac4da89230cb601ec6ca84c9240201bc05f80c31e6a413c133840d08561d7c22381bb215e14ac3568723240e29845288a5d08421352061c6370a62030c77e88ba80df248c23284590be21c4c1fd80ab00f6365428f84c900de413c215875f088e103c295869d0d5a138c1bf8ac70f5629841b88a5080df196c9008047136a01ec6a48f350c6e14c40378263058630d48ce81bb043e0e04106406f8992109c03f818509c63d740e98dc301b20394037804b0236318c61e85b902a10e8e1c782ca85870e8c7d942198d520ff48368de30785041e2f881070586132413b8219023a2bd402490c50222157c1e682d50349157e862855f01c50f3658385f115fe3c249274219842a00ec1fd82188587024413b8092820f20640838f2705850cfe28f8bb905462e12161caf915ea0b0c7aa8b0702b6117c28f8a0500f617147c3875f0d3a0dfc3d587af0f121d6406a8db115fe177c57b42c395ea056c088845f15f200d408e84c9084e01fc58485b9082a034458682c315662c148188f3d002a3f4a161cb0915f2069458388590a7648dc79a887084771dac3aa41078562049c26485f10156248c1fd87530e26196c22c8639246e048c2368ed30aaa19bc227844d209e10ac223840f058614ac0c48f8f020d080e0c884af079d07161e688a6820f224428f803d04ce1d7c34e872706fe0b2416687af052a080c3ac8055020e009c09c823b067e2f8c6d88bf281a3056c2dc86150d42358c3d987af0f9e1d6482185d5038a034240cc0911e4e024a3aac3ff1b8d1d4e3b58d591da613aa39acd731a26064c696445b87ea016486790891e1a116c03947318b8a40546f38640890b1054242471f809223ea1efc51f07bd1c760b38db48cef19dc69c4071807601c2370c0671c650f6e1f183da8dbf107436f440182ca1b8200bc401002d0bb61f682ec8c8309b47ab4633882223c219bd1e9066d181632086048c5718cc31541bb83763e6a14dc2f705351c3626190568e0723cc71e44218ade1082380c41510991be623388e68dc7107468446e1882e2912361c41521fd1ad6725834e8d473e740628559242d18c634586c48c5718ac318862d08d60d4a314d0c71c020d3a307cf690889077e0ef8f7303c517b620b85b90c26097c767415197fa10542648151185d157e862804907da2b6482e8ed508ea154c236415182a21212218c55f08621b8c1a98e9d1e450ed62e28f8704ce0ed22efcfeb16f5103e1fd904f088e103c380852a8b93105c31445c1895a104a2d7c42b209d166619385c88b2f094426545678c360804213807f082a094429d900f002f002400b42c3980a17c484382c289271a84249853b1b7e27c22a3ce5b0f09137e2a6846b1e3d13562ac83e51f3a26fc24a884e899f10a41f6905d078a26249104489960a30ec1e98c5c8897)) (q (ReplayFast.packedGroup 6 0x2dc2076c3fd20da14f47918d5480b301dc02c81cd1eca092c77781410a3e0184055892307f6018c29c819302ee119407087c5023201e450e85a9091e080c3f28d9d1b2635d435487150f7203b2101c1d30a4e0e441b98daf04a6267c4c184911315064e0318eef0a3e01842d787e51a2a080c6c98d751a8e064c6ce82a31d8234ba1a1ce5b1ac5073603b8059039a02a45bb41cd80c20dac0e683432182384400c83c5085a010c69183ed11e6417451e865b1e6a402465e852d02d61c0c3338da886430fac30f83ac839b01841b58343008600640e687e1010e0d649198daf0762094c365899f0ce60c820e6c31b0a9214f40e6434380c20d0c1b590c11c220f421ecc68b0e3d0f4614783c581522dcc5b682d116e90d0e030834306d702a45bc4343848e04741a187e11c2e381c14083731b5e1b2c12988468687430414787e106b20d0c5b68d711a160fac13f434381522cb45ba83e504fd0a3e0218d231156417202cc077003202940308c2301be0d0c1b58c1d2182307c1688c1700b20a3a1b5c42d0032292405589230cb6119474a841307f6287c4a188cb1e3230941ac92330d8a22b460f89c5182d0d0e05589230cb60184611833f88da085e2268ff880ef029403b821700c240043f28c56842f01dc052821685e30a8c0cd42d187ca109213fc45f02b6044413f4217a002085a162cd9504ee1f943a9421780c21f94072871307f6319462083e5084a410462f40779e4e01dc05280a9161101de7938077014a085a03bc0a5058a10b428f807704ee36546e48043023a022404590c1216a11141f1814104f610cc05482f105a20cfc088845f068621fc42e837f07721ebc43a87991d250d0e20a86a900f63b6c5be433f9662109459b42d189de466c03d82d10c3e19cc43f89f90686380424942f196720cfc0cd42d18a3e19f459f82a316d101de05282c500ee02a417882d0866318c44fc42f1885a430422287e1160e48cc586861f0ce61a844fc868b12822b9c36242ed808e0fe418d912d07850b461628af5045a117c0ad811121821f845838b0d04ff464c7978d6280f71aa4350806e80ef1054052807701522c1457a82ed04fd01de05282c500f602a458282ed0f5641c457e90c100ee122c2128afe80ef0b4403b42ed8322147c3cb86df216a2bfa168c62b008e10b41f6922d11e610fc1e284650a56150c2b086b10752441c34c9008858b018416280a917590b16030851f043209dc6ca8043011609ec0548b67167a0a8c5c4421980c207460548b0a81472b4c051407787da48b4023846504320f1202cc92308ca0fec055803d085a433c02c88f31e66199c54981d100ed0a3e82888ac851b02a45a642198cb610b421f8127043223cc79a8e950a5a181c17684ff07b1099659a8525166d091e08886e1165908a668d8111167907e602381f88433049c168421187a21e3c3cd84a88407330c38c41e9882a15d206bceef007e332c21483f500b2035a09bc13715b1059e0a281571a05036e665845a81ab029457d40c587fe42e2030c0db018a059c7bb80c5008642dc054806101220354056822881ab031402190b7015a031405480610be200645ba8b2d0422044422f8b6d07ca0354225878f16e61e6c8cd823f06b1059e06d80ad018a02440f4816701a61c620b3c1e91246116405580c51eca092c777905900c2006486281dd0a7a048c337820302ce35b416280611a7e044421380911b0a14640c8847109ea34a40b881191f1e0b8446d89911071059e0f480c51dde3d94125892308b201840ee82030222048c05590c50a72416428f8167043235141238d9108562acc914835912820dcc8378d43159e3e3c12982e112c5091e39a80ed02e21ee456787570e39086603080c503d23d94125851f008608646ad4167884e35cc69d85b9082a059c08d81711a49080e062804300c2109c6898d0f0b72147c20a8219023604640b88d0283d3018400c80c50152109c2f8809116ee284450a8b2d0b72080c5ba861304222db41f280d50ab23c5c3c587910f1e0a3414787ad0fae1e6c11484250bfe0f7c3bf851f02b6117c0f4422981a62dc2108c26512c9080e08885b9008602a40308427218a0fe418d81b516ae355429c8b7108b2147c20a81670236427c5a141e988e619cc33a837f05e2198a062c0ad014a031403081e9085602a457d83fb141637da0f4c0c5015201842f881bb014a07a405680910126018460b8be1183e307408883e5089507a64bf86be83770fe491a876d0a8a10a46b087ed088e48dc29587230b59031605680a900c217c4048801903d202940498afb1842307c26480ab124600f41fd87130b721054309923702463c2429c8c170376031433783e50ce61a8c293835883d3018404890c5014a2abc0498be11842117c08885b9082a034412381ba83c3055c92640db815a036a0eac047216d03b60c891188183011c1b58269026637b43228eb715561bf42a18f191c9a3c8c06080ec81b7036c412820281b7080c06d8061003202a404881d5156e2dc477780ab12460fec031816b08ca384c3e28d6d1a5201e402a8a1d031a16942d4848f09aa361c77b821103a636140cf81e10a550756041809106c9036e101803f00c217c40488e171c0e4034043824b02320cc4055892307f6018c32d84651c26036c3e2807903d2015450e81d50b52) (ReplayFast.packedGroup 6 0x45e32281168947185c3098b7489271ab43af43a380660e8a247c16903c50e8e12e853b07460212201d10d1cb623221b3ca691cb64432174c3671bf61c22134c11307ce100c56841e383c60d9a099c2e9008e19146f6813304d2152c2a985431d6e1bf43248f2323a112160408484817b3dbc2a8804905d609b40db80bd03bd05561d0839d0d5502f602280bd00b60552195cba11ee22c0214ccff908aa0cac1214077885a172c14c860b0c1a114c918843f07da01dc29a8d4b1cd10d6e052847683ef07647fc842d1d661a4c8b9835b00ee007c0fb41d9885a3acc6ff85cb0532128c8bc81cd091e0764748918b1cd21be42b4801f20b9123e21685cb00ee09141f6916088ef1f942318499065901967fc90c5085a1c9402485cb23ca3ae4032869907da23cc82e844d022d11ce23283c288c70164197432d80b202a43f28b008487172c121432b9b9606f479a4243848639a4143832d06563b9222dcbbd0a762da222acff90b960f0c1e0801f1a9228f41218e692296131a225c5bf138e3b12218c1711ddd10968df8b9f04022d72210cf771afd103e12590a687a302cc5ba43298eb626da122ceb305320ca412286ea875f1dac6ac8c3686d70e843118845102221fc1bb853686d301640568d7886bb0e74354835c866b016432742a580862b6c15242d1808e0fb4214922d15b242342cc42a581c6133a147c419230d08b6350822c851b10b475942858ce6189449d427393863ad468c426ba18e38047a0422d82ca117c1d78e3a84333c146ae864883ef3b9482e41e5a18e380483541e39bf607920c9d0f1219d01962e5804304d63a1c0db8eb91d160a9409886f706d239dc0f18aab0dfa150c2a9806508aa009a0bccd2307da355432d828f08da191c4fe416b87da3722020c04102d5035630f8956811f12ec20940618a1e48f202cc06100b2023c06a836b011e086406ac17900b2023c7d080d50326356406b83fb088610ac168419380b2023c06a876b0669035673f8178811f48f40c9805902f2149429384df01aa023c50f86c90459035602c81930a4e05e40ea85250fca10b42df8da109f637240fb860707da18d42b48def0bce1c1413e80d483a307440c2422d84e6412a0c9c05902f220940c987e51b9242d41f180a50459035605680d483a316fc6f783790bcd05e614281d102f20164030836a82f30744146819300b205e45c5818282f3074402c8d59050a05e2146ce1703a30a1403081d1050a0a3402c8c2d066b3e8405285af08410a36030828503a20fec1428061015a0294832833518450a160c98059012216fc216828d0826010c91d84311c2e0f440c1840f050a3c6c7a0905d084a412a218c0430fca16fc2168413138e12d42078f4120ba1b5c44f440f889a103a1e8c5bf085a104c26d923c851b016421685bf0862430414687e1247a42d422986070c6a1b1c6f785e704e21c12146c0910326067c2188bdf030201641e8811d051a1ff405283ac87a310b41e8892308831134744428d831a06441464437a19e0f5c84444319582016421883fd085a16fc91e90b50826136425c83190bcd10c621685bf0eda3a0c753442593863ad4344431993861bac31983031c61064e18c900d00b20c640c98061084a0dae7b8836a884b109402c8319032635647d08c2d01563d941e885e30c760b4605680611b16364c6cc82d11ae910960308193084a0c64778836b815a0daa212c0591eee0c620bcc0ad02f10c660c9806103a216bc18c80591f42064c4bf80a50843018462b8c5f18ca0b446204319814a01640c98061063202b46114219814a08620e8c0a503a1064e02c80910b7e10b44e38413098612ec0c987e50086403420783c920ba1b5c21b440f8cae1bfc2364193814a01647d485bf085a104c25687e5032602a4052842d088642d41f188c115fd035605480d487a302ac491854d08d901660568058878b116449142e78156248c32d846d06563cb215ec5230a3e2eba123c31b13923bda0b5c26b036e3a2c744816b08ed0776158897b04aa2bf20bbc47b204a466206fc7ad0d520af438a40c19272030202cc06100b205dc06f824706d605e60308eef200e05040bc8d2f20b235d40ee92031b3204a46c94247878a016406f8e0f02ee037c173805907a21fd4048819f023a091c2108191081e14a46d783b1103510860548b72881f14640c8881e85cf016406f842d0f0d037e0bb80a501be01640bb80a500c2308c2168a490032248c1fd849b088105de02c8ac1081e05dc02c8091200209dc6ca8d51023a3bc40cf865d015201845da8b6717122cf40c882e6881f05dc02c80a51582018419a8e7f03a10cd60308c5f032202445f7811103a2317c051892307f625fc63290af18820f9423883351322237a1fec42d1dd10fd6238867304210f460e68058878b39ac02c41779e4e1f940bb41d788e208420bbc05902ee075c1f18e5283af05dc02c922f03ae016405281cd045b02a45828aff15ee12cc46041d7958201620bbc22d014a0eb408e8059012207340bb83ed20ca067c2cf881c82ef029402c817703ad0eb6088811515e9094e48c8523040719cc43541cd885a3aaa0bbc42d158243044f48177032702a45824177939611c4054878f1dd22bd4586879b0222157203bc2990b96467429a8dfe80b3018403b80591b161f9403b80590152))))) (q (q (q (ReplayFast.packedGroup 6 0x14a41ac86150c3232e40dd8cb6815341940268cb501520d646588105196e03142148caf0a3211c41a890af124504160268cb10a5232d42f8851912fe01346588caf07ca26ba054c04d196217c44bf804d196a145c3698423195e11c408280a9190e12cc27987bb0f1a3e7c65b804d196a11c427a8ead18e504160268cb5195e11c436986f10be222847f089da815301348038bcb097632d436986f10be20b4c63980a9020a1bb47b6830505ea04fc08f801c820b013465a8caf08e20ec40888daf109240944c640a9809a0b4c63984bb195e11c436986f10be205d487786cf072604140ab88c2806f00dc02b80a9009a32cc55b8fc08153013402b8ea3046e02a201dc215007609e41668e85020e0bbc3af4237809a08942f88713199e096c1f2823684b7013411280e519d108de0268ccf01560fec49185f10ade156484382370a4e1d0c6734237809a15bc67780fba18e46d2054d24700af013402b89451639015e0268b1d1b06013402b8b8f01f62e9c01b8b711d4611c458e842f039202a45d5829b0be239742b585590c26275207dc04d01522eac02b8b8f006e2dc458e842f053617c42938ea3175e18546c18e5d0ad6156433980fb03d748cc4f940fb966a047408888788153013401b8b71163a02a401191aa8153013401b8b711bba2c7202bc04d163a00dc7858b70806f013401b80571756185c58e82b10be22b240548b8f01f62ea42ac80431c2202646cd822b0ad624da07dc04d006e360c58e40a9809a00dc91c8b1c80eb11c48b78ec680af00dc15882bb159100de01b80571eee27b202bcfc100ad01ce33989971c1a27ca01bc057006e2b8c7e0406d879613bc2388fe113a9015e026803719d63ddc2fb4037809a02cc054803703d62f4a01bc6170be2013419a8fe3085e333c2158ce719b611c420d8eef1eca0ffc223850f22d6248c05590af135200dc02b805500da01e45398e41231101b603685a907b500de026803700e601d43e2831d18f2125c72885d709ea03ec11b813f191909262b682d71a0902a602680a90be208742fb8ce919de0cd48cd8ccf19b60a4c673421d885e413a054c6f1015216bc29541eb94b23f02054c617088e0ffc0528d53009a251467340a58be213bc28d86f481230e1c0f5824880b318541b0404d81520d6c02680a500b2024410e836507a90876793821c815308740268059051602a41628b9a800f096c003428b809a0da210ec0a500b201340488093065a313206dcbb10ab22e42067c10f019d035e2a38d62815b16e4309870a80ff3ddc8378ace809b029423b804d00fe01640548ba2809b013426482c500fe02b402c835b1b0101fe264804d01b6049421e804d00b20cbc0568421015a01642f8804d065e087406b8d6b076e021c55880db029212c4213807f082a16e435483c50815087602c804d065e3bbc06d8125099241bc0c140db809a016406d821d1eee0cba10ec0db1ee2013206dc0ad00b211cc06d8d7f058e013426482c481b70a2c02684c900b2036c69e82c500b20a2c10e40db809a016423a80db156210c423140db88ea036c21585b9009a118c12d841507f6219491440db8b7217c4026805900fe35ec84f80a915622dbc361803701b635aa23acf27009911ce056804d09920164693843d9b2a160a1eac0ad1b010ebe31f84bf071a11fc283438d897e2e1a19ac0d720b10b9e2ac84af082a16e430986a91cde292c3d5878b0fa6134427883d485173844026411b895e3c42061cb0b0f0a2c32028c7ab0f8e1e1435b8828809b029402c84a700b202940268c4906b61324072864e809b029402c80a916020b9c62384af009a0d6c6268c4b00a2301c2b38c190ade145421385b9082a294c26483fb007a02ac4918c151a6e1164061811b17ed0146052805901522c04026835b189a312c30982e7188e12bc213841500fe06dc01d8437186e0edc02885590f2a44ec1f189230516076c60c42e780b20294253842b00b2029480a804d06b631342138c4b0b72105452a8a53099202ac491853908b20cd462785210f0a046c3e68bf70f6213046b1894f1d3a05046148f2305cd0cd61fd8e4684cf10542588ea9149d06461158329125e19ec71c9129125624b43838906831b187487a40958b8a09c4855404d809a029419a404d809a17440528059189a1f94054832a809b1d7c1d786bb04ce013432581bd003e132427181850d5a3e1c32a85c523b217c40528059012229545fb8649031a18ec0cf8c4711161454443871b216e22341da85f5111101367c385c523b2029402c8a55009a177c61b404d8be23e1c8ec85c504ce1d7c1d786bb056201645588161014a0f3462384af0a2a10f42b783b50322013452a86ad0d3a109c2ac80a9160211cc3a8878b0f72025484b84f7051217e41f18f7d059223bc8b88357071911ce3d683c506fd10f605280590a8a31221d7cf870b8a4764052805914aa0ebc0a88c46875f029402c8c4f0a42099c2f884c909de1b4c167852b0152278c5808619153a3122026c0a500b2013402883af16010d7e1f68357808e11cc563420f841e45ea0f6c4b303d90c9e257835e8427394c21e84e883f3084c0fc421f8ade2b6423a83ed0562049c10f801b08f20d5c21488f30e820c9c83541fd8a3607f2261c4170b72097c6f244b98c5a1812254c3ed1ad5129610382051a79) (q (ReplayFast.packedGroup 6 0x1a4a0c9c03b0b0601c437a85dd0d4248f4287842d050a43142f1861f0b7a18a4339819284f316f42f185dd0ce601c437a851d0076160c35082850c52064e0c985530661064e1a7809393be27e43458940807700ec2fb85e9050900ee142803b00921544049403b850a0ae401d828504f21544307403b8bc6064c1f185f106aa16ec142803b0bbe09e42de850f0c4e01240738f6f0aa21a24118871b08b23afc089878f0f261e6c3a284ab057e07ec2c6419381ea0a12049c5f10dca0a12038c4c90f0616f40c9868900e2177c02780930bc60fa42168ee9158211142ee85670a1e19cc08a810b883a075a038c10b0bae064c34485bd1cd6159c238842d0126178c1428ee90bba01c43398625074227644cc8a190901042e0c986890b7a39ac2b38471085a024c2f182851dd208542ee80710ce6042c4ec89270c3e16242c189d30b7e09ca085d0250902042c74741939cd60a141ef81930bbd0f7e2de83fd0bba39ac2b3842d0126178c14283550b76145c33983eb00920fb4314905d093626c219ed0c71b7e3f0a049c4c9012617dc14287250f7e13245698782850b0cf42fb90b50d1216f41ef85e307ca0a142b384790fca177c08a804f005e081489f433da16a1a242de83df0bc60f94142856708e211e42f885590b460cf42ef43dfa18217dc04984c907be177c2a780e50bad153e1ef85df1f42160c1fc8e490a7242d41428923215e159c86085f7012612bc34485bd08e210741db847904a2185c3fb924487bf0a142b390c10bee024c1fc90b50d1216f423883e720b61e3c3cd83df0a9e1c6c22c82fd808e0f0a142c2fd0f0e175c3c285bd216a1a2423c85e307ca080414285f70ab2186c30485df07a63afc2c18791012a1cdc2ce85dc8c13175c85a86890bc617dc30d855907ca0fec724908713790a163c385d70bc642d434485bd07ca0a142ef83fb1c92250c70085dd0c4a1822142c78700ce08ac85a8689009e175c23c85e3040216f408a87e10bba0a1419085828f0f10ac2de8787246a178a3c3d0b50d1211e42d785df022a1e1a3c2c7850dea024c73585f68f0b16f43c2845908be248c38d85df008e0f0c1fc85e308f242d434480b5022a175c3c3c73d00ee17da3c2c6930b7a10ac85a8689209e177c08a83e70a3e05848cd85dd0d4a0dfc3d784430f320fe48c985e2850b16f42f185dd0f4a0a123c1c0930bed003e20a8015001e44c237cc6a10a42188c76888c506ee27822e3cf610a650d0e1a1904288773de473843378df2171c047410188760a5c14d8f0b1bb20cdc04f80230fa9013602681008f03013464b477f809a38623b8c04d1a691dae0268c0c8ebb0134750475b809a3a923aac04d1be91d4e0268e048ea3013472c4743809a38aa3a0c04d13090a4602682908e6b01345474721809a2a2a38fc04d15191c760268a908e3701345e24719809a2a0a38ac04d19151c460268b228e1f0134592470b809a33aa383c04d19a91c160268cb88e0701346594701809a2c5237fc04d19611bde0268a748deb01345e946eb809a320a36dc04d18fd1b5e0268c788dab013463d46cf809a31ba364c04d18e51b160268cd68d87013466446bf809a2f1a35dc04d19291ade0268c868d6b013458846b1809a3212356c04d19211aae0268c8e8d47013465b4699809a2a22349c04d17991a260268bce8cf7013463a4675809a29da337c04d1631199e0268ccc8cc70134667465f809a29e2327c04d1931192e0268b1c8c6b013458b4633809a2822318c04d14dd18460268c9a8c1b0134589460b809a327a303c04d18e118160268a708bef01345ed45e3809a2f5a2efc04d15e517760268bdc8baf01345e545bd809a2f422ddc04d147516d60268c928b67013466d45ad809a33a22d2c04d19dd167e0268c7c8b330134640458f809a31da2c1c04d17b1159e0268bd48ac3013467a455f809a32ea2aec04d19c515560268cec8a9b0134660454b809a32fa2a4c04d1989151e0268cdc8a6f01346684533809a32d2298c04d19e114b60268b1e89ff013467344f7809a33ca278c04d19ed138e0268cae89b7013466944d5809a3362263c04d19fd12fe0268b0e896b013466f44a7809a33ea24bc04d164111fe0268cfc88f301345e44477809a32a223ac04d194d11ce0268caa88c7013464e4447809a3282213c04d19c110860268d008837013467c440b809a2c9a1f8c04d16350f6e0268ca287ab013467243c5809a281a1c3c04d15010e160268a9686d301345424365809a29f21aec04d15310d6e0268a7e86ab013451c4351809a2a1a197c04d15290cb60268a7a863b1ae483343198876443c2da85cb1a9212d418c40358a3e044401a830588be1d72177c25502c20d743c187810f661f3455242d78da6108c28d91a6858f057484840eb8042006c075429380fa1054145808481430aa42e5841d08e2144421d84af0f121e5c36f84f303161b44050861100963c52145c41d08e2105428884af0e8e1d2c3cb90c30f621b7c27985bb0b7a3cf41aa84d1070a0fc436a425b855610e41508dbb21262b3404f87dd0a660b2c7e782210ad1033e01680ce846f0f6c4e089a883771a444ed40c5815200dc0628446827f01347d08cf0823f01346fe4105809a3e8466940c5809a185c30e85291a0202cc7bb80928153013401b85f11bd202a48328e7f088e) (ReplayFast.packedGroup 6 0x149c5a381c9169a43745a48471087a11e45a9856b0b7615641e78d4d035a218223cc2a108f116ee5a58af7082e24845a3856f16a615ac1d1855916a222fc8c281848acf2d0429d85a916960ac4059862115ee159c2878527169a43741628d9f010e2d122d4d1f70d69160e2ac811110590dc635a91f716aa1ad41b88b53085e283c50685670a4a2d3485a8b49168e160c5a7876d205613648f345838da6143c21784a08acf251435a4371a3da073a195c2bb16a10b168f18b43168a0e7435a8b491652044428c842f023a385c0c1868f03922d1c238885f108614a41d84229876e1074818417f96622ca40948b38829710bc0a58442829b2dcc1628b4316da3b34596414b8576052c0bf90b5039e10bc2e883e307f204742b3814d128a0a6c287856b04520cac5cf8b4917462e745c68b3300fa12cc21183b70ab20b5c7fb91a7119a2e943b485f323ee1e7c20b80d084530dc4114814715fe2e5c5988423234e127c08885f5101d08a61148b4e86e32cdc5da80db06e108a65a38b2916a615641b8414d8296159c08e817f0b0608a455d88e3029a16762a78b6e8acf2d145658b7d0ace2dfa0a6c58d029a2c145d88b37176a186c24f414d829a166e0598af6829b063c0a3814d0ff916360598b008b07160c5b7839d16fd160e2a7839d168a2b2c5be856782522e122a7cb7316862db40a381188453047445888030a9e04441148b390c362cb22a7cb9f1746186c5b7414d82222cc20a5c14d02962bf22a1c76d03aa048c77241cf839e14d621784308a3b0fc487b84be89f31b4c25044eb89de2eec5de8b93173e187436981ba893f032c0ab849e837711c40dd419d833a4382267c0b309570aec2ef44a1884611c42ac8f9f0f221e3c3eb87bd09e613e4204818b205a180a240c42f03323ac41e6823d013d11e62178acd1b0636f412d809f1aee0b2a198c6f10d42187c3398679066110c61548e7b013e008c02d84a116c606820acc6e9033a05621fec42f0d050f7e46a899b06e625521ebc41721950e5e1d083b303190d566f98349885e10ac28a851f0a8d0c4e15d805909ed03261f6805f0092032476a425384a60d62162c41d084635d2159cbff18ba2c246358c69187e34cc625428588ee39bc23142798a7202ac3b84075883a01d211bc6c71386190c3178cbd1e82403423641a78872170a0c9d03d0dde05661cb809e81a300dc5d640cf816a1c3a038c833105a17d44174059819e02d4067805900e214e47054071832601c4067805904a2185c00684150b72373c3e587cd0eb21dbc3d8825101a212fc6aa91e308b2056431a40d1810e403431a86b51536293c2968e470815033e038800d0992064c2f88f270e0200640d380cb019e1a8c1e9896509c5033e0c98f270e02069c087800d02b601c420a83f91aaa11640688359156614cc2e387ab0f5e003c3ac80ce834f064c793870100e2003420a85b90dfe147c0d381190d0a37ac1fc83ed0d460f4c27141a79e4e021c3644173a0e21eac3d7800f0eb246ba038c0711c223c9c3274071832602d4708860c801b00340c981a701a601c4862860c80e3069c069800d1e4e431405a864e80b30f8c038400d9e4e06fc02c856f01a600dc38185b307d6003202ccf270326020c02881a702e60fc43808043063648ac30b8539023a12fc11b840b00b21fd431a4237a45601342948ab310d214642964173832602d400c86f70dfe010c1fc831b080e48ac08a8d550a7a0474364845908c2192411b861520ca0d6429985290d5e43a40b986b6846f0fe46aa922b0fea06fc3b58a35107d069e7938037016a1c0a0c9ce111dde019c1fd8d550326176401b419387f6382c29c8d5508b23bbc0a08f65049616e420a81a70c2e0c2c3e687b11ec2064c6c687c508ca01e450e85a90b5e08dc2a34193a0de3d9412583fb1c1614e42dc81a706161f2c3b787591aaa11647778141068613242e884eb03262acc239867d02b21baa0d3c4c9058a10541fd8f6504961bfc327851f1bd6046421880870d6e00d43644193882a3bbc0a08f6504960c2c3e587cd0eb21dbc3d88f6107b61b540ac906f1595003600680710336094405a8e0b0a72355422c849704f23bbc20a830b028241043e68fed0a6100362f8800d032600342b7807104a214ec05a81a70be23bbc19a8141208214dc6aa84591fe609e60698036834f01c42b780b5008600342e8866f2082133a038c071001a0fb41fd8e8c8327118c19a80b50c1901c605a83fb07f2125a028c03b01a616b2006ce110c2e15640068edd0f221cdc5f487930e8a1e2c3e485b9062615bc159859b0a723d04055860b0ee20afc303808708d218448868446801b15642b783cb0c2e013c708800d0c1a010c05583fb136a26f2006c001001a080429d8775186100ee028919b0b7a0d2434481930bee01c437a803b0b0610541428567095e11c402490c50bc6184c2ac8f9f0f16292c3fd87f70a6a0f5a028c5bd032617dc1a48689083e00ec2c180710dea177428e82790ace12bc23886d3034e13cc2ef879707f6014213cc285218a10ac2ee803b0b06064c2fb861504f10d26142819306920d54024905d07da3b542a190c51eb6038a1a4d0c515b10ae63cb87ee83271f9403886f5247a064c2938567095e16f4287803b0b060a142ef90b50d120d24568818f0f161afc3d690711c6e))) (q (q (ReplayFast.packedGroup 6 0x2dcc2e2842f0a3202f45b8808f024a053205ec06f15f6285c00c8701006a073c5bc90b516da2dcc2e2842f082e057c05e8ec502a23e5c91a8b7482a3116422f8f1f165902f60378afb02be132401a8701216a2db45b9842f0b8a104c5a1854302522dd201ac701085e17142098019142e01bc57d8faf034e0f3425e8b711686105c5b7851f017a05445ab8033006a2cb426f81d506be3c7c3248459037a2bbc16f824b0fd61d842b541258032285c7bd812508d239e4294831c824b17847298b6f07c6153a037c06f024a0a8c15d8b76824b05fc727806f03662dcc1378b790b7205f4068841502fe381c1258043011214540928b4302e209946f58a9b07f2128a092c17d04de034403781b316e614545bc84230b7210540bf804301120504092818f1df61eac8388f6104ca1164043905d029a2dba0d9c26f00de2de40be80d1082a05fc24080e7010212c40d987ab1cde48e45b641b382fa09bc068806f02fe2dbc28f848101ce1054384910304ca117c0438b2c82fb05fc727817f03660f8c021808902fa4014347806f16de2b042a742a39c9e05fa137c18702fd0996727811882ff01bc380849907bd01be15d806f02fe09bc043900d035a039c2c6851f096209947088b6516b2100c5b3426584de00fc045806f1c220992137ce1102fe478c0d6806f0c1a2d945af8b2b16b2147c22f8367026a2d9a132cd690c1906b65cd8ba105ce2dfa0bfc17f1c2201bc79c860c82ff3844021900501ce385c0a083df03660fb41fc806f16ba066c5ad812915822d82037c2b1037e0aec0378e0f02fe06b4151804307f20fb404c8f39177208ac5ca811d0cee15ac5df82010ab220b20bfc17f04ca37241ef426582fe37a20d9c9b31aad05fe13782b1037e0fe4115806f1c1e13240218e171c0e22748028099028235a432e83ed0c0615ac08e82a516622ccc0bf8b3d16723d442ac8265125206cc41642a587da0ac40df822b054a226c5c48b8516fa160c5bf42a5856206fc11582e111fa1094088883e84df0fe40378e0f037e12fc24b877107be18842168ee90816010c44e83610c6901be037864b01a2061e1548e7b0b9635a480b406f80de06b415d81bf0562010c137808724720a8c09a8099172a0fe45df8bb9045615ac100861b030d09be7038e17035a0aec0df8b3b04de04d456781b903060b842408bb3035a10bc5d08677023a0a940e48f3117290a8e6f481ac80df478c15185f704a206fc0218e17028204d404c8603128a2e24158806f07f20fb45c2822b113615ac0c38b7c80df10546aa8e0b08b214e41a18dcf1fe201ba151c5f704a20aec158839d02c21aa409a860306e217dc15d82b1037e04d43018e170d5210bc12882e70a3e0a8c195849d07f208ac219892d112a3d44201900d0962039a301c6170c4237a41fc8bba893b147c354839d05620cac1fc822b0866266c49e8abb07561ca444a887f13f212741b3432b8d52058420a832a8bef478c31a86a907be10b415d81bf0562385c8608433092e08ac310820112791636325813501a10b9e1f8858d16de17dc580816900fa0ce420a842f1bb23c2c14b804b171a027c0c58d830e8204d45d185b90bda107c3e38efb05ce2d240cc8b9c8b1b16342fbc33907e217dc3d987cf0c062dbc88681351745180e72783f08bef0fc42178df302c20fc435484150e1213445a484af09022e722f9c205040e34ea10fc567099210ac2f9904f078a087c33745f38ace17a615d803b01661c0438984e28b8702cc37f421f87da10ac479821f0b860d7a2f1c66f1cde1c3a142c07d0f561ed4142874f15a9177e20c807d07461e545ad45dd987e2c24607873d18d1175e72b85d716ed0cee48288ff0676242a2ebd1bf1d8512166cb8d7d1b32361c6b88d2b023216e420f84848b7b389457386cc8b77102c29686d30e1d16a608781151a39166e29c906a896f166c5db80af18c228bc72784f0850712dc141459b89e22ba47e04567857611e6057803a87bf06b402c870e871b443c57c421b885e104410d838d0a190b16059803a840702cc58441ad85761c42080c05f0fe62aa468f8109147d039e35a842f01ce017c1f687f31a3e229479f40e782022d440738b55035a2d0c1d0862304062d2c05986a115ee381c70b824b06e60504162808706e31b2c1ef432b9bd610244d142c596922ca408e818302220de44234203858a039c5aa8b490a4614942f09065165204741fc8111169e0cf410142c5835a2d0c5a48b470d6a10bc5a681c908e20cac5a5859b169a383c162432b81ce2d545a18b490a460e8426480b30a562bdc4c38e0706e6385a0d6cb470d6a360c5a78b4907ca039c5aa867302022d4430f842f053606b45a58ac1169a0724238847913b20a847068e09059506b60738b55169e2d243398b510c3e1ad421784c90d4209fc1988b2908d6011c919814b879219544fc410181ce2d5435a842f05760dc491a8af7169e24840598b43053603745a990b50c322d1c2b58b490ab219cc46689f324660602073c6b5085e283c50681ad218a0cac5a1829b128a42d42938b4d03922d240808b510aa2039c810814a82031ad40808479968e2d3c5a9856b087b184c781432b835a02cc7088af6835b1ad421781ad246a2d3a0d6c1ad168602cc2b3832b15ed06b62b785a916962d0435a842f141e283414d8945216a) (ReplayFast.packedGroup 6 0xfc433986b50a5a01bc01d819f154e3d34094866f245e079408e804d104500962058013092e00141e28025097e084c0fc40258976187c037803b004a05d431a80d514ce16dc387842d08250096037803b093e0fc2009c0050a5a01bc01d83c500260fe403b864b218a48ac30684bf04ba00cc0ab90a70e8e37147fb802501cd01de037803b02be001429690c50c1a097401990a70e961ec483084590786011c28e4013800a14b4037803b0c6a431430680330026192c257816906aa078a009d0c50c1a01bc01d863504be1064163874d0e921dcc3ac83f9245612fc009804d07e100168cd8077000a1c3c2058615018e192c29285e107e2047429180fd809a21a2063c077000a1c3c20586150b7201bc01d84190d42148407e825f04ba18d430680c70baa14e46f684bf218a3b5424b83f107c609fa063c06f0076057c3e687b106fe228c07380c7097e117c1f840fd8d4201bc01d815f0c2a16e48218a9f068634843e384bf08b200040148789245a0f0c33783e307f23b7424b40059b0603f403b8ac101a2057c21582971bb23c2c04f80230096062c0cc80e7096237a41f18445000a293c293841900fa2f0c5de87951731001625887ab0f6a37143a7812b20e60c94002840f048103f6560806f01fa39f458640fd80ee03440378b0b0b7210ac14b8f0b013e2bfc0cc83b7083e039c077c08104cd02f619889f50c9a27ca049c0470126052a039c6f1006a2efc5d08b950ad62ee430c85590ce627cc706891d236d00d6039813b1ec6054409d842f01fa01cc03785c504da38d40be87eb0ef21a5c81c8f6b006a02547c686410a8204c43348a270dfa29342c84035827601cc33282a7006a03f405e80ef024a0bec51b8a33072e288a092c13b085e01cc71a869704da1de42e2817d01fa04940ae80d105063d2a0aec0ef00de2c14586851b006a0e8407e8b0b0da6108c0398e35064a04ec2e2817d017a1f0457b908102622bf41d88161116504ee255812505aa01ca07ec0730be205fc0d98750817b01cc0778f6d1c6901ce039860d085e3d1405e40ef80e601bc21580ef0c1a2be47a2812481df10ac1758730817b01bc0928af8814b1864927407380e63d540a84073817a04940528073072a025431a40bd814a01cc037809515f902960528073037e01bc05e8afd160603bc0a680fd04560ca407e806f161a00d41d0818d160e00ec0d98b0b0c322264484837702ba17ba07ec06f160e2c3401d81b3161618642178a03140a37a414d9019033a48e4580830d15fe15ac33986530ab216ac4f940ef80de02f401d842f1e8a01bc05e8b0d160a00ec0d98b0b0da610bc3488b070c3206fc1158329127d02f603981bf01fa17c407784970c6a02f42dd813b006a08ac127820104e20b3c47c413b81de102c07e80bd0a5a17c424b80730c6a09f416783b520d2073a05ec07301de18d405e827d08560f14319895c81fb02cc01a807301de18d438785bf085a48f47598453048903be05983950069029603780a5036604ec01a8ebd014a10bc774813b006a02cc039806f15fa09c4037807315fa04ec01a80a5036610bc2e2806f161a0e840df8329045637c404784130d222c1407384230da6146c0fe818f0322243457a88d91b4e135c1d980fd061e03ba0aec06f161a2c1c7008563160104ee1ca80a580e623dc31a407380e606f424b80a5027605743f0852d07e205bc0738129039f42d4337416f82ba10b42df83c50896023c2f3864b0d3a105c1ee8dfb219504ee052919b037a0294039852d02ba04ec06883dd01661d2c38087b1129a0f5a09dc52d0e1e125c29486b9185619bc2ac8445081a35842739087215e46e41f840a5814a10b403981bd081610ac296825901a216ec214866f081a125c19c815d073e073c12686871f8e05bc17c8f6d027622ca126c1bd08160294215839f085a125c38784290cde156430c85bb067206fc25f82e1049a25d47c786591ac1093637391290c5a18f40d1856512c1073e29680e702520fc2052c1bd081601cc052817f039e192c56081d8839f0f7412c85210d4a1d2c29687b11f52228c07340a580e604940de840b092e1c3c30c8073039e14b412c80d1014a171426c875e839f06f420584970e1e186403983f1073e148c33981cf01a2149419e89de839f0f74352831f0e9906f62178f45024a01ce037803b00e606ce06e817e80e701bc583842f161606cc4a2829b0a1e42d42b58aff160215640de8527161a18641cf8072837b01bc57f855916022c140e484a108e23c0c2fc829712b106ce0df8035049a0e740378b07161600d430d8329045642d457f855911ea242449b90870ad6492417b830306e906360c68d53031a05fc0a8803500de1494068812516022c1c58686250ce60e840a681b3218e38247068e0112120d3c194414d80de00ec0ad814d15e906ce4cc837311a506360d9817f006a01bc75e8035074205fc0a880bd085e1a44059861d00de2c045838b05031a19cc3698e0d13f506ce0378125161906360378b0b031a2c120d3c68b1bf105fe01a80b302fe01bc01d86dd02fe3ea4073806f23da2c0c0a48151160e2c042df80350f4a2c341d086250ce6266446983b106ee0dcc2f5417f839e02f20bec42f082505466c180bc829b01bc0a081491cce2bda092c0b3006902f6267803596de1c0401a81cf216a)) (q (ReplayFast.packedGroup 6 0x1cc58686230df21bea049c09301860fe483240c3812601cc037800500f62bec585861716022b240a6851f018e2bdc06d84b108062bf407e80c315662c32061c06f00f62c2c0028afb00e61bc452787b30f9e030c821853904a237b457c40fd830204741d6880a818f01bc03d803b0f4e389c063818881b701bc03d8527161a01cc20a803b08562bdc0408a4f09621eac7378aff07e60402063c06f000a01ec57d803b00e6420c85e8afd064a0bba049c07300de001403d8afb1616185c580842b006a2c1c0498aff091615645608ac91aa6149c5868673066209fc3178af50aca07aa049c06f00f6004c01d407b80e601ec12b800501262cb45b78111023a1c0412e8b57049639cc5bc897b0c8a006450b90c5026e01241188b750946493c5b6409380e601ec12b800504ba2d5c00c897b00de040c060407ba0820fe4560800500de2b2405980c7158201ec3f080db057a01cc2158005006a0d64350861f045a19cc596923301260cc206dc00507a1032600280b30e01031e059800516dd01ee00280b316de001403980b316f2128c2dc870116ea106403d8b2d0062055c8cf918702221f8c5ab87470e9214e406487890eb23b541a78b6d07c611647e48edc80f700140598b7516f201cc25185b90e02106403d91511cf211a49178f4d0a723f0c5b6869d0aea0004690407b800a02cc5ba8b7900e61c04068807b023217b46e987c7000248e48208789123e2db203dc0b3000a2de4039841916ea03440af83a316ae01bc0604073800a00d45bb806f0405004e1f688a4800b00d400287110026360c5dc4013806a00140398bab158200d4002871100e62eac0098025177e2e548fb8bc1085e2ecc5d0851709f101ce01a80050e2201cc91c8b9480e70f2c002803500f62ecc2b78711085e0a6c8cd8bc100e602f68cd842f05360a8404f8445217e1414241407b806a001403d8bbf006a0014388842f0542027c0c58e610096424c5ca8dc9088a0f8c2878ba108ba1b7a03dc035000a004c5ca83b7084612bc0378b09082e1c4403e80770b6e1df43c58f9f174101de2178dd900460a5c04f817d233a4422009c035000a3c2c388400580263c2c0098077000a36940684005800a01ec05e80c701b603f45188a2d172e1d6c12e803305262e8a07ecda50025036e03d800500de2bfc5858013085e0a84037809f0316398402584af1b922c041f1921081ab008c075812f1f09031e009842f053601bc0a0815f140a280c58582a11cc2027c02d816102b6052457e8af515ee3b8c1d382e50596393407540bd80f6004c21782970e4a09840e08a33056d001603d8013000a36945da407b818e004c03b842f053600142f880370ad603545d880db0c2602f403b8005018e2ec43098a23144201bc5828037082a004c2178035128a057c1d188cd16c203f44fa807b04ea0a5c15b40fd85361c9c1ec899720160de40d881af056e21e41a388ee817b2e745d88035176e1a8433980bc81ab031c009842f053617c42b58005006a01bc06a8b0715fe06940e48f031601035600990e501aa2e34009842f1e4a03f403b80370a22031c06a8b930c26108c009818b012e04945cc86a10da619cc19382b90e2d0496009805b0096031c06a8b930c26286c158812700ee00dc25785b9085e0a6c1d282c90496057c54d85df04ea2df207ecddd0025035603e8077006e12bc20a85b9018e004c2178a4b0f72035407e83e3173e144436f8fcb0dc503f66f4801281ab01f403b8037095e105452587d30f16004c90c82891b7a012c8728edc818f360c00940778026001421791f71bd20a6c03b8b9d176e360c91c802517622e445da856b0c3e19cc2ac89f30fb616ac700862912e624dc4f581c316c101de009842f088a0a6c6f491f7000a360c91c81c9004a0ff42b580770b56383472a407780ee2e345cc8b9713de2e4a03bc07717462f0c1578bba80ef01dc5de843d174901de83486d30c2a06ec5cf4025885e111491c82b1024e0a6c6f491f7054239846b3809f0036126c85f8d4f0791004e00980050a5a14641f8401380ee009432586a90c6a098c009849700de00ec20c80050a5a07dc387861307e2057c1d1860d009206dc07182311df23c0c3374025818e01dc34e80250026125c037803b083201f4002852d0a52076438785b90846184c3fc877b0f9e035431a825f15ba2544130827881ab004c002802503b214a41d482630e661cbc18a8f1c818f01dc34e80250026125c002852d095e12cc32586b50a5215ec0e684690e1e0fc408e861301f901de0128013092e0014296806f007601dc20484ad095e12cc7fc864b0d6a1c3c294843509d2184c31a84bf04be00c488f407780de00ec03b80c702be192a063c0250026125c037803b083201f4002852d0a52076438785b90846184c4f087f90d7a1dec31a87cf04be176a03bc0250026125c037803b083201f4002852d078a18cc03b864b0a52076438785b90846184c1d189e1118a1fe430684e520761dea03bc06f0076106403e80050a5a13443d58077001200cc89887510c1901de037803b083213443d5801300fa00140f1863503ee42d42f1402587e2102c002852d004a192c2578013092e01bc01d867300ee1ecc52f40778816001429680250c96144c3508013092e187c3ce87170da20a342dd402580260014012840b092e) (ReplayFast.packedGroup 6 0x128c42a800101b603265d885751721030e02b8073000a00d40378b09160a2bec57e85b903ba185c54d40b9800a00d403780fd003e003c039806f026a03445da8b89161612bc05c83c30052434424740b980de2c2c0b4800516f209540398bb5095e28b451883e307da2e5c5d182930a2200046f04099800a00d40b1897b16ed007e217800f00e6001401a806f003e02e404c8b09145228ac5d98b51167648b4023922b172a2e845dc8471018603cc0bd822b0bae05dc0a28892818701cc01a8bb31742003c9168b951ca60f8c0a38ace813302e400780c3013203249168e5307c602cc03980050b390326061801f000a032204cc0c3003e001404c80c981662cb204cc0b90186039c0a28005245605ec099822b001e48b4023807302ee394c78f842f006a02646a789450a52246418c859116ea13ac5d840c3803e10bc0078073000a01bc5028a03160a2bec57a922d008e48ac57f8b01160e11c431080c301e605ec194822b02ee2492061c06f003e2bd472983e31602003c9168aff01722bdc0398b05028e2bf205cc01f085e003c039806f09763a7406180b3140a280c05c8af4818710bc25d800f00e6001450b8019165a02e678f922d017e0b4c87d81a71fc2115a00fc42f001e001401a806f003e030c25d8e9d01922c245bb8a29145602e40b140c9801e00140378a410192095c4bd8a1701710326007800500de281457d80b903b9030e00f8073000a01bc08180c3160a2bec0ee825115f243148878b0701c62c0458580c915fe1d943c68f9e818701bc5208073000a01f420c80c304ae09745b98b7916862d5c25990c5041a2dd45b789bb16d9040e0078073000a00d40378b0916ee28a45d980c3049e2efc5b2834f218a012410681b7210e2ee45d08ef9172a186c781401f800a00d4037801f01fb024c58440b99d020df4346401f885e003c0398005006a01bc05c81cd011e16dc00f803102ae03f469087e30d3a14e4740857b069e0f04143852907fa0ec41fc894b08b503f600280fd16f2128c30a83f906c503f630b86230c422f0c5dd85291d4d007e05c9239019604740378b0100e62c145018a05085e023c2e784bb1d3a003c002803515fe07243868219003e3a6c14386c11d0102e621780b901fa040674480730a6903f60378af7000a2bec0398b05001e00d458585b90c2e108c06487670ec61f3c3eb87b901fa41ac82e83ed1abe14e40248aa90aae1684202846f0c0217fc34e915705ae0a24368850f161a390c396810911c503f60378073160a2bfc55a8b00819301bc57b80731fee2c1205cc07d0832055c147874d0e8e1f3c6e280c901fa040405c800f000a2d4c5a18e6f1b9e166c5a341018966039a07ec419001e01cc0028b73176a373c29c834f07822d841fc83a3176102e605c8dc5083201f47dd800f00e600145b98bb51cde373c2cd8b908193055c2178e89095a039c09687e91e91003e064800e80bb15ac8a4805d1b79007e23881111069003e0378b0100e601bc5828519003e2c2c211800f007610bc501846908c22bd41d6811d01fa2bfc1f68aa908de11f427a82f9060e2bdc1f084bb011e08f476b40fd801e01bc01d842f003e2c2c0398b05079611c4857885f0a522c3434880a18da6219a007c0a1003e1164039803500de03440648b09140a280c5828b0b082a12bc28a836715fa03f457a8b01001e1e843d58f6122062bdc79082ed160e0b442458aff08e206a41e7400f819201bc07e8af51602007c585845901a200d458480a100e62c1428a836715fa10545018a050f12003c6838af71e420bb458382d11f3e2bfa07ec06f0192007c585845901a200d45848073160a1454257841502b613343d587af001e1d6406d8a6d1601036e20a8003001244c2064c0b30141031e0af80d08143007c22c8073000a00d45b98b7716f216e421180a101a200140378afb02be01cc0028b73095e01bc57d803516ee106403e870116de144479e82290f562db43cb83ed213902860028469165a2dbc380842f003e2de40378afb00e62dcc0888157023a028429484e10d223fec1ac40a188d20474037800515f62cb40ab8b6f022201cc5b9851908c2119c380842f0032285c40584dd09a5007e22c8073000a007c21680c701922dcc50b801916de14640508469066e165424d811d02ce2cb4088880a814300145b7807316e62dc483090b50f5602845b640c98166007a063c0c9003d030e00280350496030c3888b771ce6093c5b240c38496001412b825d0e0239cc5ab409381662dda00fc07300de030c01a803b000a280c5808093161a031c862842f1ff20aa422687df0486007c12340c780de2c040398b0501862c0c01a8b09082a00ec217800515f611645838621018e2bfc85784710fee036c2db843102f9036e238841d076e08a40d58f82818f01bc91c803a812701bc01a8b0901862c0c0028073160a00ec22c882901261eac29c82a901422bfc4bc83ed1daa0a62061c06f007610bc5018a05093601bc4a2803a812701bc0028afb00e62c1401a8b0909960774037800515f601cc5828035161200ec2cb838c80f7380c6af407380de001403d8afb007601cc5808ac11592147c0618527161a188c0498b070ce6448c3f887ad0f92293c5528af71c4e2bf2049d0c10125030e04987e100f601bc580800515822b2428f814d15f6)))) (q (q (ReplayFast.packedGroup 6 0x2ac1fd85390cb602a421382bb0aa2151401d860b210e105c0fa854d023e0fec04a827107aa089c1b640a9895e105402c803b00fa059489887ab00e61332006c2bb0aaa003438540a39246014600080af016a00ec79386fe809b0144860804c80af1c641b48648809b42d4028842d016e02ac00080a3009a197c33a80c8809b028c02b80b70156000402880cf009a02a4063404d815614a428780511582013405580010a52143c21680c50e320da4064c49b018f02bc7a0803a818b02ac0008113009e10b420e8471015e13d40eb80b5007619cc3c081271e820d7419b404d8002013c36a86eb083a01341fa4057a16a0144560859f018a12d426d853108e2107434c8351085a146427a86ad066e3ffc4918056818b2b0402884b5216a136c2988471083a1a641a8859f085a143c24d892309ea000435680af1fce00ea05bd0b501462b040288529085a172c13940a9885a0cb41b2849a814748f4028c05107da10a405b84c9014600ec15d80d3001a3554203871f07dd028e560805112fe0012028c0a3016e01442b780d300ad01460518001016e132402880a3036a015a051c0b70992019c05583fb0a7202a433d80c7020a136c38390c5014601642dc8463018a078401d40c781520fec05b89231582119c33385370a3219ec088856f01a600ec0ab90af0156421c06385d90ade199c06488b71016124448d88c6819315bc29490c709aa19cc30c88d2818f15bc33380d1018e14a427090c706021352063c56f10be273448d857f13a102a65608923215e0fec05580b7015215bc84380c70daa42542c740c7816e02a42b780d300761564491846707f6055c06383e51f3a044406c884f09c2246c4d6848d137d031e05b80a90ade034c01d8157015614e4491846708c20fec19683650192109c1a2902b1fd2182c063854d03460b842ec81c4818f15bc069803b09920e0406340c986ca0cb42dc8613233e483430581170a9902a6055853907f6019c05b84c901c6036c25a80c9023e4314051803b084e182c05480c502ae093c85240e381560fec05b84c90b3e028c2a280a90db6016416240db816e107c56084c901b600ec15d8313001a401c28c847109ea16d206dc0b71582038c238851901b5038e055853907f6019c2648531027e13dc0ab90c5014616e41ed80a9018a093c3f140db87f6248c08885d902ae0fec05b8ac1099222f440485291322221406380a308fe06bc4578db90a620b5c88086ac816f2b0400f8599070a0cbc2b0897f124602ac1fd86c508b2118423390af0a72157420e84710222146427a86bb200e00ec0ab803101a20f943aa84a7098e4314051853d1dee106423b855f1e0207d43a486c30eb205d405b843a81a3269427088b4819f0f9c1f484b481930aec0068426818f02cc054c0670152157a061c51f060900ae015848e818321bc2bc8872817307bc1ff80b8817f00dc2aa40b986060bfc18483071dce050a04cc30305ee0bfc1848307119e01e2028c0af00a100a601480008127149c1ea407b8cce27bc26a40738a1e0d2421f406f8ace000202bc005007500d60008479003e016415d8001016a3c9c3824029816a1c1200fc0050076033c793855e802302d4000400f9c1e00ea002c0af00030004002870100de0b12001c0bf0136027c7c4801b00b60b6c1c7915f03e10006007806f0002004457a8003002f0fe417e4011802201bc00f800102b62c0a001c06f000a000457d803516122c1c310801f160601cc582800f1602005c001822b06522c2c15484551ff20fb42288aff08e2249200bc011028201bc00f80011606280c5028057001e01cc002910f036e1914099804906a6038c57a8ef9029e1c3457b401180de00d40008b09003e2c0c20a800500e62c1402b809916162c0400890c5160e03040718af50d662bfa008c06f006a2c2420a800515f601cc582800f15f2094400183f907820f0c29c804706162bd48d687cc800701bc01a8b09000a2bec57c825100e62c142118617095e2c1c194853b002e0c2c92287cb0022000c80e40018126106403e8057003e003c039800500de026406880b90512032412b80c700022ed45188a2d005201ec5cb8ba3051643dc7808b3d01822d9a014c073176a095c00783f90786011c59e90f71745000612b8419001e00041fc83c1078614e40148fe50615000630b85b904ae0a2420c807d001e01cc03d80e701e60d3c29c830b0f8e1f443a790a70002036c06140f380e62d6c5b0819b076e10742ac811a81cf16e420c807d00e63c041d187471726430c5d840c7803e031a03dc07b20d5032620c800516f203245ba80e716ae031c1d140e7800a01cc5b9800f009241745b7890116d90326002807316e60344007902f07f22d5c1e1825d008e2cb487b8b6e8173007c04c80d1085e003c91c8dbd013e006c025818b07860f8c05c40c381922e7205cc073000a02cc5b98b6f05ba2db204cc42f0201015e00f80b90186015c049c035000a024a02bc09900fa015c0078073000a039c08c8b811596108c0798f1f245a14e45be83b7248903ce0398acb013200d40818b2e81cf026402b8005006a039c07980fd0c2e2cb4081d0f7035903f635485b9082e21542ed80db0f8d03ce039800516e62cdc30b8aac81cf026402b8417001e01cc00280351e3e48b40238539035a0f0c26183f90f8e) (q (ReplayFast.packedGroup 6 0xec6ca80150e3e1c74382841b05da0fe431f801715a641bc19a87c5159e40346c687070046015450e839d0b6a173c0e980791dce13dc0cf8091031e11c446e4017802a0024007803b1b2a00a200ac017001e00ec02c8027001236540658033218200d42af832f070a41bc19a8eef002a03b4128851f0d861b143a181d301be15843dc818f223100ce007803b00b200246ca86a3094e00b621680b50059005e007803b00b2009c0048017094e066c2168040802f0164004803f0992431400b83f90636181423b863108ca11ac652853d0a3e10b456989fd05da3a540d3800108c61b6450f86970d3613142e083db23921ac2013c009001e00ec6ca84270dfe01642ae8027096a2b4c0084027801e00ec21380091b2a1bfc00880091b2a1bfc31080590aba10b4837854d201a1c5425880410c1614ec0308d9e801f003c01c8427004e00143f2855d00ce105c0af83a3008a1d4a013c039096a014401c800f084e0cb425a802706ca13240048a9d1bae088c1ff81070a1e02641618fb302be182c14f8a730a9a0a5401982e905961c541c58934804f00245628027006900e6002803902be0024023800f082e132449180ab0fca116407284c7111e106c3838f970b5e13da01cc0050156003c004804707f61f9444784c901ca26d429c892308d6119422c807300ce0ac4093841700fa057c01c80451a6e173431b804d00ca466c1e6806b01ae0e8c239406b8eb61aec019825d05bd0196033800908f6043445d82f50cfe1984032875b0ac2029c019825d0525019620b8f9707461d72026c4a70b72035c114847f233614c2022c3fb03b6248a01cc15f082e1b1426d83a308c6085404c858700f1009e01c83f6801f170c28f815f082e020c004800f015e02cc557800100321c1437b803304ba248c042845908ca11ac3a582df1d361ec435b83cd0b8d003e0db8009008a057c20b807d015e02cc00083fb124602ac86280190dee11642328f1903a610dc2998ef91b92421c27180310abd002e0078009809a002c03a85ad00121b5c0138001021e00d4035803b05761c2c2d9811d00ca1bc4339861f04d621f2035c027000901963f085a4804f002c0268067004e02fa005c0090856002c016d04f0001002e23c80750016159c20d84150b3e00b408784b501861ab428f80b51c2e1a8c0b8827705e21522005c009085602bc05a803b0576466c22183e30efe01ec01680650842109c382845f04ee08fc23a87a30f5208143ab8745001601aa032c0b5015e00ec004919b00f6056c6a9877f00ce10ac221811d07c60aec03f806504fe0d6203fc0af0076019c24c803480f7019c01a84990d9100560a0815f002901d602883ff20820022032c5270126109c350836b0dfd014686080348013013400480a9009a002436b805100ea00ec03284ff218216b43f2800115a21e4c3a282bf040e08143818277088d01d60268009070e0d6c0578001124602ac09192370cb6085c3244065a16a198a004c00900ca009c0374065804e00042168051009a019436a84af0a2205ac33d83e7009e01d43688ff90b9601fc01d90c1046d01960268ff900fe00ec02180651a46417432d85e480cb01fc01d8051004e000403d826908be1c1c20a849909c6019423181ff04a2430426d853b134101fe013800480f7009c0008479004e0004028804300ca126405183db0a6614dc0ff82bf0e7e1d5c0e387391b5a1aaa013c04d124602ac32d833e8013013401a897f124600f491b80091e1202e42b6400980121584189803b006a1b5405b897f0a6e02ac29c8051004e13dc2dc807b0a6243141ed825d0fc6185c769853280f713dc1fd80510ab20f9430989bc804f0c4c01d80ab0a720fec49180f51f4204fc1ed855907ca1004565809501f613c2004c03512fe014449190af007a0fec0268009004e01ec33d86db08e23e847848f9d0b3d01ee013800900a2144401a8923009a02ac32d846d089e25fc91b803d00f600ec0f982bb0e0e11c415d803512fe1c1c0288923215e0fec7ce841b04761c1486284750e6a1c8402680ab0cb611b4224812300fe478c17081b90d9a25a44b5896f0ab61a9c34f873b0fce25b40aa85f512be0d344b8407b806a02dc055853912fe248c8578459007a0fec03e841721ee092c12480310e0e041407a8fa108c610042a5836d012a0b3c6df807a80633cf43d587970846144425783b708e208a47a384f30bf62752013c00900a2144401a8923009a02ac29c897f215e0fec2cc86c5098e11c415d80f50eaa00ec23b83e50802269436180950a55002625780351246013402880ab0cb611b4227864712fe42bc091863908b200f420a80090b321b1423880b71e7a1ed43a780c5007601f401890f706f608a4142824b04ae1b0c2db81b71c5e0b8c2af8ef5004d03162cc85d1006a248c77791e31c220e440dc86c308ee1aa44ce40b78282059400aceef0075002620a80510a2212bc01a8923009a02ac32d846d089e11344bf8059007601f4004814102ca054c33d86cf149604e43dc818b0dbd002602c803b00fa16e42118415006a248c028845912fe3cf481882290f5e002400a867b0eb229b2054c0bf001a11e2028c0510a8d028e02682bb02f1014602890b50ccd0146028804d015210b405180ab0cb6110423640a9814611641db83cb009a16cc2ae858f006a) (ReplayFast.packedGroup 6 0x360c91c8041004600840a08e1700720154033822500ca01ac00091cb18060f4c619406b8012089400080af187205848e58c2680cf002421780150562049c017820b1dd5019600080af0bba318a01cc009085e0a6c00a800f23ee0ac409380210282385c01c8041004600a48e58a6480730ea452683a48043002401c802080ab002401cc225022a0002010c0090082008c6c19239085e0a6c2b5800f088a0ac4093800d002a00a411280211c0e00e472682970972090404f82c9032604bc1cd83a50e4e3a6440087ff102a162c2e98af0807300241128001059a0e9439483ab007100860048041004600846c19239085e0a6c2b5800f088a0ac409391f7001a0054014802f044a0004727829700ee098c25c8061082208e40c9813d031216f403282cb074a1ca401cc0550071019600d8021115203c4395406388e20134431857910c10186004822507563934165405f98be122462d405980be0164416858910dd017e43c882f0aee21c202cc5710afa20aa022cde90011003e004800d008a003a02bc009008b0094022405187d241f2026c04f0215003e0048d83001d01160268008802b002402d81950135003e004842f1e4a01140078051002a04bc0048297112d015602a887d105e160443c405580aa20b42bc883080ab15f42c9887a802b0024217808f005213b48c6834f00124754776400f801210bc0078dd900120034217829b044a025c83a80350a56023c11c8fc6801f0024017800d0dda00a4217829b044a01440478ef11bd211148eb83e30a1e010402f800f1fc2047400a8000801f002411280010b52017c057800e80a30024006804d885e45fa01fc297001100560578015007e30fc61d80cd18810116004800d085e0a6c1128de9088a0ee41dd852b09c239e404780410042008c04b9033008a08e40ef9074808b0024217800d088a14ac1b780419bba002201fc04f007e31246328c5b08e2028201fc0a5189a317c2388673083a084201ec5710b0a21ea01cc0af14c100be004842f053a065c04f4029872a002200bc00917ce02bc0598001044a3432009c02f002e004c0148e170002466c0578c4e8027005c01780130052385c019c001015e3112009c009005e00e400b87a7006600a40098e17000200dc6c180bd015e2fdc01dc4b10102105452780af0f5630dc7378c4c806700a470b8001015e312a00bc0090066005c0c04039801210e47a2802f00520aec0008037816a02bc60c4033890200da017c009005e00b401984390136006c0458ebb011100de01b8e16806700cc016802f006f478c0c14035928a0022019c009128a002401684390112006c04e808d09fa08d40be402d801200bc016843917be06046a98527006600dc22c89230026000408e80390316140401a88091b0602f424388130c5238346df8811001e3efc401403980121164468809b00360f0c1e483f91a9e3804408880f102615e45f5845f18a500de00480331aa6149c80c802f03022f7c01684390052004c08e8807246e38fc01b88d10136027c00d821b0c76114c2368657102e196c3288815101a0c6c40986f30ad2319c2b9880e806f00240178bdf00660604014811d100e48dc0098d530a4e00b421c818b0a0a205c01a829b1b0602f42b4848b218e203c40288130772204440685850bea319201ac001159202d45f887c317c100ce08a8029000100c60048ff9246213ec3db402f89020022016c00500530fec004803d20ed009e004801f844a001200ec009098205f40cc84390a12143410d85270726438a00bc0091d623b7c3d34015822a386a007cc4318ce304c39e8c6c801b3ff4004400b84f6060c0444009801600240ea800f003a005c00692470029003600683cb00160aec01d801f210e02ac002401f80160aec01d801f006a170c005834500120d9419683fb06ae248c05584df001a0f2c827842b215e043419988ba803f00341f28009008e0f2c01a83fb1246007c2778471215e168c4d4857d0af2243c1e389aa803f00d400683e5003e16bc2b0401f87f600342ac89bd0c32186c00f83590a4e14ca00fc0091246119400580ab0a7e137c827842b00ae124c25b401780160aec01d85ad082e0d4434c84b5001a0f2c03e8009003a129c01a80ab07f6248c1a2908706ae11640cd904f085614c485785c9006215240a98f210d59003685a800b001200340ea84da801b002c0068017003b1f9400a4017802e002c2aa801f0d8a087c4bf401780160aec01d80090be2003c26f8017006a087c03383fb12460d144bf845908ca118c333865f0cea14dc2e48ac71f2a152c1c085e8802f17c401b806700690056037800a801f002c006c2bb00760054004400b8016002400a800f00162dac007806707f6372405f400b801200ec007800b1b2a1c0c016800c802b39fc002400f802a15bc004800f007600fc6ca801720de0efc1fd8d37201a363400e8079195a0bd42d887e50eed005e004800f0076021c0088001004e045428f8035002a0fac00b8009001e00ec6ca811902c210b40048d951c0e403412586b701be1c2439f87b300821dcc327853b005e081489781ca802f0024007803b1b2a1c140088009001e00ec6ca8705002a15bc013803f20de3d941fd89230156018c3e28acf1b1a11943838a1d073a01e41f283c7058225f44c08495108100560138009001e))) (q (q (ReplayFast.packedGroup 6 0x19cc28b804c8037411475f4019843a002200ac6730695002e004842f246a0024003801d0156002c00c8015247200a4024834f004624c455580011c9a007c00d4023862a388c74f4019804a006200ece110015006600480070016005491c834f004602ac0008d71009e00646c78ac1003a361c69580af0292307c15d8281090900660048007247235c4006800b069e116476a83e3006a143c0558001022a284a005c009000e48e401a850f01560004217802508860f8c0168527001600346b88d8f015e045460f8e2d1425002e0048007006a00b42948527004a02ac1158015247200a4000842f12620c543948723005e3c7c6e191fd00b20be417a800b010e403415d8e070232068404f823300d2240c19d8abd0d522ae2005c009000e10bc01a802d0a4e02ac1158015247200a44988025005e3c7c6e1805908d61194334844300320004577802b1d3605f47bc8115000e005405580011832360400584a8805f001c000811d005d00b60048007004a02ac1158015247200a40008359005a24c448e9233005f1b8402c402d800e009400a80351b3200bc6cb802d1c0e3d0470b824b08b2050427083431b0d00b600380ab005a0002017c0070156000415d802c8057171492487231bb500a602e8008804b02ac0084023801238fc80c90ae8043001c6118c17184202b460f401f822a001c01b40158b9600240be842f002a10c200dc01b10f221f42b98870803700f40604015806200240c38009000e00d42938f3b0036431c2928a250156000400f804708ca11ac155802101c203a40e8894100461bf411782f3062e3a5422980f70029008e00491e90012001c80c82ab0a4e10bc01180090646009474a82ad06190096336866b126203dc5764023871200a41d940218012001c29390c70a4a3cec000842f05b20084011802b004a0e245514025800e005415a80251372081c2b180368057001c000802b005b02bc60f402b800e0d045708ac902922fc2011c0092032008c090802985f63a5422987b6804b0ad431289b8804700240758e7a8043001c0049019055610bc3ec86fd1c2a0c4474a80eb02fa13f404d401f8a4a004a00dc5251e3e004a00ac007145d0036003800915be00346be400f87c60112006cfc10021002e00383e9009e01f40588d271af607b46bf40078012007c00380090042398400d80250015001e004800f085e0084150809f0316398402580dd2126359c006829b000e08940008c4b17fe298c61f8fcf07ce3cdc62e400f80120084730805b003610bc150809f01ba359c006800705e60bd4007825b00462b047318695001625246258015005900860048e4f00422b04004800d005210bc0108ee9000e089478582b280430024006802918aa360c004800d005208940008021000e2ffc6348c63247230fc75f878b0eae1ce45f6878f0f7a10bc14d856b022a2ad42ee8c5d0c56466c33c91a918d500860048e4f001200342178f451895005e6c18008802b00246de842f0536001c17d82210d2a0b2c0c2914101d500360048d8300123c2c00a919b002a008c01085b9001a3c9c0038017076e107c0158bfd18a603bc633402b8012005c217829b002a008c2b580210b7200347938007044a0004309855907d2009c4de82890026027c22292331a2e00ac4f989d5092a2fdc622803b189d005e0048015004600840068f27000e08945fa8c43187a30e430980168047002484980bc8043002400a800d1e4e174421782250002319462b8c4d005a045485a919b188231b40278331064218ac6084015801200340118f27000e08940008c5117f6105404084b11b0642d462d8c3b0042426c62f400d8012008c793842f1dd22b042218445001a00bc62f82a1013e00542d390be805f00240118ac11e4e001c2178443001a311c1128001022a3ba425b85f10c2a1a4401f809f002a256c2d38881106e17f443c4015801210bc0038014805700241f1842f044a00047578879051203fc030400d80123c9c0118ac1044a00046238115085e3ba425b8a5d14b6174414d80071d92015c62d8c5f0c26003402f8c3b0ad6302c2ac862913e5003600487f31eea003c1a3800c804700246c18009052e008a013c61300a1008e00484ef085e001c1128dbd013e016c47181a105960b241308e1c80430024217829b000e0a84730809f00b60e6200bc4b101021a8420a80010b72426c52787b30f5e30dc3e78799005a122c08a85d51ea608fa005cd95000e002c04540159b7a0b2c04f805b11c5003e17c8fbc801b1a0443e4007801200a40108007004e393c625400780120084007842f002a00bc14d82250002393c14b8007015e0ac40938c4914aa083a003c00900420ac42178dd90046472c5588f0b1c9e003c8fb800d044a000401a850f0066001c61b8dab095e00aa003c009044a0004217829b002a003c8fb80211c9e0a5c1588dd90046472c5588033024e003401780af14aa311c1d2907105961ecc3d581fb1c9a082c18887730f12301c75f853b189a001c01c8016806700241128032804300246d280208073002421782a1013e035473040218012089400080af001200a400791f71b0648e402080230042050470b803900aa019c112806500d600040378c0918ae0f4c629406f8012003c8fb8d830042050470b816100de140c8e98c2e80df0024014800f23ee) (ReplayFast.packedGroup 5 0x4428c804d025219c402980508013003401e806124a201aa002c013000642d401280911c2e0504703824b00860aec0088017003200040058539200a40340b8811d011a021400a802300120014023806b134e0162004c045007e010428a84af0d5216e400440158022000c70b8171010a0064000900d011a010c80282bb00263844037806500ce015402b81730071001600c8001009e005c00590b5210e000c703824b0576004c00885390046001428c8062800b01a40f4805a8007004c85a8011000a005c00c800100160094014802d006200ac08a8003210e00bc2ac873d0076154403a85b90c26009c03682890065000e00280110056004c01890b5005a0064000804f002e00a41f48ec70f1e1ef455a804b0f161eb428c81151426116400e808300be049c0058025089601d403e80911dd238c402e8063238241c408e818b010a05b40014013803200040028011216a004c0168017005201240178ebf0f221cdc3c983e9009e01ec02f8079024e002c29c80250056045400a873d010600ec2938551075e01d40108f190b72184c01386d1070612f400d81e70a16022428382090316012c2378291017603e2009c0110126004c043800b002e012415d8e171c0e009470881d31c5200d4293826b0106025c03f80f6803f023c00f40938016005c15d90410772024c7e1852f1c223f72024c08b00160044093800500be227c00b802900320004015811500920ef43f0809b0a4a178408e80948137002c002801100320004015811500ea005c01490b5005a013c04183210076154c012833100b9012600c80010022001401581150016049c02f889f00ea42d4016804f002e00a41f48a1f1286020c70086730642214c01d811d00922e0a008c0190021002620a8d30800b006400240038006002204cc1930011001e00385f2812f05640044095800e094a049cdf1001102460e48008811f001c252408d800e1b82045c187001102264ca8008810b001c08c4083800e0d62040c0071db101fe003837280fb0aac004407b800e291a03cc007148501de0038d2480eb001c6104073800e35ca037c0071afd01ae0038d8e80d3001c6c24067800e35ea032c0071af101860038d2a80bf001c524405d800e306a02dc0071b2501660038d1080af001c6864055800e3602028c0071a5d012e0038bf0808f001c6c34045800e35b2020c0071ae900fe0038d6e807b001c6b8403b800e300201cc0071a7900de0038d408067027c0044031800e3072017c007184500b60038c168057001c60c4029800e307a012c42f0011008e0038d891b2235cc1348d12803f001c6b5801b1b0100760038c1f183a)) (q (ReplayFast.packedGroup 2 0x940488015001a01cc0208613007e01dc0c781150016421c70380811a92001c04c88d712b601c200ac0190002005c00890b50026001400480030576002c29c8e1100de0154309801e801b006400080030026004408a800d00b61cf47088036801b00640008115002e002c85a90870006385c0a08e070102) (ReplayFast.packedGroup 0 0x1800f0116000c70880190002005c00890b50026001400480030576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26118 : (runProg 6 (evenMask 217) (s26118,get4 s26118 0) p26118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h80 h85 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4907,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,Z5907,Z1002,Z1002⟩,⟨(R u37 Z1874 37),Z6947,(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2829⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5053 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z6148,Z1138,Z1138⟩,⟨(R Z2221 u108 108),Z7051,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z548 91),Z5353,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z6724 u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z7171,Z2415,Z2415⟩,Z3273⟩,⟨⟨(R Z719 u80 80),Z5714,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1565 27),Z6833,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2656,(R Z7671 u108 108),Z2656,Z2656⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4933 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,Z6010,Z1033,Z1033⟩,⟨(R u37 Z1971 37),Z6979,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2872⟩,⟨⟨(R Z352 u69 69),Z5091,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1184,Z6274,Z1184,Z1184⟩,⟨Z2241,Z7089,Z2241,Z2241⟩,Z3172⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5390,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1430 91),Z6744,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2451 16),Z7316,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3300⟩,⟨⟨(R Z773 u80 80),Z5751,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1626 16),(R Z6866 u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2675,Z7687,Z2675,Z2675⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6046,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z7007,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z5169,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,Z6485,Z1238,Z1238⟩,⟨(R u101 Z2317 101),(R Z7121 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3203⟩,⟨⟨Z671,Z5431,Z671,Z671⟩,⟨Z1504,Z6765,Z1504,Z1504⟩,⟨Z2574,Z7507,Z2574,Z2574⟩,Z3353⟩,⟨⟨Z885,(R Z5783 u120 120),Z885,Z885⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6882,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u101 Z2732 101),Z3757⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5031,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1122 85),Z6088,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z2148 98),Z7030,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z498,Z5270,Z498,Z498⟩,⟨Z1324,Z6654,Z1324,Z1324⟩,⟨Z2368,(R Z7155 u108 108),Z2368,Z2368⟩,Z3247⟩,⟨⟨(R u16 Z687 16),Z5603,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1526,Z6801,Z1526,Z1526⟩,⟨Z2632,Z7638,Z2632,Z2632⟩,Z3441⟩,⟨⟨Z933,(R Z5848 u120 120),Z933,Z933⟩,⟨(R Z1817 u97 97),Z6905,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2784,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4913,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1009,Z5960,Z1009,Z1009⟩,⟨(R u37 Z1885 37),Z6953,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5068,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1148,Z6156,Z1148,Z1148⟩,⟨Z2227,Z7059,Z2227,Z2227⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),(R Z5369 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z6728,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,Z7227,Z2430,Z2430⟩,Z3278⟩,⟨⟨(R Z723 u80 80),Z5729,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1584 91),Z6837,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2660,Z7675,Z2660,Z2660⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z4944,Z35,Z35⟩,⟨Z1037,Z6018,Z1037,Z1037⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6985 u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5119,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u85 Z1190 85),Z6388,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2248,Z7093,Z2248,Z2248⟩,Z3178⟩,⟨⟨Z640,Z5398,Z640,Z640⟩,⟨(R u85 Z1475 85),Z6748,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u104 Z2475 104),Z7337,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3309⟩,⟨⟨(R u16 Z778 16),(R Z5764 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1647,Z6870,Z1647,Z1647⟩,⟨Z2688,Z7719,Z2688,Z2688⟩,Z3732⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5011,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6056,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2064,(R Z7018 u108 108),Z2064,Z2064⟩,(R u121 Z2945 121)⟩,⟨⟨Z455,(R Z5179 u120 120),Z455,Z455⟩,⟨(R (R Z1251 u72 72) u120 120),Z6512,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2329,Z7126,Z2329,Z2329⟩,Z3207⟩,⟨⟨(R u16 Z675 16),Z5452,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1508,(R Z6772 u108 108),Z1508,Z1508⟩,⟨(R u98 Z2581 98),Z7511,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3375⟩,⟨⟨Z905,Z5793,Z905,Z905⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6887,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u101 Z2740 101),Z3811⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5038 u120 120),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u85 Z1126 85),Z6098,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z2161 98),Z7034,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z504,(R Z5288 u120 120),Z504,Z504⟩,⟨Z1350,Z6688,Z1350,Z1350⟩,⟨(R Z2377 u102 102),Z7159,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3259⟩,⟨⟨Z691,Z5625,Z691,Z691⟩,⟨Z1532,Z6805,Z1532,Z1532⟩,⟨Z2644,Z7642,Z2644,Z2644⟩,Z3449⟩,⟨⟨(R u91 Z964 91),Z5852,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,Z6911,Z1828,Z1828⟩,(R (R Z2802 u102 102) u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4917 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1025,Z5981,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6957,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2858⟩,⟨⟨Z300,Z5078,Z300,Z300⟩,⟨(R Z1169 u21 21),Z6160,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2231,Z7064,Z2231,Z2231⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 Z578 16),Z5376,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u91 Z1422 91),Z6732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2436,Z7234,Z2436,Z2436⟩,Z3282⟩,⟨⟨(R u16 Z733 16),Z5735,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1591 91),Z6851,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2664,Z7679,Z2664,Z2664⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4949,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1041,Z6023,Z1041,Z1041⟩,⟨(R u101 Z1995 101),Z6989,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u8 Z365 8),(R Z5144 u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1201,Z6458,Z1201,Z1201⟩,⟨(R u37 Z2285 37),(R Z7111 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3188⟩,⟨⟨Z654,Z5403,Z654,Z654⟩,⟨(R u85 Z1487 85),Z6755,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2523 121),Z7342,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5771,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1656 u80 80),Z6874,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2696 u120 120),Z7840,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5017 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z6068,Z1108,Z1108⟩,⟨(R u121 Z2102 121),Z7022,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z482,Z5186,Z482,Z482⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6524,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2353,Z7140,Z2353,Z2353⟩,Z3211⟩,⟨⟨Z679,(R Z5490 u120 120),Z679,Z679⟩,⟨Z1513,Z6776,Z1513,Z1513⟩,⟨(R u98 Z2586 98),(R Z7548 u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3384⟩,⟨⟨Z913,Z5820,Z913,Z913⟩,⟨Z1787,(R Z6894 u108 108),Z1787,Z1787⟩,Z2753,Z3817⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5043 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1130 85),Z6116,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2175,Z7039,Z2175,Z2175⟩,Z3052⟩,⟨⟨Z509,Z5321,Z509,Z509⟩,⟨(R u27 Z1377 27),Z6704,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,Z7163,Z2388,Z2388⟩,Z3264⟩,⟨⟨Z705,Z5631,Z705,Z705⟩,⟨Z1539,Z6823,Z1539,Z1539⟩,⟨Z2648,Z7656,Z2648,Z2648⟩,Z3493⟩,⟨⟨(R u91 Z973 91),(R Z5858 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1848 98),Z6920,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2806,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4924,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z5994,Z1029,Z1029⟩,⟨(R u37 Z1915 37),(R Z6975 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2864⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R Z5084 u120 120),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z6168,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2235,Z7083,Z2235,Z2235⟩,(R u121 Z3150 121)⟩,⟨⟨Z605,Z5380,Z605,Z605⟩,⟨(R u91 Z1426 91),Z6739,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2442 16),(R Z7275 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3290⟩,⟨⟨Z765,(R Z5747 u120 120),Z765,Z765⟩,⟨(R u91 Z1598 91),Z6855,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2668,Z7683,Z2668,Z2668⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4983,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1077 85),Z6030,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1999 101),Z7003,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),Z5152,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u8 Z1221 8),Z6474,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2310 101),Z7115,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3198⟩,⟨⟨(R Z666 u69 69),Z5409,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,Z6760,Z1500,Z1500⟩,⟨Z2541,Z7501,Z2541,Z2541⟩,Z3327⟩,⟨⟨(R u65 Z866 65),(R Z5775 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1752 98),Z6878,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u37 Z2703 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5025 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z6080,Z1112,Z1112⟩,⟨Z2117,Z7026,Z2117,Z2117⟩,(R u121 Z2979 121)⟩,⟨⟨Z489,Z5207,Z489,Z489⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6578,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2358,Z7144,Z2358,Z2358⟩,Z3239⟩,⟨⟨(R u16 Z683 16),Z5561,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1518,Z6795,Z1518,Z1518⟩,⟨Z2600,Z7562,Z2600,Z2600⟩,Z3415⟩,⟨⟨Z925,(R Z5832 u120 120),Z925,Z925⟩,⟨(R Z1812 u97 97),Z6898,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2776,Z3827⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5047 u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1134,Z6136,Z1134,Z1134⟩,⟨Z2214,Z7047,Z2214,Z2214⟩,(R Z3099 u108 108)⟩,⟨⟨Z534,Z5326,Z534,Z534⟩,⟨(R u91 Z1381 91),Z6717,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,Z7167,Z2407,Z2407⟩,Z3269⟩,⟨⟨Z715,Z5661,Z715,Z715⟩,⟨Z1546,Z6827,Z1546,Z1546⟩,⟨Z2652,(R Z7667 u108 108),Z2652,Z2652⟩,Z3551⟩,⟨⟨(R u91 Z982 91),(R Z5869 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u98 Z1856 98) 104),Z6926,(R u104 (R u98 Z1856 98) 104),(R u104 (R u98 Z1856 98) 104)⟩,Z2815,(R Z4659 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4910,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z5954,Z1003,Z1003⟩,⟨(R u37 Z1875 37),Z6948,(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2832⟩,⟨⟨Z247,Z5055,Z247,Z247⟩,⟨Z1139,Z6150,Z1139,Z1139⟩,⟨Z2222,Z7052,Z2222,Z2222⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R Z5359 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z6725,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2416,Z7176,Z2416,Z2416⟩,Z3274⟩,⟨⟨(R Z720 u80 80),Z5715,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1571 27),Z6834,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2657,(R Z7672 u108 108),Z2657,Z2657⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4934,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z6012,Z1034,Z1034⟩,⟨(R u37 Z1972 37),Z6980,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2874⟩,⟨⟨(R u8 Z354 8),Z5115,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1186 85),Z6285,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2242,Z7090,Z2242,Z2242⟩,Z3173⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5392,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1446,Z6745,Z1446,Z1446⟩,⟨(R u16 Z2454 16),Z7332,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3302⟩,⟨⟨(R Z774 u80 80),Z5752,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1634,(R Z6867 u108 108),Z1634,Z1634⟩,⟨Z2676,(R Z7698 u108 108),Z2676,Z2676⟩,Z3726⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5004,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6053,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z7008,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),Z5171,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1248 u72 72),Z6486,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),Z7123,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3204⟩,⟨⟨(R u16 Z672 16),Z5432,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1505,Z6767,Z1505,Z1505⟩,⟨(R u98 Z2577 98),Z7508,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3357⟩,⟨⟨Z898,(R Z5785 u120 120),Z898,Z898⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6883,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u101 Z2734 101),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5032 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1123 85),Z6090,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2150,Z7031,Z2150,Z2150⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z499,Z5274,Z499,Z499⟩,⟨Z1344,Z6664,Z1344,Z1344⟩,⟨Z2371,(R Z7156 u108 108),Z2371,Z2371⟩,Z3251⟩,⟨⟨Z688,Z5606,Z688,Z688⟩,⟨Z1527,Z6802,Z1527,Z1527⟩,⟨Z2639,Z7639,Z2639,Z2639⟩,Z3443⟩,⟨⟨Z934,(R Z5849 u120 120),Z934,Z934⟩,⟨Z1818,Z6906,Z1818,Z1818⟩,Z2786,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4914,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,Z5962,Z1016,Z1016⟩,⟨(R u37 Z1888 37),Z6954,(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5069 u120 120),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z6157,Z1158,Z1158⟩,⟨Z2228,(R Z7061 u108 108),Z2228,Z2228⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),Z5371,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z6729,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,Z7229,Z2432,Z2432⟩,Z3279⟩,⟨⟨Z724,Z5730,Z724,Z724⟩,⟨(R u91 Z1585 91),Z6838,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2661,Z7676,Z2661,Z2661⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4946,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z6020,Z1038,Z1038⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6986,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u8 Z359 8),Z5122,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1193,Z6393,Z1193,Z1193⟩,⟨Z2249,Z7094,Z2249,Z2249⟩,Z3180⟩,⟨⟨Z642,Z5400,Z642,Z642⟩,⟨(R u85 Z1481 85),Z6750,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7339,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5765,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1650,Z6871,Z1650,Z1650⟩,⟨Z2693,(R Z7777 u108 108),Z2693,Z2693⟩,Z3742⟩⟩,⟨⟨⟨Z88,Z5013,Z88,Z88⟩,⟨Z1095,Z6058,Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z7019 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z459,Z5180,Z459,Z459⟩,⟨(R (R Z1252 u72 72) u120 120),Z6514,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2350,Z7127,Z2350,Z2350⟩,Z3208⟩,⟨⟨Z676,(R Z5460 u120 120),Z676,Z676⟩,⟨Z1509,Z6773,Z1509,Z1509⟩,⟨(R u98 Z2583 98),(R Z7515 u108 108),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3376⟩,⟨⟨Z906,Z5799,Z906,Z906⟩,⟨Z1765,Z6889,Z1765,Z1765⟩,(R u101 (R u85 Z2742 85) 101),Z3813⟩⟩,⟨⟨⟨Z165,Z5039,Z165,Z165⟩,⟨(R u85 Z1127 85),Z6100,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z2163 98),Z7035,(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z506,Z5291,Z506,Z506⟩,⟨Z1355,Z6693,Z1355,Z1355⟩,⟨(R Z2379 u102 102),Z7160,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3260⟩,⟨⟨Z702,Z5627,Z702,Z702⟩,⟨Z1533,Z6818,Z1533,Z1533⟩,⟨Z2645,(R Z7653 u108 108),Z2645,Z2645⟩,Z3488⟩,⟨⟨(R u91 Z967 91),(R Z5853 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1838,Z6913,Z1838,Z1838⟩,(R (R Z2803 u102 102) u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4918,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5982,Z1026,Z1026⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6958,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,Z2860⟩,⟨⟨(R u8 Z308 8),Z5080,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1175 85),Z6161,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2232,Z7065,Z2232,Z2232⟩,(R u121 Z3143 121)⟩,⟨⟨Z580,Z5377,Z580,Z580⟩,⟨(R u91 Z1423 91),Z6734,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,Z7235,Z2438,Z2438⟩,Z3283⟩,⟨⟨Z739,Z5736,Z739,Z739⟩,⟨(R u91 Z1592 91),Z6852,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,Z7680,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4951,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1070 85),Z6024,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1996 101),Z6990,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5147,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1207 8),(R Z6466 u108 108),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z2291 37),Z7112,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨Z656,(R Z5404 u120 120),Z656,Z656⟩,⟨(R u85 Z1488 85),(R Z6757 u108 108),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u121 Z2525 121),Z7347,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5772,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1657 u80 80),Z6875,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2698 u120 120),Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,(R Z6074 u108 108),Z1109,Z1109⟩,⟨(R u121 Z2106 121),Z7023,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z484,(R Z5187 u120 120),Z484,Z484⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6525,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2354,Z7141,Z2354,Z2354⟩,Z3219⟩,⟨⟨Z680,(R Z5495 u120 120),Z680,Z680⟩,⟨Z1514,Z6777,Z1514,Z1514⟩,⟨(R u98 Z2587 98),Z7553,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3390⟩,⟨⟨Z920,Z5825,Z920,Z920⟩,⟨Z1788,Z6895,Z1788,Z1788⟩,Z2768,Z3820⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5044,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1131 85),Z6122,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2179,Z7041,Z2179,Z2179⟩,Z3069⟩,⟨⟨Z510,Z5322,Z510,Z510⟩,⟨(R u91 Z1378 91),Z6713,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,Z7164,Z2403,Z2403⟩,Z3265⟩,⟨⟨Z706,(R Z5643 u120 120),Z706,Z706⟩,⟨Z1540,Z6824,Z1540,Z1540⟩,⟨Z2649,Z7657,Z2649,Z2649⟩,Z3495⟩,⟨⟨(R u91 Z977 91),(R Z5863 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1850 104),Z6921,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2808,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4926,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z5996,Z1030,Z1030⟩,⟨Z1958,Z6976,Z1958,Z1958⟩,Z2866⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5085,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1180,Z6170,Z1180,Z1180⟩,⟨Z2236,Z7084,Z2236,Z2236⟩,Z3155⟩,⟨⟨(R Z612 u80 80),Z5382,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1427 91),(R Z6741 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2445 16),(R Z7276 u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3293⟩,⟨⟨Z768,(R Z5748 u120 120),Z768,Z768⟩,⟨Z1606,(R Z6863 u108 108),Z1606,Z1606⟩,⟨Z2670,Z7684,Z2670,Z2670⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4985,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1079 85),Z6032,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z2000 101),Z7004,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z417 1),Z5154,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1223,Z6478,Z1223,Z1223⟩,⟨(R u101 Z2311 101),Z7116,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3199⟩,⟨⟨(R Z668 u69 69),(R Z5412 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,Z6761,Z1501,Z1501⟩,⟨Z2554,Z7503,Z2554,Z2554⟩,Z3341⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5776,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u98 Z1753 98),Z6879,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u37 Z2706 37),Z3753⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5026,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z6082,Z1113,Z1113⟩,⟨Z2118,Z7027,Z2118,Z2118⟩,(R u121 Z2980 121)⟩,⟨⟨Z492,Z5239,Z492,Z492⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6593,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2359,(R Z7152 u108 108),Z2359,Z2359⟩,Z3241⟩,⟨⟨(R u16 Z684 16),Z5587,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1521,Z6797,Z1521,Z1521⟩,⟨Z2606,Z7634,Z2606,Z2606⟩,Z3417⟩,⟨⟨Z930,(R Z5834 u120 120),Z930,Z930⟩,⟨(R Z1813 u97 97),Z6899,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2777,Z3833⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5048,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1135,(R Z6142 u108 108),Z1135,Z1135⟩,⟨(R Z2217 u108 108),Z7048,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3100⟩,⟨⟨(R u91 Z541 91),Z5342,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z6719,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,Z7168,Z2411,Z2411⟩,Z3270⟩,⟨⟨Z716,Z5664,Z716,Z716⟩,⟨Z1547,Z6828,Z1547,Z1547⟩,⟨Z2653,(R Z7668 u108 108),Z2653,Z2653⟩,Z3574⟩,⟨⟨Z989,(R Z5870 u120 120),Z989,Z989⟩,⟨(R u104 (R u98 Z1857 98) 104),Z6927,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,Z2817,(R Z4693 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4911,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,Z5956,Z1005,Z1005⟩,⟨(R u37 Z1876 37),Z6950,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2847⟩,⟨⟨Z272,Z5065,Z272,Z272⟩,⟨Z1141,Z6152,Z1141,Z1141⟩,⟨Z2224,Z7054,Z2224,Z2224⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),Z5361,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z6726,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,Z7182,Z2418,Z2418⟩,Z3275⟩,⟨⟨(R Z721 u80 80),Z5716,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1572 27),Z6835,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2658,Z7673,Z2658,Z2658⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4935,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z6014,Z1035,Z1035⟩,⟨(R u37 Z1973 37),Z6981,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2877⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5116,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u85 Z1187 85),Z6354,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2243,Z7091,Z2243,Z2243⟩,Z3174⟩,⟨⟨Z618,(R Z5393 u120 120),Z618,Z618⟩,⟨Z1447,Z6746,Z1447,Z1447⟩,⟨(R u104 Z2463 104),Z7334,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3303⟩,⟨⟨(R Z775 u80 80),Z5761,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1641,(R Z6868 u108 108),Z1641,Z1641⟩,⟨Z2677,(R Z7714 u108 108),Z2677,Z2677⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5008 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6054,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R Z7016 u108 108),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z447 65),(R Z5174 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1249 u120 120),Z6490,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2322 101),Z7124,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3205⟩,⟨⟨(R u16 Z673 16),Z5441,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1506,Z6768,Z1506,Z1506⟩,⟨(R u98 Z2579 98),Z7509,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3359⟩,⟨⟨Z901,Z5786,Z901,Z901⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6884,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u101 (R u85 Z2736 85) 101),Z3800⟩⟩,⟨⟨⟨Z139,Z5033,Z139,Z139⟩,⟨(R u85 Z1124 85),Z6093,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z2152 98),Z7032,(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z500,Z5285,Z500,Z500⟩,⟨Z1345,Z6665,Z1345,Z1345⟩,⟨Z2374,(R Z7157 u108 108),Z2374,Z2374⟩,Z3257⟩,⟨⟨Z689,Z5609,Z689,Z689⟩,⟨Z1529,Z6803,Z1529,Z1529⟩,⟨Z2641,Z7640,Z2641,Z2641⟩,Z3445⟩,⟨⟨Z935,Z5850,Z935,Z935⟩,⟨Z1826,Z6908,Z1826,Z1826⟩,Z2797,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4915,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,Z5966,Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z6955,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5072,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z6158,Z1167,Z1167⟩,⟨Z2229,Z7062,Z2229,Z2229⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,Z5372,Z560,Z560⟩,⟨(R u91 Z1393 91),Z6730,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,(R Z7231 u108 108),Z2434,Z2434⟩,Z3280⟩,⟨⟨(R u16 Z726 16),Z5731,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1586 91),(R Z6849 u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2662,Z7677,Z2662,Z2662⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4947,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1039,Z6021,Z1039,Z1039⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6987,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5127,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1194,Z6450,Z1194,Z1194⟩,⟨Z2276,Z7107,Z2276,Z2276⟩,Z3186⟩,⟨⟨Z643,Z5401,Z643,Z643⟩,⟨(R u85 Z1482 85),Z6752,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),Z7340,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5769,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1653 u80 80),Z6872,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2694 u120 120),Z7837,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5014,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,Z6060,Z1106,Z1106⟩,⟨(R u121 Z2096 121),(R Z7020 u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z480,(R Z5183 u120 120),Z480,Z480⟩,⟨(R (R Z1253 u72 72) u120 120),Z6516,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2351,(R Z7138 u108 108),Z2351,Z2351⟩,Z3209⟩,⟨⟨Z677,Z5462,Z677,Z677⟩,⟨Z1511,Z6774,Z1511,Z1511⟩,⟨(R u98 Z2584 98),Z7518,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3378⟩,⟨⟨Z908,Z5818,Z908,Z908⟩,⟨Z1773,Z6890,Z1773,Z1773⟩,(R u101 (R u85 Z2745 85) 101),Z3814⟩⟩,⟨⟨⟨Z175,Z5040,Z175,Z175⟩,⟨(R u85 Z1128 85),Z6106,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2166 u108 108),Z7036,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z507,(R Z5294 u120 120),Z507,Z507⟩,⟨Z1356,Z6700,Z1356,Z1356⟩,⟨(R Z2380 u102 102),Z7161,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3262⟩,⟨⟨Z703,(R Z5628 u120 120),Z703,Z703⟩,⟨Z1536,Z6820,Z1536,Z1536⟩,⟨Z2646,Z7654,Z2646,Z2646⟩,Z3489⟩,⟨⟨(R u91 Z970 91),Z5854,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u98 Z1845 98) 104),Z6914,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,(R Z2804 u102 102),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4919,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5983,Z1027,Z1027⟩,⟨(R u37 Z1913 37),Z6971,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2861⟩,⟨⟨Z326,Z5082,Z326,Z326⟩,⟨(R u85 Z1176 85),Z6162,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2233,Z7066,Z2233,Z2233⟩,(R u121 Z3144 121)⟩,⟨⟨(R u16 Z583 16),(R Z5378 u120 120),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u91 Z1424 91),Z6736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2439 16),Z7236,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3284⟩,⟨⟨Z761,Z5737,Z761,Z761⟩,⟨(R u91 Z1596 91),Z6853,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2666,Z7681,Z2666,Z2666⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4958,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1072 85),Z6026,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1997 101),Z6991,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5149,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u8 Z1218 8),Z6470,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2304 101),Z7113,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩,⟨⟨Z660,Z5405,Z660,Z660⟩,⟨(R u85 Z1493 85),Z6758,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2529 121),Z7349,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5773,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1658 u80 80),Z6876,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2699 u120 120),Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5021,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R Z6076 u108 108),Z1110,Z1110⟩,⟨(R u121 Z2109 121),Z7024,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z485,(R Z5188 u120 120),Z485,Z485⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6530,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2355,Z7142,Z2355,Z2355⟩,Z3233⟩,⟨⟨Z681,(R Z5504 u120 120),Z681,Z681⟩,⟨Z1515,Z6778,Z1515,Z1515⟩,⟨Z2589,Z7557,Z2589,Z2589⟩,Z3412⟩,⟨⟨Z922,(R Z5828 u120 120),Z922,Z922⟩,⟨Z1791,Z6896,Z1791,Z1791⟩,Z2774,Z3823⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5045,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1132,Z6124,Z1132,Z1132⟩,⟨Z2207,Z7044,Z2207,Z2207⟩,Z3072⟩,⟨⟨Z511,(R Z5323 u120 120),Z511,Z511⟩,⟨(R u91 Z1379 91),Z6714,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,Z7165,Z2404,Z2404⟩,Z3266⟩,⟨⟨Z707,(R Z5649 u120 120),Z707,Z707⟩,⟨Z1541,Z6825,Z1541,Z1541⟩,⟨Z2650,Z7658,Z2650,Z2650⟩,Z3496⟩,⟨⟨(R u91 Z979 91),(R Z5864 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1851 104),Z6923,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2811,Z4557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R Z6002 u108 108),Z1031,Z1031⟩,⟨(R u37 Z1969 37),Z6977,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2868⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5089,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1182,Z6225,Z1182,Z1182⟩,⟨Z2239,Z7086,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5383,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z6742,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2447,(R Z7277 u108 108),Z2447,Z2447⟩,Z3294⟩,⟨⟨Z770,(R Z5749 u120 120),Z770,Z770⟩,⟨(R u16 Z1620 16),(R Z6864 u108 108),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2672,Z7685,Z2672,Z2672⟩,Z3668⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4986,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1083 85),Z6038,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 Z2042 104),Z7005,(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z5165,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1228,Z6482,Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z7117,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3200⟩,⟨⟨(R Z669 u69 69),(R Z5413 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z6762,Z1502,Z1502⟩,⟨(R u98 Z2570 98),(R Z7505 u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3351⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5779 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u98 Z1754 98),Z6880,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u37 Z2708 37),Z3754⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5027,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z6084,Z1114,Z1114⟩,⟨Z2129,Z7028,Z2129,Z2129⟩,(R u121 Z2981 121)⟩,⟨⟨Z496,Z5260,Z496,Z496⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6630 u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,(R Z7153 u108 108),Z2362,Z2362⟩,Z3245⟩,⟨⟨(R u16 Z685 16),Z5596,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1524,(R Z6799 u108 108),Z1524,Z1524⟩,⟨Z2623,(R Z7636 u108 108),Z2623,Z2623⟩,Z3420⟩,⟨⟨Z931,Z5837,Z931,Z931⟩,⟨(R Z1814 u97 97),Z6900,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2778,Z3837⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5051 u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1136,(R Z6144 u108 108),Z1136,Z1136⟩,⟨(R Z2219 u108 108),Z7049,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z544 91),(R Z5348 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z6720,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z7169,Z2412,Z2412⟩,Z3271⟩,⟨⟨Z717,Z5709,Z717,Z717⟩,⟨Z1548,Z6830,Z1548,Z1548⟩,⟨Z2654,(R Z7669 u108 108),Z2654,Z2654⟩,Z3575⟩,⟨⟨Z992,(R Z5871 u120 120),Z992,Z992⟩,⟨(R u98 Z1860 98),Z6928,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2824,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4912,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,Z5958,Z1008,Z1008⟩,⟨(R u37 Z1883 37),(R Z6952 u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5066,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1147,Z6154,Z1147,Z1147⟩,⟨Z2226,Z7056,Z2226,Z2226⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z555 91),Z5366,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z6727,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,Z7211,Z2429,Z2429⟩,Z3277⟩,⟨⟨Z722,Z5725,Z722,Z722⟩,⟨(R u91 Z1580 91),Z6836,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2659,Z7674,Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4939,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1036,Z6016,Z1036,Z1036⟩,⟨(R u37 Z1974 37),Z6983,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2883 u40 40)⟩,⟨⟨(R u8 Z356 8),Z5117,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 Z1188 85),Z6386,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2245,Z7092,Z2245,Z2245⟩,Z3177⟩,⟨⟨Z630,Z5394,Z630,Z630⟩,⟨(R Z1473 u21 21),Z6747,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u104 Z2469 104),(R Z7336 u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3306⟩,⟨⟨Z776,Z5763,Z776,Z776⟩,⟨Z1643,Z6869,Z1643,Z1643⟩,⟨Z2683,(R Z7716 u108 108),Z2683,Z2683⟩,Z3729⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5010,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6055,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z7017 u108 108),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z5175,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6492,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2325,Z7125,Z2325,Z2325⟩,Z3206⟩,⟨⟨(R u16 Z674 16),Z5443,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1507,Z6770,Z1507,Z1507⟩,⟨Z2580,Z7510,Z2580,Z2580⟩,Z3372⟩,⟨⟨Z904,Z5789,Z904,Z904⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6885,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u101 Z2738 101),Z3810⟩⟩,⟨⟨⟨Z141,Z5035,Z141,Z141⟩,⟨(R u85 Z1125 85),Z6094,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z2160 98),Z7033,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z501,Z5287,Z501,Z501⟩,⟨Z1347,Z6666,Z1347,Z1347⟩,⟨(R Z2376 u102 102),Z7158,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3258⟩,⟨⟨Z690,Z5612,Z690,Z690⟩,⟨Z1530,Z6804,Z1530,Z1530⟩,⟨Z2642,Z7641,Z2642,Z2642⟩,Z3447⟩,⟨⟨(R u27 Z941 27),Z5851,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1827,(R Z6910 u108 108),Z1827,Z1827⟩,(R (R Z2800 u102 102) u120 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4916,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1022,Z5968,Z1022,Z1022⟩,⟨(R u101 Z1896 101),Z6956,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2857 u120 120)⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5077,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1168,Z6159,Z1168,Z1168⟩,⟨Z2230,Z7063,Z2230,Z2230⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 Z576 16),Z5374,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1421 91),Z6731,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,Z3281⟩,⟨⟨(R u16 Z728 16),(R Z5734 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z6850,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2663,Z7678,Z2663,Z2663⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4948 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1040,Z6022,Z1040,Z1040⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6988,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5140,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1199,Z6452,Z1199,Z1199⟩,⟨(R u37 Z2278 37),Z7109,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3187⟩,⟨⟨Z647,Z5402,Z647,Z647⟩,⟨Z1483,Z6753,Z1483,Z1483⟩,⟨(R u121 Z2519 121),Z7341,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5770 u120 120),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1655 u80 80),Z6873,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2695 u120 120),Z7838,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5016,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,Z6066,Z1107,Z1107⟩,⟨(R u121 Z2100 121),(R Z7021 u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z481,Z5184,Z481,Z481⟩,⟨Z1254,Z6522,Z1254,Z1254⟩,⟨Z2352,Z7139,Z2352,Z2352⟩,Z3210⟩,⟨⟨Z678,Z5467,Z678,Z678⟩,⟨Z1512,Z6775,Z1512,Z1512⟩,⟨Z2585,Z7535,Z2585,Z2585⟩,Z3380⟩,⟨⟨Z909,(R Z5819 u120 120),Z909,Z909⟩,⟨Z1786,Z6892,Z1786,Z1786⟩,(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩,⟨⟨⟨Z181,Z5042,Z181,Z181⟩,⟨(R u85 Z1129 85),Z6114,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2170,Z7037,Z2170,Z2170⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z508,(R Z5303 u120 120),Z508,Z508⟩,⟨Z1358,Z6701,Z1358,Z1358⟩,⟨Z2382,Z7162,Z2382,Z2382⟩,Z3263⟩,⟨⟨Z704,Z5630,Z704,Z704⟩,⟨Z1538,(R Z6822 u108 108),Z1538,Z1538⟩,⟨Z2647,Z7655,Z2647,Z2647⟩,Z3491⟩,⟨⟨(R u91 Z971 91),(R Z5857 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1847 98),Z6915,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R (R Z2805 u102 102) u120 120),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4920,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,Z5984,Z1028,Z1028⟩,⟨(R u37 Z1914 37),Z6973,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2863⟩,⟨⟨Z343,Z5083,Z343,Z343⟩,⟨(R u85 Z1177 85),Z6164,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2234,Z7067,Z2234,Z2234⟩,(R u121 Z3149 121)⟩,⟨⟨Z593,Z5379,Z593,Z593⟩,⟨(R u91 Z1425 91),Z6737,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2441,Z7237,Z2441,Z2441⟩,Z3285⟩,⟨⟨Z764,(R Z5743 u120 120),Z764,Z764⟩,⟨(R u91 Z1597 91),Z6854,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2667,Z7682,Z2667,Z2667⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4975 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1073 85),Z6028,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1998 101),(R Z7002 u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z406,Z5150,Z406,Z406⟩,⟨(R u8 Z1220 8),Z6472,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2307 101),Z7114,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3197⟩,⟨⟨(R Z665 u69 69),(R Z5408 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1496,Z6759,Z1496,Z1496⟩,⟨(R Z2537 u97 97),Z7384,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3326⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5774,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6877,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2700,Z3750⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5022,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,Z6078,Z1111,Z1111⟩,⟨(R Z2112 u97 97),Z7025,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2978 121)⟩,⟨⟨Z486,(R Z5204 u120 120),Z486,Z486⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6532,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2356,Z7143,Z2356,Z2356⟩,Z3234⟩,⟨⟨(R u16 Z682 16),(R Z5505 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1517,Z6794,Z1517,Z1517⟩,⟨Z2594,Z7561,Z2594,Z2594⟩,Z3413⟩,⟨⟨Z924,Z5829,Z924,Z924⟩,⟨Z1811,Z6897,Z1811,Z1811⟩,Z2775,Z3824⟩⟩,⟨⟨⟨Z191,Z5046,Z191,Z191⟩,⟨Z1133,Z6134,Z1133,Z1133⟩,⟨Z2209,(R Z7046 u108 108),Z2209,Z2209⟩,Z3096⟩,⟨⟨(R u27 Z524 27),Z5324,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1380 91),Z6715,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z7166,Z2406,Z2406⟩,Z3268⟩,⟨⟨Z714,Z5651,Z714,Z714⟩,⟨Z1542,Z6826,Z1542,Z1542⟩,⟨Z2651,Z7659,Z2651,Z2651⟩,Z3539⟩,⟨⟨(R u91 Z980 91),(R Z5865 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,(R Z6925 u108 108),Z1854,Z1854⟩,Z2813,(R Z4633 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,Z6006,Z1032,Z1032⟩,⟨(R u37 Z1970 37),Z6978,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2870⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5090,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1183,Z6270,Z1183,Z1183⟩,⟨Z2240,(R Z7088 u108 108),Z2240,Z2240⟩,Z3168⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5387,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1429 91),Z6743,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2448 16),Z7279,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3296⟩,⟨⟨(R Z772 u80 80),Z5750,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1622 16),(R Z6865 u108 108),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2673,Z7686,Z2673,Z2673⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4987 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1086 85),Z6040,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z7006,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),Z5167,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1232,Z6484,Z1232,Z1232⟩,⟨(R u101 Z2316 101),Z7119,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨(R Z670 u69 69),(R Z5414 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,Z6763,Z1503,Z1503⟩,⟨(R u98 Z2573 98),Z7506,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3352⟩,⟨⟨Z883,Z5780,Z883,Z883⟩,⟨(R u98 Z1758 98),Z6881,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u101 Z2729 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5029,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,Z6086,Z1115,Z1115⟩,⟨Z2130,Z7029,Z2130,Z2130⟩,(R u121 Z2982 121)⟩,⟨⟨Z497,Z5269,Z497,Z497⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6640 u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,(R Z7154 u108 108),Z2367,Z2367⟩,Z3246⟩,⟨⟨(R u16 Z686 16),Z5600,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1525,Z6800,Z1525,Z1525⟩,⟨Z2626,Z7637,Z2626,Z2626⟩,Z3430⟩,⟨⟨Z932,(R Z5847 u120 120),Z932,Z932⟩,⟨(R Z1815 u97 97),Z6901,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2779,Z3854⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5052 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1137,Z6146,Z1137,Z1137⟩,⟨(R Z2220 u108 108),Z7050,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z546 91),Z5350,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z6722,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7170,Z2414,Z2414⟩,Z3272⟩,⟨⟨(R Z718 u80 80),Z5710,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1552,(R Z6832 u108 108),Z1552,Z1552⟩,⟨Z2655,(R Z7670 u108 108),Z2655,Z2655⟩,Z3591⟩,⟨⟨Z1001,Z5872,Z1001,Z1001⟩,⟨(R u104 Z1863 104),Z6929,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2827,Z4906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26118 ok26118)
