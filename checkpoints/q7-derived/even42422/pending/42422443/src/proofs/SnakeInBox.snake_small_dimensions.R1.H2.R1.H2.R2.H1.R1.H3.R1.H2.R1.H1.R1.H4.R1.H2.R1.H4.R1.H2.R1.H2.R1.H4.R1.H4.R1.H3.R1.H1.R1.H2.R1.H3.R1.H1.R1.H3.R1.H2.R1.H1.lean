import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 1153052355081388112) (lf 57349)) (node (lf 125905424130211) (lf 1134992877669023772) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575583) (lf 9298239976024551850036) (lf 12953575583) (lf 12953575583)) (node (lf 8120770601) (lf 87966836064268) (lf 8120770601) (lf 8120770601))) (node (node (lf 6198790635083801870468) (lf 3211615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 1035951069262037088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1925327) (lf 135798812934152) (lf 1925327) (lf 1925327)) (node (lf 70926084186193) (lf 96760244682766) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7895918115861830975622) (lf 1134990678310223896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446957) (lf 8264952078723155656732) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287234073) (lf 135800424103968) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905708437688) (lf 1062942977795899418) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122608365609119) (lf 1116991672963498036) (lf 122608365609119) (lf 122608365609119)) (node (lf 1368215) (lf 8855464068462118993960) (lf 1368215) (lf 1368215)) (node (lf 70925010329681) (lf 6272631650169745866760) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926084087873) (lf 9445804912619148918820) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 963862688898400296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 8855464081656258527296) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930661) (lf 792726996127137804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11812470929) (lf 3342703) (lf 11812470929) (lf 11812470929)) (node (lf 3288702989) (lf 8855193843688383250456) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192777) (lf 135801094881292) (lf 62128917192777) (lf 62128917192777)) (node (lf 974931) (lf 999895880608120846) (lf 974931) (lf 974931))) (node (node (lf 720660063086346376) (lf 1144000076588236828) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849681) (lf 8855446047466539712540) (lf 132503030849681) (lf 132503030849681)) (node (lf 12839492374438441811996) (lf 1112518862144634928) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067549) (lf 129749620555802) (lf 8658067549) (lf 8658067549))) (node (node (lf 10625756967207516225564) (lf 1144019867797536832) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526441) (lf 8265006130714777223212) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490593) (lf 1152996279988125704) (lf 141302345490593) (lf 141302345490593)) (node (lf 141303956250849) (lf 1062942977796276266) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 864786795630952494) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554284164) (lf 9150666034429723279432) (lf 125358554284164) (lf 125358554284164)) (node (lf 62129856897071) (lf 1153018270220419084) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371656237074) (lf 3309953) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 135804584968204) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 990873288056193044) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 783718703467708456) (lf 51129505521691) (lf 51129505521691)) (node (lf 8855301943827363070096) (lf 8855337962174994251806) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826911) (lf 140754065293392) (lf 1826911) (lf 1826911)) (node (lf 141304358985951) (lf 990879885126402080) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454621) (lf 1144037459983581280) (lf 123708011454621) (lf 123708011454621)) (node (lf 137451504287914) (lf 9150620983040286703660) (lf 137451504287914) (lf 137451504287914)) (node (lf 15369789605) (lf 130849265795084) (lf 15369789605) (lf 15369789605)) (node (lf 3547567) (lf 990888681219489840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099802173576) (lf 1135009370343440442) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789254) (lf 9150666047623862812768) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855513644349823500462) (lf 129749620555788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230218758660702340) (lf 131951060148336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131404458746027) (lf 9297870667660967264284) (lf 131404458746027) (lf 131404458746027)) (node (lf 9076798001593970114710) (lf 135799618797588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1062930883168305172) (lf 16443547829) (lf 16443547829))) (node (node (lf 10738704532) (lf 1008900883859898412) (lf 10738704532) (lf 10738704532)) (node (lf 1098979476296319140) (lf 9150368779262130241576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202699612319) (lf 891787497707765768) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841345) (lf 7305703376888051138596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 774702708455473176) (lf 15235063971) (lf 15235063971)) (node (lf 8389140525) (lf 8265006135112823734324) (lf 8389140525) (lf 8389140525)) (node (lf 6913040425) (lf 90162369609740) (lf 6913040425) (lf 6913040425)) (node (lf 3260687) (lf 8781641079862801956934) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286727) (lf 3178785) (lf 1153051255569743960) (lf 286727)) (node (lf 99517413531813) (lf 837756401773658142) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 13282196226605658472488) (lf 1071944679626637324) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7379454317793767399558) (lf 3342687) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288703019) (lf 1144037460319125600) (lf 3288703019) (lf 3288703019)) (node (lf 1925259) (lf 12012601356) (lf 1925259) (lf 1925259)) (node (lf 7583965233) (lf 792721498568917006) (lf 7583965233) (lf 7583965233))) (node (node (lf 48929945329673) (lf 783712106397941788) (lf 48929945329673) (lf 48929945329673)) (node (lf 11216124826914795126824) (lf 7084387479601361141788) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 103972048137830297584074776) (lf 98417297195044) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114833147) (lf 999895880608120858) (lf 17114833147) (lf 17114833147))) (node (node (lf 122058542669974) (lf 1026922978950807610) (lf 122058542669974) (lf 122058542669974)) (node (lf 3825639465) (lf 9150666016837537234984) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313305) (lf 765686708812726280) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304359002353) (lf 8191147095726255112234) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 1409359877) (lf 1409359877)) (node (lf 3154452519) (lf 1080956279210246184) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 9298276011418640646208) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639781) (lf 990885382684229644) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 7822194189957278826520) (lf 7315234853) (lf 7315234853)) (node (lf 14698586323) (lf 135802974158860) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 120952453726222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635262088) (lf 810734803673841694) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751766673) (lf 8486529180390187106332) (lf 106114751766673) (lf 106114751766673)) (node (lf 139103053766869) (lf 5906235443) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 1153042459476590618) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357631633) (lf 1117002668079775816) (lf 88521357631633) (lf 88521357631633)) (node (lf 16711622825) (lf 8855337969871575646252) (lf 16711622825) (lf 16711622825)) (node (lf 140752589668512) (lf 81365202747404) (lf 140752589668512) (lf 140752589668512)) (node (lf 9482770506747171700960) (lf 891809488611885104) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 89462576903014139050622984) (lf 1080959577745129518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762355195910) (lf 8855401042256591503444) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1648386740367253550) (lf 999907975236206604) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 99516071190675) (lf 92368641548328) (lf 99516071190675) (lf 99516071190675)) (node (lf 25841409253391) (lf 8855401009271242670104) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364884) (lf 135805658841100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131093) (lf 720657310145576980) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 963862688562855976) (lf 1946378253) (lf 1946378253)) (node (lf 417811) (lf 9372026940224896368670) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 129754385449048) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 1153009474127659040) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454609) (lf 1144039659006836836) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362559517) (lf 9298276000423524368428) (lf 4362559517) (lf 4362559517)) (node (lf 16443547813) (lf 738671705165299724) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 1153018270220746800) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740205152083657170948) (lf 3342673) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 32438747504683) (lf 1116998270368809024) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416071) (lf 9372063005305799114848) (lf 5436416071) (lf 5436416071)) (node (lf 1974385) (lf 1062970465587003404) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 702645114081869848) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410602) (lf 8486258964412544385052) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 53332287348809) (lf 1062947928283119636) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 1153002877057957908) (lf 974935) (lf 974935))) (node (node (lf 120957017759892) (lf 1135001673426501676) (lf 120957017759892) (lf 120957017759892)) (node (lf 93696104730989123072213014) (lf 9150422822457658785832) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194654) (lf 999873890375270408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023743073) (lf 891802891542118436) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1351717) (lf 1080947483117223960) (lf 1351717) (lf 1351717)) (node (lf 8388976669) (lf 8265042163909842763828) (lf 8388976669) (lf 8388976669)) (node (lf 8121016393) (lf 5368922124) (lf 8121016393) (lf 8121016393)) (node (lf 3195157) (lf 129749620555856) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 125905424130181) (lf 1080950781652107294) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 9150666026733141884986) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 891802890870751244) (lf 16846266603) (lf 16846266603))) (node (node (lf 148436083138566) (lf 3178857) (lf 148436083138566) (lf 148436083138566)) (node (lf 24741897609229) (lf 1080990364070707302) (lf 24741897609229) (lf 24741897609229)) (node (lf 663565) (lf 81371846574092) (lf 663565) (lf 663565)) (node (lf 141303419363505) (lf 1071944679626637326) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84628054252200188107210760) (lf 900805696709787676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 8855301932278463594524) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846135515) (lf 98417699848234) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 5906235418) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793629) (lf 1144016569262653498) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362543129) (lf 7379508371979579588652) (lf 4362543129) (lf 4362543129)) (node (lf 70925010280529) (lf 792708307113869320) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358904001) (lf 9445624771932588654634) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 810742500590780460) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231053472) (lf 8855401035659521736776) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 139104396091565) (lf 1153014971685486604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 3187075) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 130304007577771) (lf 9297933715856727310360) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 16576544780) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 140746078945294) (lf 2007251) (lf 2007251))) (node (node (lf 1270031589472165906) (lf 963857191004717086) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 132504104607913) (lf 9150666010240467468316) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709890928797) (lf 120958292295760) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 765699902952259616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677910161) (lf 1008923973604081750) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341787) (lf 9150539918246993887276) (lf 4228341787) (lf 4228341787)) (node (lf 15369789603) (lf 93461307047948) (lf 15369789603) (lf 15369789603)) (node (lf 9482770504547611443392) (lf 8707755012281399296048) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 1008905282241953844) (lf 101716705222821) (lf 101716705222821)) (node (lf 127007486189767) (lf 9372026969911710318676) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735783) (lf 5906235404) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339658901) (lf 102264246198330) (lf 99516339658901) (lf 99516339658901)) (node (lf 61027123585039) (lf 8855464059666025971736) (lf 61027123585039) (lf 61027123585039)) (node (lf 103367511405016791359471638) (lf 12013142030) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980582645) (lf 738671708655091732) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214830101) (lf 1116985075893731368) (lf 2214830101) (lf 2214830101)) (node (lf 1466515) (lf 7379472340983537303592) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 1062971569863491678) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106302) (lf 1153009474127724576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671624773776) (lf 1135039056821846128) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8389091381) (lf 8855446057362144362542) (lf 8389091381) (lf 8389091381)) (node (lf 131407143526599) (lf 81369229328396) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178765) (lf 990900775847329862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577746755618) (lf 1080973871396290632) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 4899528713) (lf 9150666049822886068324) (lf 4899528713) (lf 4899528713)) (node (lf 7584211025) (lf 1071978764487606284) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671562903) (lf 783709907374686232) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 6862963500321660567580) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106505241) (lf 5905997850) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023639) (lf 87966836064282) (lf 2023639) (lf 2023639))) (node (node (lf 18144022421519) (lf 900815592314437678) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515671) (lf 8486403086197690269736) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 74772159512584) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 1062939679261327396) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 774704907478728732) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 8412724202890844700724) (lf 4362592315) (lf 4362592315)) (node (lf 7584129097) (lf 129749620047884) (lf 7584129097) (lf 7584129097)) (node (lf 3375385) (lf 1062970465587003472) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 810740301567524904) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575985) (lf 8855446067257749012544) (lf 8657575985) (lf 8657575985)) (node (lf 16040943787) (lf 999889283538255884) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773257) (lf 3211631) (lf 97317584773257) (lf 97317584773257)) (node (lf 59926403964941) (lf 1144046256412147824) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 135800423710732) (lf 14966972615) (lf 14966972615)) (node (lf 140753663541424) (lf 93463857414158) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 88520954912905) (lf 1026906486276390940) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524493969) (lf 8855337961075482624028) (lf 97318524493969) (lf 97318524493969)) (node (lf 1810525) (lf 98418102501424) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 130849266335770) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342732825) (lf 1026926277485690944) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526453) (lf 9297969755648862617644) (lf 12953526453) (lf 12953526453)) (node (lf 106390194929471084095537184) (lf 990866690986868744) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224751809) (lf 1062942977796210730) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1008900884195442732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674885) (lf 8855464086054305038408) (lf 15369674885) (lf 15369674885)) (node (lf 1135039063399415980) (lf 990888681219162124) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693907620) (lf 9150395792063801491480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262711230484) (lf 16576610316) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2023603) (lf 765693303332225044) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 1116979578335592478) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497320616) (lf 9372062967922403770396) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008927827197329564) (lf 129754385449040) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2089087) (lf 8191147090228696973344) (lf 2089087) (lf 2089087))) (node (node (lf 106113677893785) (lf 1026943869671735392) (lf 106113677893785) (lf 106113677893785)) (node (lf 138001528610987) (lf 8855446056262632734764) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876069) (lf 5905694732) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 999895880608383024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995751907463) (lf 3260743) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 6789194545579406164104) (lf 1135006071808557108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127007083520135) (lf 8855464093750886432854) (lf 127007083520135) (lf 127007083520135)) (node (lf 140203773452495) (lf 130849266335756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 117657408987222) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015240155307) (lf 9372062965723380514840) (lf 105015240155307) (lf 105015240155307)) (node (lf 1108007568553951430) (lf 7986675726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 891794095449096212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946329101) (lf 837764098019508268) (lf 1946329101) (lf 1946329101)) (node (lf 7852171301) (lf 6641611585233067819048) (lf 7852171301) (lf 7852171301)) (node (lf 140202833862863) (lf 720650709317550088) (lf 140202833862863) (lf 140202833862863)) (node (lf 2105473) (lf 765702101975515172) (lf 2105473) (lf 2105473))) (node (node (lf 2885984291) (lf 1144052853146370172) (lf 2885984291) (lf 2885984291)) (node (lf 4362510381) (lf 8264979113515059462196) (lf 4362510381) (lf 4362510381)) (node (lf 1108012517094375590) (lf 1062930883167813644) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293453) (lf 1153030364848586822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3277145) (lf 92919001391241) (lf 92919001391241)) (node (lf 102815948431523) (lf 1080981567977685078) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286921) (lf 9372063014101892137072) (lf 5973286921) (lf 5973286921)) (node (lf 62129856716849) (lf 1153052355081388044) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429642899) (lf 1008889888743620632) (lf 14429642899) (lf 14429642899)) (node (lf 62125695688745) (lf 9371720694350722990108) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287332377) (lf 122057803939866) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 90165859352602) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 1144009972192886830) (lf 52228882915343) (lf 52228882915343)) (node (lf 1466519) (lf 8855446054063609479208) (lf 1466519) (lf 1466519)) (node (lf 53332690051105) (lf 74772159610888) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889394241) (lf 1071946878650351652) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274378863047984037892) (lf 1008892088102420508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 9298167918430513791028) (lf 4228341791) (lf 4228341791)) (node (lf 6778593321) (lf 765699900402040844) (lf 6778593321) (lf 6778593321)) (node (lf 3522841) (lf 1071978764487606352) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 999920069864292440) (lf 155653)) (node (lf 99517413499043) (lf 1144000076923781148) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114341567) (lf 9372026952319524274228) (lf 17114341567) (lf 17114341567)) (node (lf 13282196226605658701896) (lf 990879885126008844) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 7379382255801213173892) (lf 3244383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 1080987065535823968) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695883) (lf 98415418146824) (lf 1695883) (lf 1695883)) (node (lf 70926084186161) (lf 5368922126) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1253401) (lf 711654512359882780) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 8855247889082935050268) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769369) (lf 87966836219936) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477880) (lf 96762392346650) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 104464343359638) (lf 864793392365174842) (lf 104464343359638) (lf 104464343359638)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 53332689952801) (lf 738665111048454152) (lf 53332689952801) (lf 53332689952801)) (node (lf 116061638510494949099438144) (lf 7305703380186586021930) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 729663413244969092) (lf 3260715) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412526040113556504708) (lf 1008898685172187176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 9150666030031676768320) (lf 141300197744801) (lf 141300197744801)) (node (lf 68727060930605) (lf 891806189405683724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96767761850504) (lf 3391859) (lf 96767761850504) (lf 96767761850504)) (node (lf 7315267629) (lf 9150341748868272947224) (lf 7315267629) (lf 7315267629)) (node (lf 1513271053890756680) (lf 98418102239244) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1007699) (lf 1062946276330831886) (lf 1007699) (lf 1007699))) (node (node (lf 828750302635278484) (lf 756691608145297438) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 9150593952646429409308) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 108863664291910) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389501021) (lf 130849266401306) (lf 8389501021) (lf 8389501021))) (node (node (lf 10625756967207516225560) (lf 1008916277022687304) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953526425) (lf 8855301941074556616748) (lf 12953526425) (lf 12953526425)) (node (lf 141302345474209) (lf 999873890375893000) (lf 141302345474209) (lf 141302345474209)) (node (lf 141303956250817) (lf 1071950177185234986) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 1543577607) (lf 1543577607)) (node (lf 3288670245) (lf 1008901983707070510) (lf 3288670245) (lf 3288670245)) (node (lf 15302557828) (lf 9298239987019668127816) (lf 15302557828) (lf 15302557828)) (node (lf 69826572574767) (lf 108857020432396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371454885892) (lf 83572548526104) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189349391) (lf 8265096191712208519192) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832803989) (lf 129754385448972) (lf 14832803989) (lf 14832803989)) (node (lf 1728691) (lf 1062930883167862804) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 837761898996252712) (lf 15944730714125) (lf 15944730714125)) (node (lf 434227) (lf 8855446048566051340318) (lf 434227) (lf 434227)) (node (lf 69825498701911) (lf 122052099637299) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887647) (lf 999887084515360800) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677861009) (lf 1080989264223535204) (lf 106113677861009) (lf 106113677861009)) (node (lf 1126004372998078634) (lf 9150666019036560490540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 140746078404620) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 999895880608448560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3244369) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 828759099802157192) (lf 963875883037933632) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035945575865442438) (lf 9298240000213807661152) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9372026984762365821102) (lf 130849266401292) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 136349106659448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855780697969082534) (lf 6346436651858344083484) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 53332287348821) (lf 98416223518740) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 1071938082557263892) (lf 16443416757) (lf 16443416757))) (node (node (lf 120957017759892) (lf 1026915282369413164) (lf 120957017759892) (lf 120957017759892)) (node (lf 1098979476296319124) (lf 8264952085320225423400) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699579551) (lf 74772159496200) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808625) (lf 792723699739787300) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11476983971) (lf 783709907710230552) (lf 11476983971) (lf 11476983971)) (node (lf 8389140509) (lf 8855301945472603127860) (lf 8389140509) (lf 8389140509)) (node (lf 8121098343) (lf 93461307146252) (lf 8121098343) (lf 8121098343)) (node (lf 3293455) (lf 8781713137456840015942) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 9445732885811436437596) (lf 286739)) (node (lf 95119098552453) (lf 864777999537930270) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 8855337977568157040698) (lf 12819226783) (lf 12819226783)) (node (lf 13282196226605524254760) (lf 1153009474127265804) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 1035953268285292644) (lf 26941055131661) (lf 26941055131661)) (node (lf 128657491869834) (lf 7986069516) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926083956785) (lf 87966299193358) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 48930482233353) (lf 810733704162213916) (lf 48930482233353) (lf 48930482233353)) (node (lf 11216124835161333678124) (lf 8264979100320919928860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103972048137830297449857048) (lf 135800692539428) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980599019) (lf 1062946276330831898) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 1080966174479351866) (lf 1318945) (lf 1318945)) (node (lf 3825639449) (lf 9372062974519473537064) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800609) (lf 765686709349597192) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002337) (lf 8707655929791062081578) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 1116985076229275688) (lf 6912598055) (lf 6912598055)) (node (lf 869299194036617376) (lf 9372062987713613070400) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139104127639725) (lf 999892582073188364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 5369126924) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 122052099571726) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 837756401438113822) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 8855464061865049227292) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733455517) (lf 12013207632) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 738678305187987488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910173) (lf 1026937272601968724) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711622809) (lf 9150485875051465343020) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652128) (lf 1744945164) (lf 140752589652128) (lf 140752589652128)) (node (lf 9482770506747171700928) (lf 891809489148756016) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 1116988374764159022) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468229558448218118) (lf 9150548947436481200212) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 13503584177088541540398) (lf 1062958370958917644) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117108525670547) (lf 94567664803884) (lf 117108525670547) (lf 117108525670547)) (node (lf 34637770743823) (lf 9150548914451132366872) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761367) (lf 140749501890572) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 8117288049742616723476) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1008898684836642856) (lf 51129237069837) (lf 51129237069837)) (node (lf 1482931) (lf 6420241649148895789096) (lf 1482931) (lf 1482931)) (node (lf 1576312652513853470) (lf 130849266401331) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 140204578693311) (lf 990879885126467616) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7084274890716363292816) (lf 1080990363735162982) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8389140539) (lf 9372062976718496792620) (lf 8389140539) (lf 8389140539)) (node (lf 1099008066820260004) (lf 765693303332175884) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260681) (lf 8707863098672456384560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520702001000833058) (lf 1135012668878323776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 44535120453641) (lf 9372081019704308629600) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211053) (lf 1071977664975962124) (lf 7584211053) (lf 7584211053))) (node (node (lf 5838675991) (lf 711652313336627224) (lf 5838675991) (lf 5838675991)) (node (lf 1071961176731410598) (lf 8855193845887406506012) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526963769431) (lf 108863664209946) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040055) (lf 9445723839029763080212) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1144008872681259052) (lf 1302559) (lf 1302559)) (node (lf 1515699) (lf 8265006128515753967656) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 1062924286097981448) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023743041) (lf 90165859713060) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528088969251) (lf 1116976280136253464) (lf 55528088969251) (lf 55528088969251)) (node (lf 11658630516849915559964) (lf 8486403092794760036404) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 8121016361) (lf 5905793036) (lf 8121016361) (lf 8121016361)) (node (lf 3227925) (lf 130849266401360) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1144001176435408926) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592305) (lf 9298239979323086733370) (lf 4362592305) (lf 4362592305)) (node (lf 15906726059) (lf 90165322481676) (lf 15906726059) (lf 15906726059))) (node (node (lf 148437156880390) (lf 3211625) (lf 148437156880390) (lf 148437156880390)) (node (lf 59926403964965) (lf 1117019161089736806) (lf 59926403964965) (lf 59926403964965)) (node (lf 893021) (lf 12012699660) (lf 893021) (lf 893021)) (node (lf 141303419347121) (lf 792723697592205326) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954929301) (lf 954848892238331932) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526737) (lf 9150449837458353291292) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070931) (lf 135801095192618) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 120952453726234) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 954868683447631936) (lf 35736342749209) (lf 35736342749209)) (node (lf 8120705081) (lf 8486313016404165951532) (lf 8120705081) (lf 8120705081)) (node (lf 53332287299617) (lf 891787498379329544) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358772929) (lf 93464394596394) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 837764098355052588) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 9150548940839411433544) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127590573) (lf 891809487940616204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 130303739125925) (lf 9371720692151699734552) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076821) (lf 5905997836) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 120952453791758) (lf 2007219) (lf 2007219))) (node (node (lf 1270046982769180699) (lf 1008893187278503966) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 132503030800529) (lf 9298239962830412316700) (lf 132503030800529) (lf 132503030800529)) (node (lf 139103322218653) (lf 135804450734160) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975724) (lf 765699903489130528) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123705863954577) (lf 1026938372113596502) (lf 123705863954577) (lf 123705863954577)) (node (lf 3959775259) (lf 8855401020266358947884) (lf 3959775259) (lf 3959775259)) (node (lf 15772475619) (lf 96760244584460) (lf 15772475619) (lf 15772475619)) (node (lf 9482761497348356702400) (lf 8781541988576371720240) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 97318121808009) (lf 1035926880006225972) (lf 97318121808009) (lf 97318121808009)) (node (lf 113812943986823) (lf 8412724221582542372950) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507192058031) (lf 120952453726220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 105562781081664) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122169894) (lf 9150666008041444212760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 16576544782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 765693305882492948) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214830093) (lf 1134999474403246120) (lf 2214830093) (lf 2214830093)) (node (lf 1482805) (lf 8264916056523206393896) (lf 1482805) (lf 1482805)) (node (lf 123710025162959) (lf 74767730311176) (lf 123710025162959) (lf 123710025162959)) (node (lf 9445881521099733975230) (lf 8191345248612301635616) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8265006124671624741008) (lf 1144046256076603504) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 3959791645) (lf 9150666020136072118318) (lf 3959791645) (lf 3959791645)) (node (lf 131407143297191) (lf 81369766199308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195149) (lf 999907975236288582) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342104577880973346) (lf 1117002668415320136) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 5973352521) (lf 9298240002412830916708) (lf 5973352521) (lf 5973352521)) (node (lf 7584210993) (lf 1153043558988234764) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893319) (lf 837753102903230488) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622125) (lf 7084324429206577840156) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882073) (lf 12013207578) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 990879885126008858) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165839) (lf 1026916381881040942) (lf 52229017165839) (lf 52229017165839)) (node (lf 2023609) (lf 8855337967672552390696) (lf 2023609) (lf 2023609)) (node (lf 53332690051161) (lf 1071931485486956552) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889590849) (lf 1071946878650286116) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 810733704497758236) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 8486511179185817124916) (lf 4362592303) (lf 4362592303)) (node (lf 7584129065) (lf 130849265893388) (lf 7584129065) (lf 7584129065)) (node (lf 3408153) (lf 1071977664975962192) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 837761899331797032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575969) (lf 9150593972437638709312) (lf 8657575969) (lf 8657575969)) (node (lf 15772442795) (lf 1062939679260966924) (lf 15772442795) (lf 15772442795))) (node (node (lf 96767761850504) (lf 3244399) (lf 96767761850504) (lf 96767761850504)) (node (lf 3288703013) (lf 1135043455203901560) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 98417296834572) (lf 16040714439) (lf 16040714439)) (node (lf 140753663525040) (lf 93464394285070) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 101715631349909) (lf 1080949681804935196) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 9150485866255372320796) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057749) (lf 135801497845808) (lf 68725987057749) (lf 68725987057749)) (node (lf 9372081034554964132026) (lf 140746078945306) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293661) (lf 1080969473014235200) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622761) (lf 7084387488397454164012) (lf 12416622761) (lf 12416622761)) (node (lf 106390194929471083827036192) (lf 999873890375827464) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224686305) (lf 1071950177185169450) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 1035922481959714860) (lf 1384489) (lf 1384489)) (node (lf 15302557896) (lf 9150611991234194735176) (lf 15302557896) (lf 15302557896)) (node (lf 1135037413930598572) (lf 999895880608120844) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801155093) (lf 3539327) (lf 46732801155093) (lf 46732801155093)) (node (lf 129754184655018) (lf 7896107267041817853976) (lf 129754184655018) (lf 129754184655018)) (node (lf 14832804051) (lf 120958292295692) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 891794094777647124) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236565) (lf 1134993976845107230) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855234388183685070992) (lf 9372080982320913285148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1135030266232520860) (lf 135805524607056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023726687) (lf 8781442900588476366880) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863938201) (lf 1080987065200279648) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466155454634) (lf 9150593961442522431532) (lf 104466155454634) (lf 104466155454634)) (node (lf 7315693605) (lf 120952453185548) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 1062946276331094064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 828759099802173604) (lf 864793392700719162) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575865450695) (lf 8855473100950141190230) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140203773452463) (lf 140746078945292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 123154967126112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403519221931) (lf 6641539521041959993372) (lf 131403519221931) (lf 131403519221931)) (node (lf 1108007568553951382) (lf 16576610318) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 81369766690836) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361941) (lf 864785695783780396) (lf 6241361941) (lf 6241361941)) (node (lf 93091568007182266614972436) (lf 6862972514117985091624) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123710025097375) (lf 738665108095467528) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023841401) (lf 765702102512386084) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2886000675) (lf 702645114417414168) (lf 2886000675) (lf 2886000675)) (node (lf 4362510365) (lf 8855274923874838855732) (lf 4362510365) (lf 4362510365)) (node (lf 1108016365720617126) (lf 1071938082556772364) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162383) (lf 990900775847395398) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187435657) (lf 3178845) (lf 110511187435657) (lf 110511187435657)) (node (lf 6862972516324592599178) (lf 1117010364996714582) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512009) (lf 9372081028500401651824) (lf 13490512009) (lf 13490512009)) (node (lf 8657969261) (lf 81365605449742) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671546503) (lf 1026904287253135384) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446959) (lf 8855220867485170778140) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865737) (lf 129754385448986) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477940) (lf 792726996127137818) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 52231030431771) (lf 837768496066019380) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564839) (lf 9150593959243499175976) (lf 1564839) (lf 1564839)) (node (lf 53332690018385) (lf 74772696481800) (lf 53332690018385) (lf 53332690018385)) (node (lf 70926621089889) (lf 1153011673150980132) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88255274414894044026257412) (lf 1026906486611935260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 8855473082258443518004) (lf 4228243487) (lf 4228243487)) (node (lf 8121098313) (lf 792721498568917004) (lf 8121098313) (lf 8121098313)) (node (lf 3162395) (lf 1153043558988234832) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3326235) (lf 1153042459476590680) (lf 286725)) (node (lf 125905692565667) (lf 756691608480841758) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 8265006138411358617658) (lf 12819325103) (lf 12819325103)) (node (lf 13282160192310947151912) (lf 999887084514967564) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7379454313395251101828) (lf 3277151) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 1117015862554853472) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 135798813491208) (lf 1925339) (lf 1925339)) (node (lf 8657969233) (lf 5905793038) (lf 8657969233) (lf 8657969233))) (node (node (lf 18143619751945) (lf 756690508633669660) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681343016) (lf 9150395794262824747036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426767385) (lf 806237802793877540) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056315) (lf 96762929217562) (lf 2056315) (lf 2056315))) (node (node (lf 122056529404054) (lf 900822189384204346) (lf 122056529404054) (lf 122056529404054)) (node (lf 2023575) (lf 8855473075661373751336) (lf 2023575) (lf 2023575)) (node (lf 70925010329633) (lf 738665111585325064) (lf 70925010329633) (lf 70925010329633)) (node (lf 116061638501487749844697152) (lf 792726998274670634) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 1026913083681701928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 9298239982621621616704) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429788193594314358828) (lf 93463857414156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 59926672416781) (lf 6862963498122637312024) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 135801497583628) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 108857020432398) (lf 811091) (lf 811091))) (node (node (lf 828746454143238280) (lf 774706006654812190) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318390276241) (lf 9298167905236374257692) (lf 97318390276241) (lf 97318390276241)) (node (lf 139103322218715) (lf 135802974240838) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768237) (lf 140746079010842) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516209176) (lf 1026930675532202056) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16711688377) (lf 9298023798844391161900) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 1062924286098604040) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956119745) (lf 1153014971685863466) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2617319431) (lf 3309885) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 1026916382216585262) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 1648386740367253606) (lf 108857557303308) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 83418980840616371656237060) (lf 85771571781660) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060971) (lf 9150539907251877609496) (lf 61026184060971) (lf 61026184060971)) (node (lf 134705007206549) (lf 135805524606988) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056518695862450) (lf 1071938082556821524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1946378261) (lf 864783496760524840) (lf 1946378261) (lf 1946378261)) (node (lf 483379) (lf 9150593953745941037086) (lf 483379) (lf 483379)) (node (lf 53332690001951) (lf 122057803939928) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887615) (lf 1062937480238071840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863905425) (lf 1117018061242564708) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362559541) (lf 9298239971626505338924) (lf 4362559541) (lf 4362559541)) (node (lf 134706081079461) (lf 81365605449740) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178761) (lf 1062946276331159600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869319544422404) (lf 3260753) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1008911879311720512) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9372026976508780085344) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 140746079010828) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309060) (lf 138548129915004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 7379454319987958022172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882133) (lf 135799618863124) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 1153002877057892372) (lf 991351) (lf 991351))) (node (node (lf 14765260957) (lf 1080958477897957420) (lf 14765260957) (lf 14765260957)) (node (lf 9002839869819446395028) (lf 8486313014205142695976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9371954918371161194702) (lf 74772696367112) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808609) (lf 792723700276658212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15235113123) (lf 900803498022076440) (lf 15235113123) (lf 15235113123)) (node (lf 3557138461) (lf 9150449850652492824628) (lf 3557138461) (lf 3557138461)) (node (lf 7584145481) (lf 96760244682764) (lf 7584145481) (lf 7584145481)) (node (lf 3326223) (lf 120952453791824) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1161947396767268868) (lf 3277089) (lf 9445804952201567518828) (lf 1161947396767268868)) (node (lf 125905692598437) (lf 963857191340261406) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8855446063959214129210) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 765702099425329164) (lf 16040960235) (lf 16040960235))) (node (node (lf 1400971) (lf 3514795) (lf 1400971) (lf 1400971)) (node (lf 59926672416811) (lf 1080989264559079524) (lf 59926672416811) (lf 59926672416811)) (node (lf 761937) (lf 16576004108) (lf 761937) (lf 761937)) (node (lf 141303419363565) (lf 87966836064270) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84628054252200188107210772) (lf 837755301926486044) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11216124835161333661736) (lf 8855274910680699322396) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967087323) (lf 1112518861339328548) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 108857020432410) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022470681) (lf 1116994971498381370) (lf 18144022470681) (lf 18144022470681)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 8781415865796572561416) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002305) (lf 891806190077001770) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 11342766243) (lf 1134999474738790440) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231119024) (lf 9372081002112122585152) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104396091621) (lf 1062942977795899404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 7315234829) (lf 8855211858086892765208) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 12013142028) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 129749620490254) (lf 2056437) (lf 2056437))) (node (node (lf 32437673615379) (lf 864777999202385950) (lf 32437673615379) (lf 32437673615379)) (node (lf 132503030833297) (lf 9150611967044938924060) (lf 132503030833297) (lf 132503030833297)) (node (lf 139103053766813) (lf 7986675792) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 738678305724858400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357598865) (lf 1117009265149542484) (lf 88521357598865) (lf 88521357598865)) (node (lf 9150449853405299277976) (lf 8265096202707324796972) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1859683) (lf 87963077820428) (lf 1859683) (lf 1859683)) (node (lf 9482770506747171569856) (lf 8117459201921619902512) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 837768496401563700) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858438) (lf 9150593983432754987092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132507192090855) (lf 1071965570347876364) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117110136283283) (lf 95667176431662) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026049810447) (lf 8855446045267516456984) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232775721031) (lf 140754065293324) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 8781370836397368541204) (lf 8389566549) (lf 8389566549))) (node (node (lf 6241361947) (lf 1026913083346157608) (lf 6241361947) (lf 6241361947)) (node (lf 1532083) (lf 6641602578033813061672) (lf 1532083) (lf 1532083)) (node (lf 1576329145255452702) (lf 140746079010867) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 140203773386943) (lf 999887084515426336) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8264866511433774596240) (lf 1117019160754192486) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 3959857197) (lf 8855301942174068244526) (lf 3959857197) (lf 3959857197)) (node (lf 1892455) (lf 792714901499052044) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 8781713125362212110384) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342097980676988962) (lf 1144019868133081152) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5973286983) (lf 8855473108646722584676) (lf 5973286983) (lf 5973286983)) (node (lf 62129856946225) (lf 1153042459476590604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838725143) (lf 756688309610414104) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176664260774) (lf 9150341751067296202780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 12013142042) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089207) (lf 792721498568917018) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454287) (lf 837765197531136046) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564857) (lf 8855301938875533361192) (lf 1564857) (lf 1564857)) (node (lf 9371954918370892693662) (lf 1071931485486940168) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 990882084149657636) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894275619) (lf 711654512695427100) (lf 55528894275619) (lf 55528894275619)) (node (lf 11658900732827557789724) (lf 8855337974269622157364) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 6912811049) (lf 120952453283852) (lf 6912811049) (lf 6912811049)) (node (lf 3277077) (lf 140746079010896) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 774711504548495400) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362543153) (lf 9298276008120105762874) (lf 4362543153) (lf 4362543153)) (node (lf 16040943843) (lf 90165859352588) (lf 16040943843) (lf 16040943843))) (node (node (lf 148437157003279) (lf 3309929) (lf 148437157003279) (lf 148437157003279)) (node (lf 3020251149) (lf 1117024658647875696) (lf 3020251149) (lf 3020251149)) (node (lf 761869) (lf 16576102412) (lf 761869) (lf 761869)) (node (lf 140753663541484) (lf 90165322481678) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84122774184073) (lf 963856091493089308) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 9298023790048298139676) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846151899) (lf 93464394358826) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 122052099571738) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793625) (lf 963875882702389312) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825541145) (lf 8855247897879028072492) (lf 3825541145) (lf 3825541145)) (node (lf 70925010280481) (lf 891787498916200456) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224751857) (lf 990885382684540970) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 864785696119324716) (lf 15503515811) (lf 15503515811)) (node (lf 1153027619828400288) (lf 8855446071655795523656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1135039063399416036) (lf 96762392346636) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 130304007577765) (lf 6862999526919656341528) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544200349672429731860) (lf 12013207564) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056439) (lf 122052099637262) (lf 2056439) (lf 2056439))) (node (node (lf 1270046982634954770) (lf 1026907585788018718) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 132504104607889) (lf 9372026939125384740892) (lf 132504104607889) (lf 132504104607889)) (node (lf 139103053717661) (lf 122057803939920) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975708) (lf 792721500716531744) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123708011454623) (lf 1117010364661170262) (lf 123708011454623) (lf 123708011454623)) (node (lf 8254873627) (lf 8412724198492798189612) (lf 8254873627) (lf 8254873627)) (node (lf 15504007331) (lf 108856348885004) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 96762929479728) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 1080962876280012852) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735759) (lf 122052099571724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190661) (lf 109960827592776) (lf 99516071190661) (lf 99516071190661)) (node (lf 91277957943850287122137102) (lf 9298239960631389061144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609976631495) (lf 5905997838) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114389) (lf 792714903646765076) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521677) (lf 783720902490964012) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639461) (lf 8486276985408123666472) (lf 3825639461) (lf 3825639461)) (node (lf 140202833862871) (lf 666607512983797768) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881518900173848766) (lf 6494019616045590200356) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8265006124671490523280) (lf 1135043454868357240) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8389091373) (lf 9372026949020989390894) (lf 8389091373) (lf 8389091373)) (node (lf 1108016365720846534) (lf 990873288056143884) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244301) (lf 1062958370958999622) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110510650499205) (lf 3211609) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218878664867) (lf 1035944472192270420) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933703852041) (lf 9150666050922397696102) (lf 48933703852041) (lf 48933703852041)) (node (lf 70926084202577) (lf 1071986461069115404) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429659287) (lf 864774700667502616) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688749) (lf 8264916049926136627228) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287332425) (lf 7986675738) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658034777) (lf 1062937480237678618) (lf 8658034777) (lf 8658034777))) (node (node (lf 17044242358287) (lf 1080959577409585198) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564851) (lf 9150485872852442087464) (lf 1564851) (lf 1564851)) (node (lf 53332690051153) (lf 666607517010395144) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889525345) (lf 1153011673150914596) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88253503491431971867082756) (lf 837755302262030364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 8855446060660679245876) (lf 4362592287) (lf 4362592287)) (node (lf 8121000009) (lf 140746078502924) (lf 8121000009) (lf 8121000009)) (node (lf 3424537) (lf 1153042459476590672) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 864783497096069160) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862469153) (lf 9298167925027583557696) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846250155) (lf 1071946878649925644) (lf 16846250155) (lf 16846250155))) (node (node (lf 10738606216) (lf 3285391) (lf 10738606216) (lf 10738606216)) (node (lf 26941055082509) (lf 1144050654458658936) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 135800692178956) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 96762392346638) (lf 958547) (lf 958547))) (node (node (lf 101715631349897) (lf 1116978478823964700) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783057) (lf 8855392004271011168284) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332555767837) (lf 98418102566960) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 120952453791770) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 1116998270033264704) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416622745) (lf 8855274919476792344620) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 1062924286098538504) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224686273) (lf 1153014971685797930) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 1080958478233501740) (lf 26940786663461) (lf 26940786663461)) (node (lf 14228717700) (lf 8855473093253559795784) (lf 14228717700) (lf 14228717700)) (node (lf 1135039063399366828) (lf 1062946276330831884) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83417800140907063963435012) (lf 3211649) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129753983303844) (lf 8265042148516679974936) (lf 129753983303844) (lf 129753983303844)) (node (lf 121510330785941) (lf 135804450734092) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 81369229377556) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236557) (lf 1144001176099864606) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497320592) (lf 7379454321087469649950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1135028616763703452) (lf 130853897093200) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 891800692518862880) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677893777) (lf 1117015862219309152) (lf 106113677893777) (lf 106113677893777)) (node (lf 1126004372998078634) (lf 9371954890327439704108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676963) (lf 122052099031052) (lf 15906676963) (lf 15906676963)) (node (lf 3318163) (lf 1071953475720052784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3342663) (lf 40134926082057) (lf 40134926082057)) (node (lf 792726454291169416) (lf 1080966174814896186) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 963883583378350214) (lf 9150666042126304673878) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9372026984762366017742) (lf 120952453791756) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822122132367603810436) (lf 125353990381668) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458762415) (lf 6862900449926877265948) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 129754385448974) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 990873288056635412) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241361933) (lf 900814492802809900) (lf 6241361933) (lf 6241361933)) (node (lf 101716973625493) (lf 8412499016312405999656) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862815) (lf 765686706262343688) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841393) (lf 8781415881189735350308) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11208532131) (lf 711652313672171544) (lf 11208532131) (lf 11208532131)) (node (lf 8389140533) (lf 9150422829054728552500) (lf 8389140533) (lf 8389140533)) (node (lf 7584145509) (lf 1153002877057400844) (lf 7584145509) (lf 7584145509)) (node (lf 3211535) (lf 999907975236354118) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261177481) (lf 3195229) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633859947400709554314) (lf 1144031962760986710) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490503816) (lf 9372081032898448162936) (lf 13490503816) (lf 13490503816)) (node (lf 7584194641) (lf 81369229328398) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429708439) (lf 1080947482781679640) (lf 14429708439) (lf 14429708439)) (node (lf 35737416605737) (lf 6862999529118679597084) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 135805524607002) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284664) (lf 93463857414170) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798358) (lf 900818890849321012) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564823) (lf 9371954888128416448552) (lf 1564823) (lf 1564823)) (node (lf 70925010329689) (lf 720650712538939400) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926621089857) (lf 8781641061171104284708) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274414894044227608580) (lf 1080949682140479516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 9150620987438333214772) (lf 12953575611) (lf 12953575611)) (node (lf 8121098281) (lf 891800691847462924) (lf 8121098281) (lf 8121098281)) (node (lf 3195163) (lf 1071986461069115472) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 1153043558988234840) (lf 155655)) (node (lf 125906229436579) (lf 774706006990356510) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 8855301948771138011194) (lf 12819325087) (lf 12819325087)) (node (lf 13282196221107966115880) (lf 1062937480237678604) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 1135030261064368224) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 3422666764) (lf 1794187) (lf 1794187)) (node (lf 8657969201) (lf 765699900402040846) (lf 8657969201) (lf 8657969201))) (node (node (lf 48930482233365) (lf 774704907143184412) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494649641645491191848) (lf 9297969746852769595420) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103972048137830297584173128) (lf 806241101328810020) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8523833403) (lf 990888681219162138) (lf 8523833403) (lf 8523833403))) (node (node (lf 122058542678175) (lf 1008908580441292858) (lf 122058542678175) (lf 122058542678175)) (node (lf 9076653869361316282518) (lf 9150620980841263448104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555800657) (lf 8781388844198808289288) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304359002361) (lf 792726998811541546) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1035920282936459304) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 9372026958916594040896) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057873069) (lf 93464394285068) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1812111379) (lf 3375481) (lf 1812111379) (lf 1812111379)) (node (lf 3020201997) (lf 7084324427007554584600) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 108863664209932) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 5906235406) (lf 679987) (lf 679987))) (node (node (lf 828750302635278472) (lf 783713205909569566) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833321) (lf 9371954881531346681884) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709890977949) (lf 108863664357446) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768221) (lf 999920069864292378) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357631641) (lf 1080973871060746312) (lf 88521357631641) (lf 88521357631641)) (node (lf 12416524441) (lf 8486403088396713525292) (lf 12416524441) (lf 12416524441)) (node (lf 123709958095008) (lf 1152996279988191240) (lf 123709958095008) (lf 123709958095008)) (node (lf 141303419248833) (lf 9445795908718429044778) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 3288670217) (lf 1035923581471342638) (lf 3288670217) (lf 3288670217)) (node (lf 1468229559387750471) (lf 8265105231896812109908) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1648379043718676526) (lf 990900775847247884) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 86321931657363) (lf 86871083409438) (lf 86321931657363) (lf 86321931657363)) (node (lf 61026184060943) (lf 8265105198911463276568) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 130853897093132) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 720657309608706068) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 900812293779554344) (lf 51129237069845) (lf 51129237069845)) (node (lf 417827) (lf 9150666011339979096094) (lf 417827) (lf 417827)) (node (lf 69825498701855) (lf 135804584968280) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 1071944679627030560) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454617) (lf 1135032459752079460) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362559533) (lf 9372026947921477763116) (lf 4362559533) (lf 4362559533)) (node (lf 15906676901) (lf 720657306387382284) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 1071953475720118320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205152083657170950) (lf 3293521) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 25841543503907) (lf 1080969473349779520) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933703852103) (lf 9298276029010826690656) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372022478413690945710) (lf 999920069864292364) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 139647641542782) (lf 1237015) (lf 1237015)) (node (lf 1071953480082866342) (lf 8412471988117571960860) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48934106603545) (lf 999897533499818004) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040503) (lf 1071938082557329428) (lf 1040503) (lf 1040503))) (node (node (lf 14765236372) (lf 1116987274916986924) (lf 14765236372) (lf 14765236372)) (node (lf 1098977826827436180) (lf 7379535391378320605224) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8265145767599913156766) (lf 990866690986311688) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808577) (lf 8707655926492527198244) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8338730055520019054755) (lf 1008889889079164952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8389042221) (lf 9298023803242437673012) (lf 8389042221) (lf 8389042221)) (node (lf 7584145449) (lf 108856348983308) (lf 7584145449) (lf 7584145449)) (node (lf 3178773) (lf 122052099637328) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 1008893187614048286) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 9298167921729048674362) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 792723697592205324) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988891270258692) (lf 3539297) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3020251173) (lf 1117018061578109028) (lf 3020251173) (lf 3020251173)) (node (lf 893009) (lf 98416222961676) (lf 893009) (lf 893009)) (node (lf 132507192107185) (lf 1062937480237678606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252196339615170568) (lf 864776899690758172) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 9297996768450533867548) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832853203) (lf 806241101731463210) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 1153030364848504858) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749213) (lf 1135009370007896122) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 53332555735073) (lf 792708306576998408) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358969537) (lf 891806190613872682) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 11745435815) (lf 783720902826508332) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231119008) (lf 8265105225299742343240) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132507057823917) (lf 1071950177184858124) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 9150359763266782461976) (lf 97318390292645) (lf 97318390292645)) (node (lf 981902380739747986) (lf 7986610188) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007267) (lf 130849266335758) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845128286226) (lf 900806796221415454) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751733905) (lf 9150620974244193681436) (lf 106114751733905) (lf 106114751733905)) (node (lf 139103322218709) (lf 16576610384) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 6494019613846566944800) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863954585) (lf 1135023663659057236) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 8855392013067104190508) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 90162369511436) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506746634698944) (lf 8191246178216592326704) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 864790094165835828) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468229559387742214) (lf 9150666041026793046100) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 140203907735787) (lf 1153030364848504844) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657349) (lf 98965711314996) (lf 86321931657349) (lf 86321931657349)) (node (lf 61026049777679) (lf 9150593950447406153752) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 98418102239246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 738671708118220820) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888187405) (lf 1080956278874701864) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 140746079264856) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 1071944679627096096) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8265006124671624773784) (lf 1117024658312331376) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 3959857181) (lf 8855337970971087274030) (lf 3959857181) (lf 3959857181)) (node (lf 7449927751) (lf 891794094777597964) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 108857557385286) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3408215) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577880981547) (lf 1035937875122503752) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166964745) (lf 9150621013826612281444) (lf 48933166964745) (lf 48933166964745)) (node (lf 8657969263) (lf 1062971565098647564) (lf 8657969263) (lf 8657969263))) (node (node (lf 10268893331) (lf 774702708119928856) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 16576544794) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023655) (lf 87966299193370) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 864786795295408174) (lf 52229017165851) (lf 52229017165851)) (node (lf 1515687) (lf 8412616109902717845544) (lf 1515687) (lf 1515687)) (node (lf 9371950412022486253726) (lf 1152996279987568648) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590897) (lf 999889283538616356) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 29140078370853) (lf 756690508969213980) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658900736126092673052) (lf 9150485879449511854132) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8121098341) (lf 122052099129356) (lf 8121098341) (lf 8121098341)) (node (lf 3293461) (lf 999920069864292432) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 783718703803252776) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362477601) (lf 9150548936441364922432) (lf 4362477601) (lf 4362477601)) (node (lf 16846282987) (lf 990882084149297164) (lf 16846282987) (lf 16846282987))) (node (node (lf 1215997190170861574) (lf 3195245) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7315234859) (lf 1135039057157390448) (lf 7315234859) (lf 7315234859)) (node (lf 892941) (lf 98417028366348) (lf 892941) (lf 892941)) (node (lf 132507124990128) (lf 1153011673150554126) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88520954929289) (lf 1008892087766876188) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 9371810766343270563868) (lf 106114751783081) (lf 106114751783081)) (node (lf 1126021967399051474) (lf 93466475036714) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16846250171) (lf 129749620490266) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293663) (lf 1008911878976176192) (lf 53330676293663) (lf 53330676293663)) (node (lf 8120639513) (lf 9150395803058917769260) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 74772696924168) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751841) (lf 999892582073499690) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 954857688666898476) (lf 15503581351) (lf 15503581351)) (node (lf 15369674953) (lf 9150593976835685220424) (lf 15369674953) (lf 15369674953)) (node (lf 1080994218402152620) (lf 96762929217548) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634470564) (lf 8486313005409049673752) (lf 96768634470564) (lf 96768634470564)) (node (lf 102762974726248130400632852) (lf 7986675724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 130849266401294) (lf 2023651) (lf 2023651))) (node (node (lf 1270046982769172498) (lf 1080950781316562974) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 7084346957107568115856) (lf 9298275991627431346204) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1135030266232520916) (lf 135804584968272) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1139548161054703836) (lf 792721501253402656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521223381137) (lf 1144031962425442390) (lf 88521223381137) (lf 88521223381137)) (node (lf 34638576050203) (lf 8486511174787770613804) (lf 34638576050203) (lf 34638576050203)) (node (lf 1053968771944571042) (lf 5368823820) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195139) (lf 990888681219424304) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 101716705222793) (lf 1116991673299042356) (lf 101716705222793) (lf 101716705222793)) (node (lf 118210990497927) (lf 9150593984532266614870) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203907735727) (lf 129749620490252) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136316053) (lf 116557897359444) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524510375) (lf 9372026936926361485336) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976533143) (lf 12013207566) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8707655917696434176020) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241394717) (lf 810742500255236140) (lf 6241394717) (lf 6241394717)) (node (lf 3557072917) (lf 8855211866882985787432) (lf 3557072917) (lf 3557072917)) (node (lf 123710025162911) (lf 74768535617544) (lf 123710025162911) (lf 123710025162911)) (node (lf 9408965512754617893054) (lf 7305676355290286866468) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 1144050654123114616) (lf 1335331) (lf 1335331)) (node (lf 8389091357) (lf 7084387492795500675124) (lf 8389091357) (lf 8389091357)) (node (lf 1108016365720846502) (lf 999880487445102604) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260685) (lf 1071965570347958342) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110511187370117) (lf 3227993) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082665643) (lf 1008923973939626070) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416009) (lf 9298276037806919712880) (lf 5436416009) (lf 5436416009)) (node (lf 70926084202545) (lf 1153051255569743884) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546515) (lf 900803497686532120) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622121) (lf 8855211860285916020764) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 16576610330) (lf 66526963769429) (lf 66526963769429)) (node (lf 8120901689) (lf 90165322481690) (lf 8120901689) (lf 8120901689))) (node (node (lf 34636696870927) (lf 1116988374428614702) (lf 34636696870927) (lf 34636696870927)) (node (lf 1466535) (lf 8855401018067335692328) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 666607517547266056) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889525313) (lf 999889283538681892) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88255274414894044227608610) (lf 864776900026302492) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 9150593965840568942644) (lf 8523358271) (lf 8523358271)) (node (lf 8120999977) (lf 738678302235164684) (lf 8120999977) (lf 8120999977)) (node (lf 3490073) (lf 1062971565098647632) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 900812294115098664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268019740704) (lf 9371954901322555981888) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 1153011673150554124) (lf 1941613) (lf 1941613))) (node (node (lf 11812348040) (lf 3309935) (lf 11812348040) (lf 11812348040)) (node (lf 59926672416805) (lf 1144052853481914492) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783569094) (lf 98417699536908) (lf 130856783569094) (lf 130856783569094)) (node (lf 958515) (lf 96762929217550) (lf 958515) (lf 958515))) (node (node (lf 6789122479188201341064) (lf 1134992877333479452) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607919) (lf 8855401011470265925660) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057693) (lf 135801497911344) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067565) (lf 122052099637274) (lf 8658067565) (lf 8658067565))) (node (node (lf 10625756950164884652056) (lf 1135012668542779456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622837) (lf 9297996777246626889772) (lf 16711622837) (lf 16711622837)) (node (lf 123710025212065) (lf 1071931485487497224) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224555201) (lf 999892582073565226) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 1116987275252531244) (lf 2751782921) (lf 2751782921)) (node (lf 15302459524) (lf 9150620998433449492552) (lf 15302459524) (lf 15302459524)) (node (lf 1957999) (lf 1071953475719790604) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 3277185) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129754184655012) (lf 9150485864056349065240) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916693) (lf 122057803939852) (lf 14295916693) (lf 14295916693)) (node (lf 1859795) (lf 81369766248468) (lf 1859795) (lf 1859795))) (node (node (lf 2214830107) (lf 774711504212951080) (lf 2214830107) (lf 2214830107)) (node (lf 8855301943827497287824) (lf 9150359766565317345310) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1135030266232471708) (lf 135805658841168) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358985967) (lf 87966836457504) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863938193) (lf 1135030260728823904) (lf 123705863938193) (lf 123705863938193)) (node (lf 137451705688242) (lf 8855473077860397006892) (lf 137451705688242) (lf 137451705688242)) (node (lf 130307497681061) (lf 129749619949580) (lf 130307497681061) (lf 130307497681061)) (node (lf 3514795) (lf 1153018270220681264) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098481635332) (lf 3178833) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 828755251310133384) (lf 1116994971833925690) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035941177416278150) (lf 8855473106447699329120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9372026984762366017710) (lf 122052099637260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309074) (lf 126453502009446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384971431) (lf 8855148809891132719132) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 98416223453204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 999880487445594132) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682645) (lf 954857688331354156) (lf 121506840682645) (lf 121506840682645)) (node (lf 134702322458773) (lf 8486285992607378423848) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202699612375) (lf 792708304429219848) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841377) (lf 9445498667844487168036) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11476967587) (lf 756688309945958424) (lf 11476967587) (lf 11476967587)) (node (lf 4362444829) (lf 9297996781644673400884) (lf 4362444829) (lf 4362444829)) (node (lf 8121016421) (lf 87963077918732) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 1153030364848652358) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261243017) (lf 3162463) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633913991695816810634) (lf 1026943870007279712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1794255) (lf 98415417589768) (lf 1794255) (lf 1794255)) (node (lf 7584194609) (lf 81369766199310) (lf 7584194609) (lf 7584194609))) (node (node (lf 14429642887) (lf 1116976279800709144) (lf 14429642887) (lf 14429642887)) (node (lf 62125695672361) (lf 7084360458003596869660) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 98417028759584) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284664) (lf 93464394285082) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606352326807) (lf 1026919680415924276) (lf 122606352326807) (lf 122606352326807)) (node (lf 2023615) (lf 8486529186987256873000) (lf 2023615) (lf 2023615)) (node (lf 53332690018337) (lf 720650713075810312) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926620958785) (lf 9445795905419894161444) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552483) (lf 1116978479159509020) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 9150666023434607001652) (lf 12953575599) (lf 12953575599)) (node (lf 7583899689) (lf 87966299193356) (lf 7583899689) (lf 7583899689)) (node (lf 3244315) (lf 1153051255569743952) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p34132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c3d2911ea24344846f281551e0d1e963d2818b01423a84740859d02ca429c46283d711a11e960cc818b0912120c04690c5030a155c89180a111ce236446984010f4e1e940c188e111c60e0407882e31186233433184f30c863f1a891c18b223a43140cc8e41086626843ad87031339447e05088d28e071bac381511d86e20db40c143f787e20fdc49590c31279066688f911d031602847509123118606640b288c4a247062c0788183080e0f2c4685121827a050471c48b7917222da88fd11d0822062c0b580a102ca063a88ec18b223a447c2ce80a11c82440c3b0877311ce238c376905aa23f4474888ce811d43062c8884e819d023c240b68ea09d0305bc0b98e80a23b062c86281850b3a0284720876111cd4176375905ca237061c4ce46fd8dd60ea437e511982f204c288bc1c1086144560de8430a2271e043bc898b0c62263a7dfc0f101a2060c4678407080223441e288d29c833efc72051118142231a219c40108660dc40c14fbf89223efa887d0210fa1443607e910b894e1372884c40b05c60e040c1510790ae22943ef50b3811a42ca2b1c18b003e004400b8483220a06142b1840f03062b1446d819d11854416463819711b5440e46381931185440603e809ea1ff1b4c22148eb832e23aa87ec193033a24ca87dc40b05c543e6299818f918a063c46350f79c0a377c0bc8daca1eb023484350f391a6238c3b388e6a1c7102c87150f1841e18da875c3ff21d543be48e8763124143b609e8ec489a303b425284d0a1d708bc18b82e2a1d31bac37e50e78dd61bfa872c9cf13ae1da44de50e3845e0b8a818c6eb2061438635e8734a19b10343305099a13226ec4e7877f1335426684c90cd0ef6265a866c77d0efe26ea4dfc6d9137d42b604690aca17b1dfc46950b58742100c198842ca0c342d483050bba1761dec3b289d290db433443650b5a16a42f286fc15b1bd9437648b8771123d254e4a987731289430e20490c2a1b71bb4384874e831f063c46948b5916a21aa86cc90f0efa246a86bc1851bbe37bc6d58173118d435648f8773121d434e0e08160a16f42dc08750d18a6607040b250cf86960e6436e8362a19b22e445350cba1961dcc3b7899aa19727443be899ea193062c0c990c51275431e472877311a543162ae8184a18702341e1c34d0e2a0f0a6f1cdf91c5205046f150c181d603a449850bf811a0cac15d808d003e0044195862f04420ada85ec9a10efe2702454c8ab11510c7e046831f216508e600f80170ca2195c11c50bb93761d8c4e050b9832a24b285bc7bf11590d9e1a58366a16b1d943b38996a167195c17350a7811a0d3485350b18e121cca857c34b07320d8a856c631057542ae3178220937f18b43994187830e26fc3b98996830f1dc43bf899e830b06141be8186a1531b7439a484f876626323e0c7c1109d1fd645587f4a14f0ff41dd50a58dd61b5c1cf86fca14722d43f94835906a1fca850c5af0bb120d645a8834a13f1c543a947c38f8620dc1b4502b86d240ac3f8509d8e121b1284dc7090e6942664ce878113791efe3df87f6a12f0d3437687150d89425684a81f103de25fa84ac96303e6255a1b0c34b06c10d961a58364a127254c4a2877912953d560468f5521263e2c1558e20a1270a441498e3ca12327544eb876113393d560468f671c1e0a647aa508f8ef22752174c7090ea10b9e173837b05d142363098aaea117057c0ea4aaf811a077c13e4aa9955e13dc554508981ea04923f6c89d0fd9421e1a6870f0781421637880f5094e136a841c6eb0da6417a840c6bb0b9541fe1a683baa0f31bac83c47378db61cda83ec3f3083e0da48158848a0b31bac82c44358dde08d42da85d682531ab435e84c8824304a41b88120886310d41b68430a0f71cbc3d9853720f30ea436a8700a0ef307c632877d18d141d61d381270702097a839c36d06f6097a838cc2318ee1d8463c506f82be130c29c506d97421d9c5de506b874e098244ac12703020e1a3dec7bd112941a61d0826120cf0dec21644d38dd2134a832c3a50e050b5616a8369105222ac41d50638dd60ea4381506193ae26f43b6899c84c708c42ed425d84ba0dbc131505f87521c02562c0f101de159c561c4870045138e5618ac51596138c567505d8daa1bea82dc3ab0e0541661d5870095872b0456384e515852b0627584f71581415e11b85af0bad415636986faa0a71f4c459882ca0a311c481a504f9162207240fc2db0cc11ee63dc881f04d941360b6904b809a0242824c4a90d89411e015824500c520963de8824a08b046406d4819910e2062821c5130d89410680e826ca07f22cc40f503d8082024a81dc04d20730b1c04950378126407680e881ea06b011c0315033858a09b2818c3a90dff1b4437f502f874e096a451c8b51145214e4588852a05b204c45987c6a05722e441b502984a60212813c04d0125033e2078709019d409645887daa047045c1c3502191621fea80fc7fd203b22cc3ee4815914a2052445c88d1115406e25284ce819f1bb42ae878b0ea5031e06380cf004540663778231070d08462048715077d080610082110045405e1d380f509ba4044092849900a601fc22f42d387ea065c20f422b8c8208ac1695015a02a31d42f98b86a02b17742f08b88a02708c42eb501181ea136a807c05508c507fe0ff820b0045) (ReplayFast.packedGroup 6 0x3c9e0a4815d1e4d45c63898752917b22f43c2516fa2a2047a1dfc34d080e0efa8b6c10b00c13bce7798153027e055c6f64ef39de605740a68dde9de7380c0a48ef2a2d71aec30b85d90ccd45a65368a650eca29a2885c6f12215459e1a683be89bb1bc426e5165882e0c2a8b1c61d0d8945860e881cd074610b28afc4a70d89457630c8662a2b715c40d051599e360ecc7ce51578036087a8aac01b0435454e09f8de88fd31f1c3e4c8b30fd101a645287c900cf01a40008066a2a30df4215514da29a14da8a7c4c1097618528a6c4c1229712ec8a3510d8de244323f5c8a50fd521c64558870a293186c24548098c3a186c36247fb8ff622c440442278a1a089a407c847101d451e24586158c2e18543625145882e0682851c2bb146921ae851886aa287079414151118b4244428a0c74d0ad544fe3a18662a27b15fc08581a4a277077c10d48419166210289cc4c301b944de08c808290872274421480d913a203240ec81d116220aa43ec8b310f944d630c848aa26714342b5512f8a1a1d0c89751318a1a44be2ce856aa25b1864141512b861a44a64198866a24f1bc4376856ea24b1bc43768564a2430ddc36085d690032274400511f83be0afa88dc6910cc544463a1856aa21300dc043510580a611ec22f50fd8846109c1c350f986a20d3c0114f53a1f2161c2c98f52a1f3400c2c78f4ca1bb399c2c38e5ea1971ecc32b87ac9067221c419500ba19643742bd8587201543768658ff50ae63fea865c57d0b2216247f7422da0320e1c22f8461045a120c24c8023095a136a863c03b098610f285cc6130915427e0428083074e048a848c037087d15b61d381268ad315b423f8568a11f12042428566a0cb1954327848a9f8f03e426d4fc18dda102484f47538dda1d4a7dfc70f0e653e261a580d1073a0d8a79cc08d03370d340cd4f2f931e1dcc4c649a1a1223cbc4cf875b13411bfe37f88e29e5f1d9c3b989d89e13432c4ce89d50eee273a47cc4bf0d8922e646188d909e6238a453c2c920f91c063758700911b024441bc0610fb71f6c45887c48f4b1e940c3d11b030e423c4de47f786e20db40c447a5877606cc363d0c711c50eee496893b0ee624e2113c59f0a7506667838191033205246fd4199890e04e4363853b0b3e06640468149194636cc7108e3b076605e411383e31276066c4c74227811a24b44c1819b880e0eea0ccc4870332066c0e481bd0a76089c3d286c7829a052471c4227a14e06640cd81b1038606f40e48191011a245c48f88e912062434074834507f223e47208423084e3c243c7891d0dca1b1c1cb85030df2229c45688b9111a20dc3fb83690222089c02d82e3121208a413089049e13240c48b8487090602342b589210a8e3c241d98f8891f3247c3ac8e8111f20e943cdc4030859066e0cc88e503361e6a783cde509223c0a776c08d21d53a8645287c88f3723943cd8e41112e3a26471877111b53a0686e891c912f1bac83247a59bca0574783479ba14e122404688e511a20f441ea88cf11960adc15d82150c6a1e8c47188e5011a0f441ea88cf11960adc10482150dff23242fb88dc8337429c46881c107ae23120ccc489090602340cd80a10dfe10c43d3819905ce0ffc2b1c2e3046e19720ccc1911d12023479784890906198c0cc419b814206447448eed033605e479c85630dff430c0c8808d1e5e3bb4219c3b311a1066e0c88e89011a3cbc463818508663f042b18743033323341668f3a8323066437f88e50336062c21881910336062c3c685632221064637f819911ca064437f819b03161e7c21988c683231bfc0cd818b1d021e943cd81912242236c2ce84308f4b3a0437f819b03321e940c5856311ca1e3421847a58dfe066c0cc90d111c91e6e46286ff831602822b1c487090615ac56285648aaf22cc44b419b8ac6062c75085570142062c24381850906159407e911d11b6234c0cd819d118a1e944614557831602840cc88e50dfe3a840c581850aae3f0488e85630912120c7df8e410f361e5c33188e31186236446684f31d3d3efe3ac90e721e51bfe2b18ea1031603c40c1819911ca0dfc0c2911d02461bfc720859d22423efc46246ff8eb21bfc8794fc1811a4422750c56303323f1c85c8fc11d42267a7e0ce410332062c24384831f823a042b790f90142239a87cc18b0ece0284378910311c61bfc4724fc1831624f449d876712721bac37f8fc0a1733f1c7208563090e120c2b58e81126624b43b6893c9f8f158c24384831f8e15ac8884fc783160284888818f0b3a05927e0c0a12205158e0cc818b0ac6431405088e50f163a822b1c18b0142158a750c18b014243e42d546ff87561bfa74fc08d1f0e3a7c1668fc6958b100407e818291f3245c3af892091d723ac4cb90fd11f123ae56288eb11e92b160ce90b88ac7158c46941998332062c05088db220a2b1475088c2958b444488f91050332062c5628fc0a223062c0c291109d43062c0ca8ea122474474200842a958b0e8c56280d30245447e0c580a103321c7424388c50a764482562c01f0022005c24180f515893f060cc818b0142236c38e84870a6e235c28d8fc10b263eda882c1990316028446d88d3220a06740cd911d1186231407887a59f7e048a0ccc18b03321e9488f49d38eb61dbc4e949d793ae1d744e747a58f4a062c21847a58332)) (q (ReplayFast.packedGroup 6 0x220444187fd107604c40038448a53b0e741b1529b83be0acc10f5299895a137294bc0af09aa12ba94ac50d09154a4e3858732840f081c011529183ba0e1a437c16f0261133e15a821c894b129426784b7116a21ba947d25109150f0e20483c28ff705b409887fb033d4a360b691d7a3ae04c2945c01b04414a2641e8872a50f0b349209285a03a0252941c1730afe49dc940c19f101a1f8293fc0350106021c12980a0a4fb015c1c3527b813a04844ed527982da024293bc173012149d60ef82af043d49ce1668094898b1cc4262853ca4e307942db526fa46a1b12936c5c7240149ae2e3912ea4d309148284061821601040305267820a0182932c27d050208bc20282eaa4c70b0c04952618c1a467292fc7ed0fad49763f587fea17342e4061525b873e43a292cc4cd24a5495e16b827c849f05e404a422d845a093a92ac5a30a75494e2e78446a4a31844927c60f0d89493606d80dd24971b8c1b052498dc20d9a923c0a702864462922c6930e5e18e2921c44b0582173433052418522470291fc099006e171c15a82530886087410f86e30036020408c811d06c548f64198308a477133422451c183b2470291cd1830d8a184424552378c6e18ec3978698a46b02bc2575233813e097450f52318b8e45ca8c6d18d06c548be22580e5a20e409a06fc0e50026037a916c613056209f2915c629091548a631a92058e624812913c14323a9480630682b5240148960bc8090a44700f42e39192a44320943f746038566180a8f2c03723c9487e004844aa43b274c040521b8e5e18d2458c47b0b8e4242116c68f0936183404c8053006e11ec8f2843d010a117408e8117210a08b43a682dd0cc5093e04c8053006e11ec8f29091087a021408c85bd049e175c45851e38586482c3ee87d3207e478c04752198fa2023a90bc39b242b1b8c1b152138cd21c7431a5211807a483e2e384428eaf102438a8756a41b16bc2eb520b8586409a904c2cd2079481e2408636a40b460c24552038c1a480634786368c0700f42e384430c26077c8f98223043e0e6c3015023823a408a8ffc4d7020147f60ef8280916322c423051fb880a459a8fcc54b23ef221442c51f583ca1b128f9c5c30c761b6c221460381b20d8a0f8c60903e2180a8f8c63b23df1b6c39a51ed8a1a126445551eb90a61f128f4c63b0a6a110a8f3c4ab0161479623d80530105478e002826ca3c31d0c2b251df814e051c09851dd8e320efa8edc0f701f6008a8ecd0250121475e40087e1012147560538130a3a7204c0fc51d183b209b28e7c43d239b1b7c2e551cb806207f406185b90962110a8e4c0530045471e8c58080a38b010481c51c3885202640e951c1859a09b28dfc5cd0996113a8dec1dd004546ee2148691067d46e601d8442a36f17442db51b58b82172436251b38da616bc2e551b18e861eba8d7c11713a5468e01c91a2a35b00dc029847b010946ae0538134a353173c22551a78896463e323916b913e216a8a4c03504a602028a0c421231d44be01d84c30885447e02080908227044c08d8386a223126c22e50b983da1ed280dc50f0a22170436250178c3244b488f827e958305e488c80070121275e2cf850d093a15aa4e9c24f04ae0e1a460c0410fa2409404948bf811a014c8cb489581e22252459c6b522d522c625390169157023485c48a5893a444244ec49d22811ba64e989d689a31ba426848878a062b02267c6e9099d1cf6374901a8df31b9437c435b8dce1cf21a1c34306b521460469148908f127489747f990a21fe21b4c8ab06d1209e4238826900b211c40247e5908e1f92006c8b30019204e459881290ff221c4604845910e211243cc89d117d21de44e88788f7722943dd4857914a21da41dc8a510ad1ed645887b48f6f22c443f436990760da2006c7b700191eee3dd800c8f6b1ed400651438f46225a880c33322013f1e2568fc685d31bb417450a18dde428285ac7912169416e375905aa0ab1bac82a505f8dd6417a82bc6ef20ad098e377826285030234140427b811a09ea3a7c6ed0e9d0f061a683c08eaf1bb43ab47518dda1d421dec34d077909fe046827e85070234141427d811a09f237dc6eb0df51d56376875481630d44058436386960d8a2ecc6ef0bb1175637785d4a0271bbc80945d78dde175a2edc6ef0bb5079e1a781e6a0231bc480844d98de21362270c6f109c1136e37884da89bf1bc426f5121811a450a35cc6b922410fde1fa83f6a11b0acc8464885913a22128d2c2af155d468e1c3811b06ba036a8d0c21b0dc242ba8cfc03d09821724221519d8936122a8cdc73b18f1460e2889182a3331bd454a5197806a077c011519588fe14e244fc887113d464e23e843ea3231cec32447cf82321f3a8c7c4252315463601c821ea317013c02883868f9f1f3c06e512d811a44b28c4c5cf0c05461e24e850d0b3e159a8c2c029021201823e7c0190101022e42387ce81130224007808a91471b643994839811a186416d827c8d5310443d8422586d21aa44518838843b089400a821ca307143c362518182ca27c28a9d18102a6454a8c0cdff02923bba8bfc825100545f6447883d86d2214441e47fd91661ff28bdc02101c1450e30d9142a2f3091c03351778f8e1f4e45987d2a2eb083412e5173807a10fa108c34d042144d604691349e4f3c9c733814d1bdd) (ReplayFast.packedGroup 6 0x8ce44381cf0a224c642148427039a08cc346930f0566302c56f82df013e1a3460584850c6a14fc28893190a1e14345a084372566096c380910906f2196c02984e10bca33ac5c38ae5167a04ac5b34b878bfa179c61f45e58bca17ec2ff8b8699d337946d98dcd014e33ca5a0c68d1816027c24286350a7e096c5a08053086e44225a0c4850c6a14fc28785110a1a4acc5a08cd799ae11a42368d2a99af348c2398d269683136421b92b3168233aa605c48508fe2b6e37786ed0cb908ce443853f039e10a4213848508fe335c11986690f22199c16084c3039e144498c841118162b6c6744d0d80563376020806295b70d8c286848519ba2b6c67c82850502077c0f291831a1a0a746904cf999f2347412787dd0fc61ff4419924706163b5a68ec4911d5933e62488ff695b739bc6df8adb1bb1337628785110a1a121467c8cdd19fb33f4185882b204a125c646824f198133f62478d1a99f31214142828103be0a8c15682a91c1d33a62878511090a312c66ed18303ca49c414091b5057d312e67e848f19dd302e0e7851126320734287850d090a121c1a78cdd05020de41a882bf013e00d445f90f909c201b46758ce9014e125c65f8c0b191108ce0e78cd719f2221c28893190852108c21381cd090a11fc3d486610dda0b7c68e82330502354462585b723060d2c01e8221087e01f41304d958072036a625c1cf19f21ea43768d510a224c64214850f0a1a085c10a8c4b236933ce71d8c0b1b99312e242847f0cc20b041a880db189533ae6758cf29aa3073c67dc429057d312e66e8ce9091e33446258cec99bb337467d4ce999be123c6744059890e0de402c90f89a8b35146a8846d08e2365a6a8cd451f9e11e46c94d4588d211dc2398d949a3b33e43d486ed0a224c64214850f0a1a12142438d1d09c20de407f80f92306079414085b70046085c15f4d1d99f21ea4376853f0a1e1434242847f09b60de407f918308be079421b85b699f3121423f878f0f461972675ccf919da33ac266857b08ce30ba66bc1cf084e144498c888719ad338e0538c4699bb0d2c66e8d5119d22b6e0bc814515b5335e3778adf0e02196a570c50d15c23c2c3448f1695c32b840538cd7028a311c75186891d59335e7e586891fed2b8676b86891dc12b6e5708adb07a22b72626c0a7181705146234b4198162c640958b409897029c0a28c4718962ccc58183d11619312e33e867f1f71311e1278c39a03e446256fd12d22420d3c8c1465b8cb6194c3d44887839e144498c84290a1a121423f872f0a521cb43cc878d0f3a19743779337187217448c1834b01be138c6a48d1d1a8a33cc66b8ce30cfe05e40a28ade89c7138c4438c4709da139c6264c47989613e462b488789fa221c2798c468467121c010801b002a040411953398922125c7f44c3b892e35222fccc3b0bf217fc2f88b828bf330ec5c485f918e130ee2fd86010bea2e0261cc1cf0a5210a4397872d0f3a121423f878d0cba198c16f8423084e42840e7851126324cdc37785d90d820e1c99c844296df2dbc61d8c390bee310261dc5f30bfa30ea5b7cb7316ea17bc5b7533b9c76133471b53398026003c08053378dde143c2868485090e136c1bc80ff01f2460c0f2828100464cd601e82bea66705ac2b35331809a112a2a6c73b0a994cbe1d3825ea65b1334995c04d08914ca63098280a64f133494f4425823610940ea40ad823200cc2108425249a462c056921d81324872992c04708914c4e082813b014e02fc3f39025255522b63aa874f06da1ab4874488f8222166c3fc888e8467008c87c8233070d065e0cb84f70d924c4c45688af11161f042cd867905a54c8e074819502211c36385870d09154c86007801b04454c7e162826ea63b420c83c8440a6371ec43d786d120bd469630c91a4a6330ff48b353178f12103432b82e8a62b1b743879167210e0db4202908d06c11a7e37286f902221a7c11f87c2a62713dc37c4f898dba3e22988c0bb02194c3e3068638a61b1c243a9530b8a1a4c2624e848aa60b173c9825307a3ba44b2982c60526071ef442d53018e1e0a0297fc2af03be12142888aaf05020b648b352fd8c1a18d297dc4850c6d4be62428538a5ef16748f052678052499a47cc4c711f1478624e91e0a3b347643e2524f8c7a18dc385924ea5eb1cbc2d1853b090a18d2979c53725e3184430784c125df12ec36252ed821202fa975c42906814ba63f28868a5cf022c43452e58e5e14da267c5c7099d4b8e3ec87d11032214c22585e70bba07e2970c1d903f14b7e41d8862a5bb48d430a52db8612025496cd025105516c62d885af0046118422f84991f8d4b5e24c9084a5ab126422f52d38c1a198a968c00900c54b3e8bf8134a59b0ef438b848aa59740b40fc52c98a2a187424552c78a2a144c95952c58a2a122a961c57f02e60134266854b11124b063f29276a507042c94151478936451a95fc2c304d54af6161826ca5770ebc13852b9859a409a8ebc16d009a029c8eb52b78e2a10243a85037859a40dc8e052b5894e1322959c5bd0b861b12820c2cd03b20a4c8209026a563011c0148471235247ac93352af8052010493387c5204a49e2956c47d08794aae0b6911ea507010494152a98b9e191a953c4cd18611ffe41d87fea54b11ec86352a386a607d2950c6d90b954a7e09e816f0a96))) (q (q (ReplayFast.packedGroup 6 0x82e105823281e7121c077c0f301de008a105c06b0e5a14b4397806f0a1e1444286848508fe082c221827925fe46d41c2837f18161e7404f818903a1082e396872f0a22121423f8015007a082c37782e115be09f4108911b057d0b8616d82e1057e459c14042798b9607942d7820b84f219743308211041509e63488789057e199c14082e122cd01be02c850f090e046408b8037016201bc221843d00e230cc01181e504661cbc39685ca846701dc02c85110a7e0ed427081b90f66432c346901680df143c02c8119022e02c401b811d00d601dc2888529098228fc3d687a908224c6485786690d1a01640358d5106920b0403b83b50a1e046408b80b10a1a28dc119827900dd28fe24386ed0e8a3c2c8c58022946f01dc1da8059023201ac288850d090a13846a882c10692432c35b8c0b082219a42e581df05020a14037cc4b19fa33e4662406b80ee01642438351069a0d3c3598d51146e00dc011806b00e201bc029843d0a52196c66b8ea2946f0d441a5883706d60de40928058906f057c261803b01c516b6020883701250b7e16f82e1070d01de03b905900b101de02c83ab0e5a1b54369853f1682057c03b4389854a2af21a4c2df05c2408a119cc3300de3b5a03bc511090a467c21d8443002a01dc092837d22ce44b4105c28105b60afa02cc20b092e082c2d682ef0712016424285110466057c296852b06920b041709167233e0afc55e8281002a110c37086d3219610440de8ae1146e278451880bb1d850d2610585ad05de0e2402c86af08fe1214288823302be143c80b821122ce0d24333837d06f6027c2ec80b1117e2af465f420b8b5a0bbc1c480590d5e11fc24285110466057c09c850f0a1a28fc10582c1202e08448b383490cce0df41bd809f0bb2136c029847b08b928fe2d682ef071201642428511046614b4295919f057e0a8c51f901704fa138400a90fe947f0b7c17091670502005422186d32196196c0de8427147628fc12d85eb142930ce24391968b5b0e24119815f0a5a14ac28685ad186610a416d86910f5e08448968015088532fe0af850d092e12447568f171dc23fdc22bc17908ad2b068109025158130ce6488e351d3a3b547dc8f031f7600b40bc82ad186532462488c47891e38f2355c4911b6516b61c480590a2208cc0af852d0272143436983b509c2405c1608ce90b5a3a747dc8f031f760ab461d45ad8a1a1444119815f0a5a016436983b50712138480b82c1092233a2270c21126321eb21dac4290d221eca1c4c0590d661aac28882330a5a143c9598b4086b31a349874349877e4c640e9423d86ae3d8a02cc4850466057c295850d1a4e354416d84e11e16016414082b3050a14b4295815f02722d0428684e10582143c2888ccf047a3224959423d8a1e144411e8c93256508f62868ce90b72143c288823d197e4aca11ec24f02f2311c3ee800b00060d2405380ab01521ff44098c8f19223724099918303f607e41d883b50b5a0e241ac823d0449333e5a082c10a1a336c66784911daa3ee46718f02999f143c2888ccf2565336e5a08cdb0b72124474a8ce51cf9336e5a085b919b6124477b8ebd19cb00bc1ab808f0fb220646724cdb96820b0461d8cdb005a2d041608c3b19b616e4286808f0fb220642488f6f19cf0d5c672c24303f9336e28785110a1a339c9594c3b849e311c3ee8003110f1f4c04744e18de21bac2718cf719b6347c65c8ce51a8e05e41508457805a30ca105cdbf1bb239bc6718df080b3349c6a882db046612147858281057e082c288852d0a1e01640de90cb19d646d210bcdab014e36a207dc4971a39016624285110466057c6938f0b0502354416d82bf0416085c07d81d3084e0b7c160852b0272143c28691b506f2016444384e10e02138c6a484971969016624390f9087a143402c8f6708ae1c042718c3a9f9703e40114ea394de287c2f58a728417349c6a882db046612147858281057e14b40af8ea30a56082c01e822095c314345708cf89ecf324c6478cbf19c63222105c20b08853c2e1a781e523053b5e0ef803504413a8e8578363073e432a443c0350a1e121c23f8053117e43e405880f9110e460a6a8cacf15bd349e28882330a5a08448b393190f5a0db43804cfb891e398261bc5d108c530ce9138143185f20043eb808e959f121423f8acb8dde1bb43334abf8dc60d9213cc279055a2af615082a71ecd09e6674827585460a6c70d4233846614342438abd159609d4203827923b6062213acacb157a08cc55f80fb8a1a121c6938189070a03ec07b8adf04ea008a565c2330a1a12148ee828104fe0d3c0f282e103120e148c18abf8e5a130429f4abd8466121400a8abd23ba0a0255ec01504662af416d9306957b2afc55e92f526692afe2868233002a2afc0c4838506f22b1c8c185af08fe143c2888485159e198416d92b3042e2b2a567c2170d1a1a44565cacb006e027a565ccfb03a92b1e39686df0a7d2afe205840722592af6348868d26692aee5638abb15962af42758abe959713cc2768c3695772b1c6178abb0a0630ca563cacf1aa22b1c27f8aca9aa314142808c56959f13a427784f1159d349e1bf840b15bd33ce17b822920f933ae1b58700987f12447194b6f809a025a443c5d1201d08ce443853f098208ca5b3c57b094517e62fc8b6e9683121459ec68d0c69) (ReplayFast.packedGroup 6 0x238a1a0c48921e20d020cbc08d1dfe0a5467a8cf1011a3bfc742814b01a2007c0088017003a230c46288cb26a6065c46984a511ca1b74299934d033a3bc40af836306ce0e6c1cf82150dfd12964618391011a0f2c46890c31e7241fc20288e72206231c466876101d20fd616188a6832f4d4c0a588c511960d4c208839311ae0fd43ec87d7108a20340cb83ee87eb0044047802f092e3be49078f2087271b8c06c90ae832f1c741cc84110a32231406888c31d0a121c25886cd0a6e15c486981c101663bc40d080e902e63c7c252859d11b2445c792855506561ba436b90e88297065c0a5815d1e39052e0cb814b26d1065e0cb84c3032e1b8c06890af072604e40ea81cb0a5e167c2d1816b0fee43a41fa81430f4a3c921fac7a51dd1065e09c80d1090e004400e80dd0a7a1b74867819707270e4c09e81431d910e4e75f814f1de1065e09c84870a7a14e400e801101ba072c2cf85a3019e1fdc8748197028643cc7924197a1e63ba2068c0d1011a4d8a068d365269e034406b848707ea37ac700819707260fd40cb8deb269e034406b8487076605344688e5d21ea14f21c9c1c50a7206b60a68e5c832f4d947008deb1b7239449a780d101ae0e742438483122623140d681c3038a240c4878539122e05e472e858d1cbe146c732856b0f361e24452891d1236398c1c9819687eb0a549a780d126a2052448388c507ea028404e832d064a01ec48d89050bfe24421fad35102924d3c06888c501ae121c0e28539122e0fd49af851b1d650fd69a88149269e03444628119013e0bbc0e1890f035a240c1fa9365120e0c94482838f038a245c196891b0f02107c426888b090e035c29c817926d212342cd536989223f929b3c6dd06c14d969b29367027a4d429b3d365027e37aa9b2d34f01ae00440c580d1118a027403d843ca6c7389c40dc4911f2505c640d81710f854d864848489090602347428eff059a09a47918907065a198a0d6d34f01a206b4462535fa69e03449aed0f5076624329adc08d1d3605e47cf5359880a41fa9a9c4951e393d360468f331e9a3a6a92fd25f011d3d3609e816d12053a367a68e8d02de3ad27a6c17902da3d329a7c39d011a4d3c6e98e271bd64d4c1b186ad076605141e0890d036e23429abc1791cbd4d560d488a4a6a74d3c6f58dd3135e0e740918e0101e204ec0b6816112054d3e9a7935189223c429a7c08d06a6040c9a784911db54d3e01680a7028602f43f39021092204d41d98f92935f36e428fc4911d4d147614591e28a37146c28e851f135d146e489851b123d24c62a1854712614d3646d80228f371e1c873478f874a1e3c3cd516f874606e48b750538616414c047534b8dea2a129a4c23705d51d1e3a381810ad54d1e81d9345809a441c8d4534386fa136a9a0d05b20c6022299fc7e51111459614d9164a67b05b4098533b83b240ca99bc241053a0c32988c109262102a605480e902614cd60ec8270a6670a6c751531188f2019a983d1c5058e4b9297ac2c324c64b9696c8308a5171cec94546158c2a4c2a8eac13b23a91ee60ec83090f7220b2945d28b01254b561d98270a58301348d44841814e1f243fe8841017a04bc0c983ea82e301240b88090a2af003c8ab528b8fc6227c324527d803610d422f526988e2173c693885b113e1912921c02b24d1463e8c78d26a44f00d493a51fd90ba1f9404948a18c8e209e41388a0a3bb014c22f51db8b5e17523f4c0650fd202f28ecd1eb00c9465e153835717254146023847120a247ac8d4517b9006446e4128270a1ff0ecc0a68134a197094c04c8340a13f0b342d64441806e1102807c39d01ae04927c5c1dd23453d9e34484a29e030acc8fe4ec3809a4094429924301253a8e20b830c9aa34cb402692c110b935260a9808e9a8f214c812804d2656024426593329a4f011c2254d1f8b7a170c68ed1830a6d33f60ef827a99f303d484f4b8f8b2611d40858b8f09451a76286859d25c912e628688aa896b12e434e84b499ef0e2c98840ed81da1cf21c6c38d0df133ae02a927c823f0e9c08f4ce9892235aa671c5910945336e28684990ac9335e0a48ac0999f008400a80e0997f00e48bd8222989712447f44c33a30a2e9697384a2973f1a2c2514b9b808246125ccc4911c0d2e3e9738066971b0e8c2174b8781ea13725bac37d06da049a5b8c04724752d06007928a95e7413c1354af1865210c2570c03901c22b7e0108220959f00dc2214abf82f2447a55ec15914bb0a9c04746c989fa1b2437c4a3f89ba4b5426d4a3780fe11f232dd1b50871138652a8a67078a297221cc03d08850f6e1ef83e507a62f5a13ac275076a2bbc1e28af2876b09d41e483cf171d0e265c38b750bc62dc21a4c2b5261d0b8602091d900c509e614a82ad1e0109d65788b8d07b62e6a119c29505420ab47c5420b84160e2413a420b84160ab414b8e2084172af471e40f3a67638ca03bc077174a2e641e28b9e80ef01dc5cd83d1171d01de1e583dd171901be078818880d7035c55f405980d601dc02c8485041614a426080f3087201bc1b983a323061ecc3d6865124e101be10580f3087201dc29484c3098201bc03580590a2212140928385230649c432d823281e7082c26184c10a5201bc03b805904f2432c2138125070a3c2c07942798416130403b85290a222b3c119c4e115bd)) (q (ReplayFast.packedGroup 6 0xe5419480d1039e0cb404c818b0022110c37180d90f121cf40b388730f6614640bc8da71a9a353c2cc823f22f912de0c580d111de241c1ca81bf037a06a44b0895b07ee249405480e9083e212c42488a90fea1a7c0968966882b08ec046881b05320a446258285032e12447b54197803e00440cb44138b8e18da1dbc29905223f149188f64859708ec28f808d076e0b2c145881a876f004400b80d105de017404f808705de017404f849108f63f3a1d8c54706b50da6004800100910d06047802f092e12447f48f6b11623f3a165d1e31035043e0d481b1121d02ae02480ab0766043a112c2ef013d05f684c812d8dae1cf2087c08d103502ae04787d12042002c09a40a98eb21de43bf896912ce1b7492d404b811a0ecc7994049844a241c06888ef0a3e0d4c096817d02c203644af80a926a2023c3e8804b009102a61ca8397127e259c36b905e809740840544049811e1f64412804b120e059428c816101661f448128049021a4aac087404b85960edc13540498fe622d404787d120421f5402486cd061d012625b86a50d421a8c35380ab0092012c3dd417d825a0894483805d011e06f40df81a912b6258449283f702fa1f6441283cb04e105f606888ef01d20e440c587d1204a147c02e835312d243d44ac8345061e33d418888c105920b0c1b4907d100e05f42c08f10862333d40c58d7b022202643f88f050f86012c931412d844a241c06888ef00ba023c3ea87d10a3e023468b8d151dfe2b047cf831112b60e441a0895907620f2c4b48413031606a449280e9025a1eec02088e6882702347998165033a14cc4b04341811a3bfc243848321863ce42b58925037e05b47994311811a3bfc3eb880d0fb2211428f805d06a6121c20881bd07260fbc79981650e3a05b48ad8536844b017404787d9108a147c1a98489011a0c44112841106520adc10a83411f0e0fbc452871d058e18d47d1868d222a10c47d290a503923a02112c413121e0c44112808d064e24141a08f5b056a3e1c20c82f706063e94484891b0d1a0b9a1a0c51f011e089418883410dcd104e1888225011e1f64412851f011a146c373841325aa3d6a209c3270fa240943ec851f00ba03441a9808d042a0ad441e8d171a2a3e1c44588a5082a105c20988431e660b9c7d181a911e2249c8e2903901d2239e088804b20552296422883309120c2c90983ee9117147c02e808d058e3e8c421894513320be44cd868d214a17dc4ce4843890e023420b84191e664d547d2483d8fb22114412851f00ba0d4c2438483107a064479b81a9037e0ecc2b583eb04d6430c74f8987114a444c7e4483d8fb2209495e46e78fb220940468eff1df20ad495e8f048a371f6441288330fa2147c046883d042a0ad437386690a363bfc782903305863c8c185868d08323c9228dc7d9104a1f44560851b1f3e4afc7e1483d9df22b047bb46e78a3e1f443ec8845104a0d4c244808d0c6a1c7437383ed0582146c1368efe8dcf1f6442284890c6a1c741a9851f0fa20fbc87a8327011a222c28d8eff1df20ad478282c312820c0c4ba451b95820ecc7cf431180ba004404682bd05760c9c10a832906260cb428d83110f12110a310c1a903090c4624184890a3e023c3ec88250a361b9c421866325760344243831111ce062c0b080d90a6e431448986ff0c42335441e899e8c4323ec47e8621120133560c590c52192064c49b86211269244e4c188f3032624aa473c05d10e60ecc445c98b128617cc4c44873890e3bc40df815f0a6e1b8c1b1839f1e121ecc792484384e209b416683b31e450c46008831102cd20f64cc89831336188437f4829873e0d8a373c08d0dcd1e6e0d481bf0ad51e2606c85350e6f04a439b473d873e1c0228dc9050a36246237fc08d1f420ecc7904225811e0d4c3ec881903f608940f489070b72004437f831106cd1bfe2dc80110dc6110a2cdc39f0dae0d82112c1e90912023415e805d011e1f6440c835303f616e415b832d0c6a1b741b381f500220c4428d4049844a0104024902b021d08963dd80a90156089228dc5f31235113629780dc86830ecc047911b0fb10c4606c8442861f05241d9808f07da08ae42187d6832f171c10f414ba1b2247202ec19701a2023402e8cd51d36336414a83b311962344193851b119101762cd814b118a034446181970022005c046830f214e0e4c46888d707620d041428327010223246c5839500ba009c020808f0fa240844298ac1015208ac1238f86845723540468d151a2e0bbc188832b119a23841148369107a20a4439822b0e7a237c22688d908aa3e3a1a0d0a711a2007c008808d11960a9c15082ad07aa3d6c7c38fa111ca0d043168331043d0c3e469830f11960f841e388e521ea2342187c0d111a6166c0468d151a2e0c3c16083271192146c17b88d11f0e0f2c19f88e50c621b9e24b8fa0864f1224046839b04120adc15e8361064e1b8436e8634861f0a142cd814b01a2004400b808d119a1b9c6c5808104120c3c15b46e7804e2304047459b894a065a28dc8c3072a023486190a721ea3ce483f840511ce234c4729103118e23343b080e919e512960688487011a0ecc46890c3214e43d479c907f080a239c46988e52206231c46686e7094a1d840bc82cd1a96340c6a688a51a850d06244863911c218dc1a086dd041e0e6438088c90bfa) (q (ReplayFast.packedGroup 6 0x614243859d122e14ec0ce890f030a121c2418ac50f3e1e342b240a98152043e24880ab892a3f92054c0910152241c02580490a3e0344243808d0156044429d853d04521b8c481911d06c502ae008801d227102a619380a9050a02ac008801701a2021c048805d0092052c48d8905003a00b4017810f01ba2b3c10a8ed0821f10dc2f9891881530a140688091002200740558027005a44e46bb40918096012402e80a902c2059406c8091004e00bc11f810f04f203440a58165011a166c15e82b71eb63dec3978329076603b43d590c3218a244a13cc215225d043e6bd810f1df108fe6bf8f2d021f0854567409181520a141b4804902ca012c28f805d01a20d4c046808f0fa24094048816b021e0284194823f0b3a03b4475871d1de20c3c799423f9d1a3bc493b8f1e821f3d440b68f248153012c04680a9021e0a5415683b71f4a1a4c7d0410f8152012c024851f02ca08fc08789590592256c1e5827912d10b263ce87a701d9043e06884832186429c79c9131021d08fe7a88f25047e05b44ac8f39124902a60258049011a02a487a81650222256413cc165047e1cbc24b86fe847f02347d283b31e49044614a82ad1f4a1cbc7d040a981520124076c48702c2059406c85368153122402480a90c72012c28f816501da0e64853823f022224941148f251de216740bec1731e3d0446088822902f908fe0c284010b3a10ba114ce8d02da16747a8417d926e24ec49586230dfd03b60248165091202a431c805d01a203b42ce8621021e0444746892d07c224ea088c08d04f1043e477892512b63a340c98ef081db012c24b90088097012402e8759214a05f4087805d00920344088817d0eb24294046804b030e418487a9317045203b44b389bd12ee23fc4c6819d04d23cca114c08d12b6260c4b7899704d23ccc2cb8f9281db1dfc4b083c7130d012e02e804901a204440be8759214a023405083210b56012c87a8533120e2474487890d12121d9c13489211dfe43147a6404b8eb216ac4d090c3218a0eec11f853101da267447f898d0326012a076c7590b52155486290c30a82028419083330dca254c07687731202263c864804b80963bc2076c38f11ea260c4b78995132643041a283f904524a24076423fa1aa24720bec759214a0e643ac8431085e0cd420186e902fa08fc86889d513a21d8c4ec423fa1de246a0bed0bb21c904463ac8af10222052e19680a082231d64852810f82fa3c240a580a98a660592024c05d047e02a41938905037e06f4024817d21260cb48564049831608fc054805d064e24140df894b037a25140d483f701a223b41c8892301d20a1428f804902221efc42682d3021e05e4248888e821f023477f8cf11af60c448f187dd0fa60d02024c05d047e02a41938905035206f44a283f7124606fc4a580d111da0a140468027009202ac77f40a9821e02a4107c39b0dc2083c1b0410f847e017449f8905037e06f40d482c88153125c1a4810f00ba0344244808d037e06f40d483b1068e257447782cb124a25844ad9101015218dc6d280491f410d1e02e8489096e0ccc1a34349821e0174244891122020d1e31b8c4a844b0ccc31b41db8d1e0d22087c225082a08fc046810f120a241c1fd829508ee3e4a087c225082a043c11f805d091202340df81bd09a2076c77f8d8b004e02ac1db82a7055a0ccc7ad90f11f41076e14a895b12c2249406888ef0a3e121c24183f7015201246bd81790766368c4ac90c30ad501261c880e90a3e009c020808f009202ac3e8834703b633d481287c31092498c16944d1837a06fc49f82c9928a0a5449184870906023477f935b078e15ac8618942844b1054087823f03160174068808d050a0c9c48288ed124606fc0de80e9044a3bfc6c5802701550896193805d09a2250428f82250592146c196809e8a37034447689450722252c4a7817d094234a4696907c89a30c4c04f4415821e11940688011002e021c19383b180ba026404683b1037e0edc48343b18736017404c805b01a210540de84b711de0b2c4ad892512c202a41c893230fe21fe445b88af076225641e589690dba0d8c06c895f0e7a1b244b343b1811a430c1e0896b0e0a0ec225bc08d076f0a541db441581a202340e78907214e3bb4486890904d20ede1508f86821f119411f805d0352043c482841501320c9c48384b705160eda20ac23f00ba06a4482841504120c9412e441580ba06a40d98917047e2414087808d120e105425b83331f26128448d44b7811a3e1c17990e31211105614a890687f70174244808d1b160a2c14c82911b2236946c2833321e10b2e48381bd03520fdc4ad423f847e0b2c02e8415096d08fe165805d0a3608fc268832906260fec1fb83f3035224221fdc10f125a0fec4b7451b859601743ac84d106520cb40be81bf121e246c3be90a5123908fe165823f09a312447da423f859601740688329065a0e3c268891b11fa146c0df81a9047e24da1c7c395071e23d2268c05d0652026416584d08b331b5c38044d18bfe17cc2fe85e7025a062c48e89c5133a26a44e681a9083e11f422a8939109610dc22289b510e213444d6451b872a062c48d899b0352107c49b859b1096212407489cf11521fd434f423f80ba0b2c20a84b706520cb40be8215047e26e42f989ba847f0174165851f082a12dc10a82b501d2) (ReplayFast.packedGroup 6 0x52e1ec899881db02a4244809b0c76258c0ce88dd009242944e280ed133202840a589b9038a027c47d850509e613f44d289b3135601f4297894d0b4a0bf42aa8e410ece27220a5c19d214a271402488dd09ee13fc2758503135626944d988fb01ea01ec80740ed833a42944e2804911ba0654218409b8152237400f801101da26640a589c50592088c10f804905a6065404d42c98152258c13cc08d041506560e481c304f226e2095c91912fe0044046801d038606c447d80db126a02dc0958eb8829702a44b1819d003e004404690a50446082a076c0a912c6067400f801101da2714852822302960bf4831894c81db02a44b188dd011a03b43be877f0ece270c4dc89c9014206cc86190b3037e24d44c48973123209a4179812b1df503b60548963033a237400b8483011a390407682fd06020bcc4a689c312e6440411782e7134a0b8c32984ef09f60df422f89b3221626aa054c0a9033a23740ca899915e2445485381c9038624644c489b911f60f3c4bf8049214a0c3a0cac0a9033a06544bf90a5064e2714164894c832b0f140ca42c9811a0aec0da89c30c62271c1e58773131239040bb82f712e506d6181877d1c8106b62fe89c4815302a44e388dd065a270c192894d0bfa27140ce819281532374192894d065a270c0ce8489011a1c7431a85fd138a429405482bc833b23740da819d1312430c0d690f505920ca4196823f0f550b2604682ba835b06744c4808d12c6429c843899907c2271a0cec8dd036a0b244cc81ad0596258c00f801106220cbc10f822903390c4646e81b5059226640d682cb12c6007c008808d0416087c169809e8597023416541ad859226640da88dd011a06b4165c32905750b2616482ca861f140c4e242d38736012446e807d00f2269447d85050b322712164c1b511ba023416489c3065a0aea164c1b511ba023415e80a9059204b44e242c9811a0aec19285fd129909e628188fa836b1d64244808d04f2270c31a8637210e1cbc4c482c9138a08943c38797133227244dc830f05a6062c046908713121c1c1f888dd036e06a447d89350722151c1ad88bb0f82107c18183c5036a2534104897e8593023424482790c6a421c4c4872f11ba0b244cc830f079224640df81b7137223ec2818049078a25fa187c16505a70f2448c42c9811a122413c8635210e262431b88dd06521e7c3c680a1139226e446e84870906070c0de81b111f6246449a856b0a0604ac2a38f1e84f3237434980a104f20b244c482d3133206f43ce891907ae271a169c3cb138e18c4165c3c712c50b2646e808d2186429c84387ad1332271c0df83e3123109e63d187951332271c11f83cb131108fe046907f07820db4356870084530e649b342258f320e9487341b5878a25fc36e859b138a0f141e4897f123201241b38f8901b223ec27e89aa824f4474093419587ba0652093c0f1024d06b64bf83cd12c506761ea89c6832f0f841e38195938e43d44c441938da21bea0bbc08d26b105d62068754829702347aa82b912c5044600f8011214a418c11040ed811a39947d28299201102a600f8011011a088c1108325057502460bf81812439012e2e38222809302341a980491c4e36e46f5804b012204e41d980a905de0b0c068883f07d60fb420884190e3a3994076812d0f5a1ecc86190b312d903b602480a900960d4c0488139011a389c6f583b31b720b0c068883f07d6105c70081bf094902a604680491c4e37ac1d980911c6e02a473290a501da044486190f5134104464c1898d1e5e1d9c3bf86dd1322261c299909a81db02340248e271bd60ecc0258db9214e256419484a48153012471b808d1c4e37ac1d980910272012c6dc83530912120c05483eb107e034416082cd1cc61a4433190c3130610a43c6879301d90346827826e81531d640248e37011a389c6f583b3009636e46598cb701a21044054814b022205d41f981770329052e193808d0092389c6f583b31b7205b40c9814b032b25b479c8926832702340248e271bd60ecc0488db90912120c16082cd1cc61a44331833f21861d0c310892a822303440248cb7196602347138db91bd6012c1d9875901520c9c71b80910912120c700817502220b3473186912376198c0d490c30e864d5c495411191e204441c888bb0f82107a0bac0491bd636e40468e2702970c4c2524111811a25b486183c11e7225e4382892702f20d6a054c08d11de25641c8907f1e721014492895502da05d44534091809601246f58db9011a389c6598cb701a2024448388e90152247c04683b3064e243448290c3214e41fc79c83951242243c20289030ec224240b6817507e902a604880491bd602349ae8e26812302440248deb090e051409f814d1ba638048378e5c812302440248deb01a2004400e8145029a374c2268e5c812301246f58db9011a389c04880a90eb2429409f814d0766380472e82271cbe05e43d290a7036a24aa054c091009237ac732813f029a38042d18e5c812301246f584870a7606b202ed2852381012e024808d1c4e0a5c7308049011a389c1448e37050a012c1478e14809701246f58db9011a389c24484a5032e171c1124049a6a2052402e80d10092012c04888e901523c947788111032606544878917214e1e4c48680a1063a4d82088c0a90092024406888e900963c94778890326a6))))) (q (q (q (ReplayFast.packedGroup 6 0x46aa0fdc35703f51a9e2bf86a69107173c33586468d4f13340b786a7027e220444187fd1076254c0984271852e09c24cacc9519260e1a4c9cca1193e0e1a4c8c0351259263e1478e2293130a3c64f48178fda205a2c7c58f0aea38124c1c6851cf125fe2bf932692f31ac487049778852168c0ea497382920574760415582aa3b724b7d06d17750e8e1d1812292db12f405780dc92d70e246208c3d0bd62dca2eec5dd2661068620d8595034125a60a481531de9259e020926692c71644285496184a600d40ef91a111f5257e1c0836f024525765a881f31721254e003923a928b0dbc4a2494da60217924a5c4fd09f22eea4a2c36d05d9250e262853d0e5249ba478c1d925a90fae286815f07d521ae242853c815b046447880ac8f9f00cc04c87ce821b21ac0864115822a471a2a6c1790a9924ee5bc8b7d0ed62daa49cc173209524de2018662926b407413740e186a20382496c34b069e086a40fc619103d249e12292e0924b0b6c896492382162232490c2db22b9247e2ce91b084e30ecc138800b025d246639c91690ece1db45424913866e10a434a4909869a0d3c141490582ba24060a48f1291ff1b8494e48fd80a611821c7c099071d23ee129922691eb19a486548f1a2824522446c041111923be74181431cf923ae010801501c5239e0ac815d1dd51f3e0af87ce91bb014c1c748c18dd61bb43d840f183aa03c40e848bb8daa416245bc7df10764cb245ac119211522be16e8745032922a6141912122c5229e2bf8704914b15fc8a240d187660342447c15f0a7d222e0f0802281c30d2c07048738bee2caa438c2370bb5187630e827c90df165c25141478212051c05f486d8b3e143444e484d87664c7a425c6f10dda15a2424c1df0505186e3c682e8823b00d408e861a908b0ffc216484388323d2241fc7fd10dd20f608581051db5206e3d384308d93041c3644807901a20c23fdca6715321fe620187548e5b1cb430a47178e2e0f02268c4d10d891fd62e984628fe704fc310c3b30c411fc60a291aa8f874b440fa47c183c216da3dfc3b302651e8e39685368f33167429b47938e921c6a3c4c3b304dd1d1e5688c7109e63162351c5cf0d450e36338838c8e7b211c73b470784aa09341c34705899a1a9a37fd1db18791ba62c18f528dcf12c428346e58b26128a35bc03504aa1ada369ca7900f62b22366c4a500451a9635286248d9305440d246b786ba086a353c16f0a951a96186855710591a8e16286468433054c0ac8ec6840f086410346a1852a0a9c7ac469f890a18e2332c15d02b23b2a32fc2a7052a3d72329c613056218da321c6ef08c5188e31a84850a6d18860b7813281ef03dc0788d948c3709540404135a21e04d22f2c28123f609f22d8c223262a18ea285c6f50a151666240863a8ac71b841b0455d8de203f41c3453186b607d21dbc099076d14960188ce68a3f1adc2d8451b82824a321edc1410ff5065e365819680bb0b3402e43b587b60ed2088d055022114162d0874689ff009c6a444fb80524c4a1c4c5e5071101662d1805880ab01548ff44ef893630da269c6131e01134630d927080d70e7403544b781ea442a252c6f11f8d122636986fc889b120431c442fa03e04da20fca9d14da1dcc54f441585b2408a1fdd18d04390fe6160908c87ef044c06d43f5a19a1972041d18b01050fce04692c887e316bc80943ed8a1a0fae2cf853887c711d48c243bb88f642421dbc3b7010646bc04243b780a2013c81189d301110ec62bf84cd0a950e560199136871f00d4814438d8b9e2a421b4c593020e067a1adc81510410326064802286a7149424543498c2618da1a3c04124ed0d1642886c48683186413f4327859a285a190c9e709e629da18fc55d0ea50c762dc843a862300ec8c9430f8a1a167c24e8d4686034b9c98842fd8e1a1cd2169c61304f90b2e01b847b08790b2625384d884d311a48d441ad88e246a20cec29d011d065e27980eb071a21b426941958cca120432f414b80ae46f2095c0f5024503b616d91a481af1b8c06b929c81531224241808d0ac60b9a04dc489090623740ce80a912c6026c07689c5025625341978333063226644e1863712e61df40a582691312430c4e4866321ea190c4e386232019052e07689c501362374095894d065e266419989c30efa1224054863712c606740468e31055a3e9a095c0a912c60674244808d0256052c0ca8637032e38c41558fa6832f0a441498e76832b02a404d896311ba0cd40cb8998829704ac0548011003e08ec10f809b12c6067446e8489011a052c7af8e97240618dc7c08321059a25ca095c0ed138a026c054896311ba04ac4e1833513321d9c4e490c3078e2622095c1ad01db02a44b1819d0912007c00890a5044603b44e186370256271c11286d121ce26641d4894d212a052c3b590b11391052e0468f7f1ebe0a6470f412b8152258c07689c30c46122431b801f00220674852822320c6225c4a68999212a1ddc7bf40ed833a42944bf809b0152258c46e83350295026e054819d0912026c31d80ed03262712076c0ed12fe02a44b188dd025626e405081bf07ca2462095c19d0152258c00f801101da088c0ca82c90912026c31b88dd0efe1d944cc89c921860c7c4c4897304d202840de812a859339047bd829d1cc90656076897f0152258c46e80a1032a) (ReplayFast.packedGroup 6 0x3cda7a6c7630ed61d746144c7d8eee31f2799c77d0ece3cca79bc7630eb63092799c77318f53cbe3ad876518390c5e18b83a110893cb65d18bc50ec22f1a792d2e501252b761618add24c53c8e0b9888c9e3f11bc0238b711e3b47ac8c24f01877611ec029851f16153bfe8c18942876348ec8fb83b09dd31cbc92a4ecb88ce354275cc6110902014c1658b5b094e1172759d02520713a5e978848a9cf712646c8c05308be0fc40424d0789860faa682c5a12361332e2dc91b8998f453c9854b0b8776473416545b5804e023a11ac2350b6a17623e7c4c30f9d1b5626691f926550e2e36a92b486870e2c05d8342961305240ac8e7a876b2cd45988765164109d613a83b516122bf41e38afe96130f641e68b0896032c2c5804cc39986331c60d876b18d1331e3b487811855330e3be877b0ec6307a2bbc577200a15d47f64cbb8eb629aa65ac919151115de2bb85811fc9329e80590071fce16348014b0b879a0f9458545b78c1e16da651c38106de04925add2b307752d6628691e1221a211a5a8c6792072156697484a28a9f15642a7848a94e7171c01e821e86b31cbc1ac4a2182922656150808e895b12b407c80b093271b5487442fb9452287417d8a1691bb11ec46e4989892e00924bdc48f004925461ab83b312f52526019904491db0d3c1a58039044122e6974926284b31834985407388ea00a408485ac804b3c040128ecb00e6124474b804104b23c843e38813048a10ac01588b906ee0dd41b5837906960d444c981d9131207d41ab899484b322e474b804106ee0dd41b5834d0696124447682e30d86341412c8d070586498c3f18833048e1a245ad8b59079a0c22476cee9193522e674b8041069a134c48482c101261f7c7508eb900823c82361c37706d6012c55a82b504c101ce012807319763ae2039c02514e601cc248837706d607a412d847b0d860de426e86b30e02328c12188b91b2201ec4a88949196a13cc47648b988f61b0c1bc84dd0d660dac380834f06a223245108a2b004601c44ef84f3196901ce539847b0d860de426e86b306d61c0436083770bb210ac04c8491194e32d45a8807300fe22e44e94b5199861bd45a88ccb0d262a442f58a2899872a4c51585cf0bce331c3478a9496a3178c2fe8a2694e700945a88491198610ac04c86c10d660ddc1b588d51d0217646538a6f0b9e331c3478a710bc61c045394b51a12207a41bb836b04b6124465182430d122d44661c47319692d461bb837506d60de45b9862f1dfe2d44143899299771b041bb85c7242248c455a88b100fa01cc83c85d913a6238c46f85df0135323e1428eff1e392ad61a7834b0b8e08824cacc8f106e32ea012c03b007a00dc012837706ea0dac1bc834d06963c7c2488cc31912326c64783571d6611d408481250b5a2ad4160890913260ecc4ca4f2188ee411a484c61312113c7e01b8e96903b20741844f1d9e3a341c1488d0e9e3b0a741458d049b0b44b44c9442b88563612780c49119853be62ec8666992f44a42514adda5b20c12215cadd192e105c1778f0106ea0dac21580a11df218c43448a669e0b01049314f0195ba325c78082ef06ea0dac2158417014228d2780cadd050a3bfc150837706ea0dac1bc828913253bfe1a7834d26510da609d83689df70ddc1ba834f069a09ec140861905d53be61a6834b1deb293c52d83d114d53bb61ee83cb17b53a7e40a81f495bb2b746c2c4911d3d324e0ec81fb806207ea492c34f069a249256ecc971b0a0ddc1ba836b06f23afc6498183092232244c9816d1dda32ec1a683b3027e24ac5048add1b22431c0b04eed892232240b6837506d60de475f83771326060c1a6809d07662822775c03b01c3130c0704ee9856a012a768c03708793b2e2488c889d9318349844ec1856a2642025c34f0696012a75fc34f069a0ac4994499184a6264264bc491192d3ae62488c9a9d67124465a4cbb891a32ea74fc48f1985324e2488c929d2f124463f4e81869e0d448e44da7962a0f445844da380a6274a6c8c06d00ea43e26c5c9f513e60f144fb451b814e146a6c2c491194535fe06e839d01c535ee92787310c79353e23a916c80cf09140334d4d892e390a6a5c497196535262d985d69a87098c8ed8435043d34b62468e169a5312342478e689a2f123c70d4d1588fe14f2681c5c7062133d623290c699e711f486348658f0a21e443247bb83b21eea65bc693196d33c639782b50b8e1a4c31e4ce7892a3db266cc4911ab533562478e0697db0d5c5f64cb78e5e18f20d6c04703591e6628687989967124c7294c9f892e312e24a8ff0987b460c2ce85370f5e12ec3a086c4986f12446ac4b7d892212346b34b6b8d261a7a595c48f1ad52b4624a8d988f77029c1d987bb10424cd2562c28f11e12a7e015824520a109ce0058272913711c4023824523b246a244cc4911c9909b63238899113640fc41d921f04d927663fe91d493ab123c7f1497f88da25fa4e9c03721f127362dd8a8c8c4304fc1d9917b0c41272624889b8936b12444da49c7a2fe46aa4e2d03f23a122263498652900b201444449c3891a391a4dcc4951fa126d624a8f40936711b492c49ad904a1f6404748a1914247424d5c5f303e926962409244933f47442e788a0933b1af43994999806205441ab80bc932f03d426f4953828a0ecc0ec828f22f6)) (q (ReplayFast.packedGroup 6 0xa5c17642ab8c3e009465642999df6343a13dc2ed04f60a6430f8ebf004a34441478d0885330bb413d8d39091e34241558cac84f7255469c848f1a720bb4142834f069a00f4496831b195a09ec14c8d1092ab0bb414289910d850bb64bd82ed19591ae6166899e85db25ec6688c7f1a32344433486b916360b347598d0911420dd44c4837705da173c4aa8d229d673b048604d199a321ae258dc97b18fe1ae46688c83195a2c6c6848da31a3234426d1d241203a482258dc97b195a1ae458d8d199d7e430258dc6b918fe25ec6688cad1a3226241bb83751a220bb41668a2f007a2c6a68cc2b5218109a6026826898ff26245aec97b1a791ae64bd8d19131234f435c823b0cd20ddc1ba82eb19a20b1c7928041009a320c691895519591ae64bd8b4b0d722d741238c8296c310641854b5d93121ae45ae8b4a96bf01347594b5da1561a5a4a4c34b06a2252235cc6b9169725ec68c46b992f61ae2484c2c71e491ae64c48697131234f41bb83750d72344417589088d73262435c86b306ee0dd41b58265058a0b945a58b5f0c5e2d742ef870116c12c6e199892c931326244e9c97b19a1262633490b918fe322458d82c31312274c80f8d2293a742e463f8c8916360ddc1ba82ef04ca0b8c161895580a6125c69c89d3077618bc4aa4b1ba17231fc644897b1636344404690bb1b46348a85dc669203f013479290ab218132264bd8cac98ff42e43348c7f004a407c58d8cd1048e322263fd0b90cd231fa85cd0bb218242e469c50c1892e34e26c2c97b19d932260208f2498ff0ddc1ba836b069e0de41a6849718fe322402082471e4a0b041618d84a177187c34780251a3127164e2882ca157187c012834f069608ec1218d09006a42ac10d50b9891e32b2513ca2b144e177c512501f804a320a58dc34f069a0b048968cd105863442530ca59078a2982572c5c3203d157e2af91708c032a14543875b1511021602880848bff18045768b1b0bfe2cc2300c60115ca17ec57546018c0217f458c50b388061d4a856cf731cb20a447cd4b7f806a2dfa828c50f01612dfe1268b7ea02b20cc99b415582aa3b1a7a5cd5f048a383a597c60d0c752ca63b889fe95d32ba45978b2c95d32ca457385df15d12ca62f585f71651371638690a899fb2804501875b13fd1d7e3b8875f167129f64fd89ff0bee27ba509ce3d051238b240dc1c71035283624385388a8b3d4c374857b1e95150e67e85451426150c50645458a8a151c53e4ca793f215de2bb8ca696771d9459d4b2596462c943ad8b268feb015c24d87f496ff077410f496992d22dfa1f4cdc507d20f5c5ce4dc5978a0f4c6094cfd951229dc2a48a0e98df0abc67e4b8591fa117424d843497071bac37687a892d7124473345ed81ae48421c4c5ed12d60e242f48601170917b64b5838918ea17b45c44b7f9be204fc703497392e62dfc6e2814d1ba92dfe0a290de92e705644b94b2f965e178457640d596fe40546388b8318dd032606a80c8828f00a425981469cf739ec828509b8c2e122a84ac02b21270914836508b8dea31d2840d32b1f92132c24291e0a0fb0a1431243b18afe0ec27e3c04d1f8d41ee37d90550da218d2778cfc103290d0616d83409d0b1c3c98a873285bf0b7c84648818e221d3a417c4cd0afa141a3e1c22f05d5196e8da865b0d8a1b8c111453f8b461cbc29f417d9d1a3bc40be8e8483fb00ac416882f10263a843e141f78c2609fa002c1fd000a07da41fc7190bc9200e3f98803104a23c2382c2cd11050ec60b7846d0e0a0ec44408007107d41c6356908097f32fe41e28c1c8a2f1afc35d8516924f00ac4934c6da6360cfa5c1c5e717052dfe5bf8c6d1702177c5c24c6d8bee17ac6364b7f8bfa178c2f78b7ea0db05e41705061a20e482a80fd2c7251d402e25f84c7249d2f7e96392fa97af05fc0c08706938300ec959843e936f100421649b1a48e407c55f4975a68a413249ed2df094502fe0538145017d24ce1a5839b070d0f9e3b58c6a87ab0f9c1ea8bd6926324c44e089b10a9224ca498c931136e151449e45778a82402c2bb494197be25d44a082f5129d25d617f82f112e92f7e4b2893f05f225521ecc3c707c20f645ef4f339e6e41c47998c26a0a3014c23d803723ca021484283f111f93c0601b8f00a06b00ac1209034a09f00dc23d8053010d3e3e1238f8e9e6f1ce479b4f2f8ece3cba361c03d0d851ba60c586e89f430a1c99d4ab58b7e3e82367c03d1569012e01e804a86871b3c1a150458a264a5a436c18110d903e607c929899ff10ac67f4d39804a34e2816c03121712306460907a9083054442047e980521fa2815c711091540a63de87cc80d31f7c123806896e311bc5b8500f88da4d1a806c16d1119226e015889aa0131b7c264500790be3d9a801c1790af61b527f1c68509453f260268743093a3f1e331865d058217349174fa7a20e4cc27d2c18103953e8e3a287ae80c700ac12080629f4307842dbc5d10b6d34361208d0c9f3f00ac9658cdc9f1f1a245c74f898d7e172a7c3c4810c693e06032902d124d3dfe35f86af09913dee82a905d23713dde0ef894c9247009c49149d993b21f727b2c6f513d53d7e31692a09ebb441c9954883a58245ac4414f5b8ae63d560bc86d4881b195c20687509ea3102c0374f4d9e6641c463ecf3318f93cde7a690711e66) (ReplayFast.packedGroup 6 0x42478f87c51186381481282591c1240ec6d6513fa35645fc42651398b8e18f289bc4911bf544ae24684911c0524963448925083244aa6fec4911bf944c624e8920903b0b141208287103921e610f821d03c21b8c362483190f220c2896cf1f1ca144a6309828286cb1b8c1cd8364a24308c4850486f8d0a21ba88dd1cf2121444e37190ae8dbf1b7c8af40c58ec21d9c54d40c1818a000c060510fa56e09647e04849908a212415d47878f0e0ba22fcc38920ae17e2815d17120561d4a81ac46b2069443623b8f66a2072a342fb8a94976f090c6c346d582f215f436a4bb5892e12447dd4b53976e2ed42f08b5284ef09dc17350f9845e198287ac37122a143c603e832f04c143be72a84971fed3df62468f7ca1d30dcc1bf842c866b0cd488a4d09804a3422872c1b7010d0ff638783fc8cbf197c70e828f1c5d438e7d485cf1f790ff61fe83bc8f571bac37687aaa1c3438416382c51d31438674e82cd1f090e7e1b8839ea1bf0b9c20284d2a1b305cc36a40ad929202b21cbc13d072d2136144884c85db1a441764b8580a62e121eac3e107a931f63b58c7ca1130eac844445f8936117a30dc4030c351eee14787ba815b02640564c7d8cd231f25acc59d16b12586157896092c711cc4b145258536149286ac1791259434e1fe8398863f103c18f493787fe24da172c3ff05c9419e1b790668d670dac35990e8a1a30a2c7c842718ffa40fc13850cda20e41322d6c0270b59432e2488e4ea1931bbc1bf83830dda0b8c33350b78e5218e284dc00b03e9402612389548df3491c3ff932c872f002c810933c8427145484d42038406084c01140eb81d60e5c27990b70df115e63748fe50af23f9a6d3c0370a264244804843c961f369c1e283dd161d045e08c8117006e479c21e50c589561322860c50d098212ec1a2499d8d62267285dc59f116942e620d86c8a157094c044501d9da60a2c76a46658d0a39020a8c66502a6055c0a88dd48cbb08dc850865c979740745e58bbd0ec62eea80fc2a11c812f2e3b4877b179540765e18bc70eca2ee280dca3d142a0be45174fe386f617641fa4bb199ee10fa578c435241a08822d9c5d90bb616cc3a6849d0cc52aa629a91ee86071044334830305f519963328dc702b6380a4c9caa909f2140c5d8479188f61762191c3a1064610b23a8c4890c791c46286853a8c9f007400880da881b0e944c94075866a100c3c890b5073242fc03a87130e22103432a848a881b0cd43c8869880eb0cd42018791073242d488a8af1038610b41b783710f1e3f8c3a98211081a1d4431882270c5e193c328804b00ea0adc14180150c5e194401080db203501d611386ed2462027c03a82210042468c80dc97315d13f8e19a87910d350e661cc842c846f197411b8662868b0fcc1a24fcb846a008a7d0d12f20de467c80d4f4d8a221c3429e4f1d98c2318c3b98c189df712446bc4eef8e9e466a277c4ef0b953afe5438a850ee6299228fc2cb097613041dd805308f600dc23f84870a22116c740851f0d893ace23985911ecd39ee82a905d088520be37a882e8f730a7416187b888b71bc4377845a8b630acc2d84ddf88f230b26c2cf1d0359346614e899e98d731a46358773183d3446347930e9a1f460c8a54d059d424c4267bd2c71d91337e286859d16b214da647c4450b9e476c63a4c8387320e841104b4f86c20e6c1cc8b4e98ff1b741b14c2d848200ac4aa406788ee019a5eec37b06da09825c0c41905360c2a0a3c0a7028d0c76258831c934b0ac44d288aa96e700dc73d4b1ba5e2486a551c94d0c7110be0bc842f157d2a8661c8abe931308bc4c482608fb71f6c66e4a11848e4c42504c7dd0ffa04ca2d8c61309a6077c2e3803d0b61267e3398247260d264623692a693130db4175497b975245d45b9445f80ae174c22f426d858a09b23edc7db0125207640e8fa092ab010466e87db207125460778122925b377c2488eee924b16347f148df96b612fc16548358076110c8228ae4905318342d385ab0daf1274346913e8d831e1c98645e3874a43a21edc40322e10d0e1a1883519ed0e7e1c0826086f31b5c41443518dae0e7c1b240ff81fe3f2a1a7c4a7147d0d3644090db0c710bb62148d048557029c1ed40e196960bb4063c97b069a3224155803700961acc1bb836b069e0d2c1a890c70986038489792a501c601ec03890a10e02178c063434d806e32241a6834b12f6337c1bc8d391d7e3b046888d090d823a044a88cec8d833afc6888ec11a120a440ec86b306d61c0466f802d19a20d341a58d230d8220446c2835703f60ecc0fa85f717b91b0602681d9005a1ed40538cec86f3125c64442ed96960bb42158cd1190633fc04e837706ea0dac1bc8ced030605b4360825f1a12091450246c1869a28240258a110d8634e43358d3d124a0ecc68845e391c2237c2f188e285db0bb4644834b06a220dc496837906d60494359870100960ddc12f86c1124a25ec6418cd11a12337c6958d11048a0764148810908f23e7c55085ef15451b064bd837706d6097c02586c10d6634f46418cd11a1209146d18d111d7e34e42e5866b0b762e02496c6c321810bb6644897b05571254698429992f6320a13dcf371e9a30b2025c2ed050a0a6413d82ab0096323a155c2ab053334e414c82a305d90a66496827b05da0a1414c492d9a72))) (q (q (ReplayFast.packedGroup 6 0x258c08181070102026413442178922085c3448db2842f11a4222821704d2164c2518867106612448d78db2842f12446d98243042e12446dd829b09221b9c6de825910da02346d5907f056e36c438ac3b312b1085e3558243092211a42228dbb1b82173c49e80371b7a1434683859f1b520a6c1ab8031042e1a742218dc30d3239ec8ed908a842f370425884c106ce085c6e186990b222fd210bcda90e5e3ba438a81390fde085c0614b878ce21a2471f487f892236e238ac833113e1ef418686450c12104439c86f30f5909e62468278896f12742b784850ccd09e6248846904f21c542478d6b1cd236fc25b86710d0a39d473b87831cde20e68018df08f07211c89b816b09963d7482544b7892236fc0268469088a20fc737850d096e39d424e88390946219c42f887f204a214c6a3904b2656167c2ce816b099609a473b856f0dea1ce420d8782907316442c98e7704d21a4404c8838896f12446df804d107e39bc2868469088a173c960885b10ba20ec44f87e510c6191c322904b09460b0439c816b0ae216442c985691cee09a48e18099085212dc5c38c6d159e14dc35f8f5e84f312446238491091e39a42488715091e35ac3448eff2086082c13c8619261639bc41f804d1b7d410e24882430d121b9c737849d0a1a44d471691931b7d1b9e234857b107e133425180090002218442f88631026214c42b81f9088e16e42ef86e7159d3bfe2488469091e39d467dd3471b7d24f6234857b127a26ca38ac49119f51b6604c90ba85a70ecc4c541e58c1a1a3c16d82b10ca60b4c68883590db208d40f28714886741fc219469f8e5e168c34f8b8325e618e239fc4bb25661cfc3d487af1de3109c38048398852168c8988743057a4c6c97547538b8616f477f4715811a0b6c1a090431de1108634782db056220e41a0833d046a1084214881f032a127438a8752a4df0f8c70a5267814e0514061525b891a39aa92cc48f1ce949562468dbaa3eb47d44a650bb82be02b485d40c186ae05640605245811a09623a5d137108e057c4b6817f09b90ee63a583b8a47b168c3978a77059213642878536a45f133453c43b987721c6a913c6e30991487e2478dbea37f1274026902510a6024c82582c102d619848df91868daf183436b521d891a38e22acd2770b0615625dbc247176d484e2c084a2a41f24f48d451ff8dea295a8fdc67123d5324e14985bb192547e62c981fb83f621a440786c8a3ef051461c49d9a09a05b44ec51eb8b9e24928f1c85f10dd478691e87cca3b300c402687baa39b47349184fcd86ae324c2f991ca8cfb19f43388fcca3ab0a6c1ab91ca9873013461c51d1827e05b4504d04d076628228e7c44519e54736222847ca39305b41d9813f0265401e93b8583204a401a8e3c0471e421f1c4098926a37b090c4338833266546c6015816d048a0b828d7c243266546ae3448a28a24f42a406f4eb58b0e15d475a4213893a084a453c8a71d9641346f74385870a0dfc0c19126a34b16a44f351a19b5e3b2c70c48a79b7a229c6d5519b8b2e160c7394e7f820a39fa8c8d2e924154636306921aa30311f44f246c9882e1b228bec997010145d620b841b1c81453e01887ba973f209c8c846e5973e018a0fdc4670dc9002e00581fa981712746059124a08712743868df69bfb217c2514dfb86ae03025cfd2e7173d37de24e8adb19ab410c2454c9986ae242a61bc2b10c7109a61348dfc973300dc129887891731a4c34e88b9163710dc58d4925809a45f245cc6930dff1bfc8484879856a48442e384bb25e218ec394887884d3249445c849104d2380466a84691b5a1a3c8958b99125a37e4801808d04b238125ccc4690c1a44ac8c0892d2006381424e930b1f923f1c8618e0b0d0a262a134c491006e32647048dad0b9e09a4338846910b6217441d889f0fca218c247912b0c8e453c2518e0705820ac4309922d1c0247cc2c88f0b134a382a492cb99186d22e6248848f1c0e46346fd868908d224947008dad009a20fc7028fc91c1616c475988b91bf124966fd8df704864634306868908d245d48cd808d1b5a0134700883f1c0a4c2c7e48e03124a382a8cdcdf722ea37ec12186891bf236b48c9c04d25e946367048dfb08d24d1c6d65181876624b28bfc961066d45f616691a684db0a24136517b851e4702898c743226145d6153829b1bf545c67799180a2db324c2f081f4935726ac649516b846a199a61ccc392449458e161824e972308ec002483f88ce15ec49e923a849f0ecc0bc824f0fba1ff481f883f026d2d365c8807d1699457e144886110be40fc8129033001240e28aec46517613f26306868d1f91452e1618289076624d4905483f801609aa140c83f05010f0638c83c0a06b1f2440991ca938f21341d989c69547184c5514b99891e2e648a590351bfa12442358dad24862a7c3e28e0910a6183434793251d86127470284cd1c01163e2c78e02a06f0a3c81b515b851e324a8a5c48f2296016c9118b98a2a316e4188514f9bf24ae46d6514b892237da8a0c2cd00e544de28692f6a06b124466a9137228244ac6fe846b00b6124481a82411d42218c8a58e090d12183405184a3229e382c3468359145245d490d514f8b2238028a5cc2d1b59452614d914588320c328a0d137225637f4023805b014612446fb85c7225e371c0908e0107c6) (ReplayFast.packedGroup 6 0x229e10b92430f8a409418f885309222dc455f8dea863f085c23492430f8a214c99284cb1d42218c248831f10fe2dc424686e71b7a36ec89b8dc28fcf11a410b805b088a11f412292328f6f027c50f46e78d0a338a353c685242510ce134886f1ced0e363468e64863f085c54f84911b81085e246821684f328dc83183211509085e13c849108d2111410b8d671aca11f418f838d1ada10cc6b482591f9200446b78e7b0dea26a2219c21709220c7c6b284692006355a1c6c49108d2173c33892c1201e24f4492883b1abe35a46ae88630a1a128c4d285911add0c7e10b827d8922354a10bc279042e1a9c18f849108d210cc71c827d1cd61a3c1c686851cda3f2473390031bd912de7bf8442871b1834026849108d220fc7338fc9093a39b476185911bf909f62488469088a173c33892c1124a216c41d8e29113e218c32382b10c26128c160827d0b22164c11a8e6d04d21a4c04c838c886700dc248831f197a013430f802508d21a24121900f107e229c7358e671c5218347e4808d1cda2ec467b85910dea3acc221886710be218c258905d0f7a409442b85070c12412c81384cb0b9a05ac16084b70a9e294c03e8b7a863f187c012849108d2111437387e70c1a079434789570d0a10cc13485930f6e09647e4849d1bea38c47e3816d07660f0c3a48987063e24aa3dbc469088a10cc1348d510dce1f9c30f802503ca01342488e2b1bde49e43ee87fd239110ce37387e712ae1a14222861f004a0794248846901321edc4dd82591f9221b46fa84331c6126ee01b868f198239cc39789390852168c7d183b68f6f255c34286e7088a124423485410af6133480187b71be9255e37387e70d1e1834222861f004a01342488469107e255c13485930946217c8128ec3209a12746f74957806e1a3c04c8a7111c2096466089391cf6466473949398e5e46342d189ba8fcf1b9c30f8025092211a422287e70cd219c43428cc91cf224e413485931aa239c42ce869d0982130c9788ddb24360d9c21b835717d124e639780990d3e10a42d182b1116a1ebc3d98ddb078604b41ab8a4d14b20f2c52747e78dce124423484450fce09a42c984a310be4094429904d258237ca3f3c04d107e00dc3f3861f004a124423480991a0e167c49c8e7b14a639e481b895694a716449a5495788d2187c0128939092211142e792c110b6217441d889f0fca218c32386452096128c160873902d616448998ddd1c6212041ab82b1245a47cc11a836714a524e6349872f0d3a29c45c18b1a8fcf12442348445093e39c466085cf2582249442d8e2b113e191c158861311560b048f98f0b24591b9e24884690dce19c434486851c7e39047e48e3b20063792373c04d0922111441f86e7006e1f9c13489391c76064412c493988d2164c3f7d1bd09451f9e026883f09221f9c71d82591a0e02346f28dcd229e38823f3c60d009a20fc24884690486229c3f387ef04b2341c0468dcb056e38c41ab829b083247cc5a789568fdf090c7398eb310ce20cc8a447e78d1a3f24397918d0b4638ac2e1805920de14dc6eb8367086e2fb2373c49108d2111401b86e704d2164c251886710be20cc42992c1235e38fa373c04d107e124423486e70d3239ec3f385910dea128c630885f0b3e409471d90391ce11f9e73c900f1c811b9e026883f092211a439785a30dce38fc73882431a0e1a7438888a71bb612c409c8e2f00620a6c1ab8df31e4a029c160903501861f7442a87e720964cac3da816b0996075c2b4821122511b9e2d1872f2582403c42a8e3b0f92341c34e87111b9a12c409c803106ae030c0538de48d4f124472e8279042e1a9c37384450fde09a433886690c3e00942488e6303ca389c62389390fba1ff43f98dea8fdf124472e84910d4e19c43428e630cd209e430f80250dce026465c8e650e5e463421485a30b8616f43d9905f23064164044c089086e14da373c689092238da353c217009a09e423484450d4e1b9c34787ef04d21564623c60d092211a472f8fc9093a399476191e28fdf1b9c2488e5d0d1e0264470849104b2397c3478469013229c402684910fde29e665c861f004a15c42c08e650e5e46344ddc5c30b7a10dc68e46e7809a124423484451c6e090c45386e704d2156445c8e5c8dcf124471b8e5d0486229c24886e71173397c9228e268dcf090c45384910dce389a453c28723251b9e026849108d21b9c3f7c4a310be40949128dea8dcf15c42c08e650d1a1cbc8c680590a6e170c837843706ce2fb46e946a7842e09e430f8025092211a42228e630b9e4b049a3892510b6217441d8e37113e1f9443186470c8a412c25182c10a8e1a9c134886f1cba32e472f88b91cc91a9e72e8099006e389c72f82b10c2648b468391f3046a374c1b3835714a5085e13c849108d2111443f82171b761b9c33886851b82370c3978cdf1b7a15ec26687b704d21a9c6d547b7813248f2373c2790c3e009424884450fde183434781e51b620a3c373809904d2164c3db8dbd04b225944dd83290b3a266c20d8dc28f6f11a42c984a310be1edc81284910a82229a373c491006e1114470930b1b7a20fc26686e7007e29e411d917c8fdf00dc2488c8d0c3e009423484451b82173c49e8dbd1172370c2c886f50946219c42f88630f7a214c42b91890c1246a42dc823b007e2b3c89784b11b52)) (q (ReplayFast.packedGroup 6 0x21bc73085930ce2483a437c4690b8e2e6447d91fb194120e66648b991ce91fc624783f908d211ac41c87f1127920e62358b87107120fe0b68df083f7123c1fc821708d60c3c0c5842b088a32346e08dbf24d636a46dc81fb12ae36ca0fdc5930cf207ea41cc3f9042e11ac1878e751c7e49ac6ed91f91cc511ae2358839107e123c1878e6f1d96398241fc48f08d20fe441c878308d60c3c73b886f10be40948268df0907311ac90f45598986460c96e848a8a0f14bc908446b842e49b423586850d120fe4283821688d7085c936830f08d211ac026855907f2085c41c883f24d6375a41fc30f08d211ac0268559107227646f74839861e062c23580a108d20fe43c1825922ea151e21888d288d7085c936821707f249ac1fc821708d61a2434285079c82171c223446b861e0fe4234846b1b7a160c2518869101e36cc6d486c91b7111ae0c582591b5602846d4813b02c223121fccd2907f249542348217091a39ac2e78671268e11ac492921d1ace38a42e388fa87f334a492a804d061e11a410b848d0a0e38e48038e671f9239b4437885f204a409c90583f889ef11f40518a7088cf1d24459430f891e119c02684f7088a09a4234883f061e151c41c8e6f093a14342cf8d071a8e37643e283e31cc10c3e10b844504d213dc1878469107e119c9368d6b1cc200f404c88391cde167c3c18e771cf6294a41cc21709ee0c3c93684691cc220e4233483f9a52151e18784f70a0f49b410b4467842e13dc187926d1b7d111e346918c861f123c187438da33e00f422187c125dd0c3e2a38447009a13dc2228269004a0e34233830f1c7a1a2441f8e6f093a14342cf87831a8e39dc42f8eb2861f119c223804d0a8e13dc2228269042e48c42838ca50c8e3904373868510be20fc1878e3a8a0f119c02684f70d1220fc283885f1d66229c6668fc91981229e10b89bb2462467c27b844504d2191c739849d0a1a0d146fa914b1c61191e34689388a0f13dc2228269042e409442990272096482c99582c102d6132c84691871c550e360128547088e085c8cf84f7088a09a47308e371972183491885c7137611a428387df204a20ec42f932b26623d9c2e6831f071a132c8c186c51cbe461c394874904b23ce438d438d8d4e0e3453c4507842e409c90582c1211a389a223c48f1b72119c2a384f7088a09a410b8dbf0b8e48442d885071b7a15ec6d98f6710be218c4298857088d141e6d882590b3e21b45ac8dab20fe370c1d98591130d111e2588467088a1504266857b0592111c28385df0dea314c2d18dc28a8f11a427b9255091a38e472e8d29009a1a2441f8e67042e3f2473685b11d66464471443f987f238a227bc64724b2191c22284f704d10cee489833a89ef123c51b81ad013219c42e78469042e11146df92c1124a216c41d8e2d0f7a218c47d82af094616e48ed88a71cc2462421b84f714e906b624786710b9e11a410b8d6b1b7e06b4492885d107638b4934918f0fca218c15787390582412c2518aaf02d6151c2b88481090a15ac7374a3788d2123c49eccfb1c79191e323893d1b8126ee25d9210927b332430f8025042e111492d893d12af2e64911493da4b6332430f8025042e38fc2e3921125e248dc1598e2f229637ca3f3ce211c6e45046e64647888a09a432387e70fe1229e01a80991a8629ba3f3c217056a187c0128445007a488c2e38d430132094c5cc86eb0fcd1fc633885cf08d2187c01282170b8e48443f88ca51b664bc44929237056638823f8c2172422171c33885cf08d2187c0129347191a4bc491b82b304da36c2323c44504d2085c9118445042e00d432382b51a86094c04c85c7099e04b43f3c5cf144e2a2c2fb8a928c8f487410b923108ca191a235c04708d6085c2e78671091a469c6dd82c1059a42347144647a68e4952308c50d1d2d004e0098ade8c1f1844962431f8c1e1f0213fc2c918a9085e24882171a2e111413f82690922085c18f864723423852323c44504fe09a42488217091a385c2348de11b5e41343c1902523c6387a18fc21709223874338844504fe09a42348e150b26128c42f8853258236ba13fc491042e123470b846904fe38746d786471ab60c7c33486851c3e3f2470c8c9d193624e470a90c71e3e37223a2c6a725d22afa323c491042e09fc70e848d1c2e327464d831f0cd21a243428e0f1c3e10ce39785a308521ebc3a2803712720eda18fc491042e36bc13f8e1d091a385c234831f1c321274286859f1f92351c70f885f0dce385218fc491042e36bc026883f1c2909fe2488217091a385c23485cf0ce236bc9609347124a215442d885d1076383c70687fd113e1f9443182b10c261914323904b09460b042a3827f1c320ebc6838dc90fe2378210bc49108d2111410b848f153e490c3e28ea1204a214c431932509960c7c825816b114e12343f38e751cde39a43c1918708651f9e24688a70fce085c92187c5204a0c7c81382c10f8e11a44298d270b9a204c24780250056091402d8491088a24f4306868f0cc2127473381e51c56076414791c703ea16e41ab83111bad24f610b924308d23a844318a9f092224f473c86e71cc524f610b9243153e12444538e71091a39ac3f387c5204a0c7c825816b08d2214c99284cb0d261674397908f0c7218d42dc8491042e123c54f8e750fce0a1415891c71c5d) (q (ReplayFast.packedGroup 6 0x1cbc02c84470a7616e409c81ed1ede339476f41ed835a210c36787d1011e000c0178c391ded050e02681ad0daa3dbc7f38f151dbe3fec01782430dea11b40538143006e1a1c04787d90fa21f5440c87bd0f6a1fac8e581ed0c151b560d688430d9e1f4436a802d02b2023a36acebd1dca11b436a48439e22115c76d46cf899a214c236932a8bbb3bdc9128f6e88cf16240c883ef084206b4222860d093a4c2c436850d0b3e12e4008801f20fe449415085dd056e48442e3923124d6467c5ac905d08ca180c421807d0d9e08841b1837106de442c171918708ce05ac1c6904b0b9a3e9a421d07f002e236c468811d11c6456421690bc8c073a0c74c8715109d177624e84b910da183483f930b0b3e0d64465895922b210644ad81b1222a10b48c38a0d06e2442a2c4c191035a16242ee86031d163cfc7a185b108da4cb48308f308c07177421081910b1202840d68445120248442e3926b0592111c82e85a9108610c410c8a6913ee298c532851d0c0613ac7c94901835a11147538eab2422171c266857f0592111c2d48a768bbb10842c480a1035a11142a3c60d261648445ac88430a8d16260c88421035a18342c48f2b05423a2c79f802f0bba01342368f31011a4c2c7a1932d10ba1f94912892c8b1306b4480897f1ede162474a497f92020644017829d128f06b44a38adf0fba1f4c047813d15d5251e7538eab12fe3a0a480c0a1032210840d6860d093a4c2c25c8ae70f6f0adc46547159d4e1bd47584191884206b47da846d03223cd438a8f630b6249ac74e8f851daa00b40ac8295011e1f4481288530f6e412c99684cb02d6461c7dc4715835a064479a83ef08423ed42368d1b01c211140f487151f721d4c76a81ad1e061be474e4753806e04640af896d098644bc26c87528f6f3ed4236885326563a7238ac60d093a4c2c43684b920fe3c0c7c282b70d421c520c8c1ad08423ed4236860d03224c2c7dc8d511d39044608889a887df10840d683ef1b1e11c4222860d24463d8c12e886f12021f144298fb508fa2dc44a3930b1f710fbe56e81e9035a11145b08d9704ba21bc23e846d0f6d08ae1ab808f04560fba5b0cadd03d21114120825d08fa11c43db4add835a2b748e68d82823f0e7c08f4add884206b4222860d15ba11f4911825d1ed63b3c437846f1e3e251c9858f6e969f34bc69586c495bb473c2104a7994f246e244ec181113929e638688f88af315fc2bc45e7842637da28dd25d21fd10860d684450bce146c7db8d310d1e10846cc8471188e3b745f4802715ba29e47b6824505c22d3c5b04c47835a146c2108d9917d229e47b692430f8e1f4c15381590b692fa60d6851b1ca52d867f781791e2510860d6851b1d5201347898fe508da10847f788b7916e4892210c51b035a29e47b685e71f6e394c2228ea91e262d847a0809908423e541488fe508da00bc347860d093a3b0c3e88b7b8292023a5b0c02f035a04f4826816d0fba1f4c3fe808f02660a1414883af06823e5253cc1ad0a36179c9368fb6920306b49218d8e8a37125428d45899e564b0c7b5451b8a36179c0708901088a16246818a790d1e2d3c0d684451a8a37a46b18e13212a39525a7c3110b7a00ec306849d15b619743a488f9255926f60bc8f028b13240430681ad14f21a3c7288de908da3d6c72a849d1f923f1c72d907b0b121bd44de8099150a238c2a749bd9bfe16ac0b689bd168a1584764451b892a240430681ad14f21a3c936851b1ba2384c6b1847124861f14761849d225a395228dd26d035a11146e88e130a3637fc04c84211c4a47646f4451b835a013428d8de895bf01340d69277209a3c52480c4950e950bf630691f30c6e18ec34682fc8bcf06b456f8add05de179c7f2846d12023e542d88f6d048600bc14e8f13035a052451087d90fa220cc5608a371fde3f247fa4901835a240428e4b4d8c1a171c90884d3056618dc31d870f0d1a47ba576c02f0bb92bae78892c31e292b9e14e828b1eb12b7e56e82ef092a179a56ec74b035a2a4a557c6f518822a5403e8b8895271254754428785860a1c7924a798bce1d2a41dd1ef242120c641c82431ab5145e28b848a8f0b1c243c587348be31e2c98645e7835a394c71a8e5108da2a4c2f38e250b62384c12185f11cb63f2472a8f5b1bd117c634384190e42162437a8a3710621e122f3c46d035a013493185e70fbe20ec2f84a31806e47cc1b38b4d146117c6996841914f11776121804d24c60b0c3ee87df102620ec9708f250be21772549c289053638942d88e1289a302347648cf70426144c2684a8ba11a389253cce5b1f9239522f3c04d24c60b0c56e87e30fbe20cc41d830b0bce4cc252cd0fb05c615a41be910a949f197431a4a378d0e4512512d25d23bd286e0d684451ac638947098245248600ac3e3881322a24b82421d17510863cd24c3c221046a035249ecaeb15ce17bc5764939945228942f78a2a90df21bc6c782431b05244e1e88a1a914f0a2414d8f5890df091c1228f629073091c7a547f1850e35723a5c1ad1b6d0fd61bd90a107e911ae6d882891b650fe61508b60861f0abc8bf4217929a14f20d6c491035907ee08c874a835b0c3c3f881fb042e111491181ac861f1fc4187818b08d60fe42158217088a33244ab925883f7123c3f883f9042e11a40fd804d08d60c3c0c5842b1072) (ReplayFast.packedGroup 6 0xadc050852506b210c48ba8a348c4318847b082891ead1886147829b1f050fd6292874a86d304a4001886706d23da47528e431e1a3e3479e9153005e023c3e8902123910da6001812904d20da4347849110ce18347088e231bce07641d9848d1c8e130c89786211c92127412c869d07ea242c83f898a86d304a4134800310ce214c2488db51c4639146e78de7076600c41ab816d1082202c1b4490b8d0a393a433c8671c220a547ab490189223842433c2a7131d214e70884911ed1210e2cb85931fbd205e2488db48fe70d5c8ff47bb891a3eb23cdc833146d1cfe1ac82b700b222aa367c4730dcd0ebe16083af03ed199615382a11d2510ce344866488431a3c15883411f82248219ec68f05b60ac419e4335854e0a847b0413586ae056409a412982520cd423d805309360b2c882851f2222117c22d84bb24c222ac210839b10da0adc21982e316b60dac0258b4b04b62502219c7290c1a0adc98786510e363ce483f89d726851086063822c866b04a401b8003084210cc7d48f691c86348c6928fcf034a173476c8fd91cf61a1c37a83ef06ae056420c8a5717fe2c1419a8be48867124421945cd888e1a3432385a30e5e170c39f843c8867187c0128ca9034a373c72284731c663844121860d05360d5c51882b7011a0964724857b1ece218443388131066001451b85b9088e393a210c129006e000c3478099018e115c1f784211ed234947e78ed908660d5c7ec8e7b23fd1086248868f08ae0fbc01b8ca91c22373c722843306ae39ec2108e4e82531734367847b00a60b2c1dd911108be170c25384c9025204641b5825b209d0e6e842904f04b60dc426d412987760b2c23d8053222216f424d845b0dbe129c22f8037025204641ca904f04b60dc41cd84db17624b1c3a4879b0c9d1b3e00186cf0e9726e472146cf8006149232ec4911951173600180c70b9a19747218003018e26e432ec47b0936116c11645cd818e1a3c001860d0b9a2b6c11685248c07059c4b988c48b9b126c292c48d0922391a278c58b21b1119e2388d6288af046489784c302be1f3c10780de84af095c107924b0885113e0ec828f06ae00c44d544218d0a1bd45ff43ef86ce1b8c2e18ace85a700c41ab8525102e030a0d2cd070ea5050e3b38b34826b426c061411580660452001c14324da06b40018de9026a12547894135835a000c6f48ef7054e00bc0a1868f0c1a04d48a9892d011e1f443eb880d1d06214c81281ad009a2b7c8259027093a14340b582c11d86211c3308f1b0b9a106c22784cb0ace15c40d284f11e2104d60d680031bd23bdc153802f02861a3c30681351d0646fc3e8808f02b2341c75e4003884206b40a1868f0c1a000c24e850d15b622ac16983ef1c2638946db828f14361b648e88dfe87df1834985850d093a22ac0a1868f15b606b417780e1088a05243508d07218e44bc26184650b7a170c1fa865d0d3a41fc3a4907b0d8a180c91a804d1d86132c3e88449011e215401787fd1eb2472479542d38c1a000c985850d093a22ac0d681430d1e0fbc0a486a105a605844628467120e242c189832925a6243c86183c512190b4e436907f05a50fbe7098dd11c4a47646db42d3a61600440d681490d4209bc04787d90fa21f5440c91bf0fd639f474a8e99014e3f34169426f805e00b47674003835a050c17780e1088a04d48a981e5000639547128dff0fe620043f0904d1b6d000e222814305de03840f281ad0d42000c0f6ce8b1d2a3aac74c802f185e1fca001c1ad00063dbc7a1802f128d04d60d681430d1e0bbc22280e103ca04d46f48ef71e2a3a0c35081ed1e221b3c3e2924312023bea0f6c1ad1d7a05640f6413585de03840d68445026a057c1378cd30ea633ca137c1ad04de395422b8e5084df01340d6844502921a840018f6f1f2e3f9c01781d908da023c97189fd1632026423e4135835a09bc6db8e951cfa3a640a486a1005e029c1d98135011d09be0d6804d04de01340d681490d42000c1f78f6f1dbe00bc3dd400398722b04001921884df384c6e8914f1c49050e0d6814304de37a2143c1df0566253431e426f8e9612740a181ad1c6a0a1c21084b91c4a36dc90582c30fba40fc421828904dd23be0a68de890870ebc1d984d31c491d2e0a181ad1caa0a1c3a5926b08411d2e0a181ad1ba236dc6f480a723ed0a1e14384208b1347bc893446786ce1b8c398853c850f0a1c0a1874a850f06b414381431c690a1e0a1804d035a384c7288de908da090c45b8e55093a3f2425c8e5b1c4a1a1c143419182e643520a1c14308ce16240c88421035a11144218ea71d5613347558ea72422171c164844720ba3ac438a857d083229ec60b81c918ad210e0c882a1084206442338143035a16c493583ef0a3a1b560ac81491d79115e23688b687df3e5c77e84571da5050e233858903220fbc21081ad088a050c6698cd11d2a00dc3a981ad1cfa090c14e802f1d0623bc053808f0fb21f5440c87eb23a9050e0c8846707de10842c486d512b206b422281431086240467a88b692b306b45738f6f15da3e5a0a1c1ad03221b5457383ef0842119c0a182b706b11b561f784210322162423382a10da9252681a882c8dab06b422286d502be2524421890119ea22dc69b8752916f013445b490182be252467787529087057c4a48d2f0ea51b560d681430b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa03cc245005e12547548f1319ba1f1c3e98b7a808712e403c40078006001c4808257000e12446f080151ab611dc1b48e0f04ba20e46d7809f0086232434682591c3e1d1470c4369802a001c2488d5b08ee327412b861f004a0da4812885f05aa386425786a71c3d0da600a80070922356c30f802504ae36bc020868f1bc248940498e1906ab0b042504043848e46aa003c0150006010c003830d89223582003c0150086124412b849b000e357c418868904ba355c14d81371ad2354c04f81791452281434687f71aca35bc381842084d7325c186413784b212e415b893e800f12440218015000e11cc6b2400780860054248861f004a095c6a98d571902126c1a08d5d03b20a3c1d982d51ad205e41aa82c104d6208c41288010fc604dc003809686ab355c30f802509360d046ae83b30d1e3204306866125a6174410883011256262c4c281850d0a191c6b7430189361834204926085ab1a3c30682590a1a116c250801d0b8616f40bb844d0e521e4a021c043092200ac12b8015000611dc1228db519ba3a8443182d51c66097404f8689119228a412c868d1c921a9c72742d58922010c00184771b6a09140158cdd0f8e204c12b861f004a00540f28e2310ce076449381f50b720d5c1888dce808711dc1b48257092200ac00a804304ba027c41c88c924c2144428782d5191a41b464a42d58056187c01284af2566165c89786a70b020c0443186e51d4201040bdc0671b7204246d4404386d2095c24880150085011622385c30b7a17348c1801124c1010e24d860d0d1e2b6c2a0807905de00ac30f80250c7e091425785970d4e218443187fd102640fc7508cdd1e42322c6438dab1b6200240038043008a0ecc09b817b051e07d4135835505a9165e6e1906d1be912be2a084470b8616f48c192610022173404e818521ae231c0b790f6860339046e68e3706021a9a1b4c4770922095c30f8025002a0da412e809f1072232493082590a22143c6608e3b1b7a4acc68684470f9a39cc419829b146d0da624d802b0c3e00943478341048a0da4020802b19ba1f1c3e28813204a024c16084a11c56076414781f51f3e0d5c2dc912f1bad0da66de8dab1b62116c25081d9051e0ecc2dc82c106d207e2250c45b04b2007424d860d15b64b4c33087490ba2170c226445b84b2007c00e849b0c1a2b6c31a87310e5216dc226c50d0d8a135425d84ae8813143c91c85c32451095e204825688431bd45154409892200542468d671b761024733802b08ee091417081791bd9102602084771e421f14750902510c6024c16086d71cba1b9c73643598af639721a0c68f12420ac41088340867b12547db433599ce384a12bc48d0922385a09fce510dea396a094c28f100501e621082b106b1005600a813f0252454a00ac33d00f204fc30f8409002a342419a8e12802b005403c840900a604a423d92a5089a44440b0836b0256095a226c13f00f2096419e801502524a9419a83ef02c232646e84409802a01e40298129059611ec95284bb22220584808825686d32bcc408433d825204fc8a98129027e3cac00a8079254a147c76383ef02c232649304079802a0b2c029847b2222129c24d845b08be0eec0948ef302ca095c45d908500f2028419e40798d1e031c2ff8ae500f2231212bc015093611ec22d805322220eec2de82cb006e04a48f2904f0142095c192832f018e344413a870f0dbd0c160b985830a9504fe248813f060a00546d78db908f64a9428f84731b520fbc930835712f904fe248813e866b005424d81290a1a0e1412c82cb07764a9426084bb0b7a054c0b086c50812231209fc01509360c141b484b904b2150419a861f004a04a4952844d02c211cc45c8deb076604fc0b68620889b126c286838504b20b2c1dd847b098212ec2de88d50d8a102605087290e921a3c688831325a50da600a836908ca126c8ee85d108b611cc182861f004a04a470a818509360b2c95284c11a1e0fbc6e98deb1d1a0d5c4944369825200541828185066a0da402982cb08f6147c25d911124c24044497818d11ed0da628f836924c10cd6248833486d311ec952816112210cd600a8305025224b423d92a50a3e05846e38e0124c211cc0a28910822b04541c3430586d200540948335091a187c012849b006e11ec204845b0ae2165c2c98ef31762401434683048813126c029803705960eec23d85bd2222116c77981650dbe2ec44628917014216ac41487250626344219ac48d06d2005409485a70dd2124472e847308f6268c19a4369825244aa19ed02f23590cd624d80530c1a00dc16583bb08f6122c2e1911109521324252901109b605941b8924c860b11ec0b2891b1222128448b40158252000c1b48015060a3da2155c58b020e0aaa182c0031f9e3cf47528e43005e0cd47d48243053a000c20b8153011e1f643eb8833101a28dc1828fd905821b5c7e9817311490cd60018d2303ca26e200ac00310a604a4134801500060cf419a829b1c650cf661f824309221a24722859308e6325c75140158c3e00941b480030d1e079416d82b1068248b400a8235103e065424e844d08123f042f8878d0d820cf419c807900fa10f41648abb138612547ed46219206066c486436986d204a400186210e963da47528fa91f1a3cf420b824305862714182474b80060da4310812904d2) (ReplayFast.packedGroup 6 0x498425483c10a8a100c40d83f70ac3084c47c43f789b615dc2a18f2713f1062607b860d03fa001c01c84d10c8e17cc054868d00962ad424d907f0312088c110863120d2027c8b081cb20d6174c117921111f2169433387130f25062601c802103ba0fda07bc0a9000e07f407b8bdd080e100410e809f029b18c42a240f7800e03dc30681fd0072134432385f301521a34025907f0d4e088c110863120d2418c00380f702d61a340a6809f03121e9493085610aa21882353c0211f1519861448e308c9f31ac7978c670ec2306a321c6f10c8517ce00388b10be5191e24d90c88be707f43278bdd01521a342f990a50c8d193e00385f306ba07f405180a90d1a10c4327820904c245c411781651de6423483f89f7078e27d2327c0a90d1a17cc85281fd0c8f05940518ef314f917fe2fb89fe8be707f42f98bdd000e00e426880a90d1a05942ff46219232107a2ffc0a3086241fc7798d8a8be7001c01c84d10152088400f81fd01461a340258007156a126c30690c90b56484447c821302ca3bcc65345f1a462001a075caad172a2f0c5d986cb01d5179e20c8c18815302a42eec8b1000d17364c585ef131910862108bf9181d108621083dd07a23012210cbd907962f82054c421000e02a42dbc0d924210d065338a690ec629b2054c1fd0152183424d8bdd000e12bc56d8039156a088400f83408153001c0fe84af0151165e49c91030bfa17cc54744af86ee12ba2bac23705c6198a2aeceed18020f1460945459dea29841e583dd149913460ef82b3044512be1b5826111d9108600388b109a2183424d840f000e10841ae835f03fa151404f860d242218d406b81cd03961e7c3c284ae8a8b07f42688bdd01463bcc293c9fd13f613ce2f989ee89a3001c210834b03fa02a2250c8e9123a13cc48a40a98936183456d8ab524220d0431a84bf085e02a4331445b873e116c130442183fa001c45886c3094105360a68420895f2114331440f881e102c33144a18936183456d8039156a48441dd83410c6a12fc00f864f085e088411b906a88b7406487c414d88b60534736445b82ba0524794442f8db64272210cb0f15fe2c1c1e58afc881324144778e5287b3171c00343d58e8616843d84397998641dc6308767183105360a68df4866b0cd449e436996420d565918763164d0cd619a85fd10e50cd659885f316590c0630185e682b7239c6ee815b1cd901de180807707aa2f9c1e68c0884f73cdc13d8f3318fa1dbc615430188220f6403b42d58aba33ac88841fda4da001a0fcced5028a3c0a0f2c0410fb504de38c83bc81a31064345826a80f306043a68568808b2e9479040439ea615d42a240158fbe3a847904007802a001c0228d831d2a0104021809f1c263d8c0018f6900f23bdc013849b14420a843e890250bba096425c87b68087011400380031ed201e477b8e13002a360c013849b0c3e342434780431d2a3d6435080410292023c3e8902501a20d542ee4079800e0cd4022c007002a000c0228d930056390c12281371f520a740f280791fa107960018007008a12547214137800e005400180451b2609140158d231c8612547e881e510ce01e67528d9308fa35148638cdd1db21f1c0ac8886808b011403c849b000e04dc14d828f1c6a010c7124137800e00540228d63048a00ac03c80071b6e37a465880151ac632b424d81f904ba38d409b8e55157e12bc3f1879b1cb507e66f48cb11ac632b424d804305aa389472a83b302f210bc17080a708ca431c6e841eda2ee023a022c02f00f2126c0038015054e0114437825d013e04dc46492610a22143c0f68149011e27bc3ec87d10a5a149c419881903fa28dc180868d088e2e0c39f85b9256607e4668839719fd0c067588ac11ff507f668d836883db35e46768cef1e064acc223912f1e363c4475e8a3708f20d5c0fe4045800e01e424d80150c1a0bbc34780e115b60b5402282a7005e09146b88d791b3605245609218808b005403c849b0c1a1a3c56d82ef01c20b540218007054e00bc2048149011e1f44250830120e641fc0f6845b008a0ecc06888d1058240ac96941eda04205240f68ac11f2e47247a143018936183456d84211192111c2de83008943005400380790936010c204860d0d1e2b6c17780e105aa0274022842120e60c9418c8d11261a4b4a204c4091af11086153802f0292023c3ec87d11032108422dce9915823e5a210c49b0c1a07641d980d125c207d416085b906ae4b4c8978edb1dca0f0c83d86f516d11026153802f1d063bf420488190f9a1f6466e808f08ca431c36a440983b24b840fa85b906ae44bc75e43699696363c78192b3029244bc0478fb51daa095e68287d480f3001c00a807910de09741b480071c6a0a6c00a8d63005632c47298cad1b6e027c4648a15056e37a412b814d1caa27bc1098cf702ce46e426388f90ba213421b4c01500f20974003886f013e2b44464802f092a34c46998ea91f6e3c4c51081490fa21f544f78ac11d42059c7f78cdd007645721a0ca790c6901e624d8007002a1834177868f01c22b6c03c8d63005609141a0828524060da467b808d051e38921b4c0071bd200546b18e5504ae36da1a0c00700f200546b182450056126c6db8e511bd211e466e87c7207e0d044788e2484af05e417084791ca101e6003801515a20a9c003807908f2)) (q (ReplayFast.packedGroup 6 0x111c19a837517ba0d2c398908703690d2e19a836d00720f642238703000e48045ee837501b6467c0bbc00700720b8c55a9183036a49841088177013e268446688c911a60bdc7204335800e0f6406d80392402111c306861f06fe0d2c1b583770096009465684af0d66098431a86d5078e14b419a437f800e0f6406d803905c6480455a837f04120f1c8cf9182878f001c159907f24c2027c46888d3078a233a1bfc00707b2036c159803920fe0b8c9008447233e06d60038039156a460c37d9261013e238c46888c911a606d41e588e10c62239206dc007007218341719201088e2ad424d86370c760e9c02592050022007c04f821f17ba4c3406d42e386fe126c30683830d6a2b6c56591670d1e134c17143ad9556252c5d643a98936014c321845f2046021a037cc6100de318a0a8c15107521ddc3be8a9a875329a43b78a6a874f4294831821c85eb28e417a8a4281ef3afc0a8877501ed0e8e74488e4870f45a448c8cb50efe2a721bccb2914010bc653f8a850bbe2a020e6d01b039a28a41788a4886bf2a5454c875b152d0d066328c630ec23062180ca6515061dac54442ff8ef61da454e41cd85fe0bd450b41cb848e07920d5cd41092233320cbc8d1119e0f444724039800e171c01c41898312065c1ef83d314b5065e51983c9146906264fa89f1078e27da067c3ff05c501be3ad8c648073177401c818900de033c301849b0e1a20ec003415b8682056c3be876b1539056e54a87671531033e01c816725fa07f403780cf20c641a401c8189000e056c06281cb032d056e0ad81ab13ee280410483dd13e506ae0ad89f714020f844f84197800e183431d9069041215120a8ca97152a1dcc53340cf83fa00e40c4860300de126c00380cf02a2416c0d5819722de07320cbc03902ce001c01c8189032e08741bc81cc832f001c01c8189056625cc4628197078249820a8c03902ce0542143ca19122628b20a8c151007206240378897039908de52f83d7153507364b98a7c8397195c84683c282a300e40b38007093607f401c818900de033c0a881d5039625cc0378189118a49842a885a482a310c40a8816913ee27bc4fd88c5035628041ee89f306f217fa0d5c6311b8a0872067c0cf031201bc82d8596819f033c0c4806f112e165a067c03902ce07f401c81890356126c003860d03aa072c97e80cf046e198c14390fa835705440b4852680df001c458806e823f43d41d1406f839a1a340fe849b0c1a01bc83583a717ba0ddc22d406f800e07f401c81890d1a073408f849b0c1a01bc21181ab219e1e3410e823706be198a037c03902ce001c0fe803903121a340e6811f156a126c30681ab0e560e1c0e8840f0d860c0403743878f2e165a08fc15102d227ec08f84f313f9073600388b10356126c306868d007207f41c381cd075a059c1d443ad8f1a109c11b826087530e1c0d5849b0c1a1a340c4800703aa072c3c582370752198a0e6c03902ce0e1c0d5868d031200e40fe849b000e18341d681d5039a433c3c6821d046e198c15990fa875b0e1c0d5868d0312126c003860d0f161e7c11b866303960ea65a681fd21f50e1e3468189007207f424d80070c1a05440b486c313f627f41c38bdd08b60ea42f789fe870f1a34293435f85660b8a16fc55d05ab301c5f183d11849077622f82d48357183459e419b892a38d20c0c4ad004505fe58b8b150eb62c4a07bc77b0f0230a2054cf1d0152319c3be8c1c81531ddc3ba876f183501563ae8775183d00e600380550bda02a43468055214a001c1ae835f03fa126c01c863121521c24386801f07f603dc45880db811a41a446590f301b503de0039101246100e601c80070b6e0152062c41f018a32ec5344039800e22c40fe80a90d1a17cc003805506ba062402b80390335015e0e689b703a900e61ae835f009600e455a860d01ee006400b805701ba098494d864724c2084c82440f78d1a012c55a849b0c1a190c07b817f05be060207bc49b0c86012c0e580f721a606a4362419b81521a342d2419793ea28041e589f68303066c0c0817f03520e1c36284d50fe906262ee818881ef126c26a851308c619442b74055800e22c402a40db9c82407c33040d3964a1d7c59d8b3680ab17cc054868d03fa001c06d805517ba034c0dc8ae120ba001c01c81fd00aa2f74110801f0152087493085f301b6034c0dc8ae109521834201868d222e06ac55a84d10c8e18c404f837d0096000c0cb851511f1034e0fe8055000e2f74054803909a2088410e8631003e49841e0809f0a8901562f980db0c1a07f4003803909a2191c054868d093641fc07b805520d2062406981d303ba088c00f82fc83bb1a34025863103b9034e00380d3242107760038ab50c1a484447c85a5035314543c9418983fa027a089c5810b1a25aa02ac0f70be6036c003803909a218340fe864701521a340258ab5000608741108b410c62008400f81dd24c2044c57084a9013e015488b842d06e20e940c48561032f065c2bb8600832f136c2bb854314ee2a14528819713cd062624d86510abe118a02ac1d320ba0eb41c380550b4903de2f980db000e00e4268907f015206a40d581a70d1a00e424d814d044632fc00f85450e1a2aa206dc60d03fa001c01c84d10c8e02a4346804b156a03dc0c4837d17ba0874110809f0c62008400f88eb01b6) (ReplayFast.packedGroup 6 0x2f7494840cf969a49b441d86bb0e12419c2ec80ce813718c418b90b5116642a41bf4079803e0882038c00700e216c4908923120ba00f493683d90c3e000c0088049002e01e491182590a5e421c0ca809b01b218c406b807d1195036684c8f0f1f220ecc2e64079800e49b403885b1093a000c00892112462417401e83d90c3e012400b80d90c62035c1b5807d02ba05dc03c88ca82ef00f40ae801f21e6088c3a490a882bb00f424e82fc81b349b4306883b0d761c247f1857481af1274306821d2536087c36e90c9003e07843078cd4819b1abc35d873481030dcc1c1826080e3187c00180110092005c038903107b2001c30692112462020491187290a5214bc03e8335070e1bb41c686510cb242642454081800e01c4001801124624844911807d059216942bb82791fb612347e740799c824344727407187b2187c00180110092005c003860d00e218c410e8a73046a01e4394912f071a0dcc63f4079800e187c00180110092005c038863114e6007c1ec803d2536087485281fd05fa065419a86550b4a15dc4b74075806a42948738b4107560202038c1fd07b2187c00180110092005c00383352422417436d803d00ea44bc297898718fe0db4986839700e2066203ac7350b4a15dc384839680e31a1c20c8c21184617dc5b64049804a348a00bc0110c1a05fc24e80cd009210440bf849d0022001c001860d06d600d40ed83d90c6a18ec3348285056610c483380d90be211949088075002e08ec12a8323216a05dc1be8335221601e42b8911719fa05741358408802f1834008817f00920dac003803503b60f6431a863b056610c483385f1242201d400b80710e9a10b41cc8b410239005e00b90bf01ae0202038c60d002205fc024836b000e00d40ed83d90c6a18ec159843120ce17c490880750006127406c825909160cd428983c1002601c488b8a7d081208dc37a810189223912038c43120ce00d424e8a590cce08d47e58221190601c41c9805680eb12740d881c900ea01b452c856b0ad2199c24380f91f95036683385e30f1e0e9435788451df101260bf849d0022183402480cd8d1a1d0c5274049836a1a3c003860d07b20dac0bf849d0022000c02485f100fa01fc31d82b32192418c06680070c1a00440018bd7066a074c06286c70a9d01260018011000e06d4347817f2422417402480a1019b033412c854711a645d413440cd8b560cd40b28ef306f23afa024c00707b218342f8921120ba0dac0da868f02fe127401a929b2192000c00880cd002e007c110804901ae020406c859f030e0cd206cc0070006004419a89a10e9a005c00e89a1030e08e42aa81b3037e128408091a312e503363069211006a127412c848b0426144c00980cd00da01c45a086e309920d7406c8fa5231503364458fcb11f225cc0b38ae88027004c0669226840709a479e417f82fe1a340dac60d07b218d20cccfa90b023eba0bfc007078e0acc101836b006a06d400880030c1a0cd40bf84312422171c918912f1cf6444c10a81990c1a000c008800706ee18d4159828505c6445c29182d519fa23148324215806a036c036807d08fe121c288801321923f2c1c6417f840618340018007002206d41e382150c6a0dac01a817f2422130473d80c50dda195432887c10d8e343a0bfc003002205fc0ccc34b09223f4c2be8fce82ff06d405082030c1a000c0038011078e085431a82b3050a0dac01a9211246244bc2608e7b097601f403d84d902fe1bb432a86510f820e8c68781bf003e088402484a105aa06620bfd12f00220284001864f037e0ddc20c817f05ab0b547248e231b6a458c6f342d58292056475d4215842a18bc1bb83350d0e415413d8fc105a90b8e46d82e30c010e8e0c3864f0dda460c8324203800e0f6400880030c1a080c908863520ba16942bb8335074618041718ebe8407000c00881b5000e0f1c1ec836b0c1a028490892310c6a0b24036807d00f641742d28577066a0f5c88a81b100ea034c1ed9113019a3c9c498820287b70f444b9415d9c6605747d643d780060044003833507b2183431a864f030e1bb47e0865120ca1f0438984a90d8a1b8c21043d1802636521e3c3d9165d0dfe30684d1044643ac8b542d588320b520cac19505120a8471141959c660a547c140cf819e06521bbcc3f1f510dd624886d486d7004423e85f0869739242c08e42866b432c7ec42e387b641920dac1db000d004600388b1002105de436800703b610b419a40db837a072429d403991a623941ee88ce8023001c36181770072036c12c82e30936005c321801f002200740038ab50c1a06d485381a9089a17142238c83086221b421641778072036c00386c3036a05dc346891e82ef00e4003919f05c600e406d8259000e1b0c0da849b002e190c00f801d09722ad4306844d035241fc5ee86fb02ee29ca19ac25910da41fc46888d3079623920dac49b0072036c12c80170c8600740038ab50e6206d2171c49b0072036c12c80170c8600740038ab505de48040ed80e10b8a06d6394844c81b700e400383d9088e48040da80db06d60dd421640db836a001c1ec80db056600e43069201088e126c17187290c6242cc49b857485c700e4003919f07b2183401c8635000e480422381b520d2036c1718ab524d6460c85790bf24c106d600383d901b60acc01c82e32402))) (q (q (ReplayFast.packedGroup 6 0x5d212fc5c70ac5003e3ac800320ba415483d87030df639ec5678f8708760dc41b786b1001e11f426d8d4908c507363ac8c650ff2436c0e641758cea062c3ac800302ea097c86d8a99037e07140d981c9166a2b5c5a48c27072203a418b810d8a321cc429786fb18a231e405c84fd021a12d212fc0030cea05d4130875906f20dfc16a875511021fe43a7834d06f60db431a81510e260ad4906825f037e14f41c1c43707110dfe456905d20f62a640df886a86f3000c18b817485ab2a640e4827a82eb1d640ba82d506d10d063ac834086d71bd475b40d381a60ac415a8285035a187c012800306aa12446648e1d1cc6393471786cf045a21844318d6d10263a8449382450b724c448978dda86d31d64541832906830d040e6c8ad0151034e34285810c3e00943ac8003069a0da41aa873105f20dac299852f0df6056c0e481cd01a6124473183df0dea308a0adc9fd02b62a540e382290dea27a406f8a55016e3b9a1b5c759069a0da43988bb915060dac11481bd17ea0f94590436b8eb21bec1cb43698c7218f430985c70cbe2ee451e81c91e590d56001833880ab01541948a890eba2a1a02ac05507ce30721a9c5e321ce170c31e434b97ea07bc7be41cd8eb207341a443398922496a18bc7590b4905d63ac831718ca104486d817501521d4419c432391021d3c389848a85cb10c48ba8c1884cb0bbc162832302ea309c83382ef04ca0b141728bd486930d345e3432397aa1fe45e6431f859a2e7c8bd431798ca1fe460c43039aaa372c17fc041206d0bf61669241104e1922130c09904c22a6217ac75702ea07da16ad0db18c9098604c87590ff21d3c86d81750d5a054437e833e84b34cfc04b415d957e4cfc2a641378006054413d8f09013e1d54440874f06f60db431a86bd0e26483412d848b093e11ec827901111f901d621982588073264c1d640078072000c16a8007006a01d426982b3211a10143e1815d227501d603a82d50006001c91888b108ca0982089cc651686152462a4075807204dc003811300ea000c86d8507046d0a061408af7172a0f3c5ce428185020f941e98bda85032c341e68b02826f00e4003811300ea000c86d85a5046d01d609b903100e904de01a86330912439c85282808227044c9358136839b2f0c3b38ba2826f001c0e6813685c7050c4cd8352826f044c01c87310e52001c01a82d5000604dc83390e9219e2bc406c89bb0d8904de001803921b6044c09b85070287330c1cb81430efe1db463c4143872e330c6138765184504de01c87310df5044e00382d50072000c09b81c9037a070c17a819305fa01f42c490db0d76404c0a1843305c6044c63085e918bd0bf60c990670006171c1e890a90d76175c06a42f5826e070c0de81c900720ff400381cd219e089400190db0aee0bd41ed836885eb433c00190db0c662f2c4b98b00839b01f4918419b83363eda09bc0390006436c11c8136800f001c15985c70691001e17a926b00720bd439482d500060b9c04f90db007a171c9088239097614d429782371c8207343158007219e419c874906915e20e32003c00703aa0bee651906a839b07346bd42f585aa027c01c82f50c6608e42d28577150629fc2f78a84839b02040e642f585aa000c173809f0072436c11c85a5046e39042bb82f515050b5601c82d505f30ad42e39211097644bc91f92071af6488c1b9864318fe4c82171ca71188231140e4876518690b5615a803904d74844209870b23dd050e0a181c1039210244ff89fd0ec6280a0a1c237037a10241da83550ef61da459c41378aee16941cb40d39662050c588400785f6034c181800681a7299c17b8a48807300e400185c7242208e425d919f0c7a18d492882b5110243a409b4039800609ac3fc803904f2034c11c923108ca169411b82608503455408e40d380061fe40e481bd047248c423280d304c109e615a913884d700e40019139056a08e42e392310c6a1194440827b04c3390419a81ad20024d1c75842598cde1a1c7de4209a11a437c3e14039916200e444b9139056a41a404f85c70b2d06ae5618023214e1c6a069c0d308123c9c2c0868500dd04de13d81aa807322c489c82b50566027c12c820d04122f747c380390a8a04dc9664259a2720ad404f85c70b2e08e682e9210846f08dc17f8a950eca2a6211bca89150a1d8c54142358ce61a8a10acec1173107f62868da683c341541d340558eee01520edc6ed085d06d62a0857883531bc436f4199890a0a020cac6170351061e34888ae82ff12446944177a186443a0aec6dd1d0903662df831e81af00f432d40cf8f5630f204dc63f191d01e6001923680e30dec2d94057886e2dca00bc47b1d71004677981651b15001e17c8a408007000c008861f0092005c003872f07e9001e00392310b8e00f4908926d00e2187c00180110092005c0ae809b244644bc29a852f04b2433c02b80788137001c936849d0b8e00f4038861f000600440248017019e18c406b80d916fe026a0aec0072462171c01e921124da187c00180110092005c038822502ba488c89785350a5e433c02b821d0c62261a02bd06708620e84878807f00ad05760018011000e49b491885c7242201c430f8049002e2d34067863101b22dfc2d2857723de065435d8a390bb201f45a940d98b8e00f468190cf043a088c1d08081073e) (ReplayFast.packedGroup 6 0x175c24183810162052a100c053094a4214100904e81ff17242e0847b00a600dc07f88fd222211741f885d70906413c165814b0232431207fc47b00a600dc2528201209e421421e40eb84c2039e1948f00817706d40d980eb0176013c0738d4b159e03fc1328205099a3f6472185a3054a2ee427584ed178622ec556420585462eca07fcd4d036606d407580bb009e039c6a58acf04ca133462c84971cb6168c15d8c5501fe31742fb850316ee01fc56440ff825a41e476b40e79a9610dc1328d4d099a021c08186d2810f13341a08ac91892415427c826a809f00dc0c582c909b2137c35f8381009e1e4422184d90d62137c1b88701094a080404389cb129e17ac4e7408789be039c4cb84a50592132c0f480ff040e08140ef808705c62e5455682e506850806100820d011a021c4b240bb81d606cc13080bb06920a7c03f807d159e41e41a58fcf1ed216ec3a3434ba45e27347b5434985922b3a05dc26101d606cc21b828d09b202ec03f829e81770a3426c80bb051a136413081b3053f0afc5ab8bb304860a7a05dc26100b6420c10782bf01750d062668ac918ba13f4624428d8d623e22075c1b3006e0a3424b8e431322394205dcbaf155a2e5405d80ea865f394c6e884b31ca10ca604682b912c90c5e753846d1d4906d60da80a3092e358c33f824714520e7c6ff8d631ca215b408589e8836b125c0da8cb3060311ec84882cb0142089402b41b5836a125c6b18e430cfe11c427b41b5836606d418082c90986125c6ff8e431ca2374433f846d099a041c6188ac9086e22ec03f8c5918ba17dc5bb4301806e06cc21e8465092e37fc7218db71aa23942172c4d90d621afc17285ca85f34c144d942e5932e137c1b880ff0e0208145e184fd15590b8e5d78c49040a1b320dac1b30b4e028417181b50cfe2a0a171cfe51fa23d049618ea8810b4284890808485ab041c41e8d96853f3da42668f6a851b0b2421e426b8b463152043c2a5051a3892035c06b06ca021a132c4971ca1098614f82a51c2506d60da85731e7d096e93284811a924412115c47b00a600dc45f84a5222223f421f843d07e24834255904f0702046405842298b463e82037c47b014201bc8484225806e014c23d91e5254a33e488841cd892236f20ded165100e1b22005c00b133106ce87781b3092239ba0d9c48f21dd06c67f784951ca905d624d815b80b244d2086c2ef01c20ad48cf81b081530c5c02ac00f0eb2000c02a8075021a02a439d81cd0afa056c86d817502b61cc4001875921b601d4319912f03660d9c6018f6b06ae3b6a0d9c15b00061d6486d807504720acc0a18f931f6a10441324175978e3ed41508e5082b7000c3ac8075039a05d43aa88810e9e22b4389837b06da18d429b85c7241a10dc12d8388815304340018055001e056c0018fbd0eb201d413584191832089463086f51fd50156001875900aa436c007810d01521cec0d985850afa3cfc0078055021a000c3ac90db01521cec0d9857d0e620bbc07082f90cde2a6472881bd06920ca437d8142837b003c1538f6a8367000c33781cc8153000c72c815b0e3a0bbc070800301523d1c20d815303660a1415a86331ee644bc017822b1dc506ce0018d3f0e6206c47b982a7179608945d041b18b8e26ec92740a985de038400182f901523dcc11282a7046e0ca45e5410d80061d64086873b0cde06c207bc00301a502a6001875902860c0411c903101323dcc49d82451b3d015617780e10eb2000c02a873b036602a40e681750dda1d5444087f9069a22b4089837b0c6a03dc192826082eb1d6463d87790ee2309c0ba8c788367015439d8759000602a40d8c577039902a63378055801e000c02a80a902b715f47f540a980060da431e86391772171c30990ac80ab000c0078d3f05de03843ac810d02264bc47f5905d0c7215f405487f900a9044e68f8622821b003c074c0031cb2034e24a8ff2816f0eec037c0570595003e05b87590b5202dc0018759001e436c069806f0e762a640e481bf038a06cc6138b3515ae2d241c880e90b4a062c086406f80de02dc0018759001e436c06983550e6214cc29786fb2422056a037c0b7035a000c3ac800f21b6034c03781c902260d54398852f0df62b3c16586291f66127c20c82e2822701bc04f40b78006160406981cd0e761d6403780b705ca10c42f38f3a816f000c2c080d3039a1cec5418759001e436c30f802505aa1cc400386fb18c2050c1b581bd0362070c1148b2102262d0c5668bf5094a05e405b88371d890b56001858101a6073439d833883df06b461f400f81a616043ac800303de003c2d44261a41a0e0a007c0030b0201bc06981ef0eb2003c13088810ff218d42e3813684d71d6463181cd06821d6c0ba8c6084c309ec0e4835e83df1d6463181cd06821d6c44b8c6081a701bc3ac800300e901be06985810eb2000c342806f0e7616a40e6406f8d0a034c3ac800300de436c2d48581150609841358c6102860ca41978bb916f208741148bf503de1bd47bc421d8b8e48449359113043909ae39887590df509862c08a830c3e00943ac826102860ca41978bb904d62de4114834a84c303344bc86eb214a1b4411286c517ea306438783c5181901be00180d30d0a16043ac85a90eb207341a0873900de0e941b4835282eb10342f185c30c45034e069873b0b02)) (q (ReplayFast.packedGroup 6 0x3b648078eda81ef01240898003023203dc24c9105209e0fc41dd40f7874603da13fcf0d1e320e5c7884113822603ca0b3c5a108f60cf422f8119204607f444e41138092044c72b8e5b02ce37a413f81451ba109fe6a5850d0b4241ba0b3cdb702ce39641638e570cda09fc24c84931ca6143428281dd80a600dc23d910521224d246c883f121ca2bea0b3c36b1cae09fc33f8499196232b40b3884710da07720b3ce571ca60cbc0b38723163a1cdc599436b84fe32b46588119067b1d0c02985a108f6413c888845f2636135c87e427f84fe395a172c46d110509fe6db8e431ca209fc171d00f1cb109fe6db8d4b1c862d643c184651da108d60a48f1a8227044c0248235092e3fa413f81491e2d09fe1508ffd04fe3f5424c8d3b1d5a34e424a8ff1254a3b84016808f0fb21f444129025207200248198f9921820b2a13fd00f1d5909561f8904e846b01242d0849d1816125424b8d391fe2211c43681fb03bb00dc23d910503ba0ea42e88255223507ee423816b1d5a3f540fd904b1dc21f7411a802d0fa6265211ac6d5081207ee01981fa8227125c7ff40f386be3eea035c48d035a3f82024c36b000600dc024823501e611ec16588b100a602dc142806b07420b247208e650d12377470f847317d903ce1b5861f046a00940248003067a044c7208e3b194a38dc07985a30e5e2e1c2bd827e8227187c01282e31ce633042d1872f0ea6044c6eb84b125e237bc0a2921b014e16e42e382d31c310b8e28c861f004a0b8c33c81ad1c9e32a472282e50e5e15ec239834982262c6c61a42e38a32187c0128cc91cc639e41718e4d0af61334397868904ff09fc089433d809208d40d689c2846b01241b580031cb608d405b828505920e82142c119073108d672a80031cb238d43398e511c8611b42e789b3099a216c44f82351c4a16c4709824305f216e41a48c5b04c62dda055c2c9016d0126248836b01560cf40248ed51c822d2c68d802d0b461cbc34f8113050a12c49788f0302b2486c05385c71ec60d5c92f80c280930dac055833d00923fec69a8d371dbe168c397811309624bc40ac8f152436029c2dc85c705a63dba024c36b01560e9c19e800300920eec45880b70b7209bc33982c91d623dd4163829d04863c94184800923a620b2164c51f0b461cbc77480db036e2304827404981560dac1d3833d0c3e0b240248ed91d4a3f64163869f050a056461d8f0c8593000c24f83a70ce60e9419e84cd201e26cc7588cd119a6216c2d1872f113e044c584823505922c7c74c852b11550e9e19e8003200234fc69e8ee30b461cbc08984b125e2056478c921b014e16e42e382d31ee50e9619e8d2f1fda34ac76d85a30e5e044c25892f102b23c4490d80a70b72171c1698f6a867b44bc08c926b09864a94775815f0b86069406f837306c102ae19e836b000602ac069c3a101a60e8e24a83931d510e8601b847b05960eec02985c30992129c05d848308b90e6e8ed84b70ba902ae1b580ab01ee000c08c8399092a3aa48078fd0873311ec16583bb209e22c402984bf0b7a404c2308a3f07020e6a1cbd00f1d050e4e7e8900f1fc90826104929a87233abc78c8cd71ff10e260bc8de8870f26f474e43838fca2dba1b5c0a306d60dfe7dd84911c790de60d68e3286d7028c247835e86d31bbc2304365877611ec01b8f012236120c2d7910486bf125c71a4355891e352a1a9c1ad0f750c060d68db485f72ee45d4850109d213d45568bb3210a2eba051c30105f6028c1a6c1ad06971244725432988e611dc6d2430186960ca417d80a303660c0423d84911cee398434484730b4615ec61a43298652028c17d834d1c0e35ac7c78e608653028c17d834b1a7206cc1a68d6b1cee3314344824708ee168c730857b1ece2de4431825d1d423e84194434d8922028a1a5c17f01450d0e1f891048683381c6b583471b7d0ca66b58e611422376217dc48f01450b9672785a31c8d0b8e73c85a31cd50a966e185a31b750a7e77887a884d735946ac81211aaa041c4f441b58b06163a07fc465218e11cc6bb40bb80a612ac2538b850045028e05d81b3036a03fc0518fd51cae3d147f4857f099a11b494f8f16814708141808f711b3a09040518f4504ba3ab40b98185140903fe05d81b5036603fc7f8826b1faa3fa42368ead116e3c5a135ce571ee200bc14e826b254a3b847568159011e1f4466b8f1684d73dc46ce82411cae0a7412e8fe904d63b840af8f17057e0524571426b82b2080212bc25d142906d605d81b3036a3d1412b826b1faa3fa42368d511d5909ae72b8f4506023fa46ce810b08f2009c7918eac84af02ec102cc4b1cad06d605d8e571ffe06cc0da8ff1040a3f5469d8d390b463e84770802d054205647f48207049f221c42a420788da4cb475642059a7634e42d18fa11dc2395c7f482a102b208046ce822b1d5a3e64161824f1e2d080612382570b6906d605d80ff892a395a05dc67f017503ae16180fe817703ac05d81b50546125c7218d6308ce091c23e897b22e506d66a580eb017606d41518497195a396c6588d631ca2091c2d18fa11ba2042410082bb02ea36dc4cf8e5884032d5c17d8aac829728940a340ff848e478498840eb8cfe02ec437825d04c20afc5ab40bb8cfe06d405d80eb077611ec02980370b8203fc95282cb0976080447e911108ba) (q (ReplayFast.packedGroup 6 0x39c03e926b08323abc6db8e7d0b62438408b407d809e00dc02487591cf601b4001807501f200dc73d8ea51d2a1c542e7831704862a545c4807d0dfd039e03680a9952636da036c04f000601243ac8075015201b4074926b058e0cbc20c80e7022f0a84016815920a501b6027803700921d6473d800300ea03e4163806d022e20ac5af8e42822f012402780030eb201d405480371cf603e416382a100da20b44158813204a40ec81c8d231a4a3da40048001034a090c0fa8357065d03e67eb8f731fd6090c2368aae81d31d6411c800300ea3fac2d886f505ce3e6c1618bd28153013c00180490eb201d407480a901cf390c8078e50815303a44dc82c720761f8c44f92a8810702a40d8406d88322e0418582a11c25013e027837f009e00dc0248759010611ec036868b1cf612440df8e60810f11ec11a406d810611ec0278d39006e01243ac8d3b1d5a1a1c043806d0a3e42448cf8fe9059639ec25d86f5139e451c7fe82c717a60b9c2fc822f03be083412d40878092013c04186871cae3dc414e80e68107020c027834c81070124343804f1faa00dc024875900da3fa473d86f5152a3fa423680370eb239ec37a8c4100f601f47568ad3171201348078ffd010631842cf81c91fee308c10382f723f9020e4e78d3b1a7215f427c8ff7198e313a036c205009f07740248355009e01b41af86811696021c38f8082810f0b2c1dd847b00a647948d68057049a4444378908510da408a041c2cb09760eec2e092a5006e1d6473d919f01061ccc297853503b61c3c0a181c3219e413c106828081070b2c25d83bb0b82147c01b87591cf6467c63b80db022e09ec61282bb212e1dfc1f4808280db0124036804f06aa00dc3ac81dd1cf6467c34082550e3e1a043ac81ad1f56164405586f503260f2463b8fbf182101b601b80490eb239ec027867b1f6a1bd454a8355006e01243ac81dd1cf6013c33d8fa91f6a11b437a8c41233e01b474e867b1f6a1bd44e78fa908da346c71a8b4b0eb20ab438f8bc318ee3efc15d899d0e66077c454870d00460b0407c888318ba3ef4266849d1f71013e24780490e3e013c024868306aa1d640ee919f152e1ccc387808700a64a948d683bb059604741b1820d0a6a0a02043c355006e01243ac8e7b0d06013c54b899d0832021c24b87591ca204fc6308c230b3e14bc0e381b8810f013c1aa803700921d640ee8e7b233e15c404387330e1208da043c04903fa013e024871f00920d5401b875903ba39ec8cf804f077616e428f86830eb20a8c20c86a50476413c0db81c5038614ec8588142809f353402481dd06aa00dc3ac8e7b04c21a0c13282bf0b3e071414f852f087a110c24b8e55009e021a14fc6830eb20a7c63b42bf8d0600dc3ac8e7b18c20a7e24b813e84c301241aa80370eb2077473d8683054610641328571233e1d6413087330a221c2c38787091796050c15d81c3222a21240ef853906e2320c88584371575098663b8c250a06070c56a4255835a2a5437a8faa837f1bd42398c408327020c0c98c61037e2cc211ad05b0226413a115c47308d2391208bc47b1886274401b8e8100a622fc1158499022e190c22e904f09ae1354089870718ee17d463985c9236a202428a83b883fb1a0c54b41dd891e0d7c24780490d0600dc3ac82611cf6125c09f82bf178506e626c86f515a6313c2738c5c82cf1bd42dd8c70822700dc98e40cf978615c43bf877117962e8c30d8bc48157164437a88650d9d020e59981bf18c501260558049019e000c0418e41035a1a242488dc31c9e39e4732849908f644141dd82c708e6415c5e740838156033c00180490106044c0ee83788107012406780030106044e08983ba8107012405580cf0006059c0d6861f004a00dc2d0868903ba32a472281810b0e391c286869d0e5e3ba497880d30c6a108c21381b901b610dc04141819c9a36d41638a83186a2f4403e82e716f216c41218e1082cf06b401b8465087e044c24884731c89044e24c80b7220a0b241f883a10232413a067c0ab009206040fe8e411696044c69081ad1f62014c24c8fc5006e11ec0b3867d08e6269c06741fd830202ac02481131a7206b42488e4b1b7e331473b8689093211ec88281671cc207f473a8505058e4d242398bce842312740ad41dd892202aa0c0c0ab0092341c0bf4113891e02aa067c45d24fa0602055c049022602ac7208b4b1a3616840cd869d0e5e130425d92f1243616f495980cf0e820a7a055c113009202ac72d81dd027210242868ee883bb01240558e5b196232b408981dd0a1a1a7477484b102be37a46e880a725e2486c2dc85c705a6384a0eec0490156396c08985a1000636dc72881dd1c8612641d091050776046412a41dd8006396433982c7009a11b42e7844b124a216c7128833113e1ef42d8864b1c261ce414d82430c120c1c37986a881a71ebc3d98211025a0b7a055c113009202ac09c80d30a1a3ba411a40ab8226000c02480d301563ac480082c71fda403c3398fd9093244141dd81dd06f64832055c59f0a1a000c34e872f1dd22e0c0af80ab000609fc19e802d1442029c01684b10fb21f443ea8825204a1fac061835706d621341c9903b19a23a6474a82b30d3d0e4e7b485b11f190dae0018d3d1ee64bc42e3921a867b0cbc77140f787263fca069c113000603dc069432f9cfa) (ReplayFast.packedGroup 6 0x71425141b5838e128a0ccc1e7092206d2010c6130986038c0108198836b06d47038dbf1cde25a49418e60836b04dc15881b500ce076c4d2872f16d506660cc821680cf11dc251885f10c6409475080671b7a3864020904680cf07f46d78db900ce36b20fec191223d06d60da804483cf12440f341fb8d261a7a0f3c1e7038e04dc15881c503ba07e623b81f51bae36f470c8e5f1bde0914020810903ef029c0a283570fd107d623b857b1bd6385484a8db883cf079c6f88dbf1cde2afc812885f094611d473041e7826e0ac4022817b03bb184c04684c302be038c01085e5129a34547a641dba33638142c08e0a836b06d473341cf9b7639ac70b82ff1c51044e0898e271b72482473141138226010404983e31b960b346f941c99b7639ac9048e28838f39842bd8e6e838b0d6486e41c39b7e39846ec804108ea30ca022cdbb1c2e11dc020804482f711dc25188631d42070c020817b1b5d070e790926f1b9106fe6df8b9b1bb106e630982b1111247c20dbc4911abd06c6009888a832700f484685c70566077c4c4821e830312446b6411b82360dbc1b88193030106ae3098c36833712641f940e3807646e46bf825f01c503de07b8e06832700ec25284db00461afc25f81e706ba333a0c0c4630bae352428b4143897e411209bc2b10c2600f42e3908d08260c6c93a41139b52370c084896280cf042c03340f782163982079d2110b8e402a055c41b015503a674780031d21036e15881f6819f0a841518e568187476c2ed8fcb08860e048f3401f89f2030a00ec1ad1c8d003e007801d003e066c01cc4912439003e0678039003e003c61f801f0072033c0d6800f801e01242d186970e5e02a43348e9d21c63ea47de8e351f6a3b5478181f9009a00b423680a70df246a44928fb910aa3e1434e87c90b6212c411e80c2819f007c1a9819a8073007c0f7800301e5007e01c805308f6007400f80e90d2e003a03bc47b00a623f41a782ca803f007c025c00302fd007e01c80cf003b11ec029800f0a3e4a9484882cb098212ec00e805700921a5c2d188b10e5e3ba431785bd07de036c0db80772212425c08987ac803b0b2c25d84c10a3e014c01b800f0096126c02491050c86168c32685d10ca2451c362801d003e1c9c38d81ab047e1eb2067c03908f6014c067800301d30e841dd8119050a16f4884849920264412067cd4b04090166248806c8073003c33480390d2e016407480490b461cbc05480cf01ee205a067c1ad006e12447268dcf1bce0b1c0a280a7026e38442d889c7019d04de14d824306ae252418440f7835a0162074c0e700b3003c01c8697009200dc33480590e5e168c054833d01d23abc7528ea71b6e3a0c2e7831705420564053826d1d3216c474a83ef04860d5c81a88551126494c30484eb17e6098c5b140e9806e03a47218e511cb237a423685cf028a029c960892510aa38943e488130b62384c12191d481d30a84016815904fe023c05387d9106620940748fd7058e21341848243072503a6150802d02b2023c3ea87eb0fa24094026903b0a3a0e447cd869d0b6212c47b9902d05a502a6261888e80b302a401c80591c860b8c7284059892a03da01cc00301d2020c0748003001e012409b80591c8636dc72b8e511ba211b415180391caa37a40a280a7028500e62d1850d108e337c5ac82110a72069c3ca82bb0071050e99687ff223104de07480031a96395a074c491001e012409b805900060a8424b81fb1d5a3f547f48ee11fee0134236802d02b2093c91d40598b4600dc02581191a0e44bc26190c702be25b48378ac7111e4be406f919500b214443ce90c9236a03a43fb8360826f000c64f413182f2029c2a68805026103e6313848a81d3073c03d81d0819f06b4711408786ae056405e4083835a01b62478e4a80d70b0c1638e2e80ab38741638dae809f0a8c1198a1280931a6c0018698801f01243ac804f000601ac0298055169600dc05b88b1059611ec1dd85c30b7a01b428f8e7b0976020c00784990c860d1415b8017216e1b12007c0030eb201d400781bf1f85020e2de85c300061d6403a8b4b1a363ed436286f50e52273c041849915c901560358053009e000c30f88b105960eec2de8055004a01b425d80870932190c88284b915ca0adc82b90131281021e024875900d6013c0368087059612ec28f861f00aa00944588003016e020c394852f21b62d6c874814280db01ac02783bb00060e8408c8285209e12641a1405580d6013c1dd800300921d6403a847b059622c405b806d0a3e021c02a84990b3e12e415b88a7019e2ee202ac4bb0b7a170c001875900ea020c394852f0c662d3c02a82fb05423952041c75901b604da036c3bb0b7a000c04184990742441408c9013209d01ae036806b187e06b4036c04f000601243ac807500d63ea47de90e31d3a03a491885b108ca01b2074c06b1ec63a740358e35005e013c00190e31f52346c5a580e9034a3ed476a846d266221543e98abc81d301ac0cd406d924a3e12035c06b00da03460d6881680d7013c30f806d004a000c024875900ea06b40689231000e1194035859f092239142c8818080d71d6411c81ad00d60b1c2488e450b621bd41738bd281a3012403681ad092208ac7088e450486164414d80d081cf06b4292407d835a2262036c04f000601243ac807500da))))) (q (q (q (ReplayFast.packedGroup 6 0xe40d680ff091e12447198e3f1c7a49ac8f687e681ff06b404f848f092238cc71f8e3d23da0b9c7108f4b04ba0c9a01cc01500710076147805c802b005400e81ad0619034e0b6805c803b005400e849100062caa00ec01504fa038400a848d02fa123c00e8491013a03fc6b58d6d01a6357416680ff013a35b40698d591aaa04846b2810713c62514338826b0d2635bc3818f6481a735648f68d690ce2160c6ac8d550242359413581070d26469200ec49101fe32046b58d551ada35943388473026235740698d690af600746b786f50e76063418f8d5a81a70b3424c80d31ab600c40ec828f22f60d5c4508821102a45b2098cd6501fe35548f682b11ad207ec2bd8131028a355a098cd691ada35bc6aa81311aad03fe13e8491031e027424780b301fe44bc6408d6b1aca35646b68d570b8616f42c9867102da460c251885f204a49cc6ae91ed134a06142d48a0e831f123c248818e83330ac40ee418f9a0e057c89784c3190235ac2e181898b7a038c8c184a5128505f62488d6681ef0f0438b919c81e305b494092aa8107042c73f4067848a07da00ac491002a000c04180e1009603c404e849b000611dc033848f198a03dc0e38dbf1cc239bc7038f23068205cc941802b00521f8409c8e1b1bb220344428305233e44bc0d184cb0b8210442ac8185031d019e23b80030a1a123c66280f71b7e39840338e070b26130c8978143107e447c44687e1204a00ac406885f1c36067c36791b5027239dc393853c81e3038402580f108ee000c2478dbf1cc239bc0be8dd90052042444681791be105f60208cc51be22afc3ef90251d42217c82386cf1c3608a473b40f19a0e123c033c477000636fc7308dd9037e04240148ea1111a218c0b586cf0e790116084889a803b1cbc34985a3069100562468067008a0074248830101e2123c24881ad008239347258e232446482400a8e1081e3123c24881ad008214347259223134a38447278f211d42218c3678e44808b1234022806681a714342cf9125022503160a18344808b1244070848f008901ce2cf850d093243041f9834507da14dc26a87330ace336c28281a70f0e138a022c499008a36ec6468dbf1b7214340c4807302264844935809d1b5a4bc4090810b1186122a039c499097236c46dc8daf00560914039809d1b5a05f40cc407383b2341c6d48357051e14c45628daa808b1264022850d01a601cc73a8cc91cc64844935811325e2376c090809d09160424461407388ee467c286849900e602740628cc51cc2381c33885930946070c42f8143204a0d149048e2c818b11dc286849909720ad42e3926b196e04840f080c51ba638047138029020a427a062c5c7056a32dc4dd926b2422467c0e485930216279c461852f091609e407892f122ae1bb46668331018901ce28684991a0e167c89281131bb200a433881c300e63982089c59f007a0ad490885c710f2043497891e906660cc4125825103a222540ea40d381a639d47318e1d08ea00ac0898e09021622340b68df28227387424c84b91c5e01046838ddb229e37ca069c0d3093211dc08981b51cc238546e98e01097200ac082909f1c4d06d60e284b9036a07266fc91411b8d071670381b58ce206662c9817a822711dc04e8113033205f46f58e15236238020ccce2d1c3603dc015909e82fb44bc26181430076143424c869d0b8616f41c28e7b24a248e436288d711c61ca427284fd0a6e2364461855516ea41fc38d4113a3da386c70380f7005620fc44640d38ce2341c0bd80d31c2a3724014807281a7341c02084990056044c0398e61097240dc713407388ee167c28684990b2201cc08482cd111a05ac2b384d502fa38b4718872f0d2610a4069417d8a1a126489291ed068a43043d18e768227376425c8302808b39ac65e8e691cba011409b82b51c520724166902500e6217c6ea86cf01e61a4c73640458932385c23a8cbd0082044c02290470b221f1473690250d26072432981ab011a4b1c9154067891a019c248848f0602007402081ad1c92392c9118e11005605f413483470fbe3a846a78e4482fb06b47248e450af606b47248e4d02fa393c0ae8de6803b124400e4067891a03842478066831b26ec8cf82b52422171c11c92510c76436c2978c6882fb1cbc349827903190496378836880cf019c092849102fa19c473a417d8cd205f439782790312066405481f90319066623b86711c3a398c7388e090056042c791418d8852168c3d787b30eae166c21041898ce237020bec6711305049624881138ce239aa033c19900ce12446df8e751c5a4824812885f065206d2033c1990922019a078c63b0b32190c9284067838a03c403381db19e2044a033c09d030a019c93582b52422171c0b08121196e16a482e8a0f150a27e44f3817d0dea063470540f181e2044c01e82b52422171c0fd8007039e4bc443c863b23d20ccc19890870311044e0fa8e711b7a38ac17f8e1881e311dc25181e70962130c0bd803d056a171c0fd8113000e07f497888790c7647a4199833104a214bc078812503a907f66468cc91982057466641e7a42205ec0af912f01c6170c2de8019015e079c39490870c5a18cc959837304be0a020f3c53d1a2a190c8c140a98b461cbc05441cf99821604666411390be218c8128ea110ae044a0e2c1c9039e4094918885f08ca) (ReplayFast.packedGroup 6 0x10e19c848d0922000423d80530932117426a9105002a123c21581251b76397473483a113824244307819b08e6415c71482cd12e1008e1b78950802b000423d8053024a00dc00780c701320edc1ca91ad06fa0dec03b920d20263dfc2204013855e094c0298037011a077c89d80ef073a03240914011886a495c906400985de07140ba819e800f126c2868615229a135489b899c8003123c0d6800700020c32003c007035a00041a54007800606b4000889908ee000400a9223035a03446168900800300040038ce88003010c0018007004a00541778011000248c40c98465030209f42488d5d1ad235942bd915f1ecd000600380030302001c00a82ef04ba09f466c8015058e19e4177809f0006090c14d8309142a28a450b8909105a18c413b80090002204c951828680230054177809f000612648f6850d05ce004c9088011030209f416388cd1492122c34c92f10b3a4492009c00323da005400980110045004e00a91ed0026000c17782e70a1a126404f867904fa0b1c4668a4901f228ba021c00716f9008e6b98d6d1b0e2edc3dc8d8c8027004c3f88d5a80270a741458d8080231a2400a4007800e03fc00a80130652069c0088f050fbe4094750885f092239840df8f8f221a130c70383eb038d004e003817e802312447164007802203fc00a82ef00060b9c012809f0026001c123806b0045001e00a82ef004a004400980ff00060b9c04f9231048e008c02a8f8f0162001c9358689233e26ec90885c7008602041cf8bdd20f24bc40418078808700540018055048e49ac177809f0086087450a82f31439001e001859f0b461a6400340b1819603a2041d217004a020c31880b120fe065c0ff845308b2036491c40838006486c31a81c3000e14a4174845108aa1592021c0150006091c34482ef013e232451480830d32189c2d18a230af6010c245850d0399010e24c81cc804749ac91892110b8e005417788cd142e02041cf907925e2075403c845108b2122c82881fe80270054177809f01fe000c173824704ba285c03582b7142a19942354011802a0bbc04f80ff00060b9c00881b70b8e4844918824700260e7c83c80230ada169c0218a7f150a290c2ef806b1502015422a8320804706dc00a80ff05de027c0088003048e004c0d1802280ab015475b4023a42241e42e3803d01fe0054177800305ce008c7bf81b503a9008e07f801505de000c17388cd17ba0e7c91885c7004a0754228845902364062009c00324621a2490885c7007a0bbc17388c91452285c34c806b03b63ad451187a1144e114421a8459039e008c25f801280ab0b1474d4011802a0bbc04f80ff00060b9c012814d00aa171c9088247036241e400881d5034701ac0d141c3951a2a542ef8a9080230054177839f17ba02042e3803d000610d41189013203224cc35d8c83077a00420d8c0030361015600a82ef013e091c12e805508ee287a02ac015048e0bbc04f800305ce097450b88c9093201ac041814300aa2b942488c8c80ab005400182ef013e091c12e82e7142e1a24035808314521a648dc8055144e450c0968795143a28641ee8a2c80ab00ec00a8003048e0bbc04f82e704ba285c03588c9086a116402a802281070bbc1738a170242277c0e1808301970b147434055802a091c177809f00060b9c12e8a170d12032c4f784911bc6015440e8dc0829b0054177809f000603fc01281b7007a171c9088689048e072434c85a1036241e400a82ef17ba072404f800305ce41fc0a681d500d621fc0ed858705e1076e2488dba83ab291452585df148d053600a82ef17ba0e7c04080030d32027c21a8231126643f40a68222836348442e3803d093223240e781b10dde1bac51341cf9efe06d4513812d07162d0423141b18932183c91892110b8e00f40a188f901b211640d841c9802a0bbc04f800314522a34040839f17ba41e454a85df152210d411890191266320c83f84e080d7124403541b7802a000c24881b724a90716177820b0572091c12b41c38386042c0848ecc83873b9c0828f4e836b10d480985d704420dbc90a40d783be12640cd884b0ace214426a80d682eb1a5c0ba804882f700a44aa40ff802a0094177817b092233143448247013e36fc0bf81b501fe1a5c73a8a29058e262452441b5802a05ec24882ef013e36fc0bf84770d12023470d819f1a1a1a5c02487c50c324c2c0ba9025068239ba0cfc2ef048e0974514417b836a005417780030326097404f8491038647b423b817b002a067c0e2829b1c3907160208c2d16a215ec70c417b848e000c3448a29142a4c1c3178e631ce244bc2bd817a8387000c0dbc47724b630b469641b58006005417784910d12027c0c9824704ba28a434c87591b722e3c6d6848d1b760a948f68a2303ea36f20d3c4911b7d068e2489254833f0a6c70a40398a1a12741c2859d226e211c348874309ae13540c1872d0071063e30e8c6f26320cda097c7dd0ffa40fc139812e831b1cbc34981aa82fb057c44792f91eed04c6309850d02be0fac2628227097a1ca48fa403988021eba00ac015007206da07fd19f093618640ef91350a22143c8c191b5236d00e600a80390006324201cc0150d5600e400a80ff091e124471f8e3d24d6064c3f340ff81fe124402080151c76383c23b8b87208e3a844318b671c6d03fe00a86ab002a)) (q (ReplayFast.packedGroup 6 0x384a033c0011b6e019c0458d63015b00046568cb11a0e3e8472a8de90ae2168c0ae8e5a8117094c3e74067800236dc7288e1300ce358c0208479208e1f148128de9157e341c72a40678132032a012c0011ba236dc728802500fa019c04c8d63008211e40848029230a22343e2902501260b34712808b000247b41c48e54811700040208e5108f246143e2902501260b347128cad0c7e03246f48abf1ca901f60008e35001e358c123847902f5019e0008db71ca23744033807d0116358c0208479230a1f14812809305820b34545407d800232b47288cb11ba218fc05d8d63008211e48c287c5204a024c166919f1c4a01cc72a92251bd1019e0008db7195a39446e88e13006201f40458d6300ce11e40848e5507122232045c63f016d01f60008e131ca202ec6b1804108f204240634025800239446db8dd11c86403c026846d1c6a46a442e808b0fca461481392b91ac60b047128099015a01f40128e12815b00047218e5108da36dc02691a910b61ef442a903f0b9e32b4056407d800238d404c8e431ca211b46db804d2352216c3de889f10aa155c2e7863f1cae01f433585bb015619148c486050852168c39c86f304761eb419d871d20f9034624c9294819700046838e550986057c6db8e13019614fc72d81990cde0c7c71240cb8002341c72a912f0c7e395c838866b0196034434a80d281a344bc0af84290b462b1c0e88425077e0d8413a40cb8002395c335912f20e2341c72a8cb10c7e032c06880d39cb604fc7bd8eee81a344bc68384c302be10a42d18977158e074483792f9057a0efc7858f510505032e89790710986057c34a832b062a168c56381d120de4be415e83bf1e160a0a033c0011ca2358c23c81091b6e01046588de900ce044c70940c9800211e40848cb100e6467c70980c780ce37a205dc8dd06c901de0af807681371bd404d40b1834a33ca056c0011962255c7098dd1006e00841ab917b1c4a063415880ab027e39ec33781f1172d026e12285bb00ca40a430540818002395c1728db680fb1d6403e808301024d0484880010c7e1a5472b813f0cd6026a040c0010eb218fc34a8081006e39ec72b813f0cd6026c47d81671c2502ae0008e5a81070004721408188ca01e203ec001001e3cd203cc0011cae36dc3828e2480ef02b445a4071856248b418d8aa280971a4c975400b820e002a00ac2dd00e2061a000c491091a01dc24780010096003c00a8003014208947344077891e0054001834c809712440254057893644142e8805308f60e3c585405580a611ec88880f5093644142e892a50a3e42441658123035201dc842404b80aa012c00a40558002031c00a805701da094c02a847b00a64a9428f82cb0776126c8279111071e17040d49085025601de3a4836d223a15ac297907f032901b64ce861480d7167c34890812376211c42e82c102d60e0a02bc015000600041b28055802a06b4001806c802b015c0008079002a01ac02b401d8d26486a00ac055003a06b4000801500ee094c44c8023a54a0b2c1dd904f0b82008a03bc01d00020d944ea40558002026402a88dd00af007403e4055800200741b281ad13a900760d6801c807f467c01b825303be0abc012821b05820d8c8d3803f02390096129830e803f029c0a2801f01790086924836709822b3a00ec001002a015c035801d001e19c4134802124d6431c2618465120207bc3f785931086160c34e8fdc8043015c035801d0ce2008491884650002003c13481010b26128c434880f187e12443648dce8043007402b806b0ce22404000800f04d2020c000800f04d212447198e451b9e36d416381bc803b015c035861f004a000400a801d24d644bc86385bd0b86119422b82690106015415886710042128c09c8869101e12446548e451b6a379c8c1816d134a0684727405590ce12447088db51c46034c6f3401d8002015c0358015003a197410a401d8002015c00a806b003a0154338807704d2170c30f8025056207ec37d83ef013212447088e451b9e1fcc72740778b8616f404184910c3e00946548e450456373c8c184a3134a21a4727880f217100763388491003901560008acf0ce2015430982b1111218ec82e871d0a5e01dc1348099092239145298e4e80ef124472280ab1c9d0156338800107de4244232808104d2026403b401d90ce38446e78db51c4600740188357059a01540ec88a11042178474f407780ee218425184911c2239146e7859106ae393c3498a54810319c4000909108ca0204041c59302010206251886100ef40fc248801d803a36d2035c61f004a000400a847b00a64a9416580b7024a4bc425d8b5b0e52016400780a080b30eec2de80b705960264011904f06660c9431c402388f600dc0358023025603d41b785d700ed008e02988fd08ba4834241802280af015c02c800100f3003c037405780b2000400a82cb0776015c04c847b00a64a9401b836504a649fc009806b11fe086c19683130922123c6df8e611c5a19c423982cd179d01ae93e92d7170901568bd835b22b5005600a80e680871bd45e0401d9c2245ec7114015800200540378491091a010c0008015091e10ac7338e031b7639ac73481731162004470b801d1c51004623d90910b8616f405b82cb00a6049400b8037011a0ac405d80110d8a23f4842910906320ccc06d870f0355) (ReplayFast.packedGroup 6 0x5140bd88531a8a019a006c00d001e075e31f82170142403c05b820280e3125c13c400d80e21464012800d02c20bbc070863f05160dd411882a7092e0d5c13c80370042075c57783bb0c66005a006c0990c7e00dc01080b7001a0a9c1ba81d7037a03142e7846d10aa216c81f87bd238209340c682b1046a39ec33786f501ae18240f98b9683af0a9c1ab81d703b6029c04481cf23820ecc9674089831a0ac473d80890669075e153802f049e031205ece7b01131bd45cb400d86ea007c24b800d08da0a0200fc49704ed0036153802f06ae125c0fc8281014e013406285cf0df2215413e87c9206a00342cf80bd24ce007c0f584fd17ee2fc48d98bf280e30bbc0708519004a05d4038814504de07d405380990c7e02dc429804d018a11b437c8855030e40fc006859f0e22125c04481d70506184c158894c80e3051413781f5014e046c04c863f016e214c02680c508da215437c903f001a061c0eb850d0b3e125c14180890c2648b4158807124ae1052044c2f302ce0b343c44071806e184c1588071129a02248f4429b82164abc27d84f501e10a3e17b82d5047107565588aa707962a920b9c17303dd01661bb805903a9092612482c70ce6090c14d900f25b605b40ed424986ee3c1c0efd0cd0189063e0c081a9201e214a0b8c1d903fa042c015900c82d705b40fc412f8cde1bd406b4081810209a206bc46d01ae031208ac5950a15026e015809a81af216c3de9188818b11b496040958b9e11b45d340818016009203cc1df055e1adc03c82d905ae045203cc1df055e063a034c18b055a0bc40b683b3025e0252005c2bf0196062c31f800b014204048078083016e0adc23c91c5021601a2005c00b057e032c0c58079013a0adc08580810b8e484493582b5196e41740908093827e27aa040c2c50cd6020415b80410c7e031415280930559031615b919f19120afc07f818b055e4bfc06b82f12506096c24c80c481af0afc15b810b08f232240c58237024200a44f48f23111a1a5412d816b0b3a035a040c2b7010633cc958823680f30bbc00581e901960afc07f82dd0592062c31f805b04a6085401182c5010619ac2e7846d2582020403c885b10ba0b4416788fb0f7a1f942dc860523121bdc0b88248801704ac15f80cb031618fc00580a10202403c04180b700f7377c15b400b82560afc065831300160c3202cc46d00b9005e00b92a500b1017696091072571002e01b8c89057e03fc31f800b00ba119423690c7087a020c25d92f100b21ca45ad405d801604ac03d818d054a0a3c187805c80f700dc15f80ab027e39ec337807b225e4a942dc808323124c0c960407b825608dc010810706ae2fbc03d8ab88627032c15b84790056042c446830f82da0ab2186c0cb006e04ac15f863f001602dc04185cf08da4b0442a885b207e1ef48bd82a505620634055813f1cf619bc0f88bc1086a21c4916400b82560afc16283650cd616ec154808308da4b0442a885b0aae1f2440987bd0c4a002c8c48d510e3a08dc09f825b09861e62067d0370549000600080ce861700041c342d580020b52183c00108110c16000886e84df0004137430380021c5209fc001027d0c0600090e285ff000487042fb800240720aac00102a90866000821885ef000441e42f380021a82178c00122a50ba60008ffc85cb000464242e3800234ea16fc0011a650b760008caa85a7000472c42c9800232ba162c0011cad0afe0008e50857b000478842b980023d1a15bc0011ac50ace0008dfe855b00046f442a58002389214fc0011a7d0a5e0008d2e8517000468042878002334a142c0011b390a0e0008f70850300047ea427f80023e6213ec0011fed09ee0008ffe84f300047a2427780023b8213ac0011fd109ce0008fbc84db00047da426b80023eda134c0011ca509960008ff084c700047f2426180023fd212fc0011fdd096e0008e5484af00047a1425580023f9a128c0011b3509360008ed28497000476f423f80023b8a11ec0011db908e60008d74846f00046e8423580023b92119c00119c108c60008ec6845f000476a422b80023b6a114c0011fd5089e0008ff8844b00046cf422180023fca10ec0012001086e0008fb8842f000479a421180023d22106c0011e81082e0008f3e840f00047f642058002344a0ffc0011d7907f60008efc83f7000474141f980023c5a0fbc0011e3107d60008ef683df000478a41e780023c4a0f0c0011e3507760008d7883b7000478641d9800236220eac0011f0907460008f94839f00047c641cd80023e5a0e4c0011f39071e0008f30838b000474c41c380023e6a0dfc0011fad06f60008ed8836f00046c941b580023f420d8c0011f9d06b60008d24835300047b541a7800236620d1c0011b41067e0008d7c832f00046cb41958002363a0c3c0011edd06060008f6282ff00047ba417b8002360a0bac0011e55059e0008f58829b00047b6414580023b3a095c0011c2504760008f72823700046854101800238d207fc001196103e60008e7c81eb000475740ef80023a2a074c0011d55039e0008e9481b7000475440d980023a92069c0011ae1032e0008db68193000475640c780023ac205dc0011d39024e1668297076624d404940ad8afa0572033c0471b0900960008e53000237fc01280011b6e39440338e35001e358c23c8c2d015a))) (q (q (ReplayFast.packedGroup 6 0x267a025c00f0c7e065414c82e5034e0b1c80781b7049e48440c992f124d60b9c11c88cd01a2094462681dc807f00fc17780e100ca00340258067092a04dc039926b034e074490487dd052a1f4c18385b480e74844258923108ca04dc0398041011601f409b82b50b8e092c11e824d0466043465b82cd0cd24a2c11a408b80e648c42328137011604242d682cd03a20814089408b847a08cc089407d804e010408491850b5a1f1c16687c9017e07f2039d211026e0ad42e3803d05ca07640d3823925e2044c65b863b23d209440d1852f0afa0a540ac8af480cf026446e81ad12ae2722025c03f05de0384032800d092a012c01e8497050a0a04132847900ce09fc16685ad0206042413b8d0702be130c13e80dd03f202940a48aa080cf467c171863f00e609f403e82770986019a03ec9b103f1019e0af82af25fe05f429e85a325263dda025c09911ba007a01fc445001a012c17780e100ca003401f8495088a11f46a28497050a0994863806704ed00fe04c846d007e022c24a825304ca0b7c382807903a100fe24b803f00f71254132403f88da031442a8497207e173c0fc803f04fe0b3414a8788807f0264157896111ea00fa032c00d0c7e01940078101013e0adc1638673133e091c03d869714922624514407b8202064c14482a480cb322407f80810a3218fc032825b0ae602b42e382b5242201ec01580f3097e1a4c82e9251015604fc2d2863b0e76436c634407b815a012c45882b704b608dc15681790295019664480ff0102146403e85c7056a04dc90882a5009612640328143005603cc15692510d26417431d813f07661cd4843898d0c1d019645882b7026e0a9411b82ad028e029c28d404ba46248fc23e404388f24022015c5c3098e46e200dc1090b590036006801b03ad00460cd8010803700340f8801b0056003c0bf402b803612540154031823202648f2402b803607c4018800d005e0a9c01581a7008211e482387c70fa60c1c047402b854e18fc08c809923ca06d406285cf06aa2154132903f24820744158802b012a010c349804b11122a8c1078437199d010e1308f7b008500ae2ea91db0d7606e48dc401b83e2006c007807b0201006e04081f100620034056801b056e01040678091056e0914158802b0082322407f8307055a0334041803304b605e42b9809710f614842588ccb00c9025e8129021012e0ebc099406588f201043e2889100ca13f4273860b0c0e152c3208258819b091423c803b088a226c06285cf08fa0c4442a885b087a16e443e87bd0962181c281852081231c7439081ab0d2602aa019c08d028612640cd92b3037220d200dc0ad013204640198c8901fe18fc8f28083018a173c236885510b640fc3de917b054a0ac41568f5b04b6006c0558f7b027e1c840c88bc1179203342ea401b8562026421485a10d26074c551801b012107c6006814d092a04aa018c031001a075e10681cd892a0aca0e4c49704fd06661aa826480fb02b40404031801a00c4007807d023605fe24a826b1a32069a03ec07d046d00c600682ef01c200c408d8175092a05fa0c8c66f0dea07c20bfc23d02fe0b440d3417f85be08f431f822d006e06d41cd80c50b9e215481f924103a20ac41f7919682eb12540aec49704c9046e24a814c80630034040812b046e12cc018811b0082042423c824500ca1f1c0a2c7c912e637ea08dc2b7013208dc259812b0c7e00dc05683a10736020c06285cf08da216c3de80b100ba29d453782a5086e194a058c5cf0cd21a4c492813f054a46240f88609056207cc5e090a5172502b624982c4801b003405690c708ca130c28c80250162016c013830520120b8410b83eb0616086a058c00d015a146401280b103ae067a058c4c307d6003c12881dd032a0c140bd8179058e19cc14e92da815b431c2328519004a02c402d802708fa02b40ba80711b4609140e382e123da064412b40ad804e431c23284c307d6046c6d18497025e02a40a28199039202b40fe414589860fac0cc81cc825f09f484981f88237130c1f5815f218e119401d818703ea05e4446810301ba037c252812d09c615c42d1815d02fd02c689785b90a320094058811b033e4a940388203018a215481f9241038e063409782108237130c1f5811b0152115c12881a30cde1cec0cc82fd03b1046e22b824e81630bbc070912f0b72431c232817b023605d495287cf0db202c4429823b030e0a0c33582f8803f125c140400d803e003428c8025028a08e40138479201208ba0a2c00d003e14640a2802483ff03141458854828b00b418280d708f2255498882c90301035e0bd8195058e19cc14e8309051620b200fc00d028a007c06b8519004a00bc11c8da308f2091454f824d05c206f48f6824b02f207fa06bc01f001a051428c802501ae0b4602082cf88f2411c164c7c705171f4c0f5c02f1579035e06b802f054e056404787d90fa22094810924103b247b4128924703b9035e0db847d1a8a03142e7885510b640fc3de924103b2063415881a30cde1bd430480d703e22eac11d90a512b9007e0f58519003e00920f5c00d028a14640f58024810f00bc043424f892e0a120f6d24103b107ae01782a702b2125c142804108f207b482341458a3200940f5814502f6010423c8109230a16b43e29025092e0b34141816723da061c55f81f483d7) (ReplayFast.packedGroup 6 0xdfc00880ed04fe07e409e816d092a09949528a090501004600582e9050600bc0fc813d092a0994863836508ca0a046a8904d04fa1f7424e850d0fa644d4047829104fd0036006849704ee0a1423c92af03f100360ba824f0216009c24b8022801700440058025003e003401f88b1201e080a012c03f003e00cc0388024802300fc00f8011033d00ce00f803f0399002e00f800b007e085a00fc01f00d20204005803f00b200441638033014218fc03080b7058e105c339900f022e06f2034c033001600fc050863f00220164163808900c3028431f82b702420a3c11c89e305ce064c18280d680670164163800b007e0284008863f00661a5c3398a49016e01844af82eb06fa0db4091406193d2041c80781bc80b3002c01f80a1002218fc0808195045e125c1bf80b706ee01642d881ff0301007e030801f0c7e002c01f80a1002201a4040808d016e025c91885b124d611940e8805d0369025e0058249031d02360d3926b225e05ec182825d053a19cc514862f142901a6005803f0142004431f8069011302dc8078495010501a624a82b680c3007c005803f01420044019804b0102057431f912f254a1a5c33991db092e2a442e782808097146424a80a2808705b40b94033849e0ada00fc033003e002c008803f0c7e065413580a1016e49ac12481808067002c24a8100803f002c008803f003e18fc0ca837f04d60284952912f0d2e0c048ed866b1521007e0058096802301a4013800b007e004402182168023009c005810b08f216b444682c702da3c1a005c011011200f417780e10066007c005804b007e0b9404e8061056a171c908926b25e2048414791e902a6276a044c033003e038c00540618066007c05282848067002c025810b00c200cc025810b0016009c23c888d02da07f2019c011026e012c085800b004e11e4446816d092e07e2008c00b0022012c08580610066007c0b3847902e1018616684790b5900ce052804b0022042c0058027003e00fc019808902420274085802704324a0c23c806113ca1f1c23e87d3019a061c8f682828113431c011846508fa3c8c44691ed02da07ba019c03f0016007c04e804b0022042c0198121011205a44ed4033814a0bbc07080110016012c0a99283092a053413282df04be2a7c01981b48047431c232816b1119007e02d8011003e008a009c2530026413a011c08d0016008c0e882cd015e06d4458815c8047094c01f863f0046029405882cd015e0a040d682148163081410a827e811b023409b80a504c90236129804b007e18fc09b8023014a02c2044c14f02a901e60a791d6803f12540054011803e002c044808d017e038c17780e10c7e0b2c23d8053077612fc09292b30022002c025811b018a4a1c24a8078818b12540e8401185de038400840bf811a022400f800b009600fc952817b03ba05b494381d9031a47b40d18f7b0b5206142ca86f516890236044801f01aa00ac17780e10016012c31f912f0b7a023405f81ad03b6460c0b69287039e0ac40c688ab1ef60cd424f85950dea0a9c5dd855b167d02fe005802f218e1194025803f03be173c062805d03fa215442d818d0fa61ef40f082f1017d022600f800b011203441d080e3892a069a068c00b04de012c01f863f002e04840bd828f013a033415387d913c2209415881ec802f0bbc07082cb08f6014c1dd84bb024a4acc39480168113012c01f808902420a3c04e80cf9a8a4602044c00b04de022406880cf1391035600589c90016012c0ef849503cd034608d800a81130234005826f0096033c0de814f0112073c9208291135902260de803700420a9c1ab8088819f002c01f80c510aa1f4c066c21914b902fe0c8808e803f007c00580bf049e4a940ba40bf8016012c24b80b18502077c0fc408d8096214c0ef81f4803f0234005824f06ca002c00f846d00ba0722046c08d0016093c780800b04de00fc10c801f018a21543e9808f092e0a9c14140af81ca0312025c00b001a00fc02580a504f249ac4da404b807e08c4057804b0016003401f81372462071c23282cd0035012e01f819f007e02bc0068253007a00fc31f82b5026e171c45884cf1a86071c0258202815f09e4052c497001501e60b681e68017002c034c08100f2042c2c58069055901e601f82b280d30504078403584a601e2005c035007e0acc00580690b62028a01ac081006a0adc00680a500d30a941668068814b02b407f82ef01c218fc052801111bd02960568613056201f4006812b007e18fc04185db018a11b442a885b09e221f43de825b0162184c15886370b7a16e431c871d01fe0bbc0708bdf115600ac2c5851902ae148425880a50cde02ac39286c5015e059407140a588da173c8c48c5f09ca154c62d4035814a020415b8253006a146431f8493058a22c409b85c7099e0e6c04182a5009704b4025866901a9029604082b70a3202b41d0800d025608dc04184b3020e03140a2885481470d54162409789260dfa01fc18b007d01ce1538072812b00a49764077813201da048c1490f7d022e17780a2809f0bbc027407d83c6495a039c02d0269019e82e90550871019610f92170445012e23691ea807f0194006803f001e027c24a800f0c7e012c01380672462064c23282ff207a16b43ef81091d423374039926b048e09aa039c22f05f6267a033cbb50542)) (q (ReplayFast.packedGroup 6 0xb4c02780158056341c261912f02be0622008c00700160154003800b002208940848029008200541398019023a090402f87c70fa607ac16940198016001c0088225002a09cc004803d0b8e48c4169820908ca070c161801a802b0024003800b00220894059804116ba0a7c1698013059e0472009c03d0b8e484415a92f100ca18ec21a872907190046005800716ba0a7c0048001001e0b4c008823f045a069402740118016001c169804f000e002c000800f16ba0a7c004822d037e0134236803701660b4c10a811d00420a9c1ab81f70df2453c11381c30a1a0ac44d280bd0439002600980078006001c162807b000e000400a800f050a0b14004849d1a0e143413b913503f2029c008827e802b001c00a80071a720b8c1628009093a0004683850d10da167c13b913504fe07e40538011050a00dc04c8057076e0a0483f8465009a0ecc8a7801f050609ec73d919f0dea263430a899d229900460ac802d008211e48c287c70f8a006c3da87d304ce16d2003c0090022001c24b8101004619fc24e80011a0e143411b9135054a0a8c075400786aa004402080090002125c24e850d0b3e449489a8d0705de038402d8237054a11e40148109003204ac01e800708fa10f46638b59027e0442003d19f007a1274286859f224a0ab489a82a510da0bbc0708025027e39ec83f884f000d009624e850d0b3e449489a8d0705de03842148691226e0bb4843800707aa42241d988f280230004008800f092e0ada008c355092e0004004849d0a1a44d46838011056e020c11b82a5055a00dc04c846d009a007c055813f1cf600948a7812a804b1274286859f224a44d443682ef01c2467c83f871f076626340368c14803f00042cf84290d221d0c98d806a8023000424b82b700ae003a004c011001209f423c801f050222dc0fc401f8022002423c82c5004e000424d801f06fe091c66e81e50f9a0b0c419827f054228dc13d849502b6099200fc01100120b1423c802704fa007c0978282803f03b413f81f902f22afc3ee87fd01210046004800104fa0a1416282e3001e0044140846d003e07e47aa86f90ae201dc13b401f8012005602582648013125c01180150002003c04f82b71912040407f825b0cfe11e400f85a3008608dc6798fa10011007e000800f0092009200ac4930029004604c8010803316ec12282931f01005624b8269002a0adc020801f0002009400c8033046d006609f82b701560bbc07090c7225e130c01d815f1ef611f424d8053025600fc08180df01ba1b8400c84a509dd014e15684c3225e03fc8cf80ed0b820a948c1853d137e421c1d9898d1e9900ce23c804304b50096055867b027e0adc020825b0afa0004019803f004a04ac0338c60806704fc0818109046e130c01d815f1ef6313c06e84e7094a3172012c2b7015619ec09f8041000200fc095806715a606bc0198b46802b096c00f80ab0afa000404c8011027e020c33d804d099a11b4996802510aa216c42c87fd0f7a21dc00a84b1159e16e4305823b0f9e08dc05c80b522320ab200fc25b003e0adc00085a301fe0bbc0708479008608dc7d082ad212a04aa021c10900522234019c1790559007e00085a30d2210a412d80ff0132004403b8083046e0134266846d0892215442e88130fca007c1528033192604aa019c09904a646ec16082ad02f22dba00fc0ed05b604ac19f85bb05520d5c5c840118936014c23d88dd23ca11741dd828d20210006005800100220ae200ac46d105d00460018011000201c2008c2b30003016400a90c708ca0004019800b03ee0b4c00882248003016401980150002002c26192a503ee0b4c0df816d027a412c02187e10d3a20340d0821c802b005409c8033003e002c11f81f70536089200fc01502c600cc000800b05a600e400f401580660054005823f04420aac0fb40158066000400582d3047e0054083801f007249ea00ac01521d90166019800b00ab0b4c027c4950441010e000800b044e4b0c0df8039802e01ba019c003000100560a7813b1be50006000801380160ba424b82d2801b11e48bc40018002012c0cc4001801a004c24e850d226a0bbc0508001002a107421882bb009e28d200ac01504f5004e00682ef0142004a000d137108e03f417780a1108e060c891840b080e000420b90172145005624b80aa8027004c2bf81b280270614021800d141e16a43ac808b0086061450787a7082e282a006c013001a0402009c013001a002c16940138066003401c8013061e431c95284650106016495282c5002a12742869135055a0a94055813f0b2a19ec178871f083609c445e401380720384019805500260d9202ccd5104b501560068083046e276415640158d2244dc423801519bd00e602a8033001a038415b830f021633cc01c825b05e24a0a01cc49b225e027407f850d028644d402c8b7500c2084c01c80f70c2a228c5c686e10a89018609388c680b32774461911d00721c0c049401581fa060c26e801513390156006805508f20ada02ac00d056e08dc95782ac807f11e433d809a80670034134800d0159008e2498268802305b4491400d81c2002c0068011092e09dc174837f004612541328013050201e40fc40258892216443b8508804709dc0fc807906ca0a02009c253209e004c02a401f847e06fc03c81f680230034005849705d2) (q (ReplayFast.packedGroup 6 0x7c15880330057254c01a401f800600bc0148011000a003c2d1800b0e7600ec01080390212006c015802d003d00ee0ac8016805b168c0dd81c10a662acc0bb81d4803f2be4483801e8057009c01282a7002d009e908801a8047009c004801b001e005c008800500720084011853f015204e410080308047000c0178007013e0024014800b0cee1cec0248022804f00241508016803f0c8c86d8d14801f007c0048041005a005c0148011000a054c01a818502de27b40b08497001e49ac01282a70252281c1588032803f00b400b802900720a8427f841702a61f5c406913d0041000e00b80030079006e01e80168033005c01e80110032010400280190072006c090802b24d6130c82c802520ea1a7412280011455006e00c802d00720084085801d006e230c06784990c22484434e8025000209144f5906313bd00660088017007a00640048005003600ec0c6803e803300f4002850d00361a7477484b10272057c0038019006a00c40138a21014e1f543f580950041006e00280170036007c24b800f007f00cc6838031006a00fc0048d0700870ecc01880a7052a18fc0038019003a00dc01080130212009499a9221010d006e0218005002e006c00fc03b0079006e010800b002e001c00c804b0932006c023846f003e003c8468025008a002433b8063083240543e64045800e006400e8037056204c402280308097005c25c803c80870b04002800b002e010c16d802f0cde00f416d802f000e00648f682b1003604dc43880250b9e09141538bbf06362d52021c0070032005c013800b001200d451087d910660fe433b86830076003a020c007013900fe1d98159227d00f624b800e8077000c0174039800e0062000c001060500de0008286806b00040fd403380020712018c00101f100be00080f4805b00040774029800203a2012c00101cd008600089ae803b00044e9401b8002036200cc00101a5005e00080ca801f0004064400b8002031a004c0010175001e00080cb003600040fd8001000e003c00b80ef0196054c05d82a1135e002495287d901b21ef41d8800b01d1005e00080ef0196054c05d8417014226bc07c8161020e276c08f89f6801700040658007254a431c261912f01b211942dc84970192000c34e80f5018e0c0c03a91888013000424b802f011e0324073802d24d603e2003c001000e26bc00480f9020e007c064800301ea006400b80d90b9e11b4143821501ce00dc06589d3054e0d5c1f7800b088612c497880c1003a1f2406388750229002e2e191db17d62adc5c9807f20b218bc5b28bfd0bfa2fea004c001003e032400180f50032005c06c85cf050e085407389af0196001c261912f03f6476c09e83b101d21a740639055060619bc63a862f054e2f02003c00101960004077800701ce48fc07d4007800203bc0048001003e0324003800301ea07a404c803708ae008405b83031cf603e406c83570b9e26045fe85db00a2030a004c0010012007c0644009800203bc00580f90d26002200fc001003d002e00082870016006200fc4970195004600080108017168c03b4009800203bc21481e9013202cc003818d0b461cbc3d787b307860d442a2400780020062002c0db0003002c0008009032e00141158007003e00949b18da3035212549358262804b000400480050456001c012849504c647b46794009803e002417780e1000a000411582970066026408c8031036200d49b1802904ea00540874029800241043828029035100d600093390002002431f8005045600cc01a8099006206c42e782b10c2601f42ed8a3a806b0a5c17780e1013200d415381a88067000499c8001041600141158009021e000431f8017218e06c415e846512e900a623290aa801300040048229001e028413682c7000e02dc01481b1035219cc121804d053a3c92017c02f033900960128001032d009600380330072000412a803b08ca431c012403b800206a4122802705c205e415e4039806649ac0124033800a000411540258002043a00fc009003d00160048005016600040038025032e00cc0d88039074100ce0008005041601e415e4029800200241149231116216c423281b100ba4d8a012c04100b6001c002802d0166000401287df1d42082c147896700be119491882450351009600480010452001402d809d000e0004904849526c6016c0598001041604141a38263024209548f680ce800b0024002801f800208a2002c025059a00049b18007004a0b04846800100520094160908d003e010400081a90faa1fac75087d9103209141538357208e01cc002846506390096003802500021254131801f207a1f743e980e1000602cc000826d052e004c014c1eb035100960128465003e00b40e540258006007c0008229133e0a7491881a880471fec54c841121b622b40a8401f8002065c0038003000208a40038001001e026400180b70362173c059923f03520fbc1ab82a7003e1ae49b182b10c262e4c03e85da803f0004007923f03520d5c05983ef0132000c05b81b10b9e0a5c3378207003e11949608855102612542278263031a4d8a00fc03705de038404c83b721220db42e180850e022ff42fd8bea8037125406d401981b6004624a80ca8013000400484970017000415f4009800609d2003d33900030024003800b002208fc5ae829f0002) (ReplayFast.packedGroup 3 0x7003200240108015006200e40848003005e00a4006800b0e76003c00d8011000a007401b800700264bc4012801700660ac403e82f520ba00041228ad9265e2e2a00bc025002a00ac018400d802a0044002801b000600bc00b8035001206340218032801300840048015006200d4053801702b2003c2588039021202543f687cb00190056007801109860012007c011000a006c007801d006e007c00a8030803f00840118011000a006c001802f002e00a40138025003e00d4153895300660ac40c682f500161cec2be8bbc803f009c01280230036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34132 : (runProg 6 (evenMask 217) (s34132,get4 s34132 0) p34132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h38 h52 h70 h71 h77 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R Z7817 u104 104),(R u1 Z3 1)⟩,⟨Z913,(R Z4766 u8 8),Z913,Z913⟩,⟨(R u91 Z1585 91),Z5648,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2667 52),(R (R Z6939 u70 70) u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z188,Z3752,Z188,Z188⟩,⟨Z1093,(R Z4884 u8 8),Z1093,Z1093⟩,⟨(R u101 Z1896 101),(R Z5956 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2873,(R (R Z7056 u71 71) u77 77),Z2873,Z2873⟩⟩,⟨⟨Z560,Z4114,Z560,Z560⟩,⟨Z1216,Z5120,Z1216,Z1216⟩,⟨Z2241,(R Z6320 u104 104),Z2241,Z2241⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7329 u77 77),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z760,Z4458,Z760,Z760⟩,⟨(R u91 Z1390 91),Z5404,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,Z6793,Z2443,Z2443⟩,⟨Z3284,Z7566,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z4791 u8 8),Z933,Z933⟩,⟨Z1640,Z5739,Z1640,Z1640⟩,⟨Z2764,(R Z6959 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3825,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨(R u30 Z1109 30),Z4948,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2028,(R Z6052 u70 70),Z2028,Z2028⟩,⟨(R u57 Z2921 57),(R Z7113 u71 71),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4186,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1237,Z5174,Z1237,Z1237⟩,⟨(R Z2352 u45 45),Z6484,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u30 Z3174 30),(R (R Z7380 u77 77) u108 108),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R Z801 u8 8),Z4550,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1425 91),Z5457,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2471,(R Z6862 u104 104),Z2471,Z2471⟩,⟨Z3307,(R Z7615 u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R Z4815 u8 8),Z1001,Z1001⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5783,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2813,(R Z6981 u70 70),Z2813,Z2813⟩⟩,⟨⟨Z482,Z3891,Z482,Z482⟩,⟨Z1148,Z5021,Z1148,Z1148⟩,⟨(R u98 Z2160 98),(R Z6084 u70 70),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2943 121),(R Z7182 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z675,Z4258,Z675,Z675⟩,⟨Z1253,Z5273,Z1253,Z1253⟩,⟨Z2382,(R Z6628 u104 104),Z2382,Z2382⟩,⟨Z3240,(R Z7462 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z819,Z4670,Z819,Z819⟩,⟨(R (R Z1498 u77 77) u94 94),Z5500,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u98 Z2577 98),(R (R Z6899 u70 70) u71 71),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3339,(R Z7667 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3690,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1040 u116 116),(R Z4847 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1815 u97 97),Z5847,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2855,(R (R Z7019 u70 70) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z509,(R Z4034 u8 8),Z509,Z509⟩,⟨Z1189,Z5071,Z1189,Z1189⟩,⟨Z2222,(R Z6204 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z7269 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z4342,(R (R (R Z718 u70 70) u77 77) u94 94),(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R Z1355 u94 94),Z5337,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2424,(R Z6722 u70 70),Z2424,Z2424⟩,⟨Z3268,Z7503,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),(R Z4736 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1515 30),Z5601,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u52 Z2651 52),(R (R Z6918 u70 70) u77 77),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3386,Z7785,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R Z7831 u108 108),(R u1 Z10 1)⟩,⟨Z920,(R Z4772 u8 8),Z920,Z920⟩,⟨(R u91 Z1592 91),Z5661,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2672 52),(R Z6944 u70 70),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z192,Z3757,Z192,Z192⟩,⟨(R u30 Z1097 30),(R Z4888 u8 8),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u101 Z1903 101),(R (R Z6030 u70 70) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2878 52),(R Z7070 u71 71),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z580,Z4134,Z580,Z580⟩,⟨(R Z1224 u8 8),Z5127,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2248,(R Z6370 u104 104),Z2248,Z2248⟩,⟨(R u121 Z3132 121),(R Z7338 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z776 u71 71) u77 77),Z4490,(R (R Z776 u71 71) u77 77),(R (R Z776 u71 71) u77 77)⟩,⟨(R u27 Z1396 27),Z5412,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2447,(R Z6810 u104 104),Z2447,Z2447⟩,⟨Z3292,Z7573,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z941 27),(R Z4795 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z5750,Z1652,Z1652⟩,⟨Z2784,(R Z6965 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z417 1),Z3860,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u30 Z1113 30),Z4957,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2096 121),(R Z6068 u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),(R (R Z7146 u71 71) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z617 u108 108),Z4202,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1241,Z5178,Z1241,Z1241⟩,⟨Z2361,(R (R Z6601 u104 104) u108 108),Z2361,Z2361⟩,⟨Z3192,(R Z7387 u77 77),Z3192,Z3192⟩⟩,⟨⟨Z805,Z4578,Z805,Z805⟩,⟨(R u91 Z1429 91),Z5469,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6884 u70 70) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3311,(R Z7652 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1010,(R Z4822 u8 8),Z1010,Z1010⟩,⟨(R (R Z1787 u33 33) u39 39),Z5792,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7004 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z488,(R Z3986 u8 8),Z488,Z488⟩,⟨Z1160,Z5032,Z1160,Z1160⟩,⟨(R Z2166 u108 108),(R Z6096 u70 70),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7195 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4282,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5309,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,(R Z6642 u108 108),Z2401,Z2401⟩,⟨Z3251,(R Z7467 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z823,Z4690,Z823,Z823⟩,⟨(R u30 Z1503 30),Z5506,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u98 Z2587 98),(R Z6903 u70 70),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3353,(R Z7672 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3696,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1044,(R Z4856 u8 8),Z1044,Z1044⟩,⟨(R u52 Z1824 52),Z5851,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2859,(R Z7024 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z518 27),Z4050,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1198 u71 71),Z5083,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2228,Z6222,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7277 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4362,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1377 27),Z5360,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2431,(R Z6726 u70 70),Z2431,Z2431⟩,⟨Z3272,(R Z7531 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z883,(R Z4747 u8 8),Z883,Z883⟩,⟨(R u30 Z1520 30),Z5610,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u52 Z2655 52),(R (R (R Z6924 u70 70) u77 77) u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3413,(R (R Z7800 u104 104) u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R Z4780 u8 8),Z925,Z925⟩,⟨Z1606,Z5702,Z1606,Z1606⟩,⟨(R u101 Z2734 101),(R Z6950 u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3793,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1101,(R Z4894 u8 8),Z1101,Z1101⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z6035 u70 70),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2894,(R Z7080 u71 71),Z2894,Z2894⟩⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,⟨Z1229,Z5144,Z1229,Z1229⟩,⟨(R u101 Z2310 101),(R Z6418 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7370 u77 77) u104 104) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z781,Z4510,Z781,Z781⟩,⟨(R u27 Z1400 27),Z5433,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2452,(R Z6822 u108 108),Z2452,Z2452⟩,⟨Z3299,Z7604,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),(R Z4800 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1656 u94 94),Z5764,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2794,(R Z6970 u70 70),Z2794,Z2794⟩⟩,⟨⟨(R Z455 u77 77),Z3866,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1125,Z4964,Z1125,Z1125⟩,⟨Z2117,(R (R Z6072 u70 70) u104 104),Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R (R Z7151 u71 71) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4222,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1245,Z5187,Z1245,Z1245⟩,⟨Z2368,(R Z6606 u104 104),Z2368,Z2368⟩,⟨Z3201,(R Z7415 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z811,Z4622,Z811,Z811⟩,⟨(R u30 Z1450 30),Z5478,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2523 121),(R (R Z6888 u70 70) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3315,Z7657,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,(R Z4831 u8 8),Z1026,Z1026⟩,⟨Z1797,Z5813,Z1797,Z1797⟩,⟨Z2837,(R (R (R Z7009 u70 70) u104 104) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z497,(R Z4002 u8 8),Z497,Z497⟩,⟨Z1168,Z5043,Z1168,Z1168⟩,⟨Z2194,(R (R Z6138 u71 71) u104 104),Z2194,Z2194⟩,⟨(R u121 Z2973 121),(R Z7208 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4302,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5317,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2412,Z6678,Z2412,Z2412⟩,⟨Z3259,(R Z7473 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z827,Z4714,Z827,Z827⟩,⟨(R u30 Z1507 30),Z5568,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2632,(R (R Z6909 u70 70) u104 104),Z2632,Z2632⟩,⟨Z3372,(R Z7770 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3719,Z176,Z176⟩,⟨(R (R Z1067 u5 5) u53 53),(R Z4864 u8 8),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u52 Z1828 52),Z5857,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2865 52),(R Z7029 u70 70),(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨(R u91 Z544 91),Z4066,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,Z5090,Z1202,Z1202⟩,⟨Z2232,(R (R Z6265 u77 77) u108 108),Z2232,Z2232⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7300 u77 77) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z729,Z4382,Z729,Z729⟩,⟨(R u91 Z1381 91),Z5377,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,(R (R Z6740 u71 71) u104 104),Z2435,Z2435⟩,⟨Z3276,(R Z7543 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z896,(R Z4753 u8 8),Z896,Z896⟩,⟨(R u27 Z1554 27),Z5632,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2659 52),(R (R Z6929 u70 70) u77 77),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3432,(R Z7805 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z4786 u8 8),Z929,Z929⟩,⟨(R u30 Z1621 30),Z5734,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2742 101),(R Z6954 u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z396,Z3820,Z396,Z396⟩,⟨Z1105,(R Z4900 u8 8),Z1105,Z1105⟩,⟨(R u101 Z1995 101),(R Z6044 u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7099 u71 71) u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z602,Z4166,Z602,Z602⟩,⟨Z1233,Z5153,Z1233,Z1233⟩,⟨Z2329,(R Z6462 u104 104),Z2329,Z2329⟩,⟨(R u121 Z3150 121),(R (R Z7375 u77 77) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z789,Z4530,Z789,Z789⟩,⟨(R u91 Z1421 91),Z5441,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2458,(R Z6857 u104 104),Z2458,Z2458⟩,⟨Z3303,(R Z7609 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,(R Z4806 u8 8),Z985,Z985⟩,⟨(R u98 Z1758 98),Z5775,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2803 u102 102),(R Z6976 u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨(R Z1144 u70 70),Z4988,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2143 u34 34),(R (R Z6076 u70 70) u108 108),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2938 121),(R Z7175 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4242,Z671,Z671⟩,⟨Z1249,Z5191,Z1249,Z1249⟩,⟨(R Z2377 u102 102),(R Z6618 u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨Z815,Z4650,Z815,Z815⟩,⟨Z1488,Z5490,Z1488,Z1488⟩,⟨Z2541,(R (R (R Z6894 u70 70) u71 71) u108 108),Z2541,Z2541⟩,⟨Z3320,(R Z7662 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3647,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1036,(R Z4836 u8 8),Z1036,Z1036⟩,⟨Z1801,Z5824,Z1801,Z1801⟩,⟨Z2849,(R (R Z7014 u70 70) u104 104),Z2849,Z2849⟩⟩,⟨⟨Z504,(R Z4018 u8 8),Z504,Z504⟩,⟨Z1176,Z5055,Z1176,Z1176⟩,⟨(R Z2217 u108 108),(R (R Z6143 u71 71) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7257 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4322,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1325 30),Z5327,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2416,(R Z6716 u70 70),Z2416,Z2416⟩,⟨Z3264,(R Z7493 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u1 Z836 1),Z4730,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u30 Z1511 30),Z5591,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2644 u116 116),(R Z6914 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3378,(R Z7775 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3729,Z184,Z184⟩,⟨Z1073,(R Z4879 u8 8),Z1073,Z1073⟩,⟨(R u52 Z1838 52),Z5870,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2869,(R Z7036 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z554 91),Z4094,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1208,Z5101,Z1208,Z1208⟩,⟨Z2236,(R Z6274 u77 77),Z2236,Z2236⟩,⟨Z3075,(R (R Z7313 u77 77) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z739,Z4418,Z739,Z739⟩,⟨(R u91 Z1385 91),Z5399,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2439,(R (R Z6771 u77 77) u104 104),Z2439,Z2439⟩,⟨Z3280,(R Z7550 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z906,(R Z4761 u8 8),Z906,Z906⟩,⟨(R u27 Z1565 27),Z5636,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2663 52),(R Z6933 u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3439,(R Z7810 u104 104),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R Z7818 u108 108),(R u1 Z5 1)⟩,⟨Z914,(R Z4767 u8 8),Z914,Z914⟩,⟨(R u91 Z1586 91),Z5649,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2668 52),(R Z6940 u70 70),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z189,Z3753,Z189,Z189⟩,⟨Z1094,(R Z4885 u8 8),Z1094,Z1094⟩,⟨(R u101 Z1897 101),(R Z5998 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2874,(R (R (R Z7060 u71 71) u77 77) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,⟨Z1219,Z5123,Z1219,Z1219⟩,⟨Z2242,(R Z6321 u108 108),Z2242,Z2242⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7335 u77 77) u104 104),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4470,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2444,(R Z6798 u104 104),Z2444,Z2444⟩,⟨Z3289,Z7569,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3522,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z934,(R Z4792 u8 8),Z934,Z934⟩,⟨Z1642,Z5747,Z1642,Z1642⟩,⟨Z2768,(R Z6962 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3835,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u30 Z1110 30),Z4949,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z6054 u70 70),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u57 Z2924 57),(R Z7115 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4190,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1238,Z5175,Z1238,Z1238⟩,⟨Z2356,(R Z6570 u104 104),Z2356,Z2356⟩,⟨(R u30 Z3178 30),(R (R Z7381 u77 77) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z802 u8 8),Z4562,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1426 91),Z5460,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2477,(R Z6864 u108 108),Z2477,Z2477⟩,⟨Z3308,(R Z7616 u108 108),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1002 52),(R Z4819 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5784,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2815,(R (R Z7001 u70 70) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z484,(R Z3974 u8 8),Z484,Z484⟩,⟨Z1151,Z5022,Z1151,Z1151⟩,⟨(R u98 Z2161 98),(R Z6090 u70 70),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2944 121),(R Z7185 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z676,Z4266,Z676,Z676⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5294,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2388,(R Z6633 u108 108),Z2388,Z2388⟩,⟨Z3245,(R Z7463 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z820,Z4678,Z820,Z820⟩,⟨(R Z1499 u77 77),Z5503,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u98 Z2584 98),(R (R Z6900 u70 70) u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3341,(R Z7668 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3691,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1041 u116 116),(R Z4851 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1817 u97 97),Z5848,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2856,(R (R Z7020 u70 70) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z510,(R Z4038 u8 8),Z510,Z510⟩,⟨(R Z1195 u71 71),Z5073,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2224,(R Z6206 u108 108),Z2224,Z2224⟩,⟨(R u121 Z2982 121),(R Z7270 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z4346,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R Z1356 u94 94),Z5345,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2427,(R (R Z6723 u70 70) u104 104),Z2427,Z2427⟩,⟨Z3269,(R Z7504 u104 104),Z3269,Z3269⟩⟩,⟨⟨(R u65 Z868 65),(R Z4737 u8 8),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u30 Z1516 30),Z5604,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u52 Z2652 52),(R (R Z6919 u70 70) u77 77),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3388,Z7794,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,Z7836,(R u1 Z15 1)⟩,⟨Z921,(R Z4773 u8 8),Z921,Z921⟩,⟨(R u91 Z1596 91),Z5668,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2673 52),(R Z6945 u70 70),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z1098,(R Z4889 u8 8),Z1098,Z1098⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6031 u70 70) u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2879,(R (R Z7074 u71 71) u104 104),Z2879,Z2879⟩⟩,⟨⟨Z583,Z4138,Z583,Z583⟩,⟨(R Z1225 u8 8),Z5131,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2249,(R Z6372 u104 104),Z2249,Z2249⟩,⟨(R u121 Z3136 121),(R Z7340 u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z777,Z4498,Z777,Z777⟩,⟨(R u27 Z1397 27),Z5416,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2448,(R Z6811 u108 108),Z2448,Z2448⟩,⟨Z3293,Z7575,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),(R Z4796 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1653 u94 94),Z5751,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2788,(R Z6966 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u121 Z2100 121),(R (R Z6069 u70 70) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2930 121),(R (R Z7147 u71 71) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,Z4206,Z621,Z621⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨Z2362,(R (R Z6602 u104 104) u108 108),Z2362,Z2362⟩,⟨Z3195,(R Z7403 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z806,Z4598,Z806,Z806⟩,⟨(R u91 Z1430 91),Z5470,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6885 u70 70) u71 71) u77 77),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3312,(R Z7653 u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R Z4823 u8 8),Z1016,Z1016⟩,⟨(R (R Z1788 u33 33) u39 39),Z5793,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2831 u39 39),(R Z7006 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z492,(R Z3990 u8 8),Z492,Z492⟩,⟨Z1162,Z5033,Z1162,Z1162⟩,⟨Z2170,(R Z6098 u70 70),Z2170,Z2170⟩,⟨(R u57 Z2950 57),Z7196,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4286,Z680,Z680⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5313,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6645 u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3253,(R Z7468 u108 108),Z3253,Z3253⟩⟩,⟨⟨Z824,Z4694,Z824,Z824⟩,⟨(R u30 Z1504 30),Z5507,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2589 u116 116),(R Z6904 u70 70),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3355,Z7679,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z172,Z3708,Z172,Z172⟩,⟨(R Z1063 u5 5),(R Z4857 u8 8),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1825,Z5852,Z1825,Z1825⟩,⟨(R u52 Z2860 52),(R Z7025 u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4054,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1199 u71 71),Z5084,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2229,(R Z6258 u77 77),Z2229,Z2229⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7282,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4366,Z724,Z724⟩,⟨(R u91 Z1378 91),Z5366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,(R Z6728 u70 70),Z2432,Z2432⟩,⟨Z3273,(R (R Z7539 u104 104) u108 108),Z3273,Z3273⟩⟩,⟨⟨Z887,(R Z4748 u8 8),Z887,Z887⟩,⟨(R u30 Z1521 30),Z5612,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u52 Z2656 52),(R (R (R Z6925 u70 70) u77 77) u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3415,(R (R Z7801 u104 104) u108 108),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z4783 u8 8),Z926,Z926⟩,⟨(R u30 Z1608 30),Z5703,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u101 Z2736 101),(R (R Z6951 u70 70) u104 104),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3794,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1102,(R Z4895 u8 8),Z1102,Z1102⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6038 u70 70) u77 77),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2900,(R Z7083 u71 71),Z2900,Z2900⟩⟩,⟨⟨Z592,Z4154,Z592,Z592⟩,⟨Z1230,Z5145,Z1230,Z1230⟩,⟨(R u101 Z2313 101),(R Z6420 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R (R Z7371 u77 77) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,Z4518,Z783,Z783⟩,⟨(R u27 Z1401 27),Z5438,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2453,(R Z6848 u104 104),Z2453,Z2453⟩,⟨Z3300,(R (R Z7605 u104 104) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z973 91),(R Z4801 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,Z5765,Z1657,Z1657⟩,⟨Z2797,(R Z6973 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1128,Z4965,Z1128,Z1128⟩,⟨Z2130,(R (R Z6073 u70 70) u108 108),Z2130,Z2130⟩,⟨(R u121 Z2934 121),(R (R Z7152 u71 71) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4226,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1246,Z5188,Z1246,Z1246⟩,⟨Z2371,(R Z6608 u104 104),Z2371,Z2371⟩,⟨(R Z3206 u94 94),(R Z7416 u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z812,Z4626,Z812,Z812⟩,⟨(R u30 Z1455 30),Z5484,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2525 121),(R (R Z6889 u70 70) u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3316,Z7658,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1027,(R Z4833 u8 8),Z1027,Z1027⟩,⟨Z1798,Z5817,Z1798,Z1798⟩,⟨Z2839,(R (R Z7010 u70 70) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z498,(R Z4006 u8 8),Z498,Z498⟩,⟨Z1170,Z5051,Z1170,Z1170⟩,⟨Z2195,(R (R Z6140 u71 71) u104 104),Z2195,Z2195⟩,⟨(R u121 Z2974 121),(R Z7219 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4306,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1307,Z5320,Z1307,Z1307⟩,⟨Z2413,(R (R Z6713 u70 70) u71 71),Z2413,Z2413⟩,⟨Z3260,Z7474,Z3260,Z3260⟩⟩,⟨⟨Z828,Z4718,Z828,Z828⟩,⟨(R u30 Z1508 30),Z5581,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2639,(R (R Z6910 u70 70) u108 108),Z2639,Z2639⟩,⟨Z3373,(R Z7771 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z177,Z3724,Z177,Z177⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4865 u8 8),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u52 Z1835 52),Z5858,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2866 52),(R Z7030 u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u91 Z546 91),Z4074,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1203,Z5091,Z1203,Z1203⟩,⟨Z2233,(R (R Z6266 u77 77) u108 108),Z2233,Z2233⟩,⟨Z3052,(R Z7301 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z733,Z4398,Z733,Z733⟩,⟨(R u91 Z1382 91),Z5378,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2436,(R Z6746 u71 71),Z2436,Z2436⟩,⟨Z3277,(R Z7544 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z898,(R Z4755 u8 8),Z898,Z898⟩,⟨(R u27 Z1558 27),Z5633,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2660 52),(R (R Z6930 u70 70) u77 77),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3433,(R Z7806 u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z4787 u8 8),Z930,Z930⟩,⟨(R u30 Z1622 30),Z5735,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2745 101),(R Z6956 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3821,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u30 Z1106 30),(R Z4901 u8 8),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1996 101),(R Z6046 u70 70),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7100 u71 71) u108 108),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z603,Z4174,Z603,Z603⟩,⟨Z1234,Z5154,Z1234,Z1234⟩,⟨Z2341,(R Z6464 u104 104),Z2341,Z2341⟩,⟨Z3155,(R (R Z7376 u77 77) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z793,Z4538,Z793,Z793⟩,⟨(R u91 Z1422 91),Z5443,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2460,(R Z6858 u104 104),Z2460,Z2460⟩,⟨Z3304,(R Z7610 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3575,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z989,(R Z4808 u8 8),Z989,Z989⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5776,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2804 u102 102),(R Z6977 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z475,Z3886,Z475,Z475⟩,⟨(R (R Z1145 u70 70) u94 94),Z5013,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R u98 Z2148 98),(R Z6078 u70 70),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2939 121),(R Z7179 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z672,Z4246,Z672,Z672⟩,⟨Z1250,Z5192,Z1250,Z1250⟩,⟨(R Z2379 u102 102),(R Z6620 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3219,Z7432,Z3219,Z3219⟩⟩,⟨⟨Z816,Z4658,Z816,Z816⟩,⟨(R (R Z1494 u77 77) u94 94),Z5491,(R (R Z1494 u77 77) u94 94),(R (R Z1494 u77 77) u94 94)⟩,⟨(R u52 Z2554 52),(R (R Z6895 u70 70) u71 71),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3321,(R Z7664 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R Z1037 u116 116),(R Z4838 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1812 u97 97),Z5828,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2850,(R (R Z7015 u70 70) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z506,(R Z4022 u8 8),Z506,Z506⟩,⟨Z1178,Z5060,Z1178,Z1178⟩,⟨(R Z2219 u108 108),(R (R Z6144 u71 71) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7265 u104 104) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4326,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1331,Z5328,Z1331,Z1331⟩,⟨Z2417,(R Z6717 u70 70),Z2417,Z2417⟩,⟨Z3265,(R Z7494 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u1 Z842 1),(R Z4733 u8 8),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u30 Z1512 30),Z5594,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2645 u116 116),(R Z6915 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3382,(R Z7776 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z185,Z3742,Z185,Z185⟩,⟨Z1089,(R Z4880 u8 8),Z1089,Z1089⟩,⟨(R u98 Z1848 98),Z5871,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u52 Z2870 52),(R (R Z7037 u71 71) u77 77),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4098,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1210,Z5111,Z1210,Z1210⟩,⟨Z2237,(R Z6282 u77 77),Z2237,Z2237⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7320 u77 77),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z740,Z4422,Z740,Z740⟩,⟨(R u91 Z1387 91),Z5400,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2440,(R (R Z6772 u77 77) u108 108),Z2440,Z2440⟩,⟨Z3281,(R Z7551 u108 108),Z3281,Z3281⟩⟩,⟨⟨Z908,(R Z4762 u8 8),Z908,Z908⟩,⟨(R u27 Z1570 27),Z5643,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2664 52),(R Z6934 u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3441,(R Z7811 u104 104),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R Z7822 u108 108),(R u1 Z6 1)⟩,⟨Z916,(R Z4768 u8 8),Z916,Z916⟩,⟨(R u91 Z1590 91),Z5656,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2670 52),(R Z6941 u70 70),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z190,Z3754,Z190,Z190⟩,⟨Z1095,(R Z4886 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z6000 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2876 52),(R (R (R Z7061 u71 71) u77 77) u108 108),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z576,Z4126,Z576,Z576⟩,⟨(R Z1222 u8 8),Z5124,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨Z3105,(R (R Z7336 u77 77) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4474,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u91 Z1392 91),Z5408,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2445,(R Z6799 u108 108),Z2445,Z2445⟩,⟨Z3290,(R Z7570 u104 104),Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z935,(R Z4793 u8 8),Z935,Z935⟩,⟨Z1649,Z5748,Z1649,Z1649⟩,⟨(R Z2775 u53 53),(R (R Z6963 u70 70) u104 104),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨(R u57 Z2067 57),(R Z6056 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R (R Z7137 u71 71) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4194,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1239,Z5176,Z1239,Z1239⟩,⟨Z2358,(R Z6572 u104 104),Z2358,Z2358⟩,⟨Z3186,(R (R Z7382 u77 77) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z803 u8 8),Z4566,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1427 91),Z5462,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6866 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3309,(R Z7617 u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u52 Z1005 52),(R Z4820 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7002 u70 70) u108 108),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z485,(R Z3978 u8 8),Z485,Z485⟩,⟨Z1152,Z5026,Z1152,Z1152⟩,⟨Z2162,(R Z6092 u70 70),Z2162,Z2162⟩,⟨(R u121 Z2945 121),(R Z7186 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4270,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5295,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2389,(R Z6634 u108 108),Z2389,Z2389⟩,⟨Z3246,(R Z7465 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z821,Z4682,Z821,Z821⟩,⟨(R u30 Z1501 30),Z5504,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2585,(R (R Z6901 u70 70) u77 77),Z2585,Z2585⟩,⟨Z3351,(R Z7670 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z165,Z3692,Z165,Z165⟩,⟨Z1042,(R Z4852 u8 8),Z1042,Z1042⟩,⟨Z1818,Z5849,Z1818,Z1818⟩,⟨Z2857,(R (R Z7021 u70 70) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z511,(R Z4042 u8 8),Z511,Z511⟩,⟨Z1196,Z5078,Z1196,Z1196⟩,⟨Z2226,(R Z6208 u108 108),Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7271 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z4354,(R (R (R Z721 u70 70) u77 77) u94 94),(R (R (R Z721 u70 70) u77 77) u94 94)⟩,⟨Z1357,Z5347,Z1357,Z1357⟩,⟨Z2429,(R (R Z6724 u70 70) u108 108),Z2429,Z2429⟩,⟨Z3270,(R Z7505 u108 108),Z3270,Z3270⟩⟩,⟨⟨(R u65 Z875 65),(R Z4741 u8 8),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u30 Z1517 30),Z5605,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u52 Z2653 52),(R (R Z6920 u70 70) u77 77),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3390,(R (R Z7797 u104 104) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3472,Z7852,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z922,(R Z4776 u8 8),Z922,Z922⟩,⟨(R u91 Z1597 91),Z5689,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),(R Z6946 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3763,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1099,(R Z4890 u8 8),Z1099,Z1099⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z6032 u70 70) u71 71),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2887,(R (R Z7075 u71 71) u108 108),Z2887,Z2887⟩⟩,⟨⟨Z588,Z4142,Z588,Z588⟩,⟨(R Z1227 u8 8),Z5134,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2304 101),Z6392,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R (R Z7362 u77 77) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z778,Z4502,Z778,Z778⟩,⟨(R u27 Z1398 27),Z5431,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,Z6816,Z2449,Z2449⟩,⟨Z3294,(R Z7597 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z964 91),(R Z4797 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1654 u94 94),Z5752,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2790,(R Z6968 u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1115 30),Z4962,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2106 121),(R (R Z6070 u70 70) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7149 u71 71) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z630,Z4210,Z630,Z630⟩,⟨Z1243,Z5180,Z1243,Z1243⟩,⟨Z2365,(R (R Z6603 u104 104) u108 108),Z2365,Z2365⟩,⟨Z3196,(R Z7404 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z808,Z4610,Z808,Z808⟩,⟨Z1446,Z5474,Z1446,Z1446⟩,⟨Z2488,(R (R Z6886 u70 70) u71 71),Z2488,Z2488⟩,⟨Z3313,Z7654,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R Z4826 u8 8),Z1018,Z1018⟩,⟨(R Z1789 u33 33),Z5799,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2833,(R Z7007 u70 70),Z2833,Z2833⟩⟩,⟨⟨Z495,(R Z3994 u8 8),Z495,Z495⟩,⟨Z1164,Z5038,Z1164,Z1164⟩,⟨Z2175,(R Z6100 u70 70),Z2175,Z2175⟩,⟨(R u57 Z2952 57),Z7200,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4290,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5314,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6649 u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3257,(R Z7469 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z825,Z4698,Z825,Z825⟩,⟨(R u30 Z1505 30),Z5538,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2594,(R Z6905 u70 70),Z2594,Z2594⟩,⟨Z3357,Z7685,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3716,Z174,Z174⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4858 u8 8),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u52 Z1826 52),Z5853,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2863,(R Z7026 u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u27 Z531 27),Z4058,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1200 u71 71),Z5085,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2230,(R (R Z6262 u77 77) u104 104),Z2230,Z2230⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7295 u77 77),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z726,Z4374,Z726,Z726⟩,⟨(R u91 Z1379 91),Z5369,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2433,(R Z6729 u70 70),Z2433,Z2433⟩,⟨Z3274,(R Z7540 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z892,(R Z4751 u8 8),Z892,Z892⟩,⟨(R u30 Z1525 30),Z5613,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u52 Z2657 52),(R (R Z6926 u70 70) u77 77),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3417,(R (R Z7802 u104 104) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R Z4784 u8 8),Z927,Z927⟩,⟨(R u30 Z1617 30),Z5705,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u101 Z2738 101),(R (R Z6952 u70 70) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3799,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u30 Z1103 30),(R Z4898 u8 8),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6040 u70 70) u77 77),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7087 u71 71) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z593,Z4158,Z593,Z593⟩,⟨Z1231,Z5146,Z1231,Z1231⟩,⟨(R u101 Z2316 101),(R Z6421 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R (R Z7372 u77 77) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z784,Z4522,Z784,Z784⟩,⟨(R u27 Z1402 27),Z5439,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2454,(R Z6849 u108 108),Z2454,Z2454⟩,⟨Z3301,(R Z7606 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z977 91),(R Z4802 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1658 u94 94),Z5770,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2800 u102 102),(R (R Z6974 u70 70) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨Z1134,Z4979,Z1134,Z1134⟩,⟨(R Z2139 u34 34),(R (R Z6074 u70 70) u108 108),(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨(R u121 Z2935 121),(R (R Z7153 u71 71) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4230,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1247,Z5189,Z1247,Z1247⟩,⟨Z2374,(R Z6610 u104 104),Z2374,Z2374⟩,⟨(R Z3207 u94 94),(R Z7426 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z813,Z4638,Z813,Z813⟩,⟨(R u30 Z1457 30),Z5488,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u121 Z2529 121),(R (R Z6892 u70 70) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R (R Z7660 u104 104) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R Z4834 u8 8),Z1029,Z1029⟩,⟨Z1799,Z5819,Z1799,Z1799⟩,⟨Z2840,(R (R Z7011 u70 70) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z499,(R Z4010 u8 8),Z499,Z499⟩,⟨Z1173,Z5052,Z1173,Z1173⟩,⟨Z2207,(R (R Z6141 u71 71) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2975 121),(R Z7230 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z686,Z4314,Z686,Z686⟩,⟨(R u30 Z1318 30),Z5322,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2414,(R Z6714 u70 70),Z2414,Z2414⟩,⟨Z3262,Z7489,Z3262,Z3262⟩⟩,⟨⟨Z829,Z4722,Z829,Z829⟩,⟨(R u30 Z1509 30),Z5583,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2641 u116 116),(R Z6911 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3375,(R Z7773 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z180,Z3726,Z180,Z180⟩,⟨Z1069,(R Z4871 u8 8),Z1069,Z1069⟩,⟨Z1836,Z5863,Z1836,Z1836⟩,⟨Z2867,(R Z7034 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z548 91),Z4078,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1205,Z5095,Z1205,Z1205⟩,⟨Z2234,(R (R Z6267 u77 77) u108 108),Z2234,Z2234⟩,⟨(R u52 Z3069 52),(R Z7304 u77 77),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z735,Z4406,Z735,Z735⟩,⟨(R u91 Z1383 91),Z5379,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2437,(R Z6756 u104 104),Z2437,Z2437⟩,⟨Z3278,(R Z7545 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z904,(R Z4756 u8 8),Z904,Z904⟩,⟨(R u27 Z1559 27),Z5634,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2661 52),(R (R Z6931 u70 70) u77 77),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3434,(R Z7807 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R Z4788 u8 8),Z931,Z931⟩,⟨Z1626,Z5736,Z1626,Z1626⟩,⟨(R u101 Z2746 101),(R Z6957 u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3823,(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨Z1107,(R Z4902 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1998 101),(R Z6048 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2917 57),(R (R Z7110 u71 71) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z608,Z4178,Z608,Z608⟩,⟨Z1235,Z5161,Z1235,Z1235⟩,⟨Z2342,(R Z6466 u108 108),Z2342,Z2342⟩,⟨Z3158,(R (R Z7377 u77 77) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z796,Z4542,Z796,Z796⟩,⟨(R u91 Z1423 91),Z5450,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,(R Z6860 u104 104),Z2464,Z2464⟩,⟨Z3305,(R Z7611 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3579,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z990,(R Z4809 u8 8),Z990,Z990⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5779,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2805 u102 102),(R Z6979 u70 70),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z480,Z3888,Z480,Z480⟩,⟨(R (R Z1146 u70 70) u94 94),Z5014,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2150,(R Z6080 u70 70),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R (R Z7180 u77 77) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z673,Z4250,Z673,Z673⟩,⟨Z1251,Z5198,Z1251,Z1251⟩,⟨(R Z2380 u102 102),(R Z6622 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,(R Z7453 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z817,Z4662,Z817,Z817⟩,⟨(R Z1495 u94 94),Z5493,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u98 Z2573 98),(R (R Z6896 u70 70) u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3326,(R Z7665 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3651,Z161,Z161⟩,⟨(R Z1038 u116 116),(R Z4845 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1813 u97 97),Z5832,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2853,(R (R Z7016 u70 70) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z507,(R Z4026 u8 8),Z507,Z507⟩,⟨Z1183,Z5061,Z1183,Z1183⟩,⟨(R Z2220 u108 108),(R Z6158 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7266 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4330,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1347,Z5334,Z1347,Z1347⟩,⟨Z2418,(R Z6718 u70 70),Z2418,Z2418⟩,⟨Z3266,Z7499,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z859 65),(R Z4734 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1513 30),Z5595,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u52 Z2648 52),(R Z6916 u70 70),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3384,(R Z7777 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z186,Z3743,Z186,Z186⟩,⟨Z1091,(R Z4882 u8 8),Z1091,Z1091⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5872,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u52 Z2871 52),(R (R Z7045 u71 71) u104 104),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u91 Z557 91),Z4106,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1212,Z5115,Z1212,Z1212⟩,⟨Z2239,(R Z6284 u77 77),Z2239,Z2239⟩,⟨(R Z3100 u116 116),(R (R Z7324 u77 77) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z747,Z4430,Z747,Z747⟩,⟨(R u91 Z1388 91),Z5402,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2441,(R Z6785 u104 104),Z2441,Z2441⟩,⟨Z3282,Z7555,Z3282,Z3282⟩⟩,⟨⟨Z909,(R Z4764 u8 8),Z909,Z909⟩,⟨(R u91 Z1580 91),Z5644,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2665 52),(R Z6937 u70 70),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3443,(R Z7815 u104 104),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R Z7826 u108 108),(R u1 Z9 1)⟩,⟨Z918,(R Z4769 u8 8),Z918,Z918⟩,⟨(R u91 Z1591 91),Z5659,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2671 52),(R Z6943 u70 70),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z191,Z3756,Z191,Z191⟩,⟨Z1096,(R Z4887 u8 8),Z1096,Z1096⟩,⟨(R u101 Z1902 101),(R (R Z6029 u70 70) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u52 Z2877 52),(R Z7069 u71 71),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z578,Z4130,Z578,Z578⟩,⟨Z1223,Z5125,Z1223,Z1223⟩,⟨Z2244,Z6354,Z2244,Z2244⟩,⟨(R u57 Z3118 57),(R Z7337 u77 77),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4486,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u91 Z1393 91),Z5409,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2446,Z6804,Z2446,Z2446⟩,⟨Z3291,(R Z7571 u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R Z4794 u8 8),Z936,Z936⟩,⟨Z1651,Z5749,Z1651,Z1651⟩,⟨Z2783,(R (R Z6964 u70 70) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1112 30),Z4955,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u121 Z2093 121),(R Z6066 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2928 57),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4198,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1240,Z5177,Z1240,Z1240⟩,⟨Z2359,(R Z6574 u108 108),Z2359,Z2359⟩,⟨Z3187,(R Z7383 u77 77),Z3187,Z3187⟩⟩,⟨⟨Z804,Z4574,Z804,Z804⟩,⟨(R u91 Z1428 91),Z5468,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6868 u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3310,Z7631,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u52 Z1008 52),(R Z4821 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1786 u33 33) u39 39),Z5789,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7003 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z486,(R Z3982 u8 8),Z486,Z486⟩,⟨Z1158,Z5029,Z1158,Z1158⟩,⟨(R u98 Z2163 98),(R Z6094 u70 70),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z2947 57),(R Z7194 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z678,Z4274,Z678,Z678⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5307,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2392,(R Z6636 u108 108),Z2392,Z2392⟩,⟨Z3247,(R Z7466 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z822,Z4686,Z822,Z822⟩,⟨(R u30 Z1502 30),Z5505,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u98 Z2586 98),(R Z6902 u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3352,(R Z7671 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3694,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1043,(R Z4855 u8 8),Z1043,Z1043⟩,⟨Z1823,Z5850,Z1823,Z1823⟩,⟨Z2858,(R Z7022 u70 70),Z2858,Z2858⟩⟩,⟨⟨Z512,(R Z4046 u8 8),Z512,Z512⟩,⟨(R Z1197 u71 71),Z5082,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2227,Z6214,Z2227,Z2227⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7276 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z4358,(R (R (R Z722 u70 70) u77 77) u94 94),(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨(R Z1358 u94 94),Z5353,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2430,(R Z6725 u70 70),Z2430,Z2430⟩,⟨Z3271,Z7509,Z3271,Z3271⟩⟩,⟨⟨Z878,(R Z4744 u8 8),Z878,Z878⟩,⟨(R u30 Z1518 30),Z5606,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u52 Z2654 52),(R (R Z6923 u70 70) u77 77),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3412,(R (R Z7798 u104 104) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z4777 u8 8),Z924,Z924⟩,⟨(R u91 Z1598 91),Z5691,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),(R Z6947 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3764,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u30 Z1100 30),(R Z4891 u8 8),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z6034 u70 70),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2889,(R Z7079 u71 71),Z2889,Z2889⟩⟩,⟨⟨Z589,Z4146,Z589,Z589⟩,⟨Z1228,Z5136,Z1228,Z1228⟩,⟨(R u101 Z2307 101),Z6402,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R Z7369 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z780,Z4506,Z780,Z780⟩,⟨(R u27 Z1399 27),Z5432,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2450,(R Z6821 u104 104),Z2450,Z2450⟩,⟨Z3297,(R Z7598 u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z967 91),(R Z4799 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1655 u94 94),Z5761,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2792,(R Z6969 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1122,Z4963,Z1122,Z1122⟩,⟨(R Z2112 u97 97),(R (R Z6071 u70 70) u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2932 121),(R (R Z7150 u71 71) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4214,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1244,Z5184,Z1244,Z1244⟩,⟨Z2367,(R (R Z6604 u104 104) u108 108),Z2367,Z2367⟩,⟨Z3198,Z7411,Z3198,Z3198⟩⟩,⟨⟨Z810,Z4614,Z810,Z810⟩,⟨Z1447,Z5477,Z1447,Z1447⟩,⟨(R u121 Z2516 121),(R (R Z6887 u70 70) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3314,Z7655,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,(R Z4827 u8 8),Z1021,Z1021⟩,⟨(R (R Z1791 u33 33) u39 39),Z5811,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2834,(R Z7008 u70 70),Z2834,Z2834⟩⟩,⟨⟨Z496,(R Z3998 u8 8),Z496,Z496⟩,⟨Z1167,Z5039,Z1167,Z1167⟩,⟨Z2193,(R Z6122 u71 71),Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z7207 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z682,Z4298,Z682,Z682⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5316,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2411,(R Z6651 u108 108),Z2411,Z2411⟩,⟨Z3258,(R Z7472 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z826,Z4710,Z826,Z826⟩,⟨(R u30 Z1506 30),Z5547,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u52 Z2600 52),(R Z6908 u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3359,(R (R Z7769 u104 104) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3718,Z175,Z175⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4863 u8 8),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1827,Z5854,Z1827,Z1827⟩,⟨(R u52 Z2864 52),(R Z7028 u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4062,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z5089,Z1201,Z1201⟩,⟨Z2231,(R (R Z6264 u77 77) u104 104),Z2231,Z2231⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7299 u77 77) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,Z4378,Z728,Z728⟩,⟨(R u91 Z1380 91),Z5376,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2434,(R Z6730 u70 70),Z2434,Z2434⟩,⟨Z3275,(R Z7541 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z894,(R Z4752 u8 8),Z894,Z894⟩,⟨(R u30 Z1526 30),Z5614,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u52 Z2658 52),(R (R Z6927 u70 70) u77 77),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3418,(R Z7803 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,(R Z4785 u8 8),Z928,Z928⟩,⟨(R u30 Z1620 30),Z5729,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 Z2740 101),(R Z6953 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3811,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u30 Z1104 30),(R Z4899 u8 8),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6042 u70 70),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7094 u71 71),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,⟨Z1232,Z5147,Z1232,Z1232⟩,⟨(R Z2325 u77 77),(R Z6423 u108 108),(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u121 Z3149 121),(R (R Z7374 u77 77) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z787,Z4526,Z787,Z787⟩,⟨(R u27 Z1404 27),Z5440,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,(R (R Z6856 u104 104) u108 108),Z2455,Z2455⟩,⟨Z3302,(R Z7607 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3572,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z980 91),(R Z4804 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1752 98),Z5771,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2802 u102 102),(R (R Z6975 u70 70) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨(R (R Z1142 u70 70) u94 94),Z4986,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2140,(R (R Z6075 u70 70) u108 108),Z2140,Z2140⟩,⟨(R u121 Z2936 121),(R (R Z7156 u71 71) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4238,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1248,Z5190,Z1248,Z1248⟩,⟨(R Z2376 u102 102),(R Z6612 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3209 u94 94),(R Z7427 u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z814,Z4646,Z814,Z814⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨(R Z2537 u97 97),(R (R (R Z6893 u70 70) u71 71) u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3319,(R Z7661 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1032,(R Z4835 u8 8),Z1032,Z1032⟩,⟨Z1800,Z5820,Z1800,Z1800⟩,⟨Z2841,(R (R Z7013 u70 70) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z501,(R Z4014 u8 8),Z501,Z501⟩,⟨Z1175,Z5053,Z1175,Z1175⟩,⟨Z2214,(R (R Z6142 u71 71) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2976 121),Z7235,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4318,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1324 30),Z5323,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2415,(R (R Z6715 u70 70) u77 77),Z2415,Z2415⟩,⟨Z3263,Z7492,Z3263,Z3263⟩⟩,⟨⟨Z830,Z4726,Z830,Z830⟩,⟨(R u30 Z1510 30),Z5587,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2642 u116 116),(R Z6912 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3376,(R Z7774 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z182,Z3727,Z182,Z182⟩,⟨Z1070,(R Z4876 u8 8),Z1070,Z1070⟩,⟨(R u52 Z1837 52),Z5869,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2868,(R Z7035 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z550 91),Z4082,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1206,Z5098,Z1206,Z1206⟩,⟨Z2235,(R (R Z6268 u77 77) u108 108),Z2235,Z2235⟩,⟨(R u52 Z3072 52),(R (R Z7312 u77 77) u104 104),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z738,Z4410,Z738,Z738⟩,⟨(R u91 Z1384 91),Z5393,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,(R Z6757 u108 108),Z2438,Z2438⟩,⟨Z3279,(R Z7547 u108 108),Z3279,Z3279⟩⟩,⟨⟨Z905,(R Z4757 u8 8),Z905,Z905⟩,⟨(R u27 Z1560 27),Z5635,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2662 52),(R Z6932 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3437,(R Z7809 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z4789 u8 8),Z932,Z932⟩,⟨Z1631,Z5737,Z1631,Z1631⟩,⟨Z2753,(R Z6958 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3824,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨Z1108,(R Z4903 u8 8),Z1108,Z1108⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6050 u70 70),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u57 Z2918 57),(R (R Z7111 u71 71) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z612,Z4182,Z612,Z612⟩,⟨Z1236,Z5168,Z1236,Z1236⟩,⟨Z2345,(R Z6468 u108 108),Z2345,Z2345⟩,⟨(R u30 Z3173 30),(R (R Z7378 u77 77) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z799 u8 8),Z4546,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1424 91),Z5452,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2465,(R Z6861 u104 104),Z2465,Z2465⟩,⟨Z3306,(R Z7613 u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨(R u52 Z999 52),(R Z4810 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5780,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2806,(R Z6980 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z481,Z3890,Z481,Z481⟩,⟨(R (R Z1147 u70 70) u94 94),Z5018,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u98 Z2152 98),(R Z6082 u70 70),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2942 121),(R (R Z7181 u77 77) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4254,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1252,Z5219,Z1252,Z1252⟩,⟨(R Z2381 u102 102),(R Z6624 u104 104),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3239,(R (R Z7461 u104 104) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z818,Z4666,Z818,Z818⟩,⟨(R (R Z1496 u77 77) u94 94),Z5499,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2574,(R (R Z6898 u70 70) u71 71),Z2574,Z2574⟩,⟨Z3337,(R Z7666 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3689,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1039 u116 116),(R Z4846 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1814 u97 97),Z5843,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2854,(R (R Z7017 u70 70) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z508,(R Z4030 u8 8),Z508,Z508⟩,⟨Z1187,Z5069,Z1187,Z1187⟩,⟨(R Z2221 u108 108),(R Z6202 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7267 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z710,Z4334,Z710,Z710⟩,⟨Z1353,Z5335,Z1353,Z1353⟩,⟨Z2420,(R Z6719 u70 70),Z2420,Z2420⟩,⟨Z3267,Z7500,Z3267,Z3267⟩⟩,⟨⟨(R u65 Z862 65),(R Z4735 u8 8),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u30 Z1514 30),Z5596,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u52 Z2649 52),(R (R Z6917 u70 70) u77 77),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,(R Z7781 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z187,Z3750,Z187,Z187⟩,⟨Z1092,(R Z4883 u8 8),Z1092,Z1092⟩,⟨(R u101 Z1895 101),(R Z5954 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u52 Z2872 52),(R (R Z7046 u71 71) u108 108),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u91 Z558 91),Z4110,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1214,Z5116,Z1214,Z1214⟩,⟨Z2240,(R Z6318 u104 104),Z2240,Z2240⟩,⟨(R Z3101 u108 108),(R (R Z7325 u77 77) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z757,Z4446,Z757,Z757⟩,⟨(R u91 Z1389 91),Z5403,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2442,(R Z6786 u108 108),Z2442,Z2442⟩,⟨Z3283,Z7565,Z3283,Z3283⟩⟩,⟨⟨Z910,(R Z4765 u8 8),Z910,Z910⟩,⟨(R u91 Z1584 91),Z5647,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2666 52),(R (R Z6938 u70 70) u104 104),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3445,(R Z7816 u104 104),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34132 ok34132)
