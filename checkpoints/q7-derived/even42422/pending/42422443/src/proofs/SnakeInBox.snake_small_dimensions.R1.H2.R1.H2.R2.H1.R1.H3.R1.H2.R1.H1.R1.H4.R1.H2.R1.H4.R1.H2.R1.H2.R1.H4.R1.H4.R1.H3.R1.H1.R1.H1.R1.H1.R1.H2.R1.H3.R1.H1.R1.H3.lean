import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s43996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980582645) (lf 8707854079378573721626) (lf 57349)) (node (lf 855771350710796430) (lf 3285391) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697948) (lf 1135043458626453624) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025195735) (lf 9298239987019668127816) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 13356032135) (lf 139104664527037) (lf 130856648556636) (lf 13356032135)) (node (lf 3154436131) (lf 878288799225069596) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821732469624815622) (lf 7895918118056491204636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 122054918258696) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 15944596496403) (lf 3162383) (lf 8781695128555888640080) (lf 15944596496403)) (node (lf 129754989961356) (lf 900827139132686376) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448519) (lf 8265096193911231774748) (lf 14027448519) (lf 14027448519)) (node (lf 136904835899561) (lf 8191020979543525720078) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 102815008792731) (lf 3522881) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526441) (lf 1080971125435793466) (lf 12953526441) (lf 12953526441)) (node (lf 122060220809366) (lf 9150620980841263448104) (lf 122060220809366) (lf 122060220809366)) (node (lf 110621361578709332567834702) (lf 120956211920916) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 1204359) (lf 206716307046456) (lf 107763145932836) (lf 1204359)) (node (lf 1297071879068287000) (lf 3424633) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575599) (lf 7084261376612771282968) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 9150666049822886068324) (lf 6510338141) (lf 6510338141))) (node (node (lf 13490266249) (lf 140203773386943) (lf 129754989428796) (lf 13490266249)) (node (lf 57727112241161) (lf 963877533110681628) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 9150341751067296202780) (lf 57729259986953) (lf 57729259986953)) (node (lf 13208337187768711561254) (lf 7305577262904345001996) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 99516339658901) (lf 3195163) (lf 8707908159957497610334) (lf 99516339658901)) (node (lf 1482805) (lf 878307491996762156) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756686) (lf 9298185919634883772444) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 909419) (lf 120955809267726) (lf 909419) (lf 909419))) (node (node (lf 33537051025429) (lf 3195211) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065261210) (lf 1144021520621748288) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853203) (lf 9150539918246993887276) (lf 14832853203) (lf 14832853203)) (node (lf 8855513644349823500462) (lf 8707800032884510294036) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 2483134469) (lf 16980599003) (lf 1540156) (lf 2483134469)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 8855211858086892765208) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772475619) (lf 84671522357256) (lf 15772475619) (lf 15772475619))) (node (node (lf 1215997190170861574) (lf 16980517057) (lf 8707854102468317904964) (lf 1215997190170861574)) (node (lf 128105521160329) (lf 783713205909569566) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 6862972507520915324956) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755045) (lf 1146892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838725143) (lf 3424553) (lf 5838725143) (lf 5838725143)) (node (lf 1098981675520925860) (lf 900815592314437678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134419) (lf 8855392005370522796062) (lf 14430134419) (lf 14430134419)) (node (lf 68726792429613) (lf 120955809267726) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 103914386186389) (lf 3408215) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 1135023663659057236) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 9297996781644673400884) (lf 68725718556701) (lf 68725718556701)) (node (lf 16175194345) (lf 8117306067439661121562) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1006706695) (lf 14020088513050675216444) (lf 129755660517446) (lf 1006706695)) (node (lf 95119098552453) (lf 878307490654584856) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 8855446045267516456984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 64328208785445) (lf 129751499767816) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 114358739894408) (lf 3252619) (lf 8707854103567829532742) (lf 114358739894408)) (node (lf 3020201997) (lf 1026927928028200990) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 9297969746852769595420) (lf 1794243) (lf 1794243)) (node (lf 66528037642281) (lf 8560226075896518934540) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84122774184073) (lf 3522869) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954029718) (lf 900827139937992756) (lf 104465954029718) (lf 104465954029718)) (node (lf 134705007206597) (lf 9297996775047603634216) (lf 134705007206597) (lf 134705007206597)) (node (lf 1080994218402152620) (lf 6936669407425293664276) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080595983) (lf 3514795) (lf 2080595983) (lf 2080595983)) (node (lf 103916399665325) (lf 1117015865977405536) (lf 103916399665325) (lf 103916399665325)) (node (lf 1008927827197329564) (lf 9150539925943575281722) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2007251) (lf 8781496940485470027802) (lf 2007251) (lf 2007251))))) (node (node (node (node (lf 155655) (lf 16980549861) (lf 8781695098869074690074) (lf 155655)) (node (lf 999903581552427150) (lf 3441009) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 5829873772398985314328) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 8855473099850629562452) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9740061028098481635332) (lf 2089087) (lf 129757942218856) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 774704902311346204) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 9297870667660967264284) (lf 127008023044231) (lf 127008023044231)) (node (lf 134705543946405) (lf 8560280116893024223240) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801155093) (lf 3293455) (lf 129757136912476) (lf 46732801155093)) (node (lf 3154436111) (lf 1008913530189774888) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 9298113862040845713436) (lf 14966972615) (lf 14966972615)) (node (lf 136904835670185) (lf 8191048001141289992206) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 1144021520219095098) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 6641611587432091074604) (lf 1794139) (lf 1794139)) (node (lf 132507192090855) (lf 130851816718356) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 1335435) (lf 136905574121656) (lf 8707755005684329529380) (lf 1335435)) (node (lf 1297089473536032792) (lf 3539321) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819325087) (lf 6641584554839210524696) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 9298276037806919712880) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1171595) (lf 17114833121) (lf 8781695117560772362300) (lf 1171595)) (node (lf 10920724715757726105608) (lf 1035913685531148316) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874249) (lf 6641602571436743295004) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777095) (lf 84671790792716) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117110136316053) (lf 3326235) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608667668) (lf 1008913530458210348) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 15101206729) (lf 9298194926834138529820) (lf 15101206729) (lf 15101206729)) (node (lf 15906726115) (lf 130851414065166) (lf 15906726115) (lf 15906726115))) (node (node (lf 51131384569883) (lf 3342667) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 1026930679290298440) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 9298239971626505338924) (lf 16846151899) (lf 16846151899)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 114362363281476) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 878287699444989976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 7822203197156533583896) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873598982) (lf 16711950529) (lf 8707908145663846449220) (lf 9961593105864873598982)) (node (lf 1044936279962468488) (lf 878304192522305566) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 8264925057125391384604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243913) (lf 129751768203276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429659287) (lf 3195179) (lf 14429659287) (lf 14429659287)) (node (lf 516153) (lf 1008901983371526190) (lf 516153) (lf 516153)) (node (lf 51132995625029) (lf 9298194927933650157598) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429788191944845590572) (lf 130851414065166) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 121508719730843) (lf 3490139) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 1026938375871692886) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043740) (lf 8486403092794760036404) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 132507057856721) (lf 107762474844186) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1543626759) (lf 16980599005) (lf 122059750096976) (lf 1543626759)) (node (lf 99517413499013) (lf 1008889885857701912) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 8855464059666025971736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 107598678076773038304034852) (lf 8560136001704948105224) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1204243) (lf 3547567) (lf 8781695123058330501190) (lf 1204243)) (node (lf 7315234829) (lf 1116979578335592478) (lf 7315234829) (lf 7315234829)) (node (lf 1925259) (lf 8264979100320919928860) (lf 1925259) (lf 1925259)) (node (lf 136904835916005) (lf 129751768203276) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 101165338640532) (lf 3473719) (lf 101165338640532) (lf 101165338640532)) (node (lf 3825639449) (lf 1026927929504596020) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 8855337967672552390696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1957999) (lf 8191048004439824875540) (lf 1957999) (lf 1957999))) (node (node (lf 6375596055) (lf 3359079) (lf 6375596055) (lf 6375596055)) (node (lf 139100906021021) (lf 1035953271707844708) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 9298239979323086733370) (lf 1826911) (lf 1826911)) (node (lf 137455329886418) (lf 8560172040397571784730) (lf 137455329886418) (lf 137455329886418))))) (node (node (node (node (lf 548883) (lf 16443547829) (lf 114360215797796) (lf 548883)) (node (lf 6509813789) (lf 3359091) (lf 6509813789) (lf 6509813789)) (node (lf 8523358271) (lf 6641530511643681980440) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 9372026969911710318676) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9740205152083657170948) (lf 1720444884831944766) (lf 8117450201319434911804) (lf 9740205152083657170948)) (node (lf 11745419427) (lf 878300893853155356) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 6641584557038233780252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 8781713103371979554824) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83418980840616371656237074) (lf 3178773) (lf 130856782774366) (lf 83418980840616371656237074)) (node (lf 11142328850567594819598) (lf 1116999921246863400) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972559) (lf 8412724189696705167388) (lf 14966972559) (lf 14966972559)) (node (lf 9150634525732254580904) (lf 90169483231246) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 8043618171440365453450) (lf 3162439) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228358203) (lf 1008911878976176192) (lf 4228358203) (lf 4228358203)) (node (lf 6241869851) (lf 8264952087519248678956) (lf 6241869851) (lf 6241869851)) (node (lf 140203907735727) (lf 8781496937186935144468) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1597603) (lf 8389615707) (lf 122056797306916) (lf 1597603)) (node (lf 319523) (lf 3391869) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 8486258962213521129496) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095056) (lf 76974940848136) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 147337511018500) (lf 17114800321) (lf 114362363281476) (lf 147337511018500)) (node (lf 10920940896786378440712) (lf 1116999920441557020) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595147973) (lf 7822194192156302082076) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143297191) (lf 8117261023746805940236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230220957885309074) (lf 3326241) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 1116999921515298860) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 9298275991627431346204) (lf 1728595) (lf 1728595)) (node (lf 1126030764565946594) (lf 8117450176030667472910) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 4093878285) (lf 3260753) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504365) (lf 1135017070347386952) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 9150539919346505515054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 62129722695761) (lf 8560289130689348747284) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221568645) (lf 2072701) (lf 127556503011396) (lf 13221568645)) (node (lf 88255274414894044227608580) (lf 878294296514854936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 9371756720948718764056) (lf 1859779) (lf 1859779)) (node (lf 55531981545509) (lf 8191093033839028895752) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 13892837519) (lf 1144052860462039232) (lf 8191291226307494019142) (lf 13892837519)) (node (lf 7181033517) (lf 900827138461597726) (lf 7181033517) (lf 7181033517)) (node (lf 876623) (lf 9150368772665060474908) (lf 876623) (lf 876623)) (node (lf 57731273269289) (lf 8117414146134136815628) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14429708439) (lf 3440943) (lf 14429708439) (lf 14429708439)) (node (lf 516119) (lf 1080971124630487086) (lf 516119) (lf 516119)) (node (lf 64327672045589) (lf 7822194198753371848744) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507057873069) (lf 8560289127390813863950) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 121508719730829) (lf 3293533) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 1135024766928781398) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 139103053766869) (lf 8855473082258443518004) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007733) (lf 120956614574106) (lf 1007733) (lf 1007733)))) (node (node (node (lf 9597689991) (lf 139105067049149) (lf 1802332) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 1080947482781679640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 9150666008041444212760) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 8560172030501967134728) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10109185061857406386195) (lf 3227913) (lf 127557308317776) (lf 10109185061857406386195)) (node (lf 59927477723149) (lf 1144001176099864606) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449747535) (lf 9150422815860589019164) (lf 7449747535) (lf 7449747535)) (node (lf 132506789404841) (lf 8707863078881247084556) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705081) (lf 1135014320561684532) (lf 8120705081) (lf 8120705081)) (node (lf 9003002017000365523092) (lf 8855392010868080934952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826572574823) (lf 6936714443421567451156) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 52228882882575) (lf 3506535) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557073053) (lf 1144039662764933220) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701855) (lf 8855392028460266979400) (lf 69825498701855) (lf 69825498701855)) (node (lf 8121131093) (lf 8117504225823265783834) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1204357) (lf 206716307144808) (lf 129753378816036) (lf 1204357)) (node (lf 4362313753) (lf 3539315) (lf 4362313753) (lf 4362313753)) (node (lf 4228243487) (lf 8412417942723020161048) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 9298185957018279116896) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10268778629) (lf 17114816703) (lf 114361826410556) (lf 10268778629)) (node (lf 15503515783) (lf 900805696709787676) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 8264898035527627112476) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273482311) (lf 8559928838321111941132) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117108257235091) (lf 3326229) (lf 8560289170271767347292) (lf 117108257235091)) (node (lf 130854635823270) (lf 878297596391964716) (lf 130854635823270) (lf 130854635823270)) (node (lf 62128917192777) (lf 9371954881531346681884) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946378253) (lf 3408201) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751533025091610) (lf 1080971125838446656) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6107586587) (lf 8265006130714777223212) (lf 6107586587) (lf 6107586587)) (node (lf 140203773452463) (lf 8560172037099036901396) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1409359877) (lf 8255266875) (lf 8191345250811324891172) (lf 1409359877)) (node (lf 15235080355) (lf 3539325) (lf 15235080355) (lf 15235080355)) (node (lf 4362575929) (lf 6641602569237720039448) (lf 4362575929) (lf 4362575929)) (node (lf 6913024035) (lf 81372987424776) (lf 6913024035) (lf 6913024035))) (node (node (lf 11610988677) (lf 16980582641) (lf 127556503011396) (lf 11610988677)) (node (lf 128104447402121) (lf 756691608145297438) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8855211860285916020764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071984270166769830) (lf 8117306059743079727116) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (node (lf 134702859460773) (lf 878300895061114926) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150867) (lf 8412490003615593103390) (lf 14430150867) (lf 14430150867)) (node (lf 68726792478765) (lf 8781532962685419290638) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51129237020685) (lf 3391829) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 1026937276360065108) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 9298276001523035996206) (lf 68725718605853) (lf 68725718605853)) (node (lf 1657386792527921232) (lf 8781695095570539806740) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 11074183301) (lf 68727329366077) (lf 1622086) (lf 11074183301)) (node (lf 99517413499043) (lf 878297595049787416) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 8265042148516679974936) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731139018789) (lf 1114120) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026924169) (lf 3162371) (lf 122059079008326) (lf 14026924169)) (node (lf 1342130966965354530) (lf 963877533244899358) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695939) (lf 7084360458003596869660) (lf 1695939) (lf 1695939)) (node (lf 66527500738633) (lf 7674737324360576057356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1677910025) (lf 3391797) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 1135014320159031342) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509764628) (lf 9297942731852075089960) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104396091621) (lf 8781695092272004923406) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 990895282651873420) (lf 3318163) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187765) (lf 1080987065200279648) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890928797) (lf 8412616119798322495546) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007699) (lf 130852219371546) (lf 1007699) (lf 1007699)))) (node (node (node (lf 10134610055) (lf 16980484317) (lf 1949806) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 1116999920173121560) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56629748359175) (lf 6862900449926877265948) (lf 56629748359175) (lf 56629748359175)) (node (lf 130307766132933) (lf 8560181037701221892104) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403111059) (lf 3244301) (lf 8707854109065387671632) (lf 10403111059)) (node (lf 130304812884109) (lf 878297596123529256) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 8412616103305648078876) (lf 5302181903) (lf 5302181903)) (node (lf 136905372803301) (lf 6051198666989325418510) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10404368998033204142098) (lf 3375425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 954870335869190202) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 8486529186987256873000) (lf 122609976631495) (lf 122609976631495)) (node (lf 61030076833839) (lf 8781388850795878055956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 122606218076303) (lf 3244397) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971885) (lf 1144040762276560998) (lf 139100905971885) (lf 139100905971885)) (node (lf 105784551419033653416149022) (lf 9150611991234194735176) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566517) (lf 127553684439066) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155653) (lf 16712114405) (lf 8781641055673546145818) (lf 155653)) (node (lf 999886538786652302) (lf 3309935) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401632412) (lf 1144050657881211000) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862871) (lf 8412724220483030745172) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7305658333200028598407) (lf 139104664395965) (lf 127558247841886) (lf 7305658333200028598407)) (node (lf 6912532515) (lf 756690508633669660) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821735768159698950) (lf 8264852999531353325596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081079493) (lf 127552476479496) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 46730922074131) (lf 3211535) (lf 8781713142954398154832) (lf 46730922074131)) (node (lf 1062952877763625100) (lf 954870334661230632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966989007) (lf 8412670146501176623132) (lf 14966989007) (lf 14966989007)) (node (lf 128108474212521) (lf 84671925010446) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 120407194837147) (lf 3547567) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526425) (lf 1116999922454822970) (lf 12953526425) (lf 12953526425)) (node (lf 118211594469526) (lf 9298194933431208296488) (lf 118211594469526) (lf 118211594469526)) (node (lf 110620845065368920025317422) (lf 122055723565076) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1335431) (lf 16712114409) (lf 7674737337554715590692) (lf 1335431)) (node (lf 1297089471254331416) (lf 3449251) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575583) (lf 8264852997332330070040) (lf 12953575583) (lf 12953575583)) (node (lf 6510338129) (lf 9150666050922397696102) (lf 6510338129) (lf 6510338129))) (node (node (lf 110512261243017) (lf 1148555359906676926) (lf 8560280145480326545468) (lf 110512261243017)) (node (lf 31338833158153) (lf 1008892087766876188) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9297915703657241051164) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208364209916567142438) (lf 81373255860236) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 117108525703317) (lf 3244315) (lf 8781695136252470034526) (lf 117108525703317)) (node (lf 33538930286613) (lf 900827139401121836) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513271053890756680) (lf 9371972895929856196636) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 876643) (lf 122055320911886) (lf 876643) (lf 876643))) (node (node (lf 51129237069845) (lf 3244363) (lf 51129237069845) (lf 51129237069845)) (node (lf 137451571470490) (lf 954873085252239432) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846135515) (lf 9298113870836938735660) (lf 16846135515) (lf 16846135515)) (node (lf 9372026984762365821102) (lf 120956211920916) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 4630618117) (lf 16980598971) (lf 127555966140476) (lf 4630618117)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 9150359763266782461976) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 84671522357256) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014782356905990) (lf 16980385985) (lf 8560289157077627813956) (lf 1216014782356905990)) (node (lf 828755251310133384) (lf 810734803673841694) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044949476249747652) (lf 7379481341585722294300) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273498697) (lf 120955675049996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268893331) (lf 3457321) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925844) (lf 900827139535339566) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14698569875) (lf 9298113863140357341214) (lf 14698569875) (lf 14698569875)) (node (lf 13429788193594314408036) (lf 122055320911886) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 121506572230805) (lf 3424599) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221912093) (lf 1135023667417153620) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861204) (lf 8265006135112823734324) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 132507192074449) (lf 8191093043734633545754) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1543577607) (lf 14020088513050138345532) (lf 130855172161606) (lf 1543577607)) (node (lf 125905692598437) (lf 900827138058944536) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9150593950447406153752) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13959807116) (lf 3318163) (lf 8560289158177139441734) (lf 13959807116)) (node (lf 7315234853) (lf 1035935127282958366) (lf 7315234853) (lf 7315234853)) (node (lf 1925315) (lf 7084387479601361141788) (lf 1925315) (lf 1925315)) (node (lf 62129453998121) (lf 120955675049996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 101715094446217) (lf 3359031) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 954870335466537012) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 7822320299542938452008) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135039063399415980) (lf 7231817312605183361044) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 4228112411) (lf 3375461) (lf 4228112411) (lf 4228112411)) (node (lf 139100906021045) (lf 1135030260728823904) (lf 139100906021045) (lf 139100906021045)) (node (lf 1135030266232520860) (lf 9298113878533520130106) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056419) (lf 107762474844186) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 286727) (lf 16980549845) (lf 8781713113267584204826) (lf 286727)) (node (lf 8191210140077751713934) (lf 3457393) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592315) (lf 6198808653873847435288) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612375) (lf 9150621005030519259220) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9740205143286557491204) (lf 69826438225983) (lf 130857453863016) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 878296495806578716) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489772093634) (lf 9371657643955939688476) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9003074085041039229124) (lf 8781641045777941495816) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46732801187861) (lf 3326223) (lf 130856648556636) (lf 46732801187861)) (node (lf 4228243471) (lf 1026927928699289640) (lf 4228243471) (lf 4228243471)) (node (lf 16040714439) (lf 9371900838335818137628) (lf 16040714439) (lf 16040714439)) (node (lf 9150666052579048063176) (lf 8559982882616152113166) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6862900449933387776138) (lf 3260741) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 900827140743299136) (lf 16711622809) (lf 16711622809)) (node (lf 6376104027) (lf 9297942734051098345516) (lf 6376104027) (lf 6376104027)) (node (lf 132507192090799) (lf 103364025614356) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1597579) (lf 2056315) (lf 114360215797796) (lf 1597579)) (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 7379454317788934766616) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 9372081028500401651824) (lf 15101321437) (lf 15101321437))) (node (node (lf 1269899) (lf 17114833089) (lf 7674737355146901635140) (lf 1269899)) (node (lf 10920940896786378440740) (lf 1035935127148740636) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12101532530700077023300) (lf 6862963500321660567580) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407277777063) (lf 6936669403027247153164) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363716799950966136868) (lf 1026927928967725100) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 9150666010240467468316) (lf 16174948553) (lf 16174948553)) (node (lf 16846266603) (lf 103363622961166) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946329101) (lf 3178833) (lf 1946329101) (lf 1946329101)) (node (lf 35738222026797) (lf 1035937878545055816) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070875) (lf 9372080991117006307372) (lf 14967070875) (lf 14967070875)) (node (lf 62129856946281) (lf 130851816718356) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 9463472261) (lf 16846250171) (lf 1605700) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 711652313336627224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 8264925054926368129048) (lf 1614019) (lf 1614019)) (node (lf 59930430972003) (lf 7231862342004387381256) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 10671480967) (lf 16175079617) (lf 8781695121958818873412) (lf 10671480967)) (node (lf 1044936279962452104) (lf 864777999202385950) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044949476249747592) (lf 8412499009715336232988) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454243881) (lf 130851279847436) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671546515) (lf 3244331) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 1008913530592428078) (lf 466983) (lf 466983)) (node (lf 46734814781461) (lf 9298239963929923944478) (lf 46734814781461) (lf 46734814781461)) (node (lf 13429788193594314358828) (lf 8191345238716696985614) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 103914386137229) (lf 3178845) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 1035945575126450262) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441811996) (lf 8486511179185817124916) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16175177937) (lf 108861986488346) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2617368583) (lf 16980598973) (lf 127557308317776) (lf 2617368583)) (node (lf 125906229502117) (lf 1008913529116033048) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 9150611964845915668504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132963) (lf 7305793433487435923464) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1812111379) (lf 3383707) (lf 8781713137456840015942) (lf 1812111379)) (node (lf 33538124849165) (lf 1116999920575774750) (lf 33538124849165) (lf 33538124849165)) (node (lf 1053962173398139018) (lf 8412553052910864777244) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 128108608659657) (lf 130851279847436) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 101165338640520) (lf 3522871) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639541) (lf 1035935128759353396) (lf 8120639541) (lf 8120639541)) (node (lf 990909030104334484) (lf 9150485872852442087464) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856929895) (lf 8559982885914686996500) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6375596047) (lf 3408231) (lf 6375596047) (lf 6375596047)) (node (lf 106115557138605) (lf 1080989267981631588) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825498701915) (lf 9298276008120105762874) (lf 69825498701915) (lf 69825498701915)) (node (lf 2007157) (lf 8781532969282489057306) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 9518817198302440767492) (lf 16443416757) (lf 1343524) (lf 9518817198302440767492)) (node (lf 4362330137) (lf 3391859) (lf 4362330137) (lf 4362330137)) (node (lf 4228341807) (lf 7084252369413516525592) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 9298276022413756923988) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10268778631) (lf 1720444884026638398) (lf 8560172059089269456956) (lf 10268778631)) (node (lf 15503515811) (lf 837755301926486044) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 6862945485923151052828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 78074720927756) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980840616371454885892) (lf 3195157) (lf 129757942218856) (lf 83418980840616371454885892)) (node (lf 131403384938639) (lf 1135014319756378152) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 8855446047466539712540) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052579047833768) (lf 8117306060842591354894) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 8043618172539877081226) (lf 3211591) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124059) (lf 1008913531800387648) (lf 4094124059) (lf 4094124059)) (node (lf 6376087635) (lf 9297969755648862617644) (lf 6376087635) (lf 6376087635)) (node (lf 140203773485287) (lf 107762072190996) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 7158066364012550996100) (lf 8389615675) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 811043) (lf 3416479) (lf 811043) (lf 811043)) (node (lf 9371810785588751483038) (lf 8855193843688383250456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 6051171642093026263048) (lf 6913040483) (lf 6913040483))) (node (node (lf 147337511141389) (lf 17114734817) (lf 8560226106682844512324) (lf 147337511141389)) (node (lf 10920940896786378424328) (lf 1134992877333479452) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 110514274869385) (lf 8264916049926136627228) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166999238) (lf 90169349013516) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7822230218758660702340) (lf 3178789) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859493557) (lf 1135001673426501676) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 9372062967922403770396) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 8191237152325639897102) (lf 1941613) (lf 1941613))) (node (node (lf 6241361933) (lf 3293521) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504349) (lf 1144024269602144328) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 9298113871936450363438) (lf 1810525) (lf 1810525)) (node (lf 13577312605488510992464) (lf 8707863083279293595668) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 10000375941) (lf 68727732019293) (lf 129755526299716) (lf 10000375941)) (node (lf 95119098552483) (lf 878296495538143256) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 8264979098121896673304) (lf 1613893) (lf 1613893)) (node (lf 64328745951333) (lf 8707601867903835865096) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 7600842271574514024582) (lf 1144052859925168320) (lf 8560226107782356140102) (lf 7600842271574514024582)) (node (lf 1342104577880981538) (lf 954849991749959710) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745539) (lf 9297942725255005323292) (lf 745539) (lf 745539)) (node (lf 66528037642341) (lf 107761535320076) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14429642887) (lf 3457327) (lf 14429642887) (lf 14429642887)) (node (lf 1396149973103722518) (lf 1116988374428614702) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 64327135043605) (lf 8412490009113151242280) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639781) (lf 8707863079980758712334) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 846763051944411276) (lf 3342685) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 95509714830349899919622172) (lf 1144031966183538774) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 121510733455517) (lf 9298194940028278063156) (lf 121510733455517) (lf 121510733455517)) (node (lf 958563) (lf 122056126218266) (lf 958563) (lf 958563)))) (node (node (node (lf 10134560903) (lf 16980549869) (lf 1818718) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1080947480969371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 9298239960631389061144) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497681061) (lf 8781532959386884407304) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3326217) (lf 129756331606096) (lf 10134659219)) (node (lf 103915460010125) (lf 1144021518340046878) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465167) (lf 9297996768450533867548) (lf 5436465167) (lf 5436465167)) (node (lf 136904835915977) (lf 8707908114877520871436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 50029859676187) (lf 3195197) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825541145) (lf 1144021519816441908) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269653250196) (lf 9298113868637915480104) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 62129856897071) (lf 7231862348601457147924) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 52231030431759) (lf 3539303) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472877) (lf 1080990367493259366) (lf 139101174472877) (lf 139101174472877)) (node (lf 69825364451359) (lf 9298167929425630068808) (lf 69825364451359) (lf 69825364451359)) (node (lf 8121131061) (lf 8707800036183045177370) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1335429) (lf 1693419988130267192) (lf 130852890460196) (lf 1335429)) (node (lf 6509797401) (lf 3252619) (lf 6509797401) (lf 6509797401)) (node (lf 8523341871) (lf 8855139800492854706200) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 9298240000213807661152) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 92919001325701) (lf 17114718431) (lf 120958896275516) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 900827138327379996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 8412471988117571960860) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616135) (lf 5682263784414951669772) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516339626131) (lf 3375385) (lf 8707908158857985982556) (lf 99516339626131)) (node (lf 130853629116558) (lf 878300894926897196) (lf 130853629116558) (lf 130853629116558)) (node (lf 12396716473473078771784) (lf 8486529180390187106332) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8255283307) (lf 108861181181966) (lf 8255283307) (lf 8255283307))) (node (node (lf 4093878299) (lf 3424585) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 1116999922857476160) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255135771) (lf 9298023798844391161900) (lf 8255135771) (lf 8255135771)) (node (lf 140203773255855) (lf 108861583835156) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 2483101701) (lf 8255135803) (lf 8707854084876131860516) (lf 2483101701)) (node (lf 124255955353763) (lf 3359103) (lf 124255955353763) (lf 124255955353763)) (node (lf 1441187619047702584) (lf 7895981166252251250712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15504023779) (lf 8191020976244990836744) (lf 15504023779) (lf 15504023779))) (node (node (lf 11611119757) (lf 16980582625) (lf 129755526299716) (lf 11611119757)) (node (lf 101716168319113) (lf 878294296917508126) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 9150359765465805717532) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071983720075411622) (lf 8560027917512914272268) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 2080579607) (lf 3326245) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460757) (lf 878304193596047406) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698586323) (lf 9297942726354516951070) (lf 14698586323) (lf 14698586323)) (node (lf 68727060930661) (lf 108861181181966) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 51131384569877) (lf 3473749) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 1035944475614822484) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 9372080992216517935150) (lf 68725987057749) (lf 68725987057749)) (node (lf 132507192107241) (lf 8781713109969049321492) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221666949) (lf 68726792364093) (lf 120959567364166) (lf 13221666949)) (node (lf 125905692565667) (lf 878300893584719896) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940565910847266882) (lf 8265096191712208519192) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 64328745918533) (lf 120955406614536) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14026907785) (lf 3195139) (lf 127556637229126) (lf 14026907785)) (node (lf 1342130966965370914) (lf 1008893187278503966) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794255) (lf 7379508363183486566428) (lf 1794255) (lf 1794255)) (node (lf 66527500738601) (lf 108861046964236) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1677893641) (lf 3424565) (lf 1677893641) (lf 1677893641)) (node (lf 1564839) (lf 1144021519413788718) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 7084360464600666636328) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507057823917) (lf 8781713106670514438158) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 990895282651824268) (lf 3342687) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115557187757) (lf 1080987063388209219) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218653) (lf 8486403096093294919738) (lf 139103322218653) (lf 139103322218653)) (node (lf 1666398940121808978) (lf 103364428267546) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 11208351879) (lf 16980484285) (lf 122060555403356) (lf 11208351879)) (node (lf 1368103) (lf 1134990678310223896) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 7084261378811794538524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307766132901) (lf 114358336749576) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 3260685) (lf 8560289163674697580624) (lf 14161240211)) (node (lf 103365704188044) (lf 878300894658461736) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449862223) (lf 8486403079600620503068) (lf 7449862223) (lf 7449862223)) (node (lf 132506789388489) (lf 81373390077966) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10404369013426501156891) (lf 3408193) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622761) (lf 1008913531397734458) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 8855464068462118993960) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438324271) (lf 107762072190996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122608365592731) (lf 3309933) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971869) (lf 1117024662070427760) (lf 139100905971869) (lf 139100905971869)) (node (lf 105785658228184424664186910) (lf 8855473093253559795784) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 7852564565) (lf 129752707727386) (lf 7852564565) (lf 7852564565)))))) (node (node (node (node (node (lf 286725) (lf 16712114389) (lf 8707863086577828479002) (lf 286725)) (node (lf 999903581552459926) (lf 3342703) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298010295745849426076) (lf 1144052853146370172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025162911) (lf 9298167936022699835476) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1122313) (lf 139104127525053) (lf 129757271130206) (lf 1122313)) (node (lf 6912598055) (lf 878294296783290396) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 8855148809891132719132) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081079461) (lf 129751499767816) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 29139004497941) (lf 3244303) (lf 122060555403356) (lf 29139004497941)) (node (lf 1062952877763625100) (lf 963877533915988008) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730831) (lf 8855392004271011168284) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803273) (lf 6936669404126758780942) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 1135009370007896122) (lf 16711688377) (lf 16711688377)) (node (lf 122060220711062) (lf 9150666016837537234984) (lf 122060220711062) (lf 122060220711062)) (node (lf 110621361578709332567638062) (lf 127553281785876) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1597575) (lf 16712114361) (lf 108862657576996) (lf 1597575)) (node (lf 1297089473536049180) (lf 3473785) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 17114341567) (lf 8855148807692109463576) (lf 17114341567) (lf 17114341567)) (node (lf 6510321745) (lf 9298240003512342544486) (lf 6510321745) (lf 6510321745))) (node (node (lf 7379454317793297612932) (lf 17114833145) (lf 8781641074365243818044) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 1008913529384468508) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 9371702679952213475356) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777123) (lf 8117234002149041668108) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516071190661) (lf 3277083) (lf 8781713150650979549278) (lf 99516071190661)) (node (lf 33538661720085) (lf 954870334929666092) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101206735) (lf 8855473069064303984668) (lf 15101206735) (lf 15101206735)) (node (lf 1007723) (lf 127552879132686) (lf 1007723) (lf 1007723))) (node (node (lf 33537051025421) (lf 3260747) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705688218) (lf 963880284506996808) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832853147) (lf 8855446056262632734764) (lf 14832853147) (lf 14832853147)) (node (lf 9372026984762097385646) (lf 122055723565076) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 2483200005) (lf 17114816747) (lf 130854501072956) (lf 2483200005)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 9297933715856727310360) (lf 565315) (lf 565315)) (node (lf 15772442787) (lf 8559982879317617229832) (lf 15772442787) (lf 15772442787))) (node (node (lf 1216014783430647814) (lf 16712081633) (lf 8707863109667572662340) (lf 1216014783430647814)) (node (lf 1044936279962468516) (lf 878300893987373086) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 936859236700815496) (lf 7822203199355556839452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498665) (lf 122055186694156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671562903) (lf 3522857) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296204436) (lf 954870335063883822) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8043744303020015894674) (lf 8855446048566051340318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429734148749317144620) (lf 127552879132686) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 103914386186381) (lf 3473751) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311917) (lf 1144030866671910996) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839366271999406669852) (lf 8486367063997741006900) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16175194321) (lf 8707601877799440515098) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 2617319431) (lf 14020088509751603462204) (lf 1704016) (lf 2617319431)) (node (lf 125906229469349) (lf 954870333587488792) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 9371954879332323426328) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598382910851810972958756) (lf 7231970428395444469768) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 13959807112) (lf 3326211) (lf 8781650087062056714310) (lf 13959807112)) (node (lf 4094009357) (lf 1080950781316562974) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 7379535384781250838556) (lf 1925339) (lf 1925339)) (node (lf 66527500509225) (lf 122055186694156) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 828746454143238280) (lf 3408183) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 963877534721294388) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 8412616109902717845544) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135037413930598572) (lf 84672327663636) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6375596059) (lf 3391845) (lf 6375596059) (lf 6375596059)) (node (lf 103916399599773) (lf 1135030264486920288) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135028616763703452) (lf 9298167921729048674362) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056403) (lf 8117450182627737239578) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 548871) (lf 16980549813) (lf 107763145932836) (lf 548871)) (node (lf 2080612377) (lf 3482023) (lf 2080612377) (lf 2080612377)) (node (lf 4362592303) (lf 6346382606463792283672) (lf 4362592303) (lf 4362592303)) (node (lf 122610245099679) (lf 9150666041026793046100) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9740205152082650513412) (lf 1720444884832075870) (lf 130857722298476) (lf 9740205152082650513412)) (node (lf 11342766215) (lf 783712106397941788) (lf 11342766215) (lf 11342766215)) (node (lf 7896134315035445444742) (lf 6346436651858344083484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 8560289124092278980616) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83417800140907063963435012) (lf 3391763) (lf 127558247841886) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 1035935127954047016) (lf 7449600047) (lf 7449600047)) (node (lf 13893165199) (lf 8265105201110486532124) (lf 13893165199) (lf 13893165199)) (node (lf 9150666052579048063144) (lf 90169483231246) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 8043492070650799079562) (lf 3293509) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405299277976) (lf 954870336271843392) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6241869907) (lf 6862999537914772619308) (lf 6241869907) (lf 6241869907)) (node (lf 140203907735783) (lf 8117414150532183326740) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1335443) (lf 8523849851) (lf 8560226089090658467876) (lf 1335443)) (node (lf 303139) (lf 3219847) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8264898033328603856920) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 5682227753418909384712) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 17114800369) (lf 108864805060676) (lf 1155085)) (node (lf 10920940888539839889416) (lf 1080971123422527516) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12101532530700077023240) (lf 7084324429206577840156) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108608413863) (lf 7305604284502109274124) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6641530511650192507012) (lf 3211553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363716799950966136852) (lf 1035935128222482476) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16175079633) (lf 9298239962830412316700) (lf 16175079633) (lf 16175079633)) (node (lf 16040943843) (lf 8560136005003482988558) (lf 16040943843) (lf 16040943843))) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026781) (lf 1080973874818842696) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 9297996778346138517550) (lf 14698569883) (lf 14698569883)) (node (lf 62129856946257) (lf 8560280123490093989908) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 10000343173) (lf 16846119099) (lf 120959433146436) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 878288798956634136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8264952076524132401176) (lf 1630403) (lf 1630403)) (node (lf 59930162520133) (lf 90169080578056) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11745222791) (lf 1144052860462170336) (lf 8781713136357328388164) (lf 11745222791)) (node (lf 3154485283) (lf 878307491057238046) (lf 3154485283) (lf 3154485283)) (node (lf 1044949476249731208) (lf 8486285986010308657180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 7305757406889440149516) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429642899) (lf 3309867) (lf 14429642899) (lf 14429642899)) (node (lf 466967) (lf 1026927929101942830) (lf 466967) (lf 466967)) (node (lf 64327672045637) (lf 9372080983420424912926) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057873125) (lf 8560280120191559106574) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 121506572181645) (lf 3195229) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 1080981571400237142) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890978005) (lf 8855446060660679245876) (lf 123709890978005) (lf 123709890978005)) (node (lf 16175145169) (lf 114359544709146) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 4764852231) (lf 139105067180253) (lf 129756331606096) (lf 4764852231)) (node (lf 125906229436549) (lf 1026927927625547800) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 8855473066865280729112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 7674728314962298044424) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5570207763) (lf 3178761) (lf 120960238452816) (lf 5570207763)) (node (lf 59927477723173) (lf 1134993976845107230) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465223) (lf 8486340029205837201436) (lf 5436465223) (lf 5436465223)) (node (lf 128108608659625) (lf 8560280119092047478796) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 101165338624136) (lf 3359035) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362543145) (lf 1080971125033140276) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269653364884) (lf 9298059825442386935848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574827) (lf 8707556838504631844884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 52228882915351) (lf 3424615) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557138589) (lf 1117018065000661092) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825498701911) (lf 9372080998813587701818) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389599349) (lf 108861986488346) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1106053) (lf 9298276040562678857908) (lf 120957285662756) (lf 1106053)) (node (lf 6509813785) (lf 3473779) (lf 6509813785) (lf 6509813785)) (node (lf 4228341791) (lf 7379400274593406222360) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 9372062998708729348180) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 92919001325703) (lf 17114816751) (lf 108864268189756) (lf 92919001325703)) (node (lf 11745419399) (lf 878304192388087836) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 7379454319987958022172) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 78074720927756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840616371656237060) (lf 3227925) (lf 130857453863016) (lf 83418980840616371656237060)) (node (lf 131404458745999) (lf 1144021519011135528) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 9150593952646429409308) (lf 1712209) (lf 1712209)) (node (lf 9150666052578913616040) (lf 8191093037137563779086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 4228341787) (lf 1026927930309902400) (lf 4228341787) (lf 4228341787)) (node (lf 8255168603) (lf 7084387488397454164012) (lf 8255168603) (lf 8255168603)) (node (lf 131407411994799) (lf 8117450179329202356244) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1089541) (lf 8523833451) (lf 129753378816036) (lf 1089541)) (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9150341748868272947224) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 78074452492296) (lf 7181475939) (lf 7181475939))) (node (node (lf 1206988891270258692) (lf 17114734785) (lf 120959433146436) (lf 1206988891270258692)) (node (lf 92919941079177) (lf 1135014318951071772) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035271) (lf 8412490002516081475612) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071984270166999206) (lf 7231862344203410636812) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1135014320024813612) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 9372080982320913285148) (lf 6107619411) (lf 6107619411)) (node (lf 68727060930667) (lf 8560172033800502018062) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6241624093) (lf 3342673) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 963886881576763476) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057755) (lf 9298194936729743179822) (lf 68725987057755) (lf 68725987057755)) (node (lf 1657386792662171752) (lf 8781650059574266019860) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 11074117765) (lf 68727732019261) (lf 130855037943876) (lf 11074117765)) (node (lf 99517145063587) (lf 783709907374686232) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 8855274908481676066840) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 107761266884616) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9597722761) (lf 1144050660901912768) (lf 8781587036667273412678) (lf 9597722761)) (node (lf 1342130966160048162) (lf 954870333990141982) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876635) (lf 9371729701549977747484) (lf 876635) (lf 876635)) (node (lf 62129454227529) (lf 8560172032700990390284) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7895918115861830975622) (lf 3522863) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 1116999921649516590) (lf 1564857) (lf 1564857)) (node (lf 12544200348022960848916) (lf 8855211866882985787432) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 130307900350637) (lf 8781650056275731136526) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 990878240020267148) (lf 3162463) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95509714816837451367415836) (lf 1026943873429831776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053766813) (lf 8265006138411358617658) (lf 139103053766813) (lf 139103053766813)) (node (lf 958547) (lf 127553684439066) (lf 958547) (lf 958547)))) (node (node (node (lf 11208302727) (lf 16980549853) (lf 1900648) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 1080971123154092056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 9372026936926361485336) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 7674737322161552801800) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3178765) (lf 130855843250256) (lf 10403094675)) (node (lf 130304812884133) (lf 878296496611885096) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989319) (lf 9371783744745506291740) (lf 6375989319) (lf 6375989319)) (node (lf 136904835915945) (lf 8781695091172493295628) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 50031738724379) (lf 3309885) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 878307492936286266) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 9371900844932887904296) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 90169885884436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87421577519247) (lf 3178861) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472861) (lf 1117019164512288870) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825364418591) (lf 8486529204579442917448) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389566565) (lf 120956614574106) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1597573) (lf 206716307144760) (lf 103365099356196) (lf 1597573)) (node (lf 6510092317) (lf 3375481) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 9150287705672744402968) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 8855473108646722584676) (lf 1843297) (lf 1843297))) (node (node (lf 11342651529) (lf 17114718399) (lf 122058407919676) (lf 11342651529)) (node (lf 1384489) (lf 954848892238331932) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 8486258964412544385052) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808365639) (lf 81373255860236) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 117108525670547) (lf 3490073) (lf 8781695135152958406748) (lf 117108525670547)) (node (lf 130854635823246) (lf 837764098019508268) (lf 130854635823246) (lf 130854635823246)) (node (lf 1513262256791076936) (lf 8855464061865049227292) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 893035) (lf 114358739402766) (lf 893035) (lf 893035))) (node (node (lf 6241361947) (lf 3457353) (lf 6241361947) (lf 6241361947)) (node (lf 104466222637210) (lf 1135012668542779456) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357961242) (lf 8265096202707324796972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372026984762366017742) (lf 114359142055956) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 4630585349) (lf 17114833147) (lf 8781650068370359042084) (lf 4630585349)) (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 8264916047727113371672) (lf 12953575613) (lf 12953575613)) (node (lf 15772459235) (lf 8559955857719852957704) (lf 15772459235) (lf 15772459235))) (node (node (lf 774704907278172292) (lf 16980582593) (lf 130855037943876) (lf 774704907278172292)) (node (lf 128105521160357) (lf 774706006654812190) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 9297933718055750565916) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 8707601870102859120652) (lf 1908841) (lf 1908841))) (node (node (lf 5838675991) (lf 3375401) (lf 5838675991) (lf 5838675991)) (node (lf 134702322458773) (lf 864786795295408174) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 8265006123018195828766) (lf 14295916691) (lf 14295916691)) (node (lf 62129722662957) (lf 114358739402766) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51131384569869) (lf 3490133) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 1080980471888609364) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555767837) (lf 7084387492795500675124) (lf 53332555767837) (lf 53332555767837)) (node (lf 16175194349) (lf 90170288537626) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13221798021) (lf 14020088513050675347548) (lf 122059079008326) (lf 13221798021)) (node (lf 125906229436579) (lf 878304192119652376) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953868501719538221060) (lf 8412724187497681911832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 64328745918501) (lf 122054918258696) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9530605704) (lf 3219847) (lf 129755660517446) (lf 9530605704)) (node (lf 1417261) (lf 1008913529518686238) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 8264952078723155656732) (lf 1925327) (lf 1925327)) (node (lf 57731139051561) (lf 8560181039900245147660) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3825410057) (lf 3473717) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 878304193998700596) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 7379535391378320605224) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127590573) (lf 6051225691885624573972) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 1080987068958376032) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 8265096210403906191418) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056437) (lf 8117414153830718210074) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13355835527) (lf 16980353213) (lf 127558113624156) (lf 13355835527)) (node (lf 3154452519) (lf 1135014318682636312) (lf 3154452519) (lf 3154452519)) (node (lf 98530627489893313900199942) (lf 7379409283991684235292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 8560226073697495678984) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 945840594210685075) (lf 3293453) (lf 8781650092559614853200) (lf 945840594210685075)) (node (lf 129754989961380) (lf 878304193193394216) (lf 129754989961380) (lf 129754989961380)) (node (lf 6375989263) (lf 8855337961075482624028) (lf 6375989263) (lf 6375989263)) (node (lf 132506789388457) (lf 6936642382528994508814) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10404369013426366930962) (lf 3440961) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 1026927929907249210) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 9150611973642008690728) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438291535) (lf 108861583835156) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 122606218043535) (lf 3342701) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 1135039060579942512) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664121374) (lf 9150620998433449492552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 7852564533) (lf 130852219371546) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 548869) (lf 16712114357) (lf 8707908122574102265882) (lf 548869)) (node (lf 999903581552459918) (lf 3408241) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298023808193998979228) (lf 1144052856904466556) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025097375) (lf 9298185950421209350228) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 40134926082057) (lf 9335178535360133824700) (lf 130856782774366) (lf 40134926082057)) (node (lf 6912532487) (lf 774704907143184412) (lf 6912532487) (lf 6912532487)) (node (lf 127007083520135) (lf 9150296715071022415900) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307497435301) (lf 130851011411976) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46731190542357) (lf 3260687) (lf 127558113624156) (lf 46731190542357)) (node (lf 1433647) (lf 1008898684836642856) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 9150539909450900865052) (lf 14027448463) (lf 14027448463)) (node (lf 132506789159081) (lf 84671925010446) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 1135014320964337722) (lf 12416524441) (lf 12416524441)) (node (lf 999917328870719638) (lf 9298239969427482083368) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 110621361574202983892762670) (lf 129752305074196) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 1204363) (lf 16712016057) (lf 8560181053094384680996) (lf 1204363)) (node (lf 1297089473536049176) (lf 3506553) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12819325103) (lf 6346436649659320827928) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457348688) (lf 9298276032309361573990) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155211) (lf 17114833137) (lf 8707908141265799938108) (lf 1155211)) (node (lf 57728185999369) (lf 1026927927893983260) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 6420241642551826022428) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643271) (lf 8559955859918876213260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108257235077) (lf 3293467) (lf 8781713156148537688168) (lf 117108257235077)) (node (lf 64325524299797) (lf 963877534184423468) (lf 64325524299797) (lf 64325524299797)) (node (lf 132506252353737) (lf 9150620974244193681436) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040960235) (lf 129751902421006) (lf 16040960235) (lf 16040960235))) (node (node (lf 51129237069837) (lf 3293515) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 1008916280780783688) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 9298167914032467279916) (lf 14967070931) (lf 14967070931)) (node (lf 9372022478413690945710) (lf 127553281785876) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 4630683653) (lf 17114816731) (lf 108864805060676) (lf 4630683653)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 9371720692151699734552) (lf 581699) (lf 581699)) (node (lf 8634112179769926238370) (lf 8781343808202534502408) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1216014783430770703) (lf 16712081601) (lf 8781650085962545086532) (lf 1216014783430770703)) (node (lf 1044928033423917192) (lf 837756401438113822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 7895990175650529263644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 127552744914956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268893319) (lf 3162411) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319459988) (lf 963877534318641198) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 9298167906335885885470) (lf 1744981) (lf 1744981)) (node (lf 13429788193594314407980) (lf 129751902421006) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 121506572230797) (lf 3490135) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 1008923977362178134) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861148) (lf 9298023803242437673012) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16175177961) (lf 103364428267546) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4764803079) (lf 16980599021) (lf 120960238452816) (lf 4764803079)) (node (lf 125905424130181) (lf 1008889888743620632) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026937276696404162) (lf 8486529178191163850776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 107598678058756990325784612) (lf 103363220307976) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13959790728) (lf 3514795) (lf 8707908146763358076998) (lf 13959790728)) (node (lf 7315365933) (lf 1080971123556745246) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 7822257242551085383708) (lf 1794187) (lf 1794187)) (node (lf 132506789404901) (lf 127552744914956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84122707067016) (lf 3424567) (lf 84122707067016) (lf 84122707067016)) (node (lf 3825639465) (lf 1008913530995081268) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 8486403086197690269736) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135039063399366828) (lf 8117261028144852451348) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2080563215) (lf 3457381) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 1144037463741677664) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232471708) (lf 9298194943326812946490) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1859795) (lf 8191237158922709663770) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 286739) (lf 16443547861) (lf 108862657576996) (lf 286739)) (node (lf 4362330141) (lf 3539313) (lf 4362330141) (lf 4362330141)) (node (lf 4362592287) (lf 6420169582758764707864) (lf 4362592287) (lf 4362592287)) (node (lf 140202699579551) (lf 9298239993616737894484) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740205152083657170950) (lf 1720444884832075838) (lf 107764756545596) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 878297595318222876) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 6420223628153316507676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 8781695088973470040072) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 83418980732527781374738436) (lf 3490067) (lf 129757271130206) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 1080971124227833896) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 9371909845535072895004) (lf 16040845519) (lf 16040845519)) (node (lf 8855486620552901755048) (lf 7231862345302922264590) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 8043618172539944263818) (lf 3342661) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 963877535526600768) (lf 1531963) (lf 1531963)) (node (lf 8255152219) (lf 7084360466799689891884) (lf 8255152219) (lf 8255152219)) (node (lf 132507192058031) (lf 8560136008302017871892) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597587) (lf 8389615723) (lf 120957285662756) (lf 1597587)) (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 8412471985918548705304) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 76974940848136) (lf 15101305041) (lf 15101305041))) (node (node (lf 147336437276676) (lf 17114800353) (lf 8560181070686570725444) (lf 147336437276676)) (node (lf 89464347826474012186542088) (lf 1116978478823964700) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 114912455614661) (lf 7379472334386467536924) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526599) (lf 84671790792716) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822122132367603810436) (lf 3277089) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363716797751741415444) (lf 1080971124496269356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1080987069898670280) (lf 9372026939125384740892) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846282987) (lf 107761669537806) (lf 16846282987) (lf 16846282987))) (node (node (lf 6241361941) (lf 3244369) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311931) (lf 1117002671837872200) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 8855392014166615818286) (lf 16846119067) (lf 16846119067)) (node (lf 62129856913489) (lf 8707854076080038838292) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 9372081034554964132026) (lf 122058944790596) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 756688309610414104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9150395792063801491480) (lf 1728707) (lf 1728707)) (node (lf 59930162520101) (lf 8117306057544056471560) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 11745353871) (lf 1144052860462170304) (lf 114362497499206) (lf 11745353871)) (node (lf 3959808045) (lf 900806796221415454) (lf 3959808045) (lf 3959808045)) (node (lf 745551) (lf 8855220867485170778140) (lf 745551) (lf 745551)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671546503) (lf 3326251) (lf 10671546503) (lf 10671546503)) (node (lf 516135) (lf 1035935128356700206) (lf 516135) (lf 516135)) (node (lf 51132995510293) (lf 6641602578033813061672) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104396091627) (lf 8707854072781503954958) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121508719730837) (lf 3277149) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 1117010368419266646) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 9298167918430513791028) (lf 123709890977949) (lf 123709890977949)) (node (lf 1085498367919587536) (lf 1261594) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 4764917767) (lf 139105067180221) (lf 130855843250256) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 1035935126880305176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276495052932) (lf 9150620972045170425880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425509) (lf 107761266884616) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1812127763) (lf 3211529) (lf 122059750096976) (lf 1812127763)) (node (lf 59926403915789) (lf 1135014319085289502) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376005711) (lf 8855274910680699322396) (lf 6376005711) (lf 6376005711)) (node (lf 132506789404873) (lf 8707854071681992327180) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 1116999922052169780) (lf 4362543129) (lf 4362543129)) (node (lf 1098995421161226388) (lf 8265096200508301541416) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856929839) (lf 90169885884436) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 52228882915343) (lf 3457383) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 1135032463510175844) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332690001951) (lf 9298167925027583557696) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121131109) (lf 114359544709146) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1138821) (lf 2039929) (lf 122056797306916) (lf 1138821)) (node (lf 6510092319) (lf 3506547) (lf 6510092319) (lf 6510092319)) (node (lf 8523341883) (lf 8264843990133075312664) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 9372081013107238862932) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 110511187370119) (lf 17114816735) (lf 8781541995173441486908) (lf 110511187370119)) (node (lf 15503581351) (lf 878307490923020316) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 7822176177757792567324) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8117206980551277395980) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3277077) (lf 130857722298476) (lf 99516071190675)) (node (lf 104465350049934) (lf 783720902490964012) (lf 104465350049934) (lf 104465350049934)) (node (lf 62128917192783) (lf 9298167905236374257692) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 8707601871202370748430) (lf 1925227) (lf 1925227))) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 8254873627) (lf 1035935129564659776) (lf 8254873627) (lf 8254873627)) (node (lf 6376087579) (lf 9297996777246626889772) (lf 6376087579) (lf 6376087579)) (node (lf 140203773485231) (lf 8191237155624174780436) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 872488965) (lf 8523833403) (lf 130852890460196) (lf 872488965)) (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (node (lf 4362592317) (lf 6420241640352802766872) (lf 4362592317) (lf 4362592317)) (node (lf 6778806307) (lf 6051198663690790535176) (lf 6778806307) (lf 6778806307))) (node (node (lf 10537246853) (lf 17114603713) (lf 122058944790596) (lf 10537246853)) (node (lf 128104447402149) (lf 1144021518205829148) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 8486276978811053899804) (lf 114912455614601) (lf 114912455614601)) (node (lf 1044962122311188646) (lf 90169349013516) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 1144021519279570988) (lf 103915996881045) (lf 103915996881045)) (node (lf 102157552558725185994768402) (lf 8264916051025648255006) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792478821) (lf 8707745986390446866446) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 33537050976269) (lf 3342675) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 1008922877850550356) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605909) (lf 9298239972726016966702) (lf 68725718605909) (lf 68725718605909)) (node (lf 1657386792662138960) (lf 8707908119275567382548) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 13221601413) (lf 68727329366109) (lf 114362497499206) (lf 13221601413)) (node (lf 125905424130211) (lf 783709902542848024) (lf 125905424130211) (lf 125905424130211)) (node (lf 46734143692805) (lf 8265006119719660945432) (lf 46734143692805) (lf 46734143692805)) (node (lf 59930430971941) (lf 114358336749576) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14026924173) (lf 1135043461647171776) (lf 120959567364166) (lf 14026924173)) (node (lf 1342130966965370924) (lf 963857191004717086) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1486246157188972610) (lf 6862999529118679597084) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 62129454227497) (lf 8707745985290935238668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1253401) (lf 3375413) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 1135002772938129454) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879316) (lf 9150359772062875484200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104127639725) (lf 8707908115977032499214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 990895282651873428) (lf 3211615) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 95509714830349899516968988) (lf 1035951072684589152) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218709) (lf 9298023806540972556346) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007715) (lf 129752707727386) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13355786375) (lf 16980549821) (lf 1933420) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 1116976279800709144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655336967) (lf 6420178592157042720796) (lf 47833655336967) (lf 47833655336967)) (node (lf 134706081112293) (lf 108860778528776) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14161191059) (lf 3195149) (lf 8560280156475442823248) (lf 14161191059)) (node (lf 130303739076749) (lf 783718703467708456) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8265006121918684200988) (lf 7449731143) (lf 7449731143)) (node (lf 128108608430249) (lf 8781713105571002810380) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639513) (lf 900827140340645946) (lf 8120639513) (lf 8120639513)) (node (lf 1540282755446358038) (lf 9298167911833444024360) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 69826438324327) (lf 8191093040436098662420) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 105014032031887) (lf 3195245) (lf 105014032031887) (lf 105014032031887)) (node (lf 103915996946589) (lf 1135033563021803622) (lf 103915996946589) (lf 103915996946589)) (node (lf 105785658228184424664186958) (lf 8855464086054305038408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389566549) (lf 122056126218266) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138823) (lf 1693419988130267192) (lf 8117414159328276348964) (lf 1138823)) (node (lf 6510092313) (lf 3408249) (lf 6510092313) (lf 6510092313)) (node (lf 12953575611) (lf 9297861658262689251352) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 9150621013826612281444) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 13490135177) (lf 17114587327) (lf 127555966140476) (lf 13490135177)) (node (lf 22542605918217) (lf 954870333855924252) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 8855193845887406506012) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208364209916567371814) (lf 6936642381429482881036) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 117110136283283) (lf 3162395) (lf 8781713149551467921500) (lf 117110136283283)) (node (lf 1071961176664227982) (lf 878304193461829676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271052884099144) (lf 9150611967044938924060) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8255299691) (lf 1163278) (lf 8255299691) (lf 8255299691))) (node (node (lf 15944730714125) (lf 3162443) (lf 15944730714125) (lf 15944730714125)) (node (lf 137451705696443) (lf 1135014321366990912) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967087323) (lf 8855392013067104190508) (lf 14967087323) (lf 14967087323)) (node (lf 9372026984762366017710) (lf 8560226080294565445652) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1409392645) (lf 16980599019) (lf 108864268189756) (lf 1409392645)) (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953559225) (lf 8412490000317058220056) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 8781316786604770230280) (lf 15369789603) (lf 15369789603))) (node (node (lf 1171471) (lf 16980517089) (lf 8560280149878373056580) (lf 1171471)) (node (lf 128104447385737) (lf 878296495940796446) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9371720694350722990108) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243941) (lf 107761535320076) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2080563219) (lf 3408169) (lf 2080563219) (lf 2080563219)) (node (lf 846777897163456660) (lf 878307492130979886) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698602707) (lf 8265096195010743402526) (lf 14698602707) (lf 14698602707)) (node (lf 68727060930605) (lf 8707800029585975410702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86322065875085) (lf 3359063) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 1117009268907638868) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 8264979113515059462196) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507192107217) (lf 90170288537626) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1105927) (lf 14020088513050675347516) (lf 127556637229126) (lf 1105927)) (node (lf 99517413531813) (lf 864774700667502616) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 8486511163792654336024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162274341) (lf 127552476479496) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 114358739894408) (lf 3227907) (lf 130855172161606) (lf 114358739894408)) (node (lf 4094009381) (lf 1026907585788018718) (lf 4094009381) (lf 4094009381)) (node (lf 1695883) (lf 8855247889082935050268) (lf 1695883) (lf 1695883)) (node (lf 66528037642313) (lf 114358605185036) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10330428896601853558792) (lf 3506485) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1368215) (lf 878307492533633076) (lf 1368215) (lf 1368215)) (node (lf 117112149942421) (lf 7822257249148155150376) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135039063399416036) (lf 84672327663636) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2080595991) (lf 3490145) (lf 2080595991) (lf 2080595991)) (node (lf 139101174472891) (lf 1117015862219309152) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232520916) (lf 8855392020763685584954) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2007267) (lf 8560136011600552755226) (lf 2007267) (lf 2007267)))) (node (node (node (lf 13355901063) (lf 139104664527069) (lf 129757136912476) (lf 13355901063)) (node (lf 6912548903) (lf 711654512359882780) (lf 6912548903) (lf 6912548903)) (node (lf 98531217785703672605851654) (lf 7822131141761518780444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 120955406614536) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1220629) (lf 3326221) (lf 8707908152260916215888) (lf 1220629)) (node (lf 129753983254668) (lf 878307491728326696) (lf 129753983254668) (lf 129753983254668)) (node (lf 7449731087) (lf 9150485866255372320796) (lf 7449731087) (lf 7449731087)) (node (lf 136904835899593) (lf 8117234003248553295886) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 87421711769747) (lf 3473729) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 1035935129162006586) (lf 16711622837) (lf 16711622837)) (node (lf 122060220809414) (lf 8855473075661373751336) (lf 122060220809414) (lf 122060220809414)) (node (lf 69826438291503) (lf 1212436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122608365592719) (lf 3211631) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697964) (lf 1144046259834699888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 105785658228184424395685918) (lf 9150666034429723279432) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 7852433461) (lf 8560280126788628873242) (lf 7852433461) (lf 7852433461)))))))
set_option maxRecDepth 524288 in
private def p43996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c57892718bda41ca533ca6724aa260442884e7014e137c0548b910c2e494c06e92710a5e233426084b7070a20a43f0857ea4e302a491ac7c524670c6c56091f99e3e0c3c83c4b91815602a421181510401299e92a898110a2139c055802b003e137c0548a5f0406495c308815104020d6c46888d30f8a1f3441487e10fbe160c35a852b091d297e52f8b912466299a52fd1f9246a297a8fcc21f23f149be0918168a4db02ac0548f1f24d707847e74981a4ba260405380a924d62b2e92d8acaa4d7497405580a70152232c46492550c5a18bc9298ae515d203742948acf0dbe498453f81d924d32b9442884e90052005c1f883ed157a1d8c39f91cf21120afc13752618156029c9308ea924cf06cc7e8526582e20e6292ec0ab014e02a492c8202a4af02ac0548a2186b20d541004981a4ba495c05580a701524954316820324c626045788a21147a10ec1d383c703b229fa51ec0ab015218b410180a706da0dbc55c8a4b013a0372510c82d015602a4316820324c625f44bc8a23147a288451d888f0ed20c6c560877515ca2314574837115bf1fb440e4981a4c6029c4b088b3115e2b1c5728ae910660ebc1b887ed087625f44c08a231306288451c881b10be1b8436987330e7e2ae456f8abd04c60bfa931c40b08222b1c4b08af0a4c306640ce8ec2a4bf28f451d525d814e02a492dd25324b318b407152578c5e495605380a901c5494e05580a924a63f4c0f08f22a4a702ac05481e503d63c0a928c59703de05e2927c0eb02f149364818987945a261a925d1a908bd49260bc9247a2b223d2920d241015d49160a892438a72160a920c45d247f23fc4bb898ea47b10b418b835f040148ee4ca8a1b120948e64c089831471256e511895aa46f0424196496d947a25b291ac217149548ce109821f15b548c65f1821f14f548be2168316a45b1bc4913522ba0d648a682f849720a1489e14786b6a443108491052258cd61fa2911d1e9065948861458316a3d70dac8f5521f885e1e8290ec7f12296207c4dfd20f137d486e155916386a6458c49e521983763ac2901c34507d609ca4b0c42b240523a64748960937328cc4dc51f7a3ee057a90bc1ab242b065c0d78eb0a4270fbc1bc9211901a0d0a013c0ab014e009c00b812f02660fec0ec520f947a2872906c213240e2bb2905c37523e948268f882b0928728344a15207815602a43048202a40b182448e5203815621241d25201821616f40b88f66a3ff25f48feca23144147ee1de91eca3f3085456551f791ce289a8fac2b123e7207c8f8c943141a28928f7c37906853d860cc8f60a3db0dd43f9824123d7207c19591e992b2287a103c14508620802101c20306ba081a8f3c22311ee28b449651d5886247528f2cf61034e3e328f1c8e9130147867ff81991dd9477e31d868aa3ab02ac054815123a928464e289ef941a27ba475c8eb14221f6a8eec63b0d6d476e4bd8959946625624b1c8eb12c60d4a4a0ca23128127a651e89e8a2db45b48a54a0b941a282a8ecc83d0fd1475e4088344923b05541b046a38ee611d435148e791ce24728eac60f0415474e42487e8a39f029c8e791d185c20b8c7645145909245128e7c0a7239b40641748eb2a397090c15551c993d228f449e431d947a26fa18dc31b06b60c728e3c2350535245e5008916a38b14e42b751c38b4a06328e0c8430745356e1b8836b1ab546fe0a491bd8a7216028ddc809110e46e63f1868ca36f202c44351b586a6458c4bc46958526190c35a468f8fba1f942b6416d8d1e1f7c34a416782da0d640b351b390f2235c2ef91b1871246be4028828a35b203c34551ab870e0b228d4c9f91313286c4c451a780ae11aa4a8c31106a6254451189668ae71134247456b8ad61f842b949538fba1f942b448938836224c1888a43141a254a8d2c14902d5468e44d862d0f46139430842cb851e1ae2163c2c706ae0b2a8d0c3891051467e094856ea33b0e2c414519b852e466631d86b4a2e312848b851979456251a4a4c4450caa00f422f48dd91ba252416a51958caa1d128c9c8fb232328044e7518f888a197c22f518d888a197c024845ea3131c9c8c48031003608ec35b86870f3a11bc3af88471016462e29d87e8a3130a4c14887a0929b00ec152808c91c7238c4a651878e4e13aa8c2c45f11c323844c451838092111422f824f2303263449cc9d9127145fe2d387e8a2fb1efc3938760a2f7455416a5179945a25228bbc0c522ab45544a451758b5613aa8a8c04122a202c28b9c7c90ec145c6033808ca2df15dc8b6c7db138245ae5198a1291c3238447c80b0932328ac4c85169926a28b447751678e3a1d128b2c32b12af0d4c4ab9163947a258a8b0c15b0445457e4a38a2b11e9457603680c4a2b723d4480ca2b12014566515891ea2af24848aaca2d1205454e4fd89d911f9454612688f9126f286c49b514f8cae1d128a6c5bb0fee21824efc9e113bd452e2998576a293143c3d25147851e0d828a2c42b0749450e21588490741450628980d284cf095c1338032a27f0e0c0b4513d870605aa89dc79922730a5c35d5137a26e388c36b8d80a26f1afc3628d84a26b1afc3618dfea2670a3c35a51318d7e18cc331512f81760c12896c365048e0ef4195512b82921602894c365075210ea130c6330d3d094e12982610065313e1b2836f189d) (q (ReplayFast.packedGroup 6 0x112c02e846a940302ac8ed49cf939e28044c552c18b3e1782945c85b0e8d251e9458946a57f0d5418c52bd913a0c543d152bba4ba178a958c4232562082295cc42907414ade220835904094ad60d8819b036a3ac2959c5830c294ac61ac8440a55f1fa493f845109d527b651189eca55b14e43f44a1394261f6a955c053037e03d409a52a9808619548c252a78b8a4a964e689ac93ef27dc51689ac922723bc048ca2d1225023e0488001011d4a8e25d9286a54344f41c1929f86ba1102925d1950caa492a94ec4950a5d4a5622592950bbd4a6e2b0855b24fd4a660a2913ca52f23ec4978228a52b15842ad92829337288c4cd529391a623341c28440a5231f0c297528f82a2160a48aca1b12294a36075817c93bb47f44ee491f923e4a2e51589849387288c4e1528985160c62943c7cd0a5d24ae48f8a2b12554a161c58360926325dc4985283a4fe13aa940c39d109d49fe397872d0fd149f61bc8440a4f709d419a8360a1a3439486a84fb21a1439627884ef21c949e6075810ca4ef00bc275527582ae04ba939c8a10c2d49b63ef87e3110d49a63e2926391361e8a930c801110d4976421839ea4b711443f44973945a25ca92cc3830881495e0b18360a4a7133c9275249889612f457648ff92ee23fa91ec89b0b3e073431585e1247a1842920c7c1112a1e8a497ca01125d273651689cca47b15742c1523580e2039a918c59f113648c2919c59f246318ac30b520f836a171a906c44b00ae1a0423551f9815603d48e151db81ea16ac0c651d5806e02c28e7c2bb0149454601b808c97c704bc1f6813297bf066457480eb24912496500892497b301440524b9d90d621dc3f44b9180ee12cc2b94b41968202c25abc85b05e206f43a3915301652d4e3a38b4993f627425a0d1530e8d2cf63129104963b1aa42588572962f21443a34b07936a274c28e84cf0b892bde021924095e30b040b180a495db016c2b1846895d300fc0d580ae95cb09fc1304adb8c4a148a56bc03f016a454c3a249fb93b227ea30cc38702d5185630c84db0c292b4e0a68580959f0f841a18341073a016412c80f500652b2e1c482c8958f20b43ba888e95870484560c37d06852af6116915084170d641aa820a935326a426b4ab9930e26b2549c043151b02c4543c51d14ff23fc4bb89b494f710a41ce4a5f82123e0252ac8f9011a23c650d88f0949f0cdc1634a4b94962a4c1dc8a8694970eec1e78b1c840f0c5c14b879c802f081c00b88c3002e081c46080ab0152081c00b8a4b0406494c05380dd01c6137c52f852f15ca028455c88bd15d21b8483a4a4b9156258627384df0c2e2e4430840179496293c4b08207002e139c26f926d15da2e445468610949f258405480a724b1292e00b80a906362b1c5ab4a3d870202924b0c017015602a41018a4e840f005c05380a9040e258451e8a4b14aa2d5c07188d30f8a2b1a51dd20f147529de51689f694ab081c4b08a4b015228f40538a7b11aa038c29587c50f9a29dc56d8961147a087c52a80a70152037404e8ac720ea2d045a986e515ed29ee4b09257149622e4400882914bf029c26f80a901c60374260852e949749744b04a3d815602a491e4961840e005c27380a709be02a451e8a5f0c2e494c92a8aed091e22e43e287cd0a56037404e8ae906362b3c55c8ac10dca258251ec0a701522b2c00b80ab014e02a451e8a4b01c6084c10c862f15da29fc0ec83fd10f62af476082e920ed28f605380a901c6005c05580a70c5a18bc9299261147a2bb49318a7f117607540ec8ae901fe048c09083a715a62b0c21d87f114cf476c1964a4b814e02a492d8a4a840f005c1038a7b14be22a45338b9c94f7081c05580a9240e080c44d831b15ae29ec56dcac716792b5e054831b14ab2b1c52a4a7b81520c6c10f8a77958e2d22533d20d14f5081e05380a901c6081c9038017115218b4527d25315d9081e10380a70152123c0714207802e02ac05488a711662e745f182172462081c576498188ea4162247c4df149e14ba00bc01724aa260442884e7015600ac00f84df0152299c1019257028a08041ad889f0846184446888d30f8a1f340b588290fc21f7c2c186b5096e123a538c1d514fd299e936801724aa260426f80a9149e48d42974a4f814e02a404f80dc802f49544c080a709be02a4533801723aa297c56d88b115ae22d418d852f01ba13040508b07042a295453b8a7115e2293a583c0a924652b5e5338981002e475452f88b124aa029c26f80a911361f14929852f15ca2ba406e84c101422b5c83a4adb94ce260400b91d514be495456d92531136029c05480dd01520c6c5a484df116a22c42978bd917be13040508b0715e31b844b0cf25061e422a00bc9810152299c4b08431015608041af8317002e2d2458b8202802f299c4b0801715e12c5e44d8ac695e302a421880ab04020d7c18b8af114a9005e4b08a6724aa2604428821f0436005c578ca8d158f02a48fc4a8d815602a444d8202802f02a421880ab04020d7c18b925709d2029c014801709be2a3459e80dd116a110429783f107da02843b1826f239e2c5a4b0ca6712c249544c084e70156029c26f80a90c26297c9298adb14962b1c06e821b14fe3f3c1c988b5116241042978ae515d249a40508ad78dc22ae2533c98109ce02ac26f80a914ce1844101925315ae) (ReplayFast.packedGroup 6 0x2c49e3d23f08bd4f1648193c391ee02c29e0c72b277f1ca43f453bd825a04bc9ddc81306814ee6075819f24a14ede23f83070d2e1e829dac2e126531c841169328a76743f43f4872b09d54ec63908964a75f1c844b453ad8db232829d5c64908bd4ea622584eaa74f21e43b253a58fce16029d1c29d01194906393850b0f7649029c4c4fd27114e8607b8544a73f00b413953058d0e476a91dd305068504de23f923b22b904c609b801902614e768ea92c722a14e6e01b82a526ae4c448a853998ce21a0c23190fd0bca4e5e3a984eaa72b16b43f45393a58e02c29c8c9eb134e198a961c75f10db21fc43690fd25861fa29c7c42724b94e3696380aea71706e42a78af6a71307bc06153878a9e043a9c2c49926f94e0e43987e8a70321e43af513591fa23d4471890122694dfe259868723854df632c845ea6f7153c22e5379920623dc05953778a7e182c2c0537590a21d7a9b9c8f501694dc602e868708dd4dbe46b88d5107a228a9b6c42b1092228a912c67724494dae33189d513414da626e8760a6cf457c16a536580f20d829b1c8510b914d8649284d6a6bf1c9c3dd8760a6bb162c2e2535b931e4d6647f80aea6af1964253845ea6ab090c22f53538d061d94405846ea6a32644476533fa67e4d329a7c89b0c214d3607581a302f14d2e0a5814f00654d2648080c2a68f249448380c2a68b240c061517b90a21d22064d17b01914d0e4078692a6831cdc2e4533f923e4c5299ec22d05a94cee354848aa2eb143c8ba533988d24cde407868ca66b151c23748e58e3a08b447289a8a6674c4422f5331825e2044135837d06814cbe4e585c4a293226c354830722914cb6272879c8cdf08dc337532b88c604ca450c8a106c14ca618782d4890715d424153278b1626a2992c50d00fa0c1c0695323846a00ca990c59102f54c7e2af87e892e325c4523531d837200fc05a531b80b611ba98cc4d50b8d4c5e33a86890fd14c562a78460a627200c374863b0d194bce8ac859125e605e2981c90f14814bde8ac859102fa4bce0088964a51b164494652f18d3611fa95ec0f503194aa601b80aea4e7016c2b1846ea4d312c457652418d521e8291ec06101851a96285848c8cdf19bc3528646a47348e443052318a1a01f406951eb8c2e468e424842b073d467e0f792512313002406151858d5215ca4c1c07d130544d6062800b05a944a626d9188a1cb143c91e50d1828a05aa58ec04323092bc627692f6946713b49794a3189da4bc2516c445255128ae3f991ea8d471b243514a238a1e468a50dc4452605286628992bc942f1cbc9204a15809a2bc2509c50f24d12836287927293cf204c8cf445d888a1172230c44508c1116e222845a88bf111422f4483888e120a23dc44708f51206223848088ff111c23f49e58d8244d223ec44708f92786205912893b3434427690e49307142c58e49778a1e48c24b8c98312e125564c18954928b260c4a2490f9446243a472c97711c9253e4bb894e927725dc49d492992ee24a248cc9771231242e4bb890a92d328b44b44013945a004a49aca2d126916764f0859c81e3278407849c793c2271a4dec9e11379275650689e6933b28344ce49c99466284a46dca3311b526de5198a30934f28cc4f2496f946625ba4bac9d912e9237e50d88de932b286c4ca49659456259246cca2b11b1269651589d48fb728643ed49a3942e1f6a4d0ca150fb516764e4859c8a6f26dc29b44d7934a135a4cfc9a309ad25a64d084d692cf269c26b4965933e135a1a9c96906a5243e4b38352921b25941a940f1921e03c246dc90d01e1004e46d801291cb239400948df91be004a46cc8d900254bee22284a70caa00f497d515d89f245728e1c05108d52b1e20d8ac695a7150456951418156470a6adc3751ab5063e055818e831702ac0c54191815606420c9c0ab03252526253894889271134249448b889a122a896c0a92281034e05480d2989f0dc4627418d815606322a2c44f0a8902f605380bc8ffb1ff48964491889a1242246c44d0919191e228864688cf112c233446f889611ba236c44b08d911ae225846aa61f112c9874aed88962bb28d3c44b234d4c464c388eea61f01742b0868908dd4c3628584eaa1fb168c87e530b89b61782501c9d914054c26336867d0fd14c1e22584cb08d52b5e38e82e915ad4c1602c8272a43701b422388ef1206264c045808d0186031423e813d083209f490d530380860bbc32f9184a5ff01cc97f53018d2e1c3a97fc07506c14bf638c8784a43745440458373243547268e482aaa5f7117c8d4d1a90e894be624b804325ea147a97bc03725ed23ce4bb88f2a5ef4bc497ac9ad11ee02ba979c49d0a3d4bc624f851ea5df133c976c85b0b8d4bae0339150a2d70d4c3ed916b12c94ba615e836084f30c04138c279003609c2973c6eb0f394b964048886a5c70de41c1812ca5c314ec2d852df83ea0d8287ec5a10fd1434686884f509ee43f296ed27f0f392d265a48748a5b70b041b052d991c6249a4b5c353130625aa930c8d324c22352490ca2d12413fc60da819b1fe14b5e1c08440a5ab1c54389863b0d754b4e41188d6a5a3131438752cf8aba1fa2966c04f057e09e2965c30104f111a62258468a5934b24755819d1da14b260cc81b31fb94b1e47788f7945a23da962c263058d4b0e22784eaa3b7))) (q (ReplayFast.packedGroup 6 0x16449a649cf939e1722abfc45d139e1712abeca7f0a4155ee24b94d8aaf31c7416c5577807e06e4057557580ce11f2ab9cab908b955c60d3956f808602ba9a0c4450086153c0dc80af11ea23e447d8965131246449a08460a4a7056c0cb80eb021e2444480915924a555b613f86c5055d55ae38491a0aad31fbc40c5567892e126c73d5565852e1ad2ab1c5ab031d5586019829106c1210641f884109d5557e1c5816aaabb033c104555b8836223aaacc4b900ee45aaaabc4970a39555646a88d310024682aa9c0410cae52eaaa8c445094a2c72aa7c8370731553620f83a0aa971fdc2e08860aa9320b444755478fee0dbc1e09236aa8b0fec561550d8fe2543440e52b983024ae2aa1d5431ad6359c3608d64aa87550c36d86cf1be9550e6fe86c51bf155064a492fb131213444d7851eaa7f13cc28f94e3018954f63938762aa771f24297553983de165ca4d80c2aa6f167c28784eaa9970174a65553580820bbc0585533800202baa98c4f10f5e147aa97d4e322b954b630f851aaa57019c97887af2a53531c518552783664bd4a6c5525a2b65192a91c8510bbd548638b88510ec5547e2f085e70b1221444b289f50e8d08c6118828505a908ce11682330462269aa8ec7270ebd25764a1895caa37516495e49a78556269c3315519a7ce0632a8bc59f298554562728760aa2716942f049a7934e24faa88c4e50bc1543e40d950da3fe10eaa85c62b269d54260749140aa0f014c0e680bca30b00e48c255058ace4c7aa81c5ab2a0306fc95e54ffa9f253f653f94d8a9f715d49a754f9806e53de0d980aea9eb535c28e54f38b4a06429a7c50f269d53c69a488ec82eb45e447b871d05d225a405980b102ea001416c53bf8ece1d8441f93bea9df19e493954ed8cf24d7aa75c4e50ebd53a639587290ac2156c3f454e7845a004aa72d3491355538e48589b4a9c325944d548e581d6164447254dd85c653729a2c0eb2689537e0f080c2a9b3189428e54c9a9925362a6ec7b10e3a195c3a294c1127724ec4fe54db8f62536601d93e11466535e47989b4a9ab004ca69c8db121952cea59847ea9a30b8455e54cf80ce4e3601b938ca99b21e42ef54cb8d0e4c1aa64c8ef11da24d44c8824d0d7e11faa60c22d049952e6276803729724f0ca6054c7932a26baa60c06711de264ca6054c5a54a172aa61c5110c25530623f86cb25d552fe9d0927ea97b27ec4d9851ea9771d148a980b0a97300dc51994b794fe02c2a5ac59112d152ce3629170a963113431f863b006612442b9850915a5473e0b191cea95f18ac2f154ad89fa07ac06354ab8a1246faa36c44d28d9463e3568360928f01244a3918ea95314242b954a786fa05a2a52c90128ed528e2d58208a94309ac098549f8e4e1e8aa4ec94705b1526e48589a8a93307e4500549789b6034495e533180ae4cc2a3ac81128e952261529488a92b0aec15a8253292703cc1b0549188be26344c7893911e60934005808ca8330c1ca0c548f8996469aa46c39f109613aaa45c8430741522601d865727c245a412654878c92469a8c0d181049952162098950a75f13dc9d754838c761fa2a40c5a90b4e513aa3fc96b145151f6148823aa8f7012432f8460a8f31c744b2547780da13e40615275807a1174045854724e94b3e2b292cea66303d49559331017951d61358340a8e71c744b454718c760a4c12d823aa7a312fc9e8546f8bf215d4246546d8a164a0aa35c71d05a951a60c893e50319519e1b5881aa8cb0c3c8ae546386be0c62a30c98b131e245c479945da8ba043aa2fc5e30bc2202c41f87e8a8bb0024045545b81d65042a2cc42903214dee023937aa8af26dc42f5455a36a10eaa29c5390ad94ff60f5862127f951462d785ad289f19c434187e8a89b019c01c84a125e24d448c2544ba6ba4fd4a24c90b13a5511e994915522b924265018908a4a701849295445807201848c288ef11da24844809252a887078491e5345888e01b40f08013268951061498643047550fe2598aeca87b16244b2543b82a2161296dc2b925b550e62c894110c424564997543790121a32a1ac4fb12c950ce48c89d2a86311545ca542f86260c541b0542d8aba4f02a15c1fd285307fc1b054278a82160aa12c54726bb18849ae54238012043aa10c1c3283f03d40c8541d89d60644425839ea837167c2ef541983ba034aa0bc0f70af21512a0ac25d0065504e1aa8204a82307942cb8178a71b06ac9c69184a81f1c8416a52f189ee4bc296fc1f725bd50364de89a2a8174f0427549bb8a6618cc2ab866313aa26ea4e0c5330aee155c4dc89c0925724ac11154098b2207849a38178a80f49fc8ba54058f461b9c3d354038e3a0ba416c915f0165500644d861aa7ff455406353d5889a4f529fed3f527f7088c4978906a7f302041b053f589fa4fd2929c1e124a6030a9fbc0eb021d4fd60f580c2a7e710a41cf53f189324f6a9f7c06d09f207840cc93ed8186456c05753eb90fe15942f253e98e4e45d60559174a7cf17940c893e5885249729f1c68724e54f861529170a7bf0df40b553dd80c2022a9edc0430caa4f1e9e380aea30b056c045517b8c9245ea8b5c50b23090e5e33c91a6872b0e541cb916aa7b30bdc9ebc05501794f56393930ca7a748fc98a53d18cf2470a9e7c25500654f360968813025d4f2e42192b8a793) (q (ReplayFast.packedGroup 6 0x23f4471946aadab1cec83b56d386fe201c1a053b789f24edab68c3f90bc95b3e409812b23dd499e0cc9266ad9b06640d58f64ad97250415556c985c240ba7a1c1e103ca3d0ab63c35f062d5b164428762ad8708b48c14a9d953a16f42df8bc0953b2a742dd8ab2ad8311342279614ad7f071c10156bd900a4672b5dc35d0b015a26b4485f893b7242c4ed56b9ab2a26aab5bc1b301655ad630e8616aa5f54bc51956b383a25a9ab58c1c701795abe44187e8ad5b167c28196acac57018cb1556ad8c52185aaffc4fd2bfd5a9e02a96a6ad57189429056a983ee03d4a0e56a785e602f28b0c1af22c15a961c382c2ad47535c291568580ce127cb4256a186be0b0ab42d68514615a7e1be833ea39f013c8e7569d847600cab4dc06d25e14bde1d7822492e70e4c39092f687a303ac048892112e604340bb821307a15a6695285c6ad2f138c01954e1a9c2146a034c06903ce030ab4ac807158553c6a78808aad274f342b4812ead23265c4859464a7c3008c34a8572940b00ec9f0494f8f06253c502568f8a0212dcb46c0770ae55a2e31d86b2ad13276c48580c2a2bf0b849da915f26395a1e27980610a3e5a16a6b808cad07127c51894d725d54d4603384a122e24d44978568191c60b62b3fc393035205f2b3ec33704dd59ee03e916aacf30704a4c5677856a08d4137567581e605840995673a32602cab38c6850ce61fa2b37c61f2cdb13bc290566b80a211b2b34c36b065d599e266850109915996289807d0d5e15caa59c03d135a26ac4d78987132223c4a59845eacc713c43d68520a4ef02ac2d7839b24ed565627c9594acc312d429786032675597e342867321f9597625195c32bbd4d7e33d82f726bd4ede036890113224edc062496784e609c411b83390fd1135e38e82e70726135c4b3892511c605f40079578acb716440ce8178acb306d4310858b25d9595e0d880b4acab27dc3a25653807a129422e565180861172b27c4bf238559362578466a8df162c4d289010c424fd40f5805f28dd56564c8890100da4a3406185752b2908c61188260a737129c030939a8e9f13943a785e4ac97019c23f56498a72591e0a88580ac8b19ec3b35643895e11a2b20c1b326b3171c9ac89d2ac7f18b43e5852eac7b202c2b65247a48e02baa66c87b0ecd52162cf862b29991f56ac780b28ab3521416c45558ab21f542aa563b8282452a446c82d111958e61b5881ca7f301fc9fc5637807e02bc53f95aeac6b58cc1af91aaaa27071ca895633813a0e1c0b24a0d941a1aeab18c09f02cd33766748cf707523372b17c05708dd53d6a7a808aac5b019c24d808aac5701944b1562989ee11f2b13c02d003604cab12d1f30555588e05d8300ac43027c0b5561f8db2207ab0ec5330aad586e4d8851c950f2a1c057530d889a4c32b0cc1992add585e03e850d09194cee285933aac2b05242c1561386ba0d540b5559f89f2567ab08c243048a0f5a93bd2770321583e252851cac1b47a419753f383224fcc0c6560b80b204ccb04c02d04e9581e205947eac0b0144237560389f24a32b00c4f30a3957fe0f7923cabfb0bac05a55fb839e04c2adac7f1103952a60e880bc824f160ca5485808233049c08c8032a14f08d427084e7009e01d40194d8fa62e363602e846e9ad70f0c1e483b71b7932b66c683b319520ea465643b39b1a0eb41d98d8e9acf56d46b586c71acd365617482e5214d36366558d8d077e3652afcd0dd2176125c87952d390ea4b4a6cdcd931b360b9416f8ebc9b370b9c6c9d5f91b36364c1d48d96abf357e46ca83b51b1d57e61d783c11b1957deafb90cf094a42b2afbc49b093e42c2afad0bb21ba126c74255f3a726022aaf8c03d266657a2ae7c1292b9d57be23a90daabdb13842738147828e050c01955eb95721472af4c4a5007a022a855c043016139b627980c49cd739ac8558e6cabcf21f42f34ed58cbe195c76a519fa2b2240427e919eabcb24944d855e391ee26b428f55e18cfe0c12aefc6550946117aaeec7bd2a79576e49c8248abb3028416355d78cd643f2aeac98712914f1e02193c6aba7053401955d18d5e124aae7c81306893aee75d865f1de5573643a880f0bcd030603080c0ab9720b4aa48861136e28faae4c5ed2295571e27980c6a157129c25090aa9cd7128c24e84a91cd55716279851eab872ae428f55a199ba33a41da8d169acb56846b255c1997232d439d8cbcab7f3114620873b187d56f627287bd0ebd519e3f99466ab7747f450455b98d9e3492adbc96d145d56d637086cb1bf956ce36486df0dc63602ad8c04311c21172ad7c4ed0a3d56b6030808cab5701fc2b955a980b204b258ec4451639569e24f8e82aa831294aa055a58de620a2928d15724a1568e37591dca9270164a49812eab435684ad186e30daa35f2ad1d5a11b0a1b7471055a18dbe1b9436c8d7a9acb3594ad08df70db637faad0c6d70dc237e26b2cd691ad61b4c6b2559f89ea3d4aacec8f50161566e28287c50a5d566638c84f112c94d26030934911e9565e2918745092a1924236559583ba184aac9d18902f156460dc95772b1f464c2e2558daaf6125cac5c9ad130e4deaac4c58b09de25a2ac3c8f911ee26244d6845d0a3a151c30e85e6ab0b01b423f5445832e5112ac1c04329ed56064e585c6a51b01b423e45c9a51a044c1da85c8a69b) (ReplayFast.packedGroup 6 0x6bcc115829887e5f02c13c0f5037e04bac12c0f5038256a2c11c54f26b960860e385a5031d5f362d597ccb03f0cdc0b4581bb02e606ac0ec67f0fd1606e2528e58b033517c27555cb8a9e572ac0bc0d51d81434e24b90da9cfb108c22041878852061c1024e759cfa12642538e749cfb434c24d8e7c9db33b8424c8ed8b02b06fcb985813acaa59b2c08c4a31d055aa62d296a8a8431694a10580f80e201f4264580d8356602e0cc81b31ecd50561369414a73f00649cf4f61836206ac7b05809832603ec9e0580783b65f340ec580583f244b40108192b00713943b1474f8ece1d3c3b256818a7215a291fc0b5247e11729a6c043034a0e4cb4080b4923f4dec48f934ca63b4c749bd5801a96e147aa07c22d281d5ffe0d9935c8bff07742ff57fd8ebe13942ef57fb89e21ebc28d57f989ee55d2bfbd7a12e815fd627797f38b2e2592bf8d0f1094e39eaa1ac58b0e4250d2bf7c15b230a002408657ed91f223c447a899109ea4bac362964aafd7165c0f2817aafd3052c0a295a8afcf125c28f57e5892e56babf1c08501cd5f86407856eafbf03d40e08059066e04d2beec5af272959b6311966cafb71174beccab90a455f5e2728764afab26b4b3756a9815247e40e196a8aafb55f405757d3899a15cabe8c01d006209babe7c51101a55f3607a8192af9713743b257c990220d02be3c7dd0fc61a42be2c49309915f0e0a88360af830ffc0c08406af7f0fbc13857bd8cb25e5abddc043092e5e84ad757b988be2ae4bb557b786fa5ca60a28168ae4319244288766ad270cdc138567f829a5a4a8c0c049230125ce0d48972acc31404b30553989fa54e29a2c4f9268954361b8950ca8130674a04533f808e4cfa9ffc7f52e5135ae18793fe876735ac1d9557b89da55eaaf8c4a52be154ae254952aaaa70bbcaa95331a66258baa1cc19d28714a3627c928cacaf1fd4b90561f8b2259faad9c7ef2c3d569e01b9656aabb1274ad352538072494a6b3d5b31acd52e625094b8a71710b4aae538580924e129abc03b26ad14de222938a8893112429b5315808e4c52351c2850d45288e3e28a22ae571afcb955675809a59d2b85c36b2e1559de0279676af6b1044b80558589f25612b79c4172de559a63f99668ac7f140cb1f55d18a165742ad2c8052b49557e0a4955eaa9f105caa74ae58d8a2b928d4d1a908bd5ece28881ff085e034ab67c3ed2d9d5c261f79708af63015c23455cf86fa573aaa2c80d2a89490e0a492428cdf1cb433757af89ba1d8aae2c45f15725712bd6c72105b15eaebd0851eaf532364476808ca47748ec13857a7889a13aabd2c5a526195e8e24c92f0af432ae422f568191fa1c84b40579f861e07ac9ff579d88525e6e0a28208af33108418f57978946117c55c9530af2b128ca985793861e031abc8c5b70e851dee3bd85fcaf1f1dd42fe5693829215ecb49578d90221a2a90fd21f0f3959f631d86ed226555de02c967ca7a7010c9e99576acbb1ec4b2e4af7888a2bdabc5c7cb0ec55e2631285c4af0f015c05e578582b604328fcc1c323f15e0e25991c2af0312f48e1577f8c5e14baaf4c0672bd1562eac594d8aefb13b424f964aaef716940e485e4aef32ae428d52bb8c524aea98ed23f26395ddeb558a7f2d6d5dd6280848caee75d04af2945aaee31424275576f892e4632bb6c11700655dae277861f0a395d062779740aed301849fa57678b16171abb2c8eb145e218292dc44f24b54a462829290a7cf073407a85a527ce5402a2dc19728b55d8e0df80f524e95d8617b8764aebf1894252803d0a9e056c0d78b0711e62464a2e575d837e52629fbc19727ed5d6eb2a8a30a9bb00eca6e57598d7a132ababc0892eab002c12652838896156c2e69282aea713c43d6851eaea312ecba7c68123b55d36223858b09ea2592ba5c64908cd537615294dca60f016c9835749825609c2ba3c4bb0cf211aab0dc5c509de4644b0d574589fa51baba1c051096611a28c0d18108bd5d06311851ca51b126c946568983d613f4310858b2d115cfe27994d8ae7b014c05e573b8a7215fab9cc58b2869492e222924aae6f1274978573589424bc2b99c7190f561d129c7c7b114651e961f3938e8f3f1e9426e879eae6303d40c55323889a0204991479b829205a23cbc7970f3613aab8fc83310c14b263fa971ea56b4ad4964572f8bde58eab96c81302522b02b95c2850ee60982b94c3c52e4f1d0442f57258fde1b6cb91c37510355c861e5824706555c7e3a088330772217ab8ec3772b695c6e1ba86e110415b7e20b96de840f13a426f80a9040e0c6ab8cd1fd10395c5e1b686e12a1f1fcca875715884e0c5ab89c8052ad55c463f686e110355c3e13e82aaae1b1fe4196570b8fe60caab84c3792e0f20341a04a0fa3c6283ab82c12102d15c0e09081d2ac731fccb1c5701905a2242b7fc4012dfb109c1d256fb884e1e8a9a4d3492551239692f888e85a70114472417da32e456416b82d309aa003c0be56f9936e287a9ffc4ff27fe4ca2554c6cf15515bde19b82e105d240d2b7ac2e921415bce41b8890ade307ac7fb56ef878a1cfc85056ed8f7e14bab75c37b102209941a256e985ca4102b73d04b2dcb128c83a56e387d60c02b70c649278d5b7e41b85f1112145ae25a916aadb3201cb6c56dd85ea404ab6dc37f06855b661bf8828adaf)))) (q (q (ReplayFast.packedGroup 6 0x3e0a7e3c71921ca621c977987b1fa659647e352efa0f65fcc7e85045a102421cbaf96591f12621c82252ddae82147c3d69086a49f41dc1c88e590bf2015422289ad135629dc4c396530a8e41e43d68719162e41ccbf98fce962f071c2d280bd162e1792872cf832fe63d7a2fcc5f921c947262ba9574a1cb396422290e51356622c83c90711efe61ecc5250e5a9b2147c3d690808bf339642fc89518a3e220e3d690788bf3167c28880a9135a26bc53b809122f2261c47896530a8e17e422684eb0e2e2544441459d8b3a268a4a8c03d08be1924b59815b230a623482090790016002416e81ad0f5a5eb408683b50e8d17e64d689872ca6151c53b85f9110741e47bf87ad0e3262422fcc9af11e2056caf49058872341dc72c83910bf200f4839986d2fed17e683b8e590722220c03e851300aa25448728453088a612cc4e960f0aea1c744d689ab3116261c4d296530a8e41cc2fc95891fa23e040df91a4a29351cc4d650e589de41ca4a8d6b300aa396483b8391110601f4226851308a602a4c4e8ad3006608ac821803d135a26bc4da809122f2261c47889312ca6151c4a890730c4641047bf871d05ce056c0d697ef05b20ea41144951839a4692441d8690ed22544821803d2cba26b44c3918d1106403a4a8c769047a2544821d74120e52546c34803d2cba220c82c49278b1651ca441c03d135a261c22f89af11e226ac4c880672c9657a4046851795ca09fc0ae91c88723396483b83910a2e01f42898453313a15e444198a330e626344c488e3135e148c3d487b1124d220e0549873131a26144c488e322b226bc4a884cf12ee07740fc8fcf1106493c7bf4951807a597428f87a9124f404c83a914930a9145e809918d131226bc87298a329f6583a1c8ce5920ee624c03e98450a26114cc4e857d0af24bbc1c898a30a2e148c3d487b120ea2544354889b25b9145e03e9845007a26b44c390432ca6117cc4592e90a8e1924a148055312e3dfa1c8d2ef0af215f403e80a9308a167ca3683910a2e148c3d487b112a1145e054844d2a6e1cb42cf96b309a2015430e851728be41040ca81c7039a0b9c07e8fcf1efe550499180eb0726249c83a4391935a57541c852efa5de628cb0789ad31161114a3990711efe1644c52d75d1f9d628e3129070b1175d7c83852ef807a59742bc857d00fa02a4c22859f28da0e4428f87a912a341d4354988a872300f44d689872ca6117c2a3864907223dfc02a81cd067a04d4098802d0c3209d21c8c03d135a261c22f8649135e23c48bc80912d661da405f815b230a623404790752082002c031806505ba0a74a35957928520e441b18950a08700f44e689872ca6252422f854720fa1924312975f1f0a621c9779042b127396483b876921ca53ec83898a329b1439687294fb89da4162872d0590bd21da422280670e3a624cb07861d12ee53ec0fe918521ca3dfac51c9af11e2628c4d685e9088a51ccc498f7d20b61644bae8fcab1271c7401e89ad130e117cb2989af11e226ac4c891792cba624caba964b2bd21cf409e8231a296284411858a3aebe056caf4905aa9f723bc476896913221624a7d95749107167c441856528d9628642583a2b13f07942cb85fc9107167ca3698892a0e220c17e589d891a124c35484ccb1371ac4249589983360e4cbf55897866a09d4138802d017604d2c4ac0f50409622e974867f3115624e01e89ad130e117cb2989af11e226ac4c884ed2d0a57a4aba964b02b2452c5088ae4a34b2b4c09a812f06fa4692c48d50731122c5e16e8b16b11f08dc323588d82b6023c14e8055017a09c40ca83212fdd622e411870c924f1f042cf889b12ee18ac9a781dd03fe5f0c0bb8827124e23344fd8b16a95f167ca57561d819e1e7aa06c533281a5872977c1b525dd62260e685e4b10f01541799886a64b4c94112588783960cdcc42c135005a09da081c10311b1507e0df941ea72318cc9c8869eb10727244f58ae4b103605c073587f935e5d02c18c1cf066e117422f85470c9257ec09a83872c11251e4a3985482c7058cc2c5429a85e44b4c189428b0fb0fdc13a587b8b225662a31c35d28c561e621183f1088161debbc918cb0eb26b44c39873a31a404ac38c3c1145561be8bc946ab0db197c809586b83a24072c34c4ed09de4172c33c0472cb96196024937cb0c701340b080f3025d618615d82b506c1617e0e08190b0bb09cc13a83370601616e4e3914ab0b30cd4ad4585782c203cc0aa41878296061a97ec88925f9615638e82e32679614e55c918cb0a347a4b1c584f8f621eb4845584d8f6241d2c25c6231679463e25c8a15231e15cac24c427063160be02782bb305d4c960ee9324b08f00b413755fb866e57eac22c1ff30870c549185841885e10844685387833a00f40ad80eb270d60f65698032a49f065c92757578b2260f249dc71d298224ec3a456d1927223c4bab53e7a55606fc2d295072da24f9ac1fc2f3066e072c202583d833a1712c1dc14501f24502c1cc9cb2cb14cbe2c58621035e153c99751c7a5be033c8e358378b225aacacc89aaad6b0bccabb52e9856e4ba2979d6ab25e626aa4ffc719135a27fcb31878511125ad2c1ac1c7306716942f258318d56471ac0dd81b20c960be19a826e8bf307942cb85f896a7596442d8b52b05b066c26b582b873224364b7890cb047) (q (ReplayFast.packedGroup 6 0x5149de51e58baa1d927b3d1e5034a06f47b3474f808623dc4c380af08be11740ca874eb21b5f24b83876694ff29fcabd56c3864a5b0a9d5c8f927561d7ac85c2452065072644281c8b21318142c056af90fa0722438c8712d5d1d4e3a985deb10b33f467d86c719fd37fe19b98849ad3359c6ff8dfb0d9e35a2c42c059310905ee0bb817b001e135416c590780c24612a51d4a3032164161fb8132b207153c884518983c24624b2d588588be117432485473109640643c94aeaeeb01dc25b97748e9f19242a3874eb1ff0d7c1ab8168aaaf13b4aab58fd81f615bac2ed561052a0d829b5c72526d55b863b398032dc2178abd3c1e130b9599eb3397a7099163ee27285e49eab13c47aa53018c924c02c5ac043016223e44c4845f11ee26b447a8991120256c4c5a972f2c0152ee39094bab1f31aec38658f789fa53c2b70c1952dc14b0631492c0b1eb066480058f383c2596ac78c6492fed0f8e1f18134b1af12e4246572fb1ae5cbabecd7d908bd63be108821b29e163b643387e8b1d722143b2579392025e4ac74c8850e9d639e0f59476b1cb0e2c0b4572fab0a580ca3b915d050a0984508972eb1c710943d158e1a2aa0b5a9e1c0432785637e2148208b1bb070495e54bb808652eac6dc1dd28ed6366b9f8a7f94fe560ac6bd15d0ee65612118c4f900da5614b01946500d24fd411858d583c2633293dc19101f61fa203cc2a52981008e02c802300f249eac69c4b50a020e529f2d1f928424f941c852dfa6464b7ac68c4f32cb94eae4c493aab19f497c44858cd872655e400781769cf3128c24b84a51cf146a638c86550f5646a2c65c5b109d558961ba9624b1933a0424d90d8b18f39fc24d90d6abef125c86f5567a1de125c86c4e77aace114cafb8e76b18b0d6c35d58c38cbe1d12c60d1070932435ac5fc4a7220d3a0ec5f8e83093239da741ce83317f129cc5ec49b21b562ee27e8964b1732044560449180ee1242a78c06129e1616e32f86552065006e016801b026927c6c2d89f0a79319249e450d3a1a662de8788499219d62d62799800b1170ba48ea52fb8e321eac97d585d87264c82c19c2e92155609617480b0aae71c643d68746aaa31c643d68744a97713fca14c30f226b44d4058541bafba064a79ecf3d092e3cea9a0d5730a3d4c7692e91a311a54a1e94388090e294a1e38a87130c761a4a91fc393034a05f49b951cf8c5e566a3c0c07d0919152e02185df0bc6151c0ca923e839316940e485e288f70cdcc1243958c5e4a1a1c8c1c330650a1e314941a84f319649e3406fa0ee0e44021906500de404c32f82ef2aa2396450d84a3092e41d482c955920f21eb438c94ba80df0e44174839104f23dfc8328043088a06ac57488fd11ea23e447b89fb122a26244d695df20ea01bc24a84a5092e396482c8071009e0afc2869559014a15cc83c81570d2e1eb427887192b3217ac9a0988a80df010c8328ae911f22624aef907511ee26b447a8991035602b4ad88b1d263a5d043fd854b0c9a41c483980e70b3e62c483c8071057e556482c84ed0a3a18749a789770aea07f40fc847d08f650a47e7800b050e01bc1b18395280509e602c90650722010c22280b111fa23d447c88f7140626244d695df20ea09e424a84a5092e396482c8071057e473c2869559014a15cc83c81610d2e1ab43d684f10e32598cacc83610bd61e0430e858920e622240ff861684f30e440219065016223e44c495df20ea02b4c58907904f2617482c4279a0ca0e4402180b111ee26b4ba09073316241e447c89892bbe41d4abd827920e160c6c188580b167556480d55c38f5a13c4ae158b18f5a13c4c0052cf81ea5084bef98ab07364b3abb3c6212ecd60162d59804b0bb5564073427980b2010c22f8649015a25dc0fe81ff25d261740118278b15f070ca4c58ada226196481a55e7839e579ac4ec4ed15256256079989487bf107c1ef925cafe7126c97541038206022a880c4f52fe5435686a9100a48f0664923989cb157114411b8032a1ab126486a58a98db63472c53c5a5032562760cc94108bd71c643d680b111fa23d447b8a032b3226b43c085eb0a41625e3b685f6b117010c3a2988b0e8d624e4048692b11b28ec44753418a424d0426a85b50e8d61a62789868b1171fd441884550c9a043c07680eb0b3952dea5b95aeb10f010cb2e588186f20d828c0c65923011bc637887ceb0eb261c8c6524b8f62492a99fc591267d51ae005946ab0e703dc2b447918f221e6438658698e321e0ac18c539025d606e19a8130afdf160c30d55e9a8e657a2bafd07d20b61a6c84055e9935a5daaaeac85b0352171aa96c4ef2a595506b968343101a179aa7dcad30925518614582c4a5df108418c43918722419293cc19b02b60c9493c52dd8e325ce293ac539225604b2927c80f0ad145be0d6810ea1cb1c6427b8964a08b1c6427b8968a07f15342a4916e8bf300f40ad937b0a9e06bca304279a8520cd4c1882788723605cc0d9881072217e44a8c4f120f117e683b83910bf225427e3d5c323192546c3a895096a7187c28d9589135917e683b83910bf2015472c803d088a02a496e89ad135626bc92789cd130e23c4b29845f0a8e192482287ad0e32622c7e390e5310e03d40df92ab24ea0cd403395990b12540496f80bd26460b7482d905d16a640fa872cf81286a) (ReplayFast.packedGroup 6 0x1e741838697026d68c627e890112ca00349fa492ba8b6188c0cb815b125561a63d69868b45f01dc8c750e5888e4392acbc7d511fa23dc2a389fb135a565ad16c8f511f226444c495850d7e117ac5ac497316968ae0218497296d68a63409782b44f12fc9065189935a46244d55a2583c2320acbfc66b32fd669602b99a4b38708dc35799c2a7bb147ca6b93dcb44726b42da9662a6ab00f4478898926aa56b2a7ac4ed093e53d2d10c7e70d19687e17b8760b43b487c18b5a1b80ae5d1ad0cc49b276d685e3f387df0ad94a4625d9290b42b158cd09c05b2c85684625a9290a8530ba4a1440f98eb250da03fc07f01f212340a89140b41f122cd06d5ab2379682e3ce831ab4131eac34d871909ee1e0a79dcf3b09323d12c3ed87d04e562b6c2d98acb40f3b4c17490bab40b10b418f550da09641c42a78f7e9dbb1044a864ebd80863b7275dcebd1d753b7676e80b4a6b7010c9ad84609d7b195432c8ebcb40706bc9fe53e78ac64f9ad00c5a503861782cffc795052e659acfed7ff0366512c4e9800133f723fca7b585f8b5e617acfcd783096601dca5899d0b3ef06ac8f38ae887c70f8cbbd59f58c9258bacf9d62f2f0e1d742f241038072040acf8c63d0d1967be287889b0f4d67b603780e0b3d71cac26e80772e86670429c848cb3d3601cab159e7892a58fabb8c5ab01561134bb859e5a2aa0b6acf1c2f9295146264908901231167861ab9966b3bf53a49d459dd802a02048cc846ab3b707e430b54838b4e16a4272850f11361ef4aee87610f3a21cca4159d9814e5ec494dd29b337d675e17c99d590f65772ce9c62d2b356746bc193372e85673e314859f110a073c2f159cd806e02d2ce5c1c52d4d5f3e03897ce8c870a4c32186b6b3930784a3b59c7816623f447d89fb23224c6698c874887c7073c07a83e32841514e4029452acd30414b34588387061e6a671c633310533662958762995b1a1cbc043b3995a0ecc6718cd707563362671c3bd0762338ace2c059066e09da755ced11d3e068c75559c38e52191ac37d86f12056706a279782a48b167c9a7924512ed66fe2259536b37b66f477681ab1f5966f60d781b31d4d66ee02e8272b37321e4aee59b780c20784a04800329e166d62a0814d01f954a6a94977c82eb23dcc12800702e966ce3d8804105de554c2689800b36301f42868572b35f24840bc59adaf42583acd5c109192166a6a719464b34f1c9ca9b562bac5625e2cd2c679096211aacd1c4a91299668643d82fab33f017413a599d8a2a038accdc0bf01c548d691a912cab0f010c9e380b1032a561ac9dc03d3275666633c875eab171454073557f8c4a011cac5854f099e55fa966c2f50cf64b32ac6c4ed2b19665e8aa9854b293127cca45995893e4612609cc13042a083467b4c1398ae08446095993845a40b6022902cb32327342798625033a1644b5589690e6a171acc7c9ab2cc5663617294baa94b529447a4a87807e2a1a533c3650752299c4f0598b8a2a18c2cc4c7f92e3d661e0b5812cb30b0be405e598381d65022cc0c09302d54d3602182e5016a4d3447a800f22b2587ab4ec12f06fa04d23c0c07d0a1a113405487810ae62b4c356969cb2ff19dc9d9597d85de54d48a99550b2f71294cb0597991ee65aac08d8111cdd60f603e850d089a02a4c1e5977854a023acbac07d0a1a113405484cd307b1e049f0983cb2e744ac24952f3833a4bcacb8c8f52b05617e07a839b30bd64960da9924b2df235c4698827113e0d82cb6c4b12e9d65ae17480b2b2c7658c8775969a37a1792cb3c6410d69659640887e8b2c718848765961895242e2cafc8f530496576ab989fb136628c2cadc64932a56566c3d89aab2af23fc05955d78cee575a968c273046a1aec968595585965a2c34a8272b2a71c64ca957f5afea5362c58c2ef3161654e3d6975ab2a306647f2594f81ee04d2ca6c4db0bc9652e57692730d02132a9b0c59726c25faaa96d589135a54b2b61c6592d8565260338a3129ae4612ca3c497093e39ba46fc22d11bd65162a397b0aa830df4aa0594383f2034a76ecedd11f1530e2d581f929856506442874eaa474c3c02e846f0c9219d43a190fd2a4564fe23894cab27b21442e5459d8fea1672c9dc067092e26b44d589af130e2644478845f2efa02343248697053a1c32bfec6492ff964e643c8766ae6b019cb9a58b783ca516c2cb98b6b26f188c923593580820b84c005933893e533a4a5c49b299d237e075839311be252cc8c593183f25f32c97c03b325564b607a985eb2570a949a85929801e0b6ac93c3750555649642d85cab24750d44e59766887310e4981565585c61c7432b87b12caa146abfac9731355491e2cb81e5033213ec92380af002223d447b89a52fea26b42fe876d2cd957f602095fca74b1a5411d93a5092558163249604929f1c844a7940eb2431b5437194c0a5e356bca6392f099bf347464f824519bd647e58d82451655647602281ad064a0432c8dc1490b09646611697acb22f0f6c0c8502d864a093a813c9f72aa1408e813902d0932408a813c4970946409a96cd2d902ed645624b84a321d1644e24b84a321cd5ef602497bcb2233b6c24c8ee6ab87570c8c64ab995726192c5bc92113ae17f276ec98908c13b6676c849709463b72869d8b70946434a7eec19f1fb963d60d998f4b21f))) (q (q (ReplayFast.packedGroup 6 0x48726bfcd7f1fbe06748514d8587263612857ce75358a42bc24f90b29fff078463c4d8585ca32aa6bfc1b503363ffa6b4cd6906fa58826b4c1250d7a5cb46b28d670c7611a43454d679b0a35a46b386cd0dca35fad42d5b9314f4c8c35a55b98d621c9c28592190f45528ea519543193a1b1c64f55438dc256e2a51cca11a561b2c6934b3388463a6a559c61519024272525ca4b16662e141db8ab299f733ec36686e5193933ee64a86cf19f533b667286cd19d915162a2884f0fd148662129880a26f045cc55976d089a1ada711c421052e62026c2cd691ace388c3688d849d37528c1004dfd8c766b1c24386b69bf733fc65086d11a4d27966c684c88dab279436a8dfd0da637ea710c09f2279387e3249a85226d3876090913e9bf3076cc5381d29bef37dc6fc8e9b03523a926fcc1a1243137de0db8f669b03325436d8cfe9af335e4aa14d7d86861f8407e4d799af21b0c36e86d91b0135e66bc86cd0da235f26bccd790dca387a6facdf51bee387436f8e1e9bef1b343648e209beb37e46fa86c71bed1b5636a86d91c45528ea51818ab597348467583b919696b1e1499ac6b50b1b6c3698b0ea26f2c445fd86d717d935ee6bd91371c426a1470f5ac98b8216fc5db5ac785325db2d62ce751ce16b0ec9387ed23e22062d60c37d357f107c2204d0f85e2216cce34d0d883e0e7a640cc811a1e34342fa8d189a1f17c42f78d0e9903320c64085ed19156af682a87ad20916aee2428582b5733b141789084b56f32cc65e85bb19616a86a0a97c8aedb0494bb6428d851a6a82d02c28b019e6812b50c3872c660274b505945892a6512d5ad56509256aceaca88ecb563127451994c72c0567ee39784eaaf1f67ec4e949d783d6162c2798625120626b44eb80c72f1e5aaad57c1af28956ab631692a2a04f409cba95aab8916123431d82990fd246642d7872f26191d4ea7487532c5d6aa62cf81cd0ac618ac2f05aa780c25a22d52c90b2ed163de0f598f6a2b7456c9fa53c580864f149fa57edafda4f1a9a7c4f92c0668cc2ba84e5269d04de03684f9026d4a5ea7c81b3252d664627981e12812030c0088903120226accc85aa389e626144c48901132226bca3b96030bde1472978c7af25e1691612f9a44b5430a240195a9f8bae15aad4ec7ef0da6206ad4dc1cf31d13af632f8ebcb5331114a1a5a97aab23c6ab78c7c731d9531698b8d8f0fd2204c13b51878152144c8c34f438c4a5314a6c4f079e865bc47835a958fe6519ca2bd457143d63b6c7693c110e619dc3b358ed8ec21d8c33b866b31d9094601d808884970944002824ab527405483e82a51cb56336490917931996a461c98fe8b51f159cb1751b98fba46e2d46c63f04756a2e6e783a91bdd50ee302943ab1971f9c3f185b0a633273453b931880f300ec03c4d4d8fba1f8c3494d3b9a9634ec3ba8d4c8c8b00c411d87e70fc61914c655a898fce1f7c2b45a87828a18241025a858d9635f26bdda85350e35ec3608d7eb50f1b6c3678e1cab7756ec40d5a858dc21b1c3698d78b50720dc4475a818dea489ad3fc77134f169f674190b889132b4c019848902a61612d3dc77534f3223c3db9a779416290ad3ac08502d569ce36e990aae7b072cb9e5a71873a0e7c07a85af283952361ad83550585502e2259481281507ee2d59501283e07ecce5948cb4df4c1417b868726e214ac2af9a6d8ace4efad35c4f323125cfad33d4810eaa4ea28e4c61313224722b97caf7278e4be447b972f34cd69a6a3b94e32aad699e4d69556a3d716acbe698dd23d56996393850f2751698e02d844b0a0612f4bc08469101e52042af940ab4c31e8c3ce82970d6d51be27e81b328dd697e02d944f08d569760cc9a5cb31f0004b2e52478c46010c9235599ab32663ad2ed19f11ea5862d2dc1e50332479cb0c5a598b164394c1c539989b64e62d2bc06d33f14ee617c80bb2da604c28abd3b922ae57fabd4c22d2f5169568139662a9eb019ca7a59bfa4fe66fad29c4e5276d69461719328b49f18a4d16c5030a5d65f632f997c9d7b0bbc75e572f91ea26444809a2d2e5d0b4e03682d2a25b0c548965a4d8b5e16b49845a4b8a7a14ec0c8573d85f25cf29abd5ad11de261c9ab5a4993da2822addd5bb0f6d56de419885f2b6e0e62d23c6db048a61c28e5c27d239569161bd970690c7218c3e888649b831b4cab44ce18f32466a66bc37b06c10f2666b83b107960f246794cd799c2335c1e78dc099c30ee41db8ce09b7b0f2c1dc8dbcb487141c297516f82b645ba911c4db09ba213a8e8c7f32446519a8e6d1d1239969061d583c5077a3702d1fc35706be05aacfcd74129c64fd2ce1c05133f15ea62238067093e5ea2cc4d3f529c659b2cbdc051096601dc0524f8d836606ac7c6492b83ca24aab7ac2e52de960461da9988a20365ecc084e79888e440273ace791ce95e9605597a4a66306fc99853af888e4ebac2bc67333855c4606b806eaa3703d4a8d54178b4e505a039c07330ad509e1ba9710a71705149c5414d829a509a90dc4f924354aee2cf92baa83b02aca0e539988964e621e8c1ad07a1517601c945ca967129ca59545f89ca517aa99c55f261151bea37968911ea54cad1ec8950f3968ee48099c8b47303d40df85ab346f07740c65a3583ba5402a72c4f300c25394b075a3380da226c28781378f46) (ReplayFast.packedGroup 6 0x1cecd3b87b499935cb4d488c870bce345c66185bb1d8636147e84cc399e60b3c65e4cc1813a05aa525d041126e14c4b8186b935826b2cd6089370a625c0c52592192e5a0df440883432f920974d77816a99171bfcb6c4c879982334c1dc8ca698ff1fc43fb8d30951f28ec40c45319c3a14c2157c37504fa0aba298c5312e5a31fcd628a8e98ff230446585e6951f0df42989adf0d7224dc6be94a72a0e51d416e8a8f2e5a6bac0539ae108124864d60832118fe18bc461816b1c4263ecca685e5013a024c6b287150f461384d6c8e03045609649f0903321e242e488990db092e197c8c14c7f8bce33a468c9a4518f320dc6454a8f8a62029cb96837d0c3a55042f38f052a0e5c1c12c99812ed914c635c9ae108461024d6f921935825cb41be8531101a5514b83823d27b2221c46188bd118220ac63c8c8b151e321c63f8cc51a16341c6828c972dbe09f41ba86e12d962902645cd191992340468a8d1319321fc43ba988d19131b84b914c878a622034aa2837d2e0e4f64443882b0fca230445e88c335c208f490986b908461024d6f921935822a3c63c8d691916321c3f88c88990f321c6998cd11a563284b6f877504fa2904d3d88931282145405f82ad010a0392645c5e922563202644c819143a289492f89432de633546528c7d84fa649a63cd54506fa5c1c02a9a4501792a3e63c8cf519e233bc2f88891148247f46e0971b19d609946494531926e35f435c9ae108461024d6f921935825cb480094a701fe400c9ef93ad151e31fc63b8c8b191220dc3fb809f18fa14c440c8c87118e23246428c830eea1464d3c45318fee322c50e8a1f24be26e45639701190a17a44658c81190644ac2dd85310aad2a3e49b900127be6b7c801837d2e5a6bac0538d7d0d72486469f8fff198a2a3c669809f0126330cd508ccb08aa42d485d885b211d3ffe90c86b9126e6b8480094a720064f7c69f9ac1084635f49d680d506fa5cb4d7580a7013a027c04993d735426b64d6d8259059e32d46578cb108aa3ffc8529ab71196577e4648714a7af0494053972d00626bb4851c2fd017934feb9693d92da602740498d3f2d822a7c5588ab7150a428c55053ad952a4eb40498d3ea75b33cc9d68a952e5a339c1be9aeb014e32ac04f809319ca6a84675874108aa414a9d6d72d014e6bc417e50a59fca0e4c8484d1799d26b4c68b500386fa400c0b54dfba03e360267dccfb1bf5400e35e837d126e400435c96d920065f24162901f013e360280fd01f0dba4eb280fcd1f0dca326a801d4a72e5a029c90c9ac135e224dcd7a90018242075a6cacd951d8d24de1be9705126d3f0635e86b71af138662d285de9c0b34546748d191beb206451d96f29b03360467c4937b5826b84211837d126d1ae6d70842335820df40ca86b9126f5cc40b446d58daa37d235cc9370d7206549eb9af52d3d1ae635c88cb11923814d704e078e660bf2702c37d28ea584c04f809d0e2a35947fc819b213d380e9c08df3a8ea1d8a35cc19535c2108cd6094a72e621ae449bd041033606c475446b9b5826b842118195294e5cc408b812524325cb41be80a735c6179cd739aeb35ca1ae422693df00ee6a84bb6809f126e34fc6eed001036a428269fc0a727b26b6a49bc1950bce24dc32f8d3f1f82096405e4d3f9a7e16f42e084551be534fe7018ddd1a7e38140b8885b1fb5380e2df82111a8524de49b89f993f216f42df8e0693f3380c2e08e18926f06542f380bd04560c8416e82592da63f0446680490f52093c49c8937131a27e43a28719200655646bf95df21d9400e801819b21494006850819b20013f067e0819b203d1ae6d609ae108460654a539ae324321ae4d7a837d02d60df4a3a81952e625cb42f380a7013e024c04e9af70f822334b69825935d96bdeb6c8d7f1af2190c35b84512ed96baeb1794752f0d1ae6d73819535c66b04d708423294e5cc490c837d0d726bd4a3a9aeb032a5cb42f3837d27b20d04b69809f013a1f7c46686bb0f8e35e46bf5af5824a02f2d79c2370fd16baeb9680a706fa51d4d759af184b26bbe0499aed867a045c092976d3156138427196c10a896bae1be83412da61f7c46686bb0f9e027c04e87108d736b9c0ca972d35c66b04d708423294e5cc4092921906fa1ae2d74c06f01c91ae60ca85e7017a0394a3a962f35ca01bc9ec948d0d725b4c46646b9918e1f1c6bf84c70d716b9e1be80db02d51ae635c8d78b5c7029c0ca94a72e5a0df4b839ae32a0e3c1412c976d012644f2d71c19506fa5c1ca53812535c6097c05e5ae3a94e06540929ae301796b9682081b520996b8e46088bd06fa6b04d708423032a529cb9894751c42359438a8d7e9adf35bc2e08d76b5c30df42205adf86fa6b762108440b5b70df4b4f83412eda1f7c11d5ad986fa5db4019969f009e059291fc2e5247d6b5e2118204b5ab108414a98809afb0df408b8d7cb5a70ee4659589b8102142cc4d4fddb58e48627b3c23504e53c1627085e09d5706747824df79bee3aac7b381b91fb93aae6fb8eaab5a3045c0b4562584fa5892d67c27d324e0dd43f891f2a85313fc38c9428b52332c467383b91a1158ee2fa963aafe311548644c95992a33e41218caea2034404bf84fff9fd2424c79a9a911ffd6b36248848d0a161a52d62c8bd1192179a859c67b0e29428e1ba81410bea)) (q (ReplayFast.packedGroup 6 0x342e4658d64951301bc0714555816632ec6578cb5197a32c46558a89191a37ec47a87ef08aa1cec41983751972207c45a8a1d143e32fc92f89b9082e2244aa494350aa934160b281e92dee529a680c8cb0a8923ae680913c8c9f193c4754d03998e2c8c5458b2b164a1154ca84d019c4207a41be96d902d210f446388b1013a024c662870e99f70b8c7774cd589e64f72547c06f20a527e64fc8a8e998f6adc66a8cc71b4d33562e085bf1b39332e66a8ccb0b7e16ec64b4cd59ae635dc2de8ca2999b64b4c2f9394999735bc64c4cc78b7a368a662c1e90676045c09283d907de62041498a99153a213c92d8cc3802e6b1a54ec4e92d2d2a6627384e10065151638a91470e1502660f4833b022e04941ec83ef06fa31e4d17991b0a8902561be9ad1153207a41f683ef012a0264314912b0a7e65a204cc37d03d20fbc1f68a99149e2aa404a96c1310604941ec942107d64f7cca6862b35ae646c03b843d2ac2026204aca99116e07a41be8a9d0129321e02594a881330264a548c86953b0cec0b4409583d20fbc1f68a4f15524f7cc7d83eb07b20df454e8095068a049421e8c7988a2620497f8239006502563f184510fce013c4b380951553139c2f24a9da1fa151215ac2b51ecd2a660f483ed07de293c2f34095809e02549e7416583d20fac1f68165149e63a20b2c1e907da0fac9ef818f02ca2a620c7c04b017905960f483ef07b20fb41f581652fae063c21198809533331c0f483ef07d6059490c8c7906fa5f2cbeb93df19862a64643842131012a6604f8093013a0fbc1f5876715322aa454e83ed06fa1f243b288c70e5237ec662879b1902420a663c37d03d20fbc1f597cb2fae059490c93df18f2330c3b38c95118e31dc04e809f1af2388c64387bf32ce1d92662c33704765db2661c4232f8618441024c958f8e1d9a643c0e30126034a63cc1e907de0fac4658766949f0df4094816882cb293c0f483ef07d61d9c1be87cb02ca02647b395cf06fa05a41be81e907de0fac3b3835b0f96059404c846f07da63a405e8a4f1ece027c97f87c7118e5f5c5548a9d2f960f64d63992d1af215cc8198c772456325263bd1e1033a3fe20b2c0e72e7a059259ece2f155f3b1c1528eb2955313a43b24aa3a42a3a8a54ec4e30ec92a66be597d70c2d293e0f483ef07d61d9c04e81e906fa05943e38a4e951f348468185bb1a2107a61be81e915070d6c2204937882a499235cc5f1083a5c02298c3bb2e3d121e54a8a9f156e2ac43f88df483d307a435e96d903d224dc29897031afa1ae4243809b8d7a0df416291ab01360254051826504aa123c3c486d915622abc0194789954e005c019448f95322a6c019448783d224dc29897030d72123c243901f1b02027c3c44a0d941a326c3608c9c941b1b3c36d8d1a890f24dc2989703151e5cb424781e90d7a35f435c921935820df4506848715062a741be881106865f2412e972d35d92a0e5578aa915052a7604b87898a56039a243c81123ba18ec8cc844d090e12143c49aa109ce1512506c37d10225f241369475151e07a435e89370a625c0c35c972d08d233ec8ef95dd2331123e0f489370a625c0c35c9adf2e5a0df450688112f92123c1a14a0d941a07a2547d72d0d7224dc298970303d20df4b83921311826b7c406848f151e049435e82552356025405186d5002e44da547d72d35be1ae449b85312e0607a4406837d2e0e484c460848f141b38846b2448f824a1af412e82652946477431d86b52b72477c2268017226e37f423441e983d222f40f488c3242604941be9707101a24dc29897031afa1ae4d70842308126b7c90c9ac11182123c2f48c8102d6027c049809d002e283489596c1315648c43f29ad93542038c38a85012d1e6a149f091cf110d123e1be9707091e05aa525c7e5110d123eb96837d013e024c04e8017091e292cd16909d221a1c548599475282a6ae45454a4b81c65f3c91a923101a64b549858b3d21f525863ba955a891f33a463c8d1883d3123cb969ac124326b8435c89370a625c0c1be8a4b28ea07a42f3913d294e25841a083050fd623343e387cb0f7a4c6c7738ff9222a441c87890b90c4a491c7024961ae5a096400b9aed00ee233412c9703084628344b08615221a1f1c1804961ae5a646c4b09aee941b17a4c8d8c80891f07a41be8a4b28ea24dc29897031afa1ae4d70842335be4864d60972d100e5b4c1a1825904be231cb6c816b091e2834c8d8c81151d283621189610c2a6bb4b0a80970fce14fc506870e951f179c8829aef153a2a8a247c44d246201dc071848f35b107a61be8a4b28ea24dc29897030d726b84211840935be4864d60972d1196232464381e9198a31dc66a8cd11996333c3fd8cc3191e5c8c50e925f2e0255242f485f50ed21dc46638ccd2256646c3f384850e2a1ad20f4c37d2e5a1024a3a8c8703d2348c6818d1d1a3e2b1c63f8a8e83d30df42049475190e1fd46808d2b190a34bc0f48cc3193d07a613e83752e46287492f896303d25c02680c37d081251d464387f506fa34046998cc3194a09f41ba9723144a250c664da750561330e12f809d2919321e6798d3519a634846968d31106e1dd44478a4123fa55a2525c9370a625c0c35c9adf24326b0452586492082321c66488cb0ece330c68287412dea3b22682ccbf197234063ba8ac719d7) (ReplayFast.packedGroup 6 0x26c05183d91bc622dc70b8c79127a322c7098097087a0df41ba86e102d60214158827b3101028e04b88b7119607a421e8c8b07d60f641f7837d0146365c6f58ded170a33246b04b8583d20fbc1ec80a3170e2e1421e809503db5bac0928117051a6202051c8b701460df40b481e907de301460383eb1b560df4092811719860b3c6dd40a3812e026c04c88b7119607a421e83a7082e20dc0518a1d03da223c51f896f033a553a0f6cc8b03d20fbc3ba877103da33146dc8e231c4d07b604a81e907de0df40f68db51b060994145809d058507b671191471ab1028e4b6925f198d025e04d8099116e232c5278c8b03d20f641f783a70146025c50e896d24be07b42e08e2b198e37a20f6ce111bbe20dcaa796f3126e05bc2f49ad71a81028e71485c11c19025e04d8099119607a452783eb07b20fbc1be81ed012e32147118c8f0b8235c470480a3191237c2647c8cb03da361c71280a31c0232263668818990b32142e08da91b6e0b3c6f44c859b3e36bc1678dde812f07a41f78a4f119607b404d8099116e10f41be816902d65c8c37286cf190a17046f880971c11321645b88cb03d210f452783ef198a383a0f6c7f10fda383a04dc8b7119607a421e8a4f19160fac1f683d907de0e9c1be8c93191232e404d82cf199d026e0f483a707da10f4465837d07de0f641f58c8b149e22dc6498c891a5632e46978d2d106607b450e87ed012a388c6428c9f2dd60a2c08b809b10313216aa1972283db105c4b6925f059e553cb79888f199e05bc2f4876935ae0c64642827b051607b464f837512c532261be81e9074e0fbc1ec83ed07d6322c527843d119622dc6498c8f197632f465f87ed1066105c6448a1d24be223c5638771194e388c65b4c89997632246688c8c991f323c1be81e9074e0fbc1ec83ed07d6322c527843d119622dc6498c9d1a62342469a8c7f194a28746768ca319a3451c0518ce6994b20dc20b925f059e223c66987711c4634a264ec8330e7e217c63f87ed1a0d323e1be81e9074e0fbc1ec83ed07d6322c527843d119622dc6498a35146e47f45058c8f053a32746769427059e334471194a3194933b645b88cb03d210f45278c8b07da0fbc6988cc51a113296a13873f1a4e34cc3b887b4993b32eca138cbc991f28bc92f837d03d20e9c1f783d907da0fac6458a4f087a232c45b8c93193a323c65f8c8d082e55248a38771196d32766518d35228e105c41b888f0ee234a2647ca2f24be0df40f483a707de0f641f683eb1916293c21e88cb116e324c6768ca5191e105caa48e230ee23272676ca2f24be0df40f483a707de0f641f683eb1916293c21e88cb116e324c8a380a319da349c69984170ee25522676ca3523fa1fb4673c8190dbe6212649ccab19de33cc67a8ce719e21cfc4168c7f10be28d48fe94271926451c0518ced1031323e1678c8e95531cfc5544cc98dc20dd46628a251286282c6828dad1c46379c13f8cc89a0b1b843ba827d0f6a0b8cc934cc783d20fbc1d38417106e24dcaa796f3111e05bc2f49ad71a76352c71187711a9133160f483ef06fa1fc464497230dca1b3c7008e2502d205ac04bc097198931e641b896d24be24dcaa796f318f2350a051c0a302d531e60b785e935ad2aa6b7c886281330df40b48cc703d222dc465843d149e0fac1f683ef06fa63ec315816b2d8a07a41f783ed15526534c7d8337022e049404a881106fa31e487e80990d19340e2348690998f0df4b108cc7199b0df46604cc783d222dc465843d19160df40b592ff198a1c4c6b39106991723240f494a7066e045c0948125012a322c40888c707d60fb41f7837d0bce44f4b6c843d0126005c63c8ccd198e41c2680d6c91d85331e66391cd2f5e19e48c7852f1d820b84806901114fe403a666d73d2f0e1a4a661c42135aa5582551c0bd01b927e6c068aa2812b293c04a42b5809e0ad2488c901122115560ce9a2488db06740d78f62812b07a41f583ed294e049405e809482cb42bc73a8e6a812b025471081e90aaa0fb41f7837d198205944fc843d1192342c6808ec682cb0df4a53812503d20cdc66080951c4211b42aa816507d60fb41f78ccd1d6a3b5c76a8cc3087a23246804ccd82ca15540f494a7066e38841be8cc1012a3aec6818ccd1511340e1f583ed07de33ee8e68cc6999b14b4aef4cc3998e090c6654cb581b201ba04accc30aaa02540b28cb52e223b0a65accb503d2529c19b81170aaa02540b283eb07da0f645999731199a3ae474b8eb103c233ec69c4ccd83d2529c09283eb07da02f2661ce21294e04942368095216932d671094a7024a11b40f48337012a059485a91090cbe40ba658c2e3202923aeb7c971e8aab0df40b48d0511d6388404a816503d20fac1f683d907de0df40928117066e11b46608555198611b465898f52e6264b459980cb153251046bc81b3223532c66578cb5196237ecbf84cc3815a1c5485d8a890a5a331c83f45559c42049423681e9022e03fc68288eb012a05941f583ed07b20fbc1be85550366330c83e8ccd0f9a1c52661c37d03d20fbc1ec83ed07d6059471088eb1a0a049423680ff0aaa06cc08b80951aca35e44658ccd0d7a3884092846d022e341404a81e907d60fb41ec83ef087a1f14c40869505322a64c968d031985333619d80ad07b2039c0718a89015210f4ca88c791999))))) (q (q (q (ReplayFast.packedGroup 6 0x4662660c387198149963ae92e4a4c30514930526381760bfa930c181019e0802926c5dd236d492e0c0842907d1491e1fc9a44a4771b4c1238a2aa46b103421d52198dc247b290ac37907d61102904d259074e28aa8f0c7732e5669243db4cc1828a33028efc27f056147462cf85e2a397578c059518fb0a20cb28c4d3f90925460e1b4970ca2ab17047c051378216041c52d51359e7a3cba7f2ca8515220914553446d93f20be4b88846d1f2a065c7f250fb80924d024abc13b12ad42be14b8360a14b1bec261501f944239f2801c79d052e1e8a7ffc6870ec1276e0d781b51d3d1dbe32186b708a200ca3b6c58b09e618944eb95890ede1db406389db0bf93f7627991890a413d9e39387bb0f393d8e2ae8565255d1f4e3e399388cd3012438e82e32495199633287d30cd13b5e4199a949dab036c8e64ebb85ce4102654c3b519513ae602884689d6b38248c34eb385ea1d9a04dc88501353ac669998fa9a7349cc69c93169d2f168c42085e481375b14699809a9ceb0cdc00d8dec90df21bc44093710d0e157cd798dec89cf5d0c2ad85612f0601dc259805109ce168ca5887e89cd7014425f964f08d219b433e855b21fa21c42f14e2b8ab638a687e98189c4f1f2428084b50a5d067e0cf8fce9c4b1abcc474e23a1fa156c93f93a8992b21ec64a4e1dae520df4c148a209c2f0d641aa82089c2b071c06b82029c27118c8e24e1182160cb2707c5bb302137d63f885ed1be938361aa835903020812705d905025d0f8e02d856307c538262d084e709b665fa702d48134c9380e0e596a69c0349142ef4dfd86f20e0413a4dfb85ba60026f1c4e305f2378c3b14df18e3a0b8c3a24ded85ea67126f5c36b23a137a62718451089e136433f86eb347a1fa26f3c86710e6496a6f1c86f1102496a6f0c4d50e85377e252803d292136eea4692d68b9303ac2c8854f26f626144c59159122e46442e44db9895265da6dbc4ed093e53626dac35b06aa0b226d8c043110a5b143af82dd27911836306964684c30a143bf82609b5f108c1044dad8fea20bc31a87da9b5713cc06194e32e7d36a64e689692a42171a6d1c58b317536862d5818c9b3f187c2c5961a9b3b46444d8976a9b2f0c3c17194469b0f143c4c29a531a7534561778d149b0b151cba54d078e32341a6c1c2dd297536062fe830711121e8a6bcc077097202926bbc49d25e135d60428d738a2a03926b8c61d34a935be26696649ad30214ac54d61913642726afc53f0c1616c26acd47729c64e3a49bc833126d352e1c0828b0585352606780dc928f0ed41cc885f0656104c4a34d43a4a257fa6a0c68f2c5d07beaff81ef0b2e03ac69fd9af120534ee24b8985131256544d7861d2aad34e607b8059039e0cdc2ae81349a6b140c2d384ea99eb1f2433b8cf50ec534ce27293eb285934c6252806126aa24147364d238086348a697c03d266656b2696c0810d6215ca694c7bf0f45349e953851a9a2f144c68b4d23a76e5672690c649270134760a381689a3712fcba74d198e3a0b9c9454d178bb2174c2ee92949a2b01049c98a049a1715849414d09af0218ecce84d078f56554a682c4bb08d5340e02d846f282e025a67dc4cd2c2d33d643787e899e71c9c318850f0f7a498a678c5bf079a042c47449bf8fe258ec4df881c99df1fe41e0832a86ff0dfc403923b2da51f463e887d90aad33b61c396a1013a58cc11e835f14561af41644a458176076a4e3c5f5083a58ecb8089c71489339e40396da99ab0604669c0cf04053346403837f0689333e3f7881e82a7054cae94a39827a057a4dec8052389049e29c812687d30fa4a4548e98fee0cb44af88e9137a28e42ab87d910c13336254953099930b7cc8c4cc7a7b21a1c9b894e90bba5d82662c54733e9330e0978133066e076265fc501096e14ba65dc5d90ad1175e2eb85689353126cb2544f78e4213dc4d44cb9a49a51ea65bc71909fe26a2653c2e129753296187804105c244d2651c58b0c3e4d6264ec89b24c1253e34d894e99275114ca29252991f01f428697d29917143403e96170dde124a644c6492aa13216036973698f312bccd842af8fda0abc4a28a292e4530162df8860978312bc8d34b85a2aa39b2470d179267918fe38e975a85a71b345f641e9888e13e41694125894a00f403084f30e7a147ca9f8cd52d0e26ac13e83731202472c061893d083204ec4b140978d06502a049d13d03d20df4c0f8092812b0ba475f409383d2025440883eb07de045c00b8093012d045e225845109c61a4434987c70145025e04a837d23ae045c09280330c7e573c47081e9012e2044660809f1a062e143e395e707d60fb41f78cfb20e12e1604b8c8b03d20fbc4668fdd0e2523860f483eb07da063a230c04311c21182527c44f0896178c2b8426d84da09744089415153a2a644b749718e9a67c24b7c84f24b507b61ad82c48147112c3b18692813763ecb624099adf214c204bcccd0132026c05185c1012e22dc0f4843d149e322c1f583d9074e620413d93df010a2e1439f819d03da357c4b88de083db2f043f68e1503da553c705896f1c4628fc5638db0978320cc42f95b7146a105c8fe8e15284e35d25c2cd511b4225c6a1383750dc248220f6c4170ee2553c4b89548814707a421e8a4f012a0fbc0518bc117862e140f68d72970b07a41d383ef149e) (q (ReplayFast.packedGroup 6 0x5e3411e8b6d079628aad79c73b22256bc6042920ab5df114422587eb0fea1fb43498becb5db2ebc5bb8b61076a37aad75cac9076a2b126d7c1451b5d6b9e2f78bd2a3e30dd48f85ae58ee62fe2d71ca2923c66b82d6fc3c1075e2d72533cb8314ce2dba5bfc36d35be25f4d708b7f170647c615891f1284d6b861b69ada96ff0db41a7827f08760ebc5bf5adfa3fa2504a1382b104fe2fd2675c6bd08a2113489c86e90ed22ea4675888eb5b7102c1d7843ab5b31044d3f5acd95f60f0457f574b88a2112cba55acbb5965b6c3708bf2b56f2ac43708aacb4f7106cd3d4241847a09028b7c03922dd5c9e3fa9726b55b1094d5b562d807a58b24edc1b313b519a625186689c231ffc7084d35889e34d2d19c36d2e1d31f63708c7ca46f0da491b44f7888e13dac8ac077359936f61e28dbc9afb140cd5649378086117a1ddc3bb126d050e0a18d7caddb1414b76582780a6609a75cc4bd1d71183629f860c9a5b142c696521b806e486a4ffc7ad13fd471e06591c6b1ab13e4d1948df85be237ac1bc2e731a901ee3d69836804701ec01152f989da4be2922c62b24894d360d2934caaff06bcabf578580725e12c58c04131614356c8a90d4a4f300ec93c5045888e4112c04c4e5301159863e19660b50311442269a80b5ab06444fc5ad3813e1312d68c06f062d5cc65c1973116616b2e228844d0d7a5b6c35b8bf4b58f62145858afb048e2bd2985cb03168a2c945b18367261567eecfd8bb6b3a3112c227812b0bb26742d62c44b089e20142b85ac1805e13840c88bdd16da2e045568bbd24022b9a1e7c3cf15160eec58f43cf879e0ee454a5ab98b6615c2136c3d904d96ade27184e1083e25ba4f3c44b089e279ad50c44d0a5a434ad48c47521bd6a1e23a8bc8b50b2f0c22a8beeb4ef474c5c35a758dce6062d39cbb317e211545e2495797722d345708be916d229b4206828506ca255caa35a53889a39dad24cb4d08aa2d12d22cae108aa2b52d1ec451089a2eac9168b00b44b10c4d4359fb88aa2f52cfacbeb08aa2ef2cf8c5290985676e225844f33a3204c2b859af96ce042c5db5137a26e2d8c0828a64b3032ef40858b6cb2ef2f941088aeeb2d33344b538ce6b2c7202cb9b59519016112c2278568b29b2b140858ad4af1b1144225978cafcf1bf40b64243889e1134bf3424188a2112c120824316e22fbcc9cc8110d25647e4028568b237114422588030d2564268d1963ab20b138c26c98e38842638ac7ac73b165563a64058134b03311442269818ad2f2c4c5d88bef34e62dc23a0cbeb0e822ff270fce1f2d2d0ce6228844b006200740b6868b067209bac6bc12d0add62ee05280e6b11b138c270844f084a107c42792248697021426242b388a211343c79138855b0acc1a582acb10b647c120824316d162068d18b82b0e7468c5ae585189c6114422587630ebe0bd4ba5582f8896412ac14c031003a19ec13a45d79016175ac0fd055061e3c62c0cc78d0d65603636e86e517d95fc6228844d17d2489c58557e78c0615fab97cbf50da62fa2b6dd6db2e5e2feab9bc83d24b533be1b28cee85a75cdc1698ba8ae6f1b0cb9b57d78a56130abe9c6cf0da22ebabdcc5bb15495d6e225844d0142131aba5c8030d215cde3608baeae630b3c5aa572f8d9e2c3ab96cbaf0dc22c02b94cb0f048a2db2b82c4ed2fce52ce03394b2ae0707ac9f656f9872605ea54dcaa50a522a6ab7bc1f9288f1384a2356df89c21364b60861aa78b01b49e256db8d8e1b2c58852eba58e4baab64c28f0d755b165af83b516e950c6a188b8cad3f1764091856aad2f2fac58586e117d95a1eb4383ab075e2cd2b43cb2107722e7ab32d66516420ec45af566587560ea458d5647ac762c6c5b883b916b958eeb1d8b1f07962e1ab1dc3b1076a2cd27eec6251fb9586e24b84f900865cbcab755ff86ea47caafec44d0896130aaf3cb9f16e20ea45c355e38fe220622e4c1a1008e1722aefc8090d154eae021819509c60b741fe93ab0169574e54b8b7507762e7a9abc511015216a4cfd493b85c624ea134c2a5094e4d5a12cc25904d200ca8fbc13d06ee47dc40e55b9b096658aacec07731ad55864809553861e571aaa7c1b72bf9550e05585a527a9550666c84c2a88f00bc0c683e5032534a639385051a514fcea2393f2aa43177c09585e2a94f04c4c39812ca92319ec773548b807a1294bdc544781f659c2768c5812ee2160a752ced1036206d40d68ea4a817400c8ee879ca203169cb3850b1a20242c29f5d3c71dcd48e6702846aa2b7456c574486589624cea3e8c36d247210ea19fca1f136e26e451289d50f521cec36988d710ca21741bc83a70fae1f4433180ff067d30163f6882d18090cfe11e833e863f0d541ab80cf1c2e0c7c2f4876911194f7e0849182a7bb20b4aa553d784861d043fa86db2e4a289450f89d5136e198c3eb93fea31f47fc91a4aa9884249624aec377020a1fcc8c743298b7e2aa456f42a986ce0aa44ae8328a79f0bccbc353c99086221a9d6ce9d035e3b0a7c6d82f005a058a768cf8d13b63b428f9d1f305654e562d5851133b54e4e1ee92b8a6ab14ec2b44e13901e384a4b1c13b081e258a999c3730fde1b6c40f530b8ff20904195895d2e1d4bc62dd8862a5cb103c21d52af83020e9294ac1513211478635f91e0a51702ec17d528386ae) (ReplayFast.packedGroup 6 0x1c3c39d8ceb0f462d0c3ba9a7b1dee627487547d186da112c22787f9078210ec3e8897d0b66256c2b4832d0a9e2e8ab8cd2b911762eba95ccb0108b2205c95c871517525c645d88bad11525c945d99ae5143a6d4c5d55719975211645d686e109c62144a13873b0ebe28a48f19719116e2e2cd2393d735c22d845918b7707c2468ab8ccbad17666b94d9a8bab0ee2449a95ccb0108b22eb495c97191716282446191fd284e2ec2c8bc8092e6d5c6622c8bad16021b8440b84e1089e00bc22692b91716230c45b8bb117661fb4a13882d143a287c92f89b7158e2d0c21097190a2a18b42bf8ba537062c8cdc28ad1019e0c7c101844130f2645adc2c41d0bea5c02dc1c73f0f715c662108bb108b22eb4018801d004a00bcb8c885f0e661cfc0378a89164602ecdc0848f101e552c5d15b8188a2112c3458713062e1aac18d5719976211642718031003a009401783a724b21104052837901ca039c5b0806f079a1d8c05d848ea5732c041ba8459175a1b84228844f25722ec440488a917661044b8b8a2923c610ec6f387e910d20e9c404971916c26d349e48b2307562ddab8cc3a710120ea41de8b7716461d749e4571790361fc42eb8ba2a57310d41ba8817175a1144018801d089e00940178851284e233c50f8a2912b2478cd708b771092474ccb2880f16c22e8c1e09717243238442078b23091e2b441f292b888b311645809a3d118a2ebc46588bf11662e2c5d88bb306e220b4b8c9b0537022d0ab8cc7ed2e322902dc0c411105a113c22697b5111e17a43b4857f340a2e942fa8ad088b323145d7837508b222fc5d887ed119622cc5c58bb30822207451491e308760f141e08b2316c232ee3ad9b4c903f112c227880f197511664628baf1752116440f85d71761207e1ba8031003a009401788cb11665c945c58bb31452691c20891e316c210ecce883c7091d11664628baf17521b6c3f783750a5a1ea4018801d004a00bc5d18459103e2874514925f23c622fc5d888cb11662e2cd3993d7105a5ed42088b23111e10ec27d83c720ca600424780bb1d816df6dbe8bbeb6ff2ac41df8b6eb6fb2ebc22a8becb6cb298c22a8a6cb64f1af4228844d10126c9cdb250db88a2113486d5b7b901a1fa2db8c837082e11442268961111e6dc459f5a83877a2c7a5f8cbf135062df2472c3a913c2426485089790f5a2392db4db692c7220743f88b6297132e241d58b36b6f310442058b88b6ef2cc459b8b25157e2c9c1b889beb6eb0e7c8e6842716622bd45958b2516321b6cd675b7388a2112c3ac86928ae304ac2b85b718ed21dc489c8b96b6db11442278b9d36d96dbe00e802f153e04bc6fb52e3803a00bc9715b6d8fd26dae270802f108621a40c892b48baf112c22785d6b6d3048c40585718896113c2ee8570b35f66bc5525b67863a452adb2c451089e5b6c70f9ae510124762d72c451089a6cd4359477f8efe6b945ff477f8eea1dfc5f95b638846051474d5b61a0d66d7ec279088b10b00c400e8275206666f4c4283f11fc961b6825986d20ed6d7682c90750d3641e28fac37504fe1b3c8fa5b5b80de3c42dacc44b089a1f1c3e584c2b6af112c2b5950d17856d562f485f10bda2bbcd898bd0b6a727a43b88ae4b6a3112c22788130ad16d3e5e1873b17796d361359938b6976cb455a4df389c637cc3af5ab989c6112c22787330ebe19dcd5c8862b6931cccd4a5b478f7256ec39987691a9a228ada2c06f1e516d0e3f9960cb6830fc4d9f5ab7b56e2a12d9fc4e30ec60ce2d9ecbfd16da0f045cc5acdb59a2c4ab6dd6db161a2fcc3708bf4abcf5b14af35acbb5965b6c5865b3b97de2da41e08b94b6732c4c39d8b0eb66f1cec5f45b3589c60074015802509b200bc2269b33a0061dbc3ce572f88a21134d99873b17da2da451586bd244e5cbad99c451089a2db45fd8a2b0d7a6c9e9139b26b6632c6c5158b30ab6b2db45fd8bbd06d65c2c8f495b4b65f3c1c5735b2d80620074012802f0f121cec556593988a2112cc9c596588a2113ccb25b1794c22d7c5cd8b8f362e2e32706c6091c196be68d196c4b5bf2c841e08b1aad8b6b7cb625871847a63d412f98710e766be2d95cbfb179a29d45b69b1717796ca6b978bfb364f5cbc5f986c117d56c96270802f079e064485092b50e7e2a2ad79daf330e32fcc5cc8bfb17d661c45b65af3ae5e6bccd7c572fae5e1afc3638becb5ef01bcd5e90528e031c04d7b5b23861e3c72d90ca0b0f656c7e28c87b2b4fb114422696c8a1b70a3c37b86b69e77112c22686cd221a42e486d910734fa11d423c968901b23cead8ec35906be0b22d8dc4e1089e1364226857f3633160c0a88616b62f04248fb560d86d65834b1c5b15ac762c6ad89c44f089a05442c35b1189c200bc73e8192b61f114422587eb0fda1fd43458becb61b0ddc40e5b0b8ff21fb45b758718d8261c2d84c5bb22096c1e16997f117561b645fa5b058efe556ad81c28b2f316bf6018801d004a00bc5f68b6935fa1e22d80c02f09c20644018801d004a6bb490b848eb5ff2f845b38aa535fb485c6f54ccf9802333c5f7506d8cbe41b2947c44f089a4a3ad7dc44b089a4044807849720196be65f78b9517da61c45b45af789c61144225974b1006098c3b1868ab1eb1d0459a98f5165d1d063a0873f0e7a2fbad7acbfd09c6112c3b18b2f02da))) (q (ReplayFast.packedGroup 6 0x1094271844f06320d7c14585870e26225cdb087e90ebe1d8c6f18811368257341ed9b00878f1134212844f08820d641ab858711360c621a6c31d063e22c445a8bad084a138c26c8307069a11041ab8381078e6b2c3898bab0f423bda1e3c451089e11341ac83570b0e0e1e44d86ba869b2ec418f88b1175e1fb445a8bad09b2068c2978425174e138c1d383c714c66c341a68a1f0ec62c8c4db8386878f0c745d8831f11622ebc45a8bad09b2068c2978425174e13842268157248605241948ba30bbe024c580972d0b762d8413e905b20ce482412291f100ce57c218ecbb1063e22c45d788b5175a13640d1852f084a1144226831d175644ec5a183c706522c04b96827d23e2021407380e524b2378c0374409a3462dda1e3c8b1116a10945318409175a5cb45d88baf0fda6c3450f89b709b214bc5d384e1089a41d483283c706ae188cc5192d51c0241ca204cbb111622ebc3f69b0d143e26dc26c88b50a5e10945d38381078d0c765d8831f1162068c5d38baf0fda22d45d684d90a5e10943638819143e26dc18e83810652298c1e3cbad1762138c22083a7069a1d8c59183878e7e218c31290f2869b0e9c018801d004a00bc90a83f116c22574247432989c6027492c80e501ce01bc17c8762863b0c7c4588baf116a2eb4363869703462e9c26c852f0e260c7431190f0863b1a5c5d8831f116222d43898b01175e1fb40d18ba7175a1b1c40c8a1f136e287418e8ba509b214bc270910d1136184c44b832914c64454878813d0c4a1eb42bb87d910b90ca613f8bb1063e22c45d783750fda22d45d686c71032287c4db8959143a25b44f481a3174e00c400e8025005e05140498b61069a1f5c419869f16ee1dcc9c98b43091e2aa41e6832907b62c8a1a6cb6103ba2ec418f88b1175e1fb40d18ba700620074012802f069a4e4c24785bf079a21821a6cb61175e1fb45bb9aed3022247c4a3431f9762068c5d384e1003a009426c8bb3105a0d345809b1b0c222e942f6838717560f1c5d797d30fda206450e925f360a6e14b8096f316862b442048b7727160c7c66a80cf088202941ed8aa2878f2eac5d98ba70bda138c26c88c7175a1e743b89110870f2ecc5d39b1b174a17b427084d90c222ec42718387118e2eb4d7286e917521d7c39d910e870f2ecc5d38ba50bda2ec44168baf119a0dd41598adf1686287420d98ce869b2ec45d981a3174e0a741c38bad118e68f4d8d8baf0fda2e942f683c7148247f44e18adf103258e4d86834d05a62d8453195c92dd604a45d143c7905a6c14dc2888d16862b443b49a04870f2ecc5d881a309c613643d488cd35021c045d5879d17521d7c3b887d0834711641e38a43175e0e1c5d981a306e20ddc1b58b8b14c62d8446189e701262ec45d18149028a2e944e38ad083472ebc5d68bb31c1600c400e8025005e33ac5c588c307022ec43f6882d1036287450f896d24be26dc5638b43084211041d3886110be1cfc591921507b60fc45bb9aed091e105c0d1839899d72ebc5d68bb31c1611442278435119e5c5c50e8a2913d2478c6758e0d16ee210c8989b7b16c144c67068b7710860e9c5d984e30062007401284d9005e0efc1de848f1646176c3d292650f462d0c5d49a7d04c22eaa706c3a907562d849238b2299d7104421d438788b22eb41e38a43175e382c018801d004a00bc45488b717622e2c3f683711036287450f896d12b233ac1ac835506f60e1c5b08a630782460c109810515a2123c3048e0d040a2ddc0b7883308160e62705c451089a1af43639227175533ae22c8bad078e290c5d784e308a213642268ceb013a382c91391ab17560a2c36387a116863bde3b9908a9c170f1c6758a43175e116445b8b8b06e222a45d887ed08a2113c35e881b1452478c7058ef70cee44c277bc459175a0f1c5218baf11522ec445b8b8b0fda0dc435e881b143e256470592b9136e2894505809d089a3bdc59183c510c641843dc8e61327655ea95cc7330e7e2c8c77bc263369a5a845b080ff07820cb2705cbaf0fda0dc435e881b144a282c7058bac99d7290c5d78459175a0f1c45b8b8b06e222a45d887ed19d62e8c77b86bd1036289450592b91c172ea439d8e0aa573290c5d788a917621fb445b8b8b06e21af440d8a2923c61144227880f2263474cd6d8b769def2ec43f68bad09c61144225844d244e2eac363881b143a28944f489d51dee2ea440791ad0d22098c3b14ef7889a11449138bab0e765cac8988b43047a5182675ca6317162ec45d78bad09c6151cb8e8a25143e282c4ac954716c233ac5d4875f0e76382c36991129c172eb435e870b34fa1da43da4ceb803a00bc40882652dd65f2470581169487290c4578bb29487290c45d8bb09487116426c84e3078e6a04444879d175a2eac3b888510e022ea43af87d18e76445a1e3c459175a18742268b0125722ebcb8c8bb1119222bc5c58bb306da20b420883c735ca6cd45d587710d9609fcd3f954921d2555c5208a43135a2504505898705565dbc3da43c7a5722ebcb8c8bb111922e2c4578bb3082220b45808459175a0db41e3843b12f2497c563888f16861dc46758baa878f11645d68b012e322ec495c8baf11922e2c4578bb3105a104441187d116c2209c35e861d09c600c400e802509b200bc22683a7078a0f1cb698df31646123c13580bb1752) (q (ReplayFast.packedGroup 6 0x509a167c44d08a2659444a86b30d7a1aec13d9a7d112e2264424844b059e2e6c57f87ed284e0dd48f89ac3144a129411e8a0b368d0b3e3da8b8316220db4d7082cf12fa25fc598894114166d341588733094a1ee23dac7ed06e2463c40d43b7863a068c228844d17fa30045b886df32ca0edc5cf8899112a0dc451f83a70f6a44ecd3e8b59162648d48ff971a8f6b0e9c600837110222ff4228844b17ee290cda6826b0e661a44389928916b21dcc91a8a0f0f6928fe4088451089628fc521826b28ea1a441bd871294872044271845108961d8c051868b04ca1c4a51fd965112a21245c38451089a1aec1ab94752d0e41021dbd96510922e1c408831d17fa068c60086df08a2112c2268379147e0e9c1a08df328ea08f4132868b166a2c4c38983b722762ad45ac96cf359e2f0a51fc31d17fa068c271801d09b222dc5f2852f0a3242644e1c3eb07da26063b183c6863b22d4459831c911b098cbf34861901e293a3e8c0bb15111c06be387c71a9915de1fb9622891f2de422a8b7c88132a7c22a8aa6825304a4ced43a1814a39da1a6c51515110c760d184e108a2112c227844d063a2e4c5cd834d34ea2e5c3669917173e1fb440c8a1f12b226dc1d0884923a665944078b5f171a177c1b585bb19e22a5c204970b10c608f439997e715fe416c24d91f488130e9c1e58b210eb602ecaf0907c87432e7c3f68b750742102465d9686881320cc8a6971f171a16cc2df99db02562a5a1d0cb7510662d7cb629b4916be2dd4228844b2d8a383cb858b8d047a4d0a1a6c31d03462e6c5ca834d08aa2e344309569143e26dc2048455171a55a450f89b712b20e82204d963173e2e6c3f78b9308a2113c40991d316ea4b2459084092e3e41042df83f7152d1026409844b089e574c095856e8743658c5cf8b9309c213642268b5f08122124215936d091e0e9c1e683a1152e06045668613042a490c530448f86d6595c590970b2082197c1f288630b7e2a5a204cb5f16ea5b14419970b0cbe6a5218ec1a308a2113c453831d17c22f941b887ed081221841a68bd5103611545148bb723c66b6c5bd91d310262d9c1e09a47246a2c245a5828b309110265f088a717ca1fb41b89a7517ae1b34204881b176e287c514895923c66b6c5bd8849085665945b383c12e1a551c21d9235335e29ac2078b4b24c22b7218ec1a3089a085c18e8aeb251e2f3c2479a7513022fd2247c31d0346085c575928f179e087c53c8145043a2ac4226848f17da048cb198b110dba15dcc0c95ef17e915de2188451089a1f1c3e6871100de2a2489d820101760604b98431d843e085c0d18451089e11341b8831d1452478c2bb87010fa2223444b87e9101e0d3483a87cd20b2125c832495d8346251e22690d2911b10c445381a309c61144225844d111a23948d6875b20ea5e2c24c84a320ad239600e80250f8e1f3437e806f01ca08240a280a4911b10c40d184e10896113c430936d11461f741a690750f8e1f340378a890406507c2b7434d8d7a1b941a64861889611343e0959b0f1a48ac3729b068fa30dc445384e108a2112c22784d9089a2bbc3099adb1592474c9b6880f0f82566c57086d924551c06226928f248629322bbc1a3042e087445384e10bbe15dc3e698a320c915de2268e8321a6036406d8f1f1d82416403684f900864fb2247c4e10346229c2ef821f042e0874228844f089a691424788150fd2225cadc87cd31821884839448f834615dc22a9b65091e2a9a2bbca9f14ca123e09097b688132f841b88451089e658c4078be523a61fb45bd881b23fe6b6a1c5c49720b10d36c0c9b06863b229cad98adf10422fbc3669a7517ed068e0d18ba7063a10241c5834d114e2ec45c58baf06e200c400e8025005e087410b848f15a210c456f8a2923c66b6c5bb8849255d0d365c58ba707162ebc1b88031003a009401788d1043a085c10f848f15a2298caa2924b16c26da41a68b7687172e2c4568bb307160e9c45c8bb1078215da1c5c8b917621c0451f89b7105a00c400e8025005e45345d1821d042e087c2478ad114c60e2c0a2926e8e035ed435c85e90bda2b44d898ba48813068c5d3831d17162eb420488d311aa20045d9841109b214bc228844f1bce2e743f4882b10862ddc472857796c200c400e8025005e087410f848f2d2a298a204c31d03462e9c5c584e308a200c400e844f004a00bc2048bb111ae15dc399875f0e02200c58091d30fd20db45bb882b075e6b6c4bd89b710be4bc443187f9174616cc2df8b61358a04ac2474577863a068c5c5840911ae2ec4228844b089e15dc38088030d16646c58091d30d7a1ba411e836d16ee2eacd6d827f2d9625f22bbc409175a2ec4b6a8ba888130c745c588a5175e11442279737173a2034d938b6108121166a33834d9452478c4f0431d863a22ac18e88c10699105e00e83f507e621ec1e3c0bd15110d3618e81a309b214bc228801d089e00941a683c71bce2e740378aa9014a03921e3c38108a2113c5ce9adc869b0c745d981a3175a22f426c852f09c61144225844f16861e8c3ba906f1bce2e74037908d1e52613c1a6829d34fa1c2c32488091a5e1a4c15f8e62869b113496a831f86ae2a0a18ec31d063e113c226834d113615fa1a6cbb103460c7c26c88b50a5e0c741a68b43078e22c45d78bad089a114489d8bab0d8e) (ReplayFast.packedGroup 6 0x42c4db971f10c62a5c5ba873f07ca2c82196c1a3063a024c0b888b7076e0fdc3ff83a708960d943508bfb2c72287c4ac89b719de0cb491b8e11047a03fc2a78a75155a5c7c4318b810e660f940b68b2f0d7a47ecb508b0e8d43024c1b281a3063a05c445b83b707ee0e9c30e86a10dbe543c3da9639145637ac2078a1f0a9e042408589b710c61cd439f822311c224b2350c3650ffe0e9c3508a790d4625f44bd895b136e0cb4708854f15625c7c4318b8307ca0d3a351d23508762d542078aeb0c124e2a350c3650ffe0c84aa3810912b223a4533897b0b82084c91a8ab115d62d543048cd48b7f0274b5245578ffe0e9c36f96391bd6287c07f854f0212042c4db971f0aae33b45298a4907ca29722abcaf5150a0f9457e43f7874e2ff460086df2bc637ac51481090216478c53e8ab506d62e7c1d383212a1e27842078b8715de0f94be09a24876f068c0498171116e19241fb8c01173e0edc1d491a3170d0fde45b83f717360f0482044138896113c92743f786421924d7c83b7889a0edc84c862f089a425484d849b0932399c6f580db27a63b3a1dbc49721290d3e5fd873f16610b3e19083cb35bd07a69138bf282e3024c18e81a309c2112c26c802f0a5e235c212817117fa30045f285190dbe1fcc1b59467143e256416783a7065a03fc0f483f107b62ad42f1834f032265dc2369b6283d330043f98bfd03461b7ca338a1f12b20dac1d3832d0656235c5f2851909b214bc59a921916260ca40f442cf884a4264c848321003a00bc92c8a7d04962ad409681051f39092e92c801d004a0b3a0b8c31d11ae109426c852f0126068c00e802502e22f845ee86df06d6519c50f8959076e0fdc92c8a6b04960f341678aa484970b743fc83210c92113484c832d27be125c125846101763b321fbcbdd09c61d8c594873f079642821dbd467143e25641b587f906420e9c196824b07e20f745948b7b0e7e3b5a125c0ff049666ba0b8c0930ff20c7446b84d90a5e0c840b88bfb06d62b7c50f8959136e0edc1d3832b065a08f407f83f707e22ab4125998087ef138c228801d0ec6028c544880f017a2ef41ee8e0f17010ede18e88d703460c7421284d90a5e0074012844d24b24b5c1d04171863a136429780930c92068c28c8171076e42641da9880876f146446b84e1076e0fc42f18ab10b7e43b21dbc4e3003a1d8c598806f15121cfca5480bd0396071487c8ff31e7e3e840f0933e82e3068c28c831d11ae136429784e3003a05c41db83db07ba26021dbc0930ff20c740d186df28ce287c4ac836b0a3205c41d3832d01fe0cac11e89b711ae109426c852f03d20ca41db83f104960fdc5bc8a9f0b7e60421fbc36b1c22383c54a43b7874e0c842718451089a028cd9f880f0e2644ec98592f11c1e1cfc58f41e991ae0e9c26c852f0346138c225801d089a0d3c1f8876300de2a24a5481c521da3fbc86795f903d244d21a7c0ff0642092c89b8a9f246e2922125c4e110c105c618e88d7084a13642978093003a009484c83cd076a642492c8171059e2a520b8c4d9063a14bc84c88d703461144225844f089a21248e9954d101e386486990ed244a216cafc4093863a068c26c83b702e2109445b852f01262db4d858b6716de146436f8819144a287c50589b704960d3cdc18b1a869f0074012925914b6086c54882cf81764b5cc5d424b84960fc41ed8a9116ba16fc298424b874e2db4271801d0ec62c6c544873f017a217c1ee883316b9024e26c831d02e222dc29784e3003a659444a89c306f2204426c852f03461144225801d004a11341a08df304ca1a2c96a835f01260e820b8c3b7063a068c0b8824b16be6594424889516ea0d3c5219687059d0d3e4088451089611341a7424b82e20edc1fb8b6f063a0edc0b883f716da068c36f824a87ef0c74228844b089a6594408889507ee0d3e1359475069e1a421fbd96510920c740d18a43059e0f141d78b1e869f0d5c1bd92d484970edc0b8831d03460d3c1259af907ee098c8d18b5d1066381c4bf434f96da138c3b196ef1635092e1b887ed1036192422682dd069e2bec1319033258a0124125809d1272296c47e8219016a2a4405d9910869f28a48f19ae130e505c618e83b7034611341d3817116da6c2c5af8b6f0dbe0dc440d8a2923c61a842098afb08760d3cc5e91f088272db436f83711036287c4db89b908a2113c209883316ba474c4078b630d461cfc2ab826316351a8e1d384e310c6170454883e50ec6444a350c31d16da068c5b786df36160dc440d8a2923c6287c4db89b9144a282c50e89e9074e114422783f70dda2dac20987d710662d748e9880f0cfe155c21d87b9069e125c350455796c620cc5ae87d90e7e214c58d855707ca03fc54896a1226d104e1d38451089625fc399873f1636098c349880f16c6552c9318a9087ef2dbc228844d0e2644ec3da8b3882e30e9c324831d03461144225801d32ca20444158849113222541678a4305ba0fdcda6826b330a1ccc34886bd0e260a749448171167e25fc5aa4171941e2e6c5cc8b75172e2a5c3f6841310be56dc51a817113da2b34351928f171d283e4bf8bfb17ea1dcc80d8abd1d9525fe3f6837128ae206a167d965112a1144226913b0d661af41678b9917f61ed45a842cfb2ca2254d3e844d08a244ec42482cf167e2d5459d8af935c6)))) (q (q (ReplayFast.packedGroup 6 0x407220ec451089e2e721c3c88523990ca60b881a3089a1f043e290d282e3024cd399b7d0346138c26c99f503d205c41c3943106e2104419487690f46107422a9a9d143a287c92f8959111e20ac41b832d091e2d8c3d287fd1649107620883711772578c50e925f111e2fc441587a5065a2cac5b483bd2a1d0ca60499a7336fa068ccfa838711aa07a4227844d063a6b94194862f0c5a15fc20e84551e762fa220ec44d17762ed43b8847521d10ca6049831d35ca068ccfa9a73089a0ca486a84550dbd0e1e0b8809334e6068ccfa84d9089a230c297838708aa107418e9ae521aa1b7e3b88bba883b068ccfa9b7d02e2024c46183871b82287c4ac8a2514161154cfd84d90a5e07a42718769366a1e8cc829b1f0e2a1cf432f8417164a2aa4923824b0daa2d8cb348408870f05c40499a73034667d446184d90a5e0ca4d9a99050e2a0e0420b84408653024c0d1844d063a6b9486a877117d10c7638a9a7d0e1505c60499a7336fa068ccfa81e909c613643af9a8502e21e7438591130e762fa415cc771222905c6dbe81a3350a1fb40499a73105a67d44679ae50e2a0e04d3e8769320a11041d3817117721cec42f8a35145e47f492f9a9d069255220b8da850fda20b40f495e3143a287c92f89b72a92217c9ee841d31ea1024c3c9a448127068c18e809302e20ae4dbe8329070e6a1445b94310dbe0dc43da99f48dbf1134cfa86df089648a4cfa84e30ebe1b7cd8783710f6e28a48f18a2514161dcc3b495ba8ee7138c3af911333ea63d439d9adb0ee6123c5a688492dfa4db48d18609288d1ede6679b0f10351dce3dc87b70ee66cdc5fb47b58dbe138c3af8451089e113491386b70d6609ec3b488950fd21facadd84a53226482cd9c8b0a8dab6d9453243cd813a03921c3c31d01261c543859a7d0ed2114419482b936fa068ccfa86df089e22dc44a943106e20e1c28a87e90fd656ea1c3c3290572024c271831d02e21d7c0d184e107ee0e1c54498f501761792194c09305720c740d1817109c2136429786d50f6a177ccfd870b34fa226cadc42b98126138c18e81710ebe068c26c82b90a5e0fdc15c8171063a1b5404988d7084a1364297832931ea0f345368bd504362a9c1f8824a879b1f5c049831d02e263d415c8451089e1b543da870b34fa22543f4881311ae109426c852f0cbe1cecb978b6d074e0f341258aac8faf024c18e817131ea0ae4228844f0daa1ed43859a7d112a1fa440987eb0d7a235c21284d90a5e0ca46008bef14fa2dc432f960d145604141d3824b15691ed618e84d90a5e257236ac093063a136429781a3089a1a8638a90d28bf72f541088ae08573068c18e809302e2151c271875f09c211442258031003a113c017844d116e0ae41ad842b0862226444e81930fd21aec3f588130e161b548698e83222618bc06d98f518ee15acc8882ff01fe3af413a987108e50ede96d87148573024c0b884e3063a1d7c0d182b9089611342fd8e831cee57d438a82bd076e498cc7a45fb81260c740d182b908960074012844d0bf61c5405290d32d3e0eda2fdc09309c60c740b8875f0346113414e82c10576434cc5697f10c5e18b479d8bec8a332e54536830384322a9a15cc30303460c7404981710a8e138c3af8451004a00bc22683b700de434c73b8f3d0e2a1c2c2a282bf0572027435d889b2e7605540ee83f70a32125ca3b8cb920551466226905887ef112c22695f8876f22dc04984e3063a05c43af81a309c21144225801d089e009426c802f089a18bc3169b510ad2254c2b588a30fd603fc9e683b70e2a1c2c355809d0b7e330489d98c7047a063406980dd1c06451423996c507ee4282239cc012c1a2dc21fbc85b2e5d0ede04984e3063a05c43af81a309c200c400e802f089a630474180db01b202740b08e1f04ea0824889969730b6063442d9afc860722dc0d1831d012605c430e854709c61d7c228844b003a0094226819533a25a7c2ec89530ad60e1c316973b11460c0cc608e8301b60294c8892272ade1b5447d911323223af4d7985ca860706540b88093063a22240d18031003a0094017844d0e2a1c2c2a286ab02aa077418182c3318e632413b858b05ba02ec3ea85c5139626942fd85fd08e63b6a181c4e30ebe138406d80d9057e080c0c0992d060663d46cd90a0870f024c18e81a308a211348698e770c621c5438582b9070d05c6454817101260c740d18451089e136429783b732c62e74cfa99fb0a3242641d491a3091d0ede41e832d0126068c5b4845532c62d8a196c451089e6dea0b8c0930346658c45594308127645c228844f01260c840b888b7076e0cb41fb8bbf101e474c40f840087ef0cb41db83a7063a068c049844b089e07a46f583f701fe5f845e141e988a2113435e86e50d9a1b7c0f48b0e87ef068c18e809302e222dc1db83a7065a0fdc1b59467145637ac50f8a29047a26dc8f187b5246a1a823dac3a70c92138c225816d0e661d8c17c886327a63b9a350d467143e26dc6f580ff145608f4228844b089a1a84349880f168a44ec389828b19da29941098ad50d47033c91746a188a2113c3998677357225fc8e9883316f10fde228844b173e2e645c686df101e519c5158deb143e08f407f89b70d266ae4348432d876e0e9c18e81a3012605c445b87ff07ee0cb45cd8b990dbe58e46f58a1f0a9e) (q (ReplayFast.packedGroup 6 0x1a8626c84e30f3a11345b88b7316da2dac39f85f58ee243ac24d8e90813302643f687f11785097e049841d119e10f409481a309c61384228844f04be0fc490a83db109e1fa42a2c7eb101e11cc0f4809888e70074017813509c217946008ab116de2efc236c10b22a902661ed83f107762d8c5b88b5d1522578c2e0809887770fc400e802f026a13842f283db03220e9c2258deb28ce0dac50e8a1f12da25644db831d1c2244dc2368b7917866d8c1dd994c863b2a5454f8ab50a9e5c7a12fc093083a233c21f843d074e04a40d184e308a200742279b3f31da1af4389825f3272028c3f5880f063a0f7405e91cd08c32c945988b1b1516042c6f5431d8d7a113cc7688cd09c6114426c844d063a0d7c35d87a3062e32d40379711019e18b48e6857f31922cdc59385f5157d0c761b090af04f65cc418e9af104d90c765898b1515ea2bec58782a9905a1cfcd4a426d889a098682c849b1cb1097e0158025005e09b4be8417180de2a2407296a705e60afc1fd97d082531b34130847301b603640d182a902e2024c225801d089e009426c802f089a097c297862d32a215ac2b4973b119e04a438a831d142a0274c828545279a110403981c1040504a627199510ebe6d44225856b0c3a151c017844d3182644488990830b161d0423087d530b6065409495a884bf1b34130847301b603640d182a902e2024c225801d089e00bc29687cd0f961cf4841825f363665442b58569079a234470b84231b5e11040e093cc84bf00742278025089a31dc10183cd2486161c052835906be0b143be823d08a2113c1d38b9d0d42234412f83f1152228ac558477d98ee1df239ec52d0e791df66ca830103b22a2a366c26103460aa426c862f0a5e1f3483a447384c2136423986cd2efd1dde2268e828d9b098436681a288e709840d186cd02e2024c0d184e30896113c22699511d0615ac2b49b51119e1d7c38a870b063a03fc3f595f507020a3cc8282c3088208f41d3972f08e51b3622687cd1d051a86018801d338a676c13b45f1b58e40ca130c17104c2202c228844f0fd221a4ca842d397362dd45af96651bd50aa6228844d0d7a60341699b072fe2489c36c8b1084c3068c1308946825300c400e809d025209d2130c09302e2068c27084d9089a0aa446688d10f8e01bc1309243081318446d79567079b0f345f39ae715e50f361e68add0bda2b621e6c5f10bea2f1a130c6a101260aa44688261079a10f482043cd81260aa446888cd0f8e0e040b884e1089600740178a8908820f342f180bd242a0f3e096856a879b112c0e882b3839615aa154c09309c6136415488cb0ebe1c5418e806f24421e8a157c3dd01790aa60d1817101261af41308451089a233c3e387c100de102404283cf13ce0f341fb871105661aec1af827b06ae05a407f848f055e2fb45b7865f05510abe6f58b7116d22ce432f82ae891f2c446f58afa879f068c0498171119e10243e382610d420afc544844b003a113c01783f7079e18ac2b58569279a072c82043cf8c6217641e7851884c3024c13088cf091e1a84228844d245a0a740b881a308961b34d83922a8d9b10241d387c7057e0b049dd9b3b079e0fda35cd103092e43aa350c1a3003a009422683a0891f024c13088cf02e2068c018801d089a279cd9d90d31cee1f1c04e83f704ea0f3e32f9afa84c309841d381a309c61134465875f00de0f3c072809d0d410f3e04981a308a20074012844d00de0394052829d070211041ad8421320a0c7435d9b0721aa6d843bf8b5084c30e9c04981710346138400e802509b22334468840904c25b3c1e780a50702110473e8421083e185c0699b1101c602ec783963b15890f3e92c812306ba44fa130c1a3012623344688409074e05c4270845100620074017844d0bc609842478129013a496413a835b083e3f040c883cf05fa1f1c6bf8fe52045123e27085e311a2112c00e8025005e02941c08441355a4f342b54409889611340b2832981ce03943e3971084c3024c46883a7034630045f78c0717ca2ad43f786d936aa206450e925f2de62e1c20f9259043629f20b8c1a3012669cc0b88329091e6a14dbe801d004a1b3436c82610eee1f1c0378a8901ca1df4a1888cb33f655a450e8a1f24be26dc35c9a45084610241d39259147a1102204c455105a5c9c6028b25017610223bec1a30db211543f6882d09c200bc1b8881b143a287c92f89b72f6a4ffc2f48b25017610241079a450432080c36a979d03211dde0d1809336fa69cc0b88329091e1b344a382618db21154d428451089a14b43e699fb0d6655a45dd8a1d13d2497c13086b9349269143b9c0cf06351b360d1848f350a05c4270844d17721b3429687cd0bbe67ec2dd98c08d9b6df40d18bb9091e6a143f6809334e620b4194817109c61144221844d0ee61ccc3b287c705ba1acc86a8be90d9a1df43bb8819143e26dc42e85b70b82259420488f5017642ac76c47738126123cdbe81a3350a1fb40b89a7306521f3c35e881900de039450e925f0ee620b4228844d245a2fa4d82831b34911dce2479b7d03466a143f686bd103228944a18085065211442268b0b0e220dd435d827b05611cf627084d90dbf6c6c308448f82e2230445f841d1bce068ccfd81a3286200c400e821f043a085c36a8409348a55149258cc1091e09d417e9665358e) (ReplayFast.packedGroup 6 0x138426c88970c210b3e04981a31002200cd42426d84da2e7c1678b5e84db09b45b883bd166909b61e29ade84cb007405e802f026a0bccc2d8bb908da2da20f6c4e309b227e493b8ea483d341940d1844d071505c655a8a8b0e7e2ab2094c73b17721704838409388a2112c00e8025025207a40f688090eb21a2c37e87cd01266d340b880a52a8a0f1a0b8c1e9025207b43ac84510896202434587cd34a6068a049c1e9025207b43ac84510896202434586fd36e600c400e826f0f9a01bc3e088bf1182024c27084d9005e2a240b880bb28d20c6c8e0826508661b7c13642af9fe24262132c1e9025207b43ac84510896202434587cd117e0992125c1c5330908061ed82ae83db07a4094844b04021d6c4468129040207a43ad82dd0c92024c0d1801d004a11340f687cd0f8239dc03783f7014a092c468861d20ca1134d2a95f684db07a409484e1005e2394a2c820284975b0427084d9089a232c20441ed83d2024c0d184e1003a009426c844d3542434c74188d13636184405280d91b5e07b2100c1e90252024c0d184e1003a009426c844d0402092c468852d21a639dc37e87c7014a32d454496c1295202f431881cb1c3a186a125c20103d204a432481a309c61384228844b003a00bc22688cb087a0994bc587cd04965e348d68e830bbe027406d98c1026664449e98f7e84cb024c27084d9363618440f4812903461134869956711ca0f32125c4e32f161f3419c420183d2024c0d184e109b2113412596c10402232c92c8611084607b61e681ec8403092cb6081e90252024c0d184e1003a136422688d10a5a434c73b86bd0dfa1f1c5448cb507ee02f440f82010c3618c40e698b9208200c400e826f04ca6bec1769b768403007405e814504be18ac13682012002075c21480ff05a64104d209b1484db051400e80bd037e06040b4837d20825b14dab425fad7e18c2125c1e90252024c0d1801d004a113412588d10a5a434c73b86fd0149092e0f480930346138426c844d11966c6c30881ed079a108c04984e109b207a44659b1b0c2204a40d1844d2562239486980d91d0507b6ab390d90f9a126488641e98126068c00e80250132092c12f871303d2233c0f680a504d90b0659b8b35164e2afc4e38b2483d3092c12f8129101207a416097d1216602640d1844d0a8a0984228844f003a1fa443497d136a208f435e8025010a029406d8ac336d62a145588457153d15160d1801d004a113473b80a515860f1a160c24b04be112c6f3928684bf04a4228844b0aae097c4048de70d25097e2ab80990252092c12f82c12f920274271809303d2068c270801d005e233c46687630a8a17d465a880f06ba108c20f813303260e84d9786a10c5e0fdc7838abf0e7e2bba350c01d03ae18c405e9b251daa2cd22fad2d7119d155e12581a3057e09b22a2c8cf05536ab4220424b83d2026409480930346138c228844b00620074227844d35ca092c467876314861a2c0b691ad04de17d41c0844106ba108c20f83a12c76161c5b98b6516c62b144e38b70849704a4228844b1012379c34541e9812604a422881e91012112c3ae869304c61a2c27184d9089a0aa41ae835b25aa1e8c216824b0743138422784d9089a5fba125c12903d2024c4048451089e1fa4434824b11aa0e8431844578fe257fa1d0c12903d21d7422680990602068c06d826084cb2e6c5c68b8f1742099456642a98126092c09481e910121144225875d0d161a4c13187130132138c00e802509b2097c0528cb505526e043d142a991aa32d4228844f005e113435d835f0fd221a442183010176036c74d96df0c6109966ad89be84bf113413081a2849704a422881e91012112c3ae869304c61a2c04c809309c6136422688c30a5e01bc12592d50f466414dc0424b83460074012844d06b649641d041e9813204a404988cf03d2092c96b8263311a0bf2125c0990126233c466831f03d204a4271801d09b200bc226871303da4b543d19905242a097c099824b04ca0aa215ccad51502170457742a989c61384228844f073a213c3f492250cfe0bf2132c4e1005e1a8c0c6424b849618bc522425f863e138c2708451089e00bc40787e9109e0e7418b80cf103e06320f6c4e308a213642268aa924b21e8cc6241e98126233c04c812903466b940f68d6703d26cd4d728c0317f60ae45fa41ed87024b5c13181ec83d307a483a40998252024c0d184e309c21144225841d119e10f412f826504c60fc490a83db109e02642a286908133098c21e92150132113c912409987e21144225869302da203c35e809908e5099614e88cf074e1924271844b09b21d8c13287eb1022203c2fa816d0d7a1bb43ce86a10d720aa45de8bfd17fe2db45a88deb0efe106cae542a98d7a0e9c22b8bf717f22dac1548b2c88af138c26c879d0d7a1d8c1d385571786301c5b884570ee228ac49d91168aaf1364271879d0d921dc488b873f164a155c58d46c989b2138c3ce8b5b166e1dfc39f908c8d736c0c65a8d4a8d431364271879d0ec611346008c0317f62fd41a7882d0ee2217c35c8a370a2a6c822fac811047a19fcd7285f503d22fec3648bf48beb138c3b19b3122260d3cd7a8a2b0e7e2dc21a7c34f18010996271876308a2112c26c844d01461a2c11e82650d7a0afc3769b310f3a1a845158c0118062fec5fa834f0be9))) (q (q (ReplayFast.packedGroup 6 0xdfc04981370a52138445584d93636184483943df89c21364d8d861101ae4ac41ef443386fe04dc049852911566c6c15681950982138426c86110a56214427184431dca0f3492d8d4910d21e8c77199231dd50ab609b837f0126130435e852911561254219843d026e0dfc049852909c222ac26c9b1b0c22121c1e69299055a114400e844f005e65440979213173a11b2243c4e108a2113c0178ee501ae2e7492d92b1213a21a40c68544887b6c6c55b8a9b154217b492d884310d265442434433815a6db409b837f012614a424a84e111561364d8d86110ae11076228844b2bbd0dfe45e841d026e22ec45c88a508660dfc82084e1005e10f40c884d90a5e6c6c30884950a8a15c655b8a9b24e22a822a2c1b503363fd21bfc801026e22ec26c88b90a5e55ac6f385d7087a00c41fc857706fd0fe66f38031003a09d42a283f8886721a43504261834602941304417a26e3d940cd8f8a84171a4c82041a981420b2209bcde7035210cc09b841711aa082c0f48429014215c400e80311002175c139857704e9175e228844b0dfe1a2a2b8c1a9086604dc20b88d5087a107410596d308b341048978692887b210c350441788a2113c5ce81a90866138426c86df20e607a40d49b5900de10ccd8d84171c2e0f3220bc1e903526d6403784570866138422584d9089a130cd8d86fb0c220f7c0d484e108661364d8d8611026e082c018801d2496080c54481bf0176484413983f9b58e1a4c80e413787f2230409b43f9887a07a2196c61125620abe1e69030826f082c1fa81a9086607a424a84e308a200c400e84d9089a22f46f38a8900de02ec1fc82af08820d5c1bc826f0bea3c348078e1f026e63e481942af847a17d4b849ac6841706a4219820b055e23546f381e9003a11345449ae9082e02f404280a107f2110490a832d06ae0d8c5488ab1356e2a143f9845923ea568c55543f991aa138422784d9089a0d7421186170b0e0f7e1e69072865b06a4219820b055e235420b844125c60d646f3806f07be138422784d9005e11340c88e9b0c2e161c1e6909d035a066c7b442af917a082c6f381a9086607a42708451089e00bc3508b9d108621a40c8832d1bba0abc5ee821d17310abe15784e309b21ec43d68d7f0de61e7483c432d917a379c0d481e9154a2a5cd74809f043e2922105c8b91bce06a421981e908a2112c227844d173a6ba403783f9065a210c43484c3013e13840178191003a136435e9951363604bc308921104163c1c56a8add15d62bcc5648df515b10fe60d481e908960074227802f013e04b41fc8f0510ea15ba1fcc1e9013e06a421988c1077e138426c9b1b0c2256e21dfcaa514d608645c942ad90d2496a0d4c02f0ae206a40f488bb055a0fe440685d7081200740978343065a210c4348de706aa0d6421983bf2e221b322b8c8bb055a02ec1dfcde715110ab60f4843303520ab41df802f081200742eb812f017a138420e832d108621a40c89b6f1bee2adc5458ab1152a0eac76e43bf83520ab40f4801d017a0efa22bc7072eb50efe0178409003a175c0979213101a6db454b42ad835220340f48409086615c445f88c311760ab45d08b8d173629845cc971d143a497cdb88b7510860cb2156c8bb035220342ed83fb03d210cc225844f089a379c9e4888736f220ac26184c50c621af404280a100de17a454483bf0b060d641a0823d05590efe2f486bd07f6138426c861b08ae08f4dbc82ada0822e244488a4123fa250415683be88af0fec40683472e0e06fc51043bf96220dc441041a983d2112c22684c50352176c0f484090866125427184510896007426c802f089a028426199510c6204cc45f88bb083a076c52297d1077e03541d08de706be17d43869ac70d76409409b8f10877f06a492585db118600bc0f48409003a6544099841d03ba18c430e844d03ae29140fc86931e564264d349094835307a4204844b003a00bc22688c308ae04b40d48843353e2a7c5488a9714921ffc1df8365246e04244af88e7085202141098a39150250ec55041a988ae1a8c225801d005e04b4d4f913710d621a47af904103523e0222bc6a1118610cc0f484e308a2113c26c844d117e1ae48019b350f3a496c5ce86bd0dee568c3f5880b0852027c22b46b98d721b241af835b24b6379c43a8433005e01bc366ce9b074218c2364c451089a1aec35086c91012496a364c8bf0d9207a235cc6a30d711b26225844d09861314050870c8d7311442278b9d07451a8e270802f08a2113c5ce94688d43200492d4433915210ca349d66516ea6a0c5ae443383d210cc21ec0a11bce6ba2219c41d086620f41968de72fa217d4d6390192e6e202c3f58433089a11444538de7114a0f1c41e832d2fa217d4386913b23466b1c35e88ab25a610f4b9890152082153c173960d163517d6228844b3125155e5948b67161247b45f0454587fa588a219c4331bce1074b114433883a229445583c70d7a20f419681e90896113421987eb10162024262809f0142115a236d1371f1606d47d14457810a007401781352082115c6ad8459226e3dfa22ccfe523e62a121dfc3bf07522a5222bdb7f173510f65b18bbf16f211645c644339152379c41e832d03d21384225801d089e00bc44385e10812635a214c44d08961312204c44b089a6b4a1fbd72917d50f1eafe81e885a7) (ReplayFast.packedGroup 6 0x22c421284e1003a00ac012802f089a22d490a88b705f202ec2ef92590882468c09a835703221dbcb6d8d7f156a2a445248a9f154a04242dd8fac8573138cbad80a107020b1c66c82f508810aa608b88b10126112c22697d7022e22c40498495084a04dc27184e1003a00bc3af8763242a22dc2ef82a9057204cc09a9b4124b10ae632499bd27d50aa690a84e108a20074017844d2db61adc1ab844136820f6c09a9ad5356d045e225844d022e232404985290552130a157d9bd278e3bb4770957f1d4d0aa608b81371192024c294840911960aa41579ae9151201bc05083df063e18c41d080bb156a6cb43758329242a0ae21d0c5290812232c46484e309b20e84c7a86eb34150c7e29484091196232427184e109b217940e880bb063e0e84c7a92e72f310f7e1549076879b0074017813306fe49f21dfd9031f510e8635e98f5069e1bac12083a116a21cfc58c43a1877e1cfc59b8b2514a620b41d08960877f2ffc5de8a7517e620b4d8283a194765c72120cb1317862d6459a8241359d0abe2708137032a179415481171192024c294801d151202f431882af242a0ca61ae842307410abe09b81171192024c154852935d2028454484e1032a17940178409003a04bc0189137055e09d4b5386eb077e3e02157c117026e23240498529081244dc27081950bca0aa4d74801d014200bc09786bd06520abcd778bc30a9a3e02194c01d1192024c29490a315110abe08b81371192024c2948409226e06541d3848f08e65c8c6f58a1f16e62dc45b189b727b90aa608b81371192024c29484091196138c270801d005e1d7c3b186770dd66ab490a813305520ca42f282b9226e0abc1df998507b66b521dfc117026e232c27184d90f3a0c7c75280d52f323eac3bf8b590b822d12194c67b07e24a2a15cc02f003a04cc27184d90f3a2ab45248a9f156e2a4455581090ee23eaa157c02f003a04cc09b84e1032a44dc2f28f808553045c4648093040314a4214411789b2045c04981e9118e14ba08bc2a9081204dc15483bf119a112c22681170652131a08bc13709c20aa41df83cd119a115c27183eb055e496c42783d9026e138c018801d07b608041378a89022e1d92157c13709c2177c15483bf079a0facd5688cd08ae125427184d9005e47bc220925b06b20d5c42782af07be035415c818d0dbe385a15cc4e10bbe113c26c844d203e185c2c382b887bf00c400e802b004a00bc2268a891d4a0f7c3e38ab11fca09d43b78a0d20650abe270844b0062007422784d9089a076c0eb80bb030209bc30b87010b0e6b1c15743cd89c2177c00e844f004a1364017844d026604bc1bf83791cfa110430b835d083e61042c39b11300e034c1e680bb1e0e42741608aef07722b221f5c13705520efc271801d082e20441bc843307da0fac05e8765151110ce27085df089e009426c802f089a11041ae8423083e610430b819301a6161c0eb82b9879a3c1c15c9104882f04dc15483bf119a112c22690a510290fa61ac929e87bf192409b8a891d4a076c3ad8a49153e2ad45488a8b278e04241e58e9e877f112c22683bf1046130a1dfc137118e0e1427184e1355a11041b48a8912de080600e820086d3138cc2886ff0ebd0aa615481370a56233427085df06d20dfc1c284e3089600c400e802b077e5b64414966735ca614440180a101b609d4c568beb16162fa43659884877f04dc24a836906fe0e14018801d0dfe1304384882324060dfc09b84e309c200c400e827508666b1c1ed896e86ff00740178be286d3138c270844b003a00bc226809f02ce1324411925b109e0f641ee813485530aa404f92a0855304dc27085df092a14ac466838506d20aa40eb9abf36210aa61c2801d005e04cc40382a886d304dc46683851cfa00bc00e812f09c206341b48ce7082d0da65408a49042a2a6a156c451089a6ca49138e1e84170424da14137805e0ab4406880b003a1134227820b2c2a04cc09b837f012614a4d8d858302a20d74455887510ee14ac270836903ae4c740c94369805e0074099846d15020efc10a8a4884170dfc09b8093055a202c43a8877101a1254225801d005e1134105813307be036c26486bd07d202ec2368a9b15622a845248a9106d22a7a1f4c13707be036c01782ad101a202c00e820b02660dfc049887510121254018827707d210ce7268f750bf240ba1f4c01d055a2024406803104ee04dc1ef80db005e202c105813306fe024c29488771bce6b1c1f48dbb07f2197c20ece8502b63ea21fccbd5043e2e521f4ca5b14a6091c53643df805e0ab4406880b003a082c099837f026e024c43a8877101214ac24a8031004a076c7528a9f15362ab45588aa10f12292454886d306d304f41b48109243a18847d1420b86fe024c156880b10ee20346f3809f2542082c1ef887706010f7e00e82ad1012203401882771bce202c43b837f0126027c950820b0fba00bc0b39a3f026a16fcd639b7507f1082e00e802f02ce584c955813507d202ec10542ad826e0dfc04985290a560ab4b9b88d4855b04dc1bf80930a5214ac6f384e309c21144225844f005613644559b1b0c220ab4d729667083a6ca406c9083079a2e7495842ad826e0dfc049852911566c6c295849509c6114426c844d09820ab40ca83f507be10cc9e38649087a0f346a48e7d0f460d5c1c098f8887b)) (q (ReplayFast.packedGroup 6 0x33c10180e3242a5ac2082c44b089e03fc2b7856b102617645b781051561041e09b80991192024c29482a90896113426186bd116e13140508085092a1874271801d089e00bc08387ed1032287450f8a2724be25644db88e7021605c409681170ade15ac40785b30ebe082cd9681ed020a2db439d8b68841700c400e827510c640d40d68fe482e304dc04c88b710266ab41bc84e309c2496c42783d90881045e09b84e3089600c400e844f005e1134096856f1f363e7440795570ebe09d44d68fa930ea3dd2085c4e308965b3c2ec881f0ad618c43af80ff0bd2042c1a4837706d65c04628410b82165c34da183a72c466b1a085cb7314b65c041a8815e820f04dc04c88c9012614a4225844d098a028458981072d9e176440f8b710ad62fbc12280ff3685041e09b88c9012614a4154844b089a22dc5fe84c501422c4cb8d8a1d24be29f460384e1005e2ad40838191170e5bcc41b820d0bd225845778cd316b1041e09b88c9012614a4154844b089a130c35e88b717fa13140508b132e3628944a18a7d06ee0214083810b0dd6477c5fb410b96261af4228844d0e1a2fbc35d87ef04f6482a083c41f1192024c225844d0a52130c09b84e309b21e7480187a30dd61d7cd684099822e22dc10580990d7a045c09b82b904ca0c7c0838bc3177e2a7c3f68819143e26dc2988b7907b2468a083c1170132042c105813709c2177c0b88425079a0ae4132831f1f461af4228844f0aa6041c55a8ab1155a578c50f833f136e2a9c40891d323de0e9c18e4107820e29e453a95e314fa287c4db8a7908a2113c3fb833f14da14c440891d314b90c7e15c8117084a05c41e6813709c2177c18f83a71f4611b454f913714920424548431f8132042c105813709c2177c0b882b9063e045c21283cd0d7a3e8c84d9137153e2ac463f83bb15210c7e35e813709c600743b180bd08c23b8c1749108857304dc27085df20e204dc27085df022e10940b883cd055a0c7c1f683a70132082c08586bd057204dc5e18c0116e2153c6f5431f841604dc08584e10bbe045c2128171079a0ab4220837920e26d5c15cc13709c61d8c27085df05722ef4592873f20ed0ae61df885b067105c60b8820b0126045c212801d005e0e0c92c809f057205ac18f81350676496c44a9462863f082c049809f0706026409b810b09c6045c212925905720c7c3b1816b074e05c427085df092a1af40ca81cb07da518c44a925b102a19fc3248703239a4f1c2ab8b35164a16ec77141718416024c08b8425003a009426c817124b2027c15c831f2532034c55181cb01b90c7e00e802f242a0fc409a42b9841658c404942418896543454f417182e204dc27085df022e10941e6921504820ab61f88a44848304dc27085df04820fac5f28a7d04362ad2120cfa3226e2a7c5248a5f152107b653a873b14d905c609b810b09c61d8c83b82b9022e109409b810b09c2177c10584e3055a0f343b1809301321af400e98f5069e1c0c12087ed1032287c4db831f07da659405e81ed02e10c7e105813702160d3c3f68099012663d438184e10bbe1af4be8930b067232c4b8f846107ba2c7a15cc137022e4104156c425074e468c93e9646855314a4204420b9162045a085c8b5022d026608b88b501320aa408b8425026e138400e802b004a00bc22688b124b2110445b83cd06ae0de41c085df0ede6b2c0858a45055a08f415c99bd153e2ac4524820b15210ae609b811705520264458842508820de41c084e1116e177c00e802f004a00ac22683570ede6b2c92c83cd021629141ac84e309b25c448d1831716661e84d6082b907d60ca2156c4e108a2112c227802f02da40cc40a8fe523a606446bf410b88965f440b685f08133045c225844d01320dfc4588093013e132204cc117116e0e9c1548117026e138c27084d90bbe22d4458843f0132042c1f883dd07da0c7c1568bfd18022cd45b8832924322c4c86d81a907430a2c3d042ad87da0f741f888b1116a13842ef83a7361e0e841ef8b6f069e446c7d782ad02126d0453c80a12c690f7e27085df074e0f7c5b68b1b0e7e41fa1efc44b2c72287c4ac89b72e16218c11e816d31e90e865df8b6316f223acb1c431f863e6c3c19c8bbf177a2c945b18b790e7e58e44199456867316ec2a78be116ce58e41b591e92e190c7e09b8bc317fa300459a8b710a9e4864da18b13047a5762085c137021609961f58bc3156a16f45f2410b822e0aa445888b5026e13842ef844b04ca2f0c55a8c01063e5e340b68b71047a042cda1431f826e2ad41568bef337a446cb53985a84cb045c15488b1116a026424a813709c2177c132831f365a0ab488d431f889619240b693c72d4e3b0a132c31f022e0aa445888b5013204dc27085df09c6112c26c802f04ca05b4b5389f9032206341ed833921b602846a487a084cb045c15488b1116a04dc27085df084a007415699bd223602f490a8264863f045c15488b1116a04dc27085df074e1094228844d0d660c7c1f58329155a2fcc1ef83a131ea0ab490a826533790faed6497b9153d0f7e225978d02da08f4ada43a1a236438434d911e865341fc83e87ab21010c7e228844d0d6613842ef8bc3156a2f945fb85bd2ebd0ae6270802f031a177c5e18ab5170e2f94577920116e10aa608b8425026e138c225844d1162024c15c82a92a82) (ReplayFast.packedGroup 6 0x5b4cb2889708a2113c40891d3092a192427180a304160cdc2018195278e04dc04c88d7119e222430e801d089a18c4bbd94a902e1082e22881370132041c0f486ff119e113c0b6881123a6082ccb28897089a22544ec88d70552187424a8649003a00bc84c851d135a261c49b845f008e3e2c0978631039a3b3a105c099026e5a1c5ba8b87078a2c7a0b6c13703d2026408386ff119e1bac228844f02da474c33b820b048a468a105c1370132041c0f487030dd61bfc46b88cf0552090c1c6816d048e114422791d30cee1fac215802f003a04cc35e844b004a11343158609098a05540428361365609ec105826d041a09041df8bc3177e47c4581420d83d2083484c420b9092082c8d142478856138c018802509b200bc3d0829b240a4db2122c42b1092138c26c88a30f42091406796c70411091609b80990416101c1d281c5151109061d38451026e026408381e90dfe233c227816d23a61fac215884911ae0aa4381838d04861bac35e844b00620094017844d0c1213140aa808506c26c5c13d829b189e082c1a7881b144a28a44a191e3056210ec2078aba8417511cb7e416d805e04dc0f48099020e1bfc46b82a9003a04cc105816d048a090484c4245841604dc04c81e9041a09061ff87d10801083609b8099020e1bfc46b861d119e1c0c24a8649214209044d6898708be083402397d105ba37a4d2a8f9084831134ba9851d2aae13bc6b09096841b117c8c680471ee105b6105802f026e07a404c81070dfe235c154801d026618744678703092a1924227844d305205b484c9225112e22544ec851d135a261c22f804700923dc2105c099026e579a0b6c13709c61d8c08381e9005e026437f88d70552007409988cf1112187424a844d05f210049d580e302da5214bbd81719db63a8c76f8ee51d5e13b4c5b416d83aa5bdc3184107826e0264225844d020e5d2c049816d33e2235a0b6c1072e96024c2259b5902d9057e3f68b8f23ee2982085da991355041e00e8025089a041c0d180931d06200c8ce91a10149041e1e38107026e026427184e108960074015802f0a5214acb3385df11ae027c06d88030bae0da4b6c8cd9026629147528240820f112c2268107098607a2083c44f101e112c2b7856908a246b42a381370132138c27084d9089a18bc3e5852f19b2178ca9088d711a661448d9849505ba02ec41491d32b6252441ab91dd1d9e5b14d9e9acd0d962fda04cc44b089a042c46380930a56429408588c7012614ac225844d0132130a082c7ed23ed026604c810b118e024c2958409020a04dc0af84e10bc6112c00e802f020e0f3a0afc10b118e024c29587c700de041404c8457116a1384018801d09b25b3c07187d104ea0854d8d9ac70659042e09b810b020a045c0af88cd084a125404c854709c2112c00e84d9005e113408381710fba203c10585e30ad604b497184092486027cd1f92990a2a132430988a3041a0b74ad8925907b60914d9685fb04231cec5ee821115cd09161d386bd09c200bc0c6801d025a055c07f85e309c61d7c4668245058660fc7778ef10c426bfa122c7690d7a6c2c018801d004a136422682750f22123c069824507ee1ecc5048a0723fa26dca13885f10662e0a122d0292076394c7e28f172b3e66da106c031003a009426c82770b7e2a8c3c880d28417138c09b809902e2203c3af8105020e045c0af88cd084a12542a3819515ee082cc7a820b041a3ba410ac44b003a52a4159420d803a00c413b844107026b1c81a420b87e2588a0b8c13701320414083810b022e057c4668425092a151c27084510896113c8e985690ade50842f181cf039a065457b925b112e3b3c7728eaf03ca4adcd75415f820a026409b84e309c2112c227880511626ab42b4856f0bc6073c0e1928124b5042e0828099026e138c2708031003a13645f2810b180220141c288c717fa045cad29713116220a40838bf716266c6c60386110f3a1bfc5b8827536aa1dc45f782452079045e26c852f03d1042e09b8099102e024c085852b08ae10245898a7d022e104c5f79333144a250cafe86ef17ee09fcda8813716262fbc36d8b71048a649a08bc137020a026427085e32d9e2dc4b1c81370132138408285e32d9e2dc440b8093021614ac22b8b1306ea112c2268a251286130c26286ef0df602145fb8bef048a55b2085c137102e0414466842517fa0264271844b003a00bc0838b710fe60dac085856b082603fc3af8bef353a1b4c50f8deb12b20e9c197823d048a091c5898b35070244bc92c93bc821704dc04c810517ca205c04988cd020e2dc40858515089e11342d9811717a215fc2f4963913ba189a08bc0990a8e205c049849509c2041409b85e3032a2bdc2d98be5119a041c5b8810b0a2a0dac3f9881d144e277c31385e90bde2bbc70a8ec082171fcc5fe881708a2112c227844d0986102426286bd14fa02140509467162628944a1821515de042c5e891f701fe15bc407870d17de44ec1228c7d16b1042e227844d0c1e15fa083c4e12d9e178cda841059196026446480930896113429484c50142021415484950c3a04dc2718031003a22dc0838bfb180630045888a7906e60414085811716de207c3af827517da091439d9034821723240828c01003a113c226881336a26ab4315857f179e04f40af891b24be2b1cdc28b5515d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41404c8b9906e6041c35e824116a209f4206916334650906082809917320dcc083816d0d7a00943798bf304fe0aac49e89e912c61a7c57387690ee508360518105026e1d04c7a8099172a009424a8b1d1d8202ec1814025803a0094226826082db041c35e8105014604dc04c8451089a233c386913b02da2fbc5f68b0b169a1fb413e8241241505b62268451020a04dc04c88cf020e028c386913b0d7a08343fa816d3672197c39d8b512c4a2fea0b6c105020e028c3868697012604dc04c88d70c3a1254121826504be01b4082816d09c6028c09b875f04db01bc7a34265820a04dc0b684e301461d7c879425f89da555c123d4c708fd090e082813709c6028c3af844d21b909062268105012605b4225834a841b11342288105026e0264467810701461c3489d809311ae090c1548b9f162630045fe8a7d17a22d641b69a9d027a103413e947e82e3439c7ab912134ae43fa0afc105014604dcda54107820e028c0828031003a0f1c0b696d904ea00ae08283c70056138c270844b0346599c04f8529014604dc3af98ad014602641fc8a6c820f04140518099003a113c012844d092a024c0f481170a2a22bc316877735ca15fc052919d2d7a0b3c12099f528620914d39882d0dc66b62082c10702e2026408288c50146057c10681a32862087ccfd424581462eec22a8be8841b14ac22b415f82be46c4082417182be041408391b1020e057c22683c70a56068c05186d5013a3a0a083c10702bf04143e6870503d1041e08288c5115a028c27084510062007401284d9089a0f1c29587cb0f8a068c3599b1b2db23a0c3088275014a5af4d3999fb315a11345858bc917d211d42f686d121c50416225844d012614ac26180930a56115c09b84e1089e11343e3806f020a041c0af88b30afe2a2431885e5038e02ec12f82c11e0e028c09b809915c22b345778aeb27ae2aea0afc7c1012614ac08381050f8e1bbc22b87a9013204dc468936d089a27640378093092a112c22784c50afe027c0b8907702be147c832415f826e13842ef8093092a028c018801d135a261c8c6815f1e823c44132885b30fa3caa0afc099026e23449b6844d20b226ac48084e1005e51dc0ee81931e0d041e049852b0f8e01bc24a87a909c21364226815f041a3d1c86e810721e508360af80930a561f1c03787c1092a138426c844d20f241648328f1f2d725d4a0afc15f0bd20414049852b0f8e1af422b80a300620074459862b041a1f441398a890146112c10a81cb30da410483b901305da2caa10ac44b2a19057e2f48105026e024c29587c700de1af43d484e10896007401785e535d2027c097815f11665434106c0a3026e02645e18b8d17722efc5e287f506e2206c51d97b482bf138409b85e50126125426c844d04ca3d0486b90ed020f56544d597e4820b024c295840901321f1c22b80a3089600c400e844f005e04142b49b510ad6254c13a93cd15121f4410a81bf07461162082c44b0126113429584090a8e04dc04c87c700de1f0422b84950f52028c227810511a218742ec862b0afe276428c810702be15bc07f820d0896024c22684c5010a43d409b831b36462d645aa8b4714b21fd48fb420d8a561ea424a87c700de151c3e0844d13b21474bed89ab0002240478f9989089a4174a3290868417537c7e1415f803a151c0498495014600c4409856504ea4044bed80471edd041e87d906c820b112c295813701321f1c22b80a309c200c400e844f1166178c082856f102609d454481d1038e450c22c4105839a2a22051c10701461be437d80928147041c225844f09b2028c40784130ade041410580ff02be1bfc1ca81e882bf04dc5fe80990896113404988d702da2fec1548243098a1fb453a8bcd010a47da082c0a3020e1364209810502da1bfc1ca410588a2028c407844f0826082c8e9844b0ade03fc08386bd026e026422681e90812131438186ff0dd6021446b881f048608340af8b7f16222c140828a5082bf02640af8b9a841b026409b8b9f14fa086455a420b820e04dc04c88d3119e18bc37f81e88147041c09b84e3089e136422680a302da1bfc37481a3022e22bc316879d0afe082c5e88bf717fa0834603424189c613643ce844d161e2c545828b0d041b1dc4d48420b89c6041c051816d0dd2136404c86ff022e22bc3ce862d072a068c41185150d7a082c92d882b041a09045c68bbb35b22f12120c38f089e11342bf809904822fe45cb8bcb082269e44e38ae3048a1dd45a7424581322e5c9c58cd514de08645554241889e11342bf809904822e3cd6c8bd28483110c226847521be435c86c877109f61dac2e085b70a9e2adc4b293611f3623d47f69583037e3b6a106c44f089a15fc27184d90f3a2ef45ff8bcd17e611d44e390df21ae2b9c3bf85c116a23354556420b89c6041c051816d026e1bfc08b88af104613844b7416d826e0264049852911ad028e09b8099020e114422781e90e061bfc37588d7119e0aa4121816d102265948e9882b112e028c0b8820b17362c4453c8bcf17062fd41b6813d35c2102c13f91b484176d34399810703d21c0c35e809904162bfc57e83af12fd082e3f69b4d0e66041c35e9723143e26dc42e85b30c6105c609b8099173e2f0c53e8b1318022f445fb8b8706e21fc4d86813d04fe581a051c1370132041c0f486ff119e) (q (ReplayFast.packedGroup 6 0x50022fac71d08b117c6651974d0e6a59ba2f7c2f510de1d9212cc52f0b61007600e82588bcb00749ab45d7803a4e5a2dfc01d1d2d16f600e8e288b7700749a545b7803a61720a9c01d02a5161e00e8d1c83f700740fd428d803a0a320a3c01d028d160e00e976c8aef00748c34489803a12222b8c01d34e115a600e93e88ab30074cd34557803a65fa2a9c01d2829151600e93b28a6300743cb4119803a0462297c01d1081146600e953689d70074a0e44e3803a5252270c01d280d136600e9174898700745674267803a099a250c01d09d5094e00e825280670074019448f8e321eb402082ef2a6a2d0447a88f734464392243c89b0c6111e6c66890288ef2214239c4ed08e60b74d1595b11526561c23ac7a90a8e1874bfe44738e9e26b4bf295570f521874b70446d930e24da160c043092e13b4a5b8a8d0f520b02230c2df26510b0630e82c086a700743dd91871c120d4a068c01d2d5203448fc44598f62453a226c4f30f5e113222bc9cf08b51146415839e889f07b435b444d861e253a225d2512711104e3d8849d0825110ecac9752887b071c07d95188867158433e962e885349142f04423a8ca538cba94417892e13b4bb7865f0092361c3d497aa8827147c208c9ad14ee3462206c2f70d0e0d22205c54f0b89102639387bd31a90fe69a3932087ef3814b1743edabb627421f5c01d230e0f1c2d085a3289e523a1efc84d07450f762c5861f0b8d0f663e39380879f150cb3843cd803a4c3c28980a908d611a433a8d171a1638aa1e3c01d0e4e461c3dd8e0927010efe22f85c703df19249ba4103807626b44d589af130e23c422f845d011a08fc08141a1834207ba194c2df06510eee16f999286ff132ccec437789965ec21bac6bf2ef90dc601e849f010a14544d689ab130e264422f977d098a4c021b6c71d05ce1d121b5c59f2a150da6a838563039a5284939435385f654521a8caed0ac60734939939933e50d3e11682e30e3a1564c2a430da2f229dc171940f32324ebc68c830d107660aa1a5c7a91b0d0d26b1785472f0e1d940ca993c868b4e149888a04867f13b424f97e52f564d04a9489ab135e1fec319827f132223c433193912ff258b44f1813d36cd0ce6a6b976a865f06f4976432d803a1c9c28980a91d6a4b0a194c30f170a4ca218fc2f7260a53b4265431d84e609c411b88130fd10c0e00e80f500b600ca169d1a311a90b3e409837b06890b0643c96e105ba152cac384e51a410ae699c91c284271ca49d49a88841f304c10b8213041e305a159c0ab0b5e51b2158c53f0a824f54c5342a9901e4ab214cd7752d1e5e0475c967d237e65ea149c59117bd09ee0e69507014e169408a426589620986cd886a70f01091eae8823a848b066cc1b414fa09e01bc7914115803a03d4029941f031a546c1048e17028a053c9e68acf0259044608a80030221090e03684f92812000c9f74241896667acbb84215803a070c2d280f528d2546c8fc8053283a178ca4b86070423385cc878208841b4f94442839084030fcc18041ed803a0a4c14c803283d313b41238a32834706649bc99c880eb01d414d416d94ee5cca0b5c4b32c2d057e28084af091a677424541378f6212a456d41298942533a08bd083020f0a9480b410587e20bea051c03714aa673204cc2ed2081024e0d882f1016500c6c0f9868805f06ccb81402b80da6624012c1eb0ed90076c17844b089e041400e80250142024c0f481170c5e647c08284e3003a009405080933502136409b8117115e1e740f4862f0c5a068c051875f196a113412299f534e61dc486f911122163d2423a84792d11009600e84e3014604dc082875f0896113c26c844d004a068c04981e9022e1ddcd4088af0c5a18bc411879d2bea15fc2b4824533ea6a14d3987710e766a1c86f40258402007408280a3026e0264226811711ae1254b8980a10e122794015401d820a04dc00e84e301461d7c83b401d820e04dc0b68827020a0094017801d00626d3c22a9621034500c600e8025020e05b441381050062588408b4031814604145f58025005e1134083813702da113cb0a8bc917de00740ab882709b20aa40d181e9072a05ac06c862d20e241cc82c8f1f025211dc9fe401d804a00bc2268107026e05b422796151046028c0a2925b003a2fbc5e48ae1177200c415488af138e69ca018c0a317722f2409b8bef09c22f5416985df0bde6c22017c107026e05b441184e10896113c2b4856f0246178c154862f03d100760f6865f026e0264083816d1046041492d8025028a1134227961502ae028cc7a84e108a200c400e802f369e11540d182a911a60b4c2ef91d30326059c106815f0176048413a902f1d6e40c47df862134b508360828137042265da0f6c137020e05b4411810524b600940a2844d089e585426c809f00e6068c0f483950d1e1154da740258146041409b98f5089e1134083809902da00942c1835f09c61384411925b0afe225c42784d911a618b40f486f30f3a6124214844b02a248cc2b4875f151202ecc31996903da2e544ab8bee83db04dc0828215369d00960518137020e02640b688230d7a07b45cf8b1314fa2fbc5e8836d0cbe04f401282ab12860d4c228844f0822102cd3b8c06804b04dc589816d020e09fc5fb86f3004907b60518105026e07b41069b390c9a197c39d8bcd027a) (ReplayFast.packedGroup 6 0xf1c9e880e48df7105c37d904b017e1454072880720e91bee20b86fa900f12fccec47eb81aa396237dc0a720ea412c78f99d900ae10cccdf855b08de1bec37587ea8ffb1c5c0e695070ac649ccc7d82dd22f51fce06a84ca8fd7226cb0e8976882f1fac20b84970ddb01b4cfc907282f724848bc817a882f1fac376841720251bb6287859f1a76125c3f9804908ba151c05385590ed21fe43fe95130c3a1bb23fec0491ff63ea411693448ff318ac3f847f3814e156481a47eba0ea14543f547f18a1e167c05385190e5e07347b195108fd71fac78f47ed8d16397a3f5c3c700dd1f66393938088f3066c23c47d791e261fa3e8cf851faa24ac84147b99ef63f24495904e8f2f5d042cb9148867f00f419f968486e303241b890790f2e365c809476d8ac61db23cbc77d0f2d1ece16e94a901311e5e83c87970f6639623dbc8e3232e26cc4fa97532aa21254a4347b581aa3cba3d9c7ad3292412c7bf950724e60b74cad47ab87360bf23cbc49720f2108c24b85150e6601bcae18f108edb541c16e81cd0e321eb427684472a3e187429089ad14ee41142c4989086e341dc194c0c906e20ca482586cd0e190ca606483710eda1e5c809806d1cb2012ccf1832920811e5e06490370092125c03699f910f24444a4294af0a8e071c22e8ffd347626123b6c371017e35d2376c49700da67e40249a692aae097c0f389ad1356261c480899108ba117c8ae96030ca20a16142914b14221a7a1b8c37120ed16e6048927888eb13b424b80492f550dc680983710b7221e4825876d0dda41d21b8c797092e21e423a81cd295e410c83a87c706e116e63be8e592a0e21e4223806708ea16e43d599e300ae412a3d5c8792a0e11d43d2904111de248482580572d6241ccc4c8fce8b73541c43c80a70a2a18aca4294af0b72071c3d585610ab6039428887890e5215123d5c03b217a423c7c988df1fc511d601d849f0f4a23bc4788987135e594c22f955708ea5f923d2c067093e46147bf476d8eaa1db23cbc77d1cb11e26053877f8b3e144425047578eae3ac23b6d4e92c5d1d3e78680d51c911b46033849f09da00f4aab825f29ea26b44d5815b130e2644b29845f08fa1fec4dd45b9910a07448e84397b32e4572064c3971d82032483a430d8c4a216c0da8709092a53647a189ad0a8e581498c40c9861a41c483b86d10efe404c3a7964f097e5ec46cb822d05c61c74382907920e61f0438e864900da189427684470b561db444d81dd28ee03244818907060e29dca39892f0f3e1d242dc82252626214421a88ce8e9f1d3c7e747098e3a0b9c384477f861a1df606a8f1e8ddf035478646d1a0ee41c418686d10efa1bbc825477d8efa4082208c4112d551df603699910c4a125cac69a6933f207743bbcfbf1ede540c80b46d18ee6035478c865f0da11dce28a9b5b20411dc60df80f51b4242123b6c66d09b2143c39782a928011dae0d7935c8e9f1894d35994533925124bab46ef8dde01b431284970da20124abd9a6904be67e44d689ab03ce261c480899108ba4574b0189f12e551bbe27696ab13562404034915d132201b4cc48625088e125c368804904be5f6cb018651050a452c81f89c50b1e27bc37794e08e8301b431290cd092e5634d3499f934d63eec0ee91252a06402a39ec1152f0d1cee27684971f8d11e6ce481e108f11cd6007902c8e270354789430d861a1c3628a80bf01c91c2642d80572f6211ac2a3864916926492382c4ed088e162ca4d98e6861b41c41868e588887216c907430da0ee404c24f8db7135e23c4033803b01160564046829f054626b48bc8447069e110c3d6830c8e0706fc380c0f52a3613aa37fc15b31ed1be6a6181d68def58bcd47931e8a2f125c033803d29ea5df4046851708bd1bbe38f869e8d4306542a384950d411b4624b957b00925e82364c15b1f450efe287852f0d450e5e1df839720e23b0436886c88dab48949ba46c9814e189427685150dde132caae90510d92469cbd886d529b21a0c2a3853b135a15b44e6973d0b8a1bce0da90408ddf1eec39384ed2096015c33c94ed333211bc8d382f910a2151c24a9041036a3d0a1cbc3bf20e20e5c76046ed8f8e66621cbc3970da3412c366d3d120e90e5e83a86cd092a127c1cb8e6e8d9b189427684470a2a53644d689ab135e2734478904b1cb241e402b867900ce46142378f7f0a8e5d5c7e780e52eba50d483943bf8d9a41c476099d7077e41d2345c0d51e890efe3dd83bf01aa55ec4d68987139a26ac312958d0e4e125c368804908be117432485470ebe1a2c03699f90dbf4edc28790728da33c4403699f9276e143c81843bfaaf626b44c389cd0e4e125c28a86d50b12189482086d1036a0efa36ac57701c91b4601e80491c991b3683a86cd20e23b04abd89ab120241e406a94651e3d1b3628a8453098a125c838957b135a26ac4d78987132223c4809804908be396432480672efa023434b829d0f8e1c3a1b8c9af11e2125c2298067007a4e8c1b846c98b12162cd3290828d73151ca1c46a38a1e45fc25046a190a23d0a349c15b29e91a2e42880a70d16136433f8f011dfa06d4bb3468b8d16171c2c485910942143cbb38f088d1706d4755467fb04e4aac1be97068cc7125c03394f52efa02340ae863304fe269a313c4a326f9184e442875e8c130e6c91145fb89ca))) (q (ReplayFast.packedGroup 6 0x3ee40df90088c270ad485d958d092e18947939a6934d63f5cd1c8f86856f1d047ad42b580aa145417b80e50cf60afc15a8273046e1aec15b904b0c4a13b4223958d2af626b44d5833f120251949ec8f03037e3bea15bc2f70cf609c49ec862509da111c15b8f39303e45744818901067e26ac7f594d9037e672c24a8ce70e210ade9ec862509da111cac6957b135a0cfc7ec81bf1f11042e1b88447056e042c30986250cc63b2cb3189ab286a3b1237dc0233155198e1b882b702161bec3318ec71d924f4471846fb8c260dc415b810b1dd63b1475f858b0df655ea331c51506e20adc08597e28c270dc415b810b1dc5105e17a8c94821713b422390710c4a042c20b86630c2601ecb3189ad139a41ccb2c8707344e207a383c0d51039184e838810b082e198c30988208cc736dc4d684ed088e249c83944178e6618942238515082e1c1cb31806f0cc626aa383c7330a2a01bc06a8e72882f1ccc22385151b6e26ac20b806f0cc750d482744179b6e26bc47889ab132226b44c38625047a13b42238517124e431a085d0710216105c33188188df74ebc4d64663b44e3a143408d8d0a8e483424a9a2727b206546cf8e808c27689c7434417821641c42238515010a36dc4d584170c26532ca1a91208c27019c6db89af11e266544d5849f088e184ca1a90848c271a046c6854727b21c1c0ca8d9f1f05105e0338db7135e23c4cca80850a2a105ca659126882f127c88b86811b1a151c9ec8707032a367c7da410ba0e2198c20b8613100e0354abd810b1d19184e28a8663151e18949ec867b102e0354ac6957b135a26ac4e686fb0c2606fcd4c8e3a882f189411e84470a2a36dc4d5882b0fd650d420b90c29057111c037943521891fae24f84ed1b6e019c4d788f1332a26b44e68625047a111c17b93d90cf6065419f87eb2ece2144b2297610f521c5c5a947eb882e3f9c0df8f968cc71454331882b0fd6208606a8e8e8fd71894276844727b219ec40b80d52b1a55ec71f89ad037e0cfc72346638c4a08f43f58db7135626444d788f1135a2734312823d0a2a20ac9ec819526ba5d9c41087f7219600f4331948a9043019c6db89af11e2665433d88211f5520ae03790cc904336dc4d6862509da111c9ec833f037e3ff23f5c417218d1c1e9ec82f70d0236349069a8f0abe04ac1388707277d0ade1b882b71d8e208431287eb06e20adc28884ed088e20ac02e86811dd61eb403d96631366280c6b48e2f1d5212fc03882bf03f216acb3580a52f9e490c30d830725f920ae399851500de3afa410c371056e3b8a3f5c371056e1fac7638ec90a2a4f4407347eb86e20adc77188211d7e0dc415b8ee30a2a01bc763958d1d3a5634abd89ad1dd61fac4d580a909da0164717807112e63aa40fc993101ea5f3c019823530911fae74e84ed088e3b3cb3c8337259a1fac71648218c4a08f420b8ebe8fd71c84a5a46f980de3decbae8fc8856f0adc37c87eb0df2035472f481d89da111c7478e6900f6672c72247ebb09e13b42238515010a28c4ca489ad139a29dc3f5907d0c4a523c3248443103a3ee47c7807b33963daa40ece032eba2072221c85b1bc2110a40ec4ed088e42a403d8fde8fd71cccb8887eb217d1be637c8681344e36342a3881d1cb1207e73399cb1c85207603390710c4a36dc4d689af139a23c4bab99251037665482099cb1c063d9237cc7332e22205c28a87332e226af437c99490fd71cccb888f7b0e665c4427684472eba415403d8fc88df31cccb88904c856f0adc37c87eb100e206688985150fe71fcc982480781aa39c23f5c0850a2a1faca6590888fd7019c28880a9219642fc6db89ad135e4ebc4788591332a3fa40fd8f988df31fac312861d216a1a046c6910905ee4f64b788c950abe14e437c47eb900e1faa40bc0d51ca9201e033849f0a2202a427688070d0236342a38817221253644d689af139a23c4bab99951ff607ec7d44817893e13b417b93d9032a41c47a18851102b1f1cb224807a0a6019c24f8511015213b422382f70cf620543d487610e2e4134a6c89ad135e52d44789995100d205633d8067093e144405484ed088e148c4d689af11e26654826833f100f3f8c0fd8f7a867f27349ec8195296a164438b85c710a25d8215bc2b720fa189406a823d2aae105c4d68e8f1d12563471e975d0e42184a15bc51501aa201c30e862500de39fc28a80d5092e114c2f4823d09da00f419f87a900ce015428882f70cf61d84a8a872925a20a7415e82b7011a50ac8e488ec900f145406a8511015208f4aab89ad139a105c037867b0df6184c0fd87ab9cb6563471c46fba7b2065426a87172ec221442e387211d15184e27684471c8252d472d4417aaae26bc47889ab132226b44c38497007a1b44b29845f0a9a198a1e3c15b1d450d4e39387bb0aee0d4caeb861286e33b04064c0c906e2105c37d83c70866412c036873320e6639ccfc8903092a24848d38aed2f6215842ad805720ea3dfc336927f2612516c44a886921fa3f3c42787ab2d611f5e24f8e588867105c37d904b0efa39643eb84331e3d1f5e033849f221a1f5c40344338a26127c8399741135e23c421987a4878f105c1e3904a86a3029c1a843c7a0ee0f1c83a48078a2a0214cca84cb15da3e9a219c43300ae029c0e6856324e646942df866d261243f49d043c78a2a) (q (ReplayFast.packedGroup 6 0x69ac07f877687471ec432a845b14ee0e8a0a0c1410e811fb63d8907e8fd7606ca4943a38e3a5e44a39425f8fa641d20a0c7d32e7a05040bcc0ad08e200ac28a8453098e029c27680e51cb65c14a59952b0f525d04840904120f61c9c28985770ad20ad444d94831fa20e8ca05839305ee376432c9014828302b4238802b09da53644d68987270a52cc3f58195037e1fb472084ed29b226ac4c889ad130e24844e68625088e1644bab94b5067e171c417864908be0004001825f08fa50440bc869902811fb64c393851c911fae9ec8e488fa702b423886bd00551c16399869d8a2a11fa333ce3500de395223fc06f1e3d0ad628782b488a316a4250410b8e0a1a0493981672d6601546c685472e9e125411e8515198e0394939845308a211fcb5882dd1cb2114c276844720f21eb4ba9995332ba54a44d689ab0fea410434e89910cce2154aba89d5021651ca332c511328511fe72c8f7f01be3f3a228d0a11d0a1f4c0e38451035a3ea2228d0a11d0a445c3e985a500ce13b47d4815b332a306447788ed0cca02444c889d522de044423f80e901da0c9c34e9141032226840fb84508fa73fec7c380df80ce00e40ad80df33291c1628a807b01ca1454331c06f209501ee17b867b0fa500ae1b8802b00f63b02186c2f52d2508c628785ab280105c61b8802b2b1601ee838807b02e201b4cc884ed04621c3438e87051faa420c2d5866333964104173830c8cc718948288663346a69a2118c70d344e08c4abd904a8463689c1188517892e412a118c9ab120251dc0ee84ed088e26b4a39858913221c743829a272c0615d4118904f0a1e5002118c9ab1322580c2ba890128ee077422384ed135a51cc2c49179139a1c74382862500da6644ac685172082216c0da82e7324a08c498c4517857e19bc17987eb2a0207147c195631b420e6c28b47eb85e63d7c7e98073066e072c28796771f1a228430d468b8f32233a28bc0fb303a4e7a0b8d07100f605c428b8495093e48343f645178a2e689c345451789da53644d788f1135a111c28b871d296a56247928e5f1faa420c03399952eba3e1228bc4ed29b226bc47889ad139a1894340962f0a8e5d5cc92851700ce206a28bc6812c5e151c27694d9135a273431299250a2e1be6ce590408a2f13b4a6c89ad139a1894bab8e4282e305c424b87b5328d05c6838807b0a2e1ed422384ed29b226b4a3985890e3a52d48bc80d52b1a3c0c77d8e031d7605c228bd07109da53644d788f1135a189403d87330ed208f422385150e3a52d4ac485171caa3c648278067332a1be228bc9af11e226ac4c889ad130e145403785171c691d0628a9ae888f31be48274141828240fa18fc2e708f105c602a80a7037e03d4a0f81632a360e3c97f9579045600ca085c535134101ee276807b02160c7c0b88165222505c618f807b0216189405f85150e82432424b958d02e269a4d358fb703ba540c8034741863e01ec085851524564f640369a6b33f23f542b481bf1f625634861431f80f60c7cd13870c863f4d7c03d810b063e125c85d431fa6be01b427694d91b5669ac4d581dd120226448ae9585060e1a5c7eb831f1f0e5634829431faa02380cc0a84db09ca468c3d3410b8216446c39382f7063e42fc350c7bd1ffd0c7e036849733f2102488c42b58b521cbc25041658e4e4f64343930526e21a84bb0407b80f63c949af8f4680f701ec31284ed02ca0ad488987270aee0bdc9ec930526e23ffc2c48195092a151c3d48d26856b144c9af9a271d0a1a04b1785470c4a13b4906849529b226b44e69757135e23c4337935f00ce665415a90a1279e072c0e28f6c856b58bc2a38625014e06d42e2858909421cbc37b8fa882cb01ec18f80d50a2a059427694d9135a273431282b50aee0bdc9ec8589032a171c42895dc8da31794880431fa6be0ad628a8a8e80f701ec7a7935f1e9901ee06a807b0a2a042c18f911a82174d7c88440df92264fda03dc0df01aa01ea06fd711218101ee11e857726be0bdc74490bf0da2188ca41911880570dc4085802b00f63a547718eeb0c4a1d0203dc0df056a01ec88386250e82422a3bcce5f32923e1203dc4ed088e3d647a687ad00f61894b558f0b135a672c4e68a771e5a0ade2218cc532490ad6792806d056a1894cc88741056d198e828958d1f090ade312806d2196198c80484972b1a69a4cfc8fb903ba280489142b5a17e0adc88e40df856a037a383ce032081184eca48f8081bf037c30986250e0e1d06cd496628e0f037c30990bd2b1a3e243129a6903ba01b424b99f933221aee7ec9503210d184e06f910b216a0ade24b842281bf3d047948f192b1a3bec27687ad1c061044820402b82160dc4276802b056e037c7798eed1dea3a6498284953352536206fcee90a2a4f4406f42b786e2042c0158ee31d2a3b2c75f99a92af500ae01582b7056a422431293d9260a4dc40ca84950a8e2c1c485908b28ca3d1215bc02b220e0ad628a9a2701c900ae28a86130e0e00ac35d90c9092e05c2015c447056a0adc3a090c500563cda3a0c4ed088e125cac6957b135624044c8874100da69ac6d599f922ba561480281dd1f661de4a1e95008e8355ec4d59a991ea51c1e30990b5092e3c8403699f920f5184e838861321121aee82893d9092e56347929a6b1f0a06fc7ea4663a1963d6424b958d34d6) (ReplayFast.packedGroup 6 0x11e602294e6889745249c743a3a7b24dc434381950a8e4d8cbb043759ef64f447c2417986ea05e4056847100560cfc225834b074611e21a5c34b2e0911e607787aa889702b4238802b09da0cfc023965d01de01b483f8d7727b24204ceb81d686eb13b4056847100565364a59958d01de0dd471c80d51df50dd6ac680ef34d63d7a1a5c067332a056c47695f113220dd20bcc44b01de3e04023834b015a11c401587af02f10d2e1a5844b015a11c401584ed2f565c1432c87131c9d05e61a5844b015a11c401586bd0fda3c8484099d701aa05e21a5c44b015a11c41a5802a889702b4238802b01de13b4a6c958d135a52cc4c393851eba38dcd3580d51df10d2e1a59014885703bc7bf440980da112a19fcfa301df03bc19f8495092e2bb4825433f81de10ac9f3904b0c0e03bc21591f903ba07342d2951b28420cfc05397110e4a09ec23c8e0303f649742044479815a11c41b887b11ab21cec3a7442b88561c94303808501de1454238863f08f2652c7e444798eaa03bc21586070e4a18fc7019041039a145404280e508e2066cca584c5209e1e241c984788eab10ac30387250c7e5d044d689211f9e380cc4c90408c7f03bc238950705ba02b41b887b129b6403493986490c7d1d0638e95388e4b0214392442b8e82035478f875501de1d043038471015a01b4cfc876d0192380c2159041063e3f223b6c06d01de029c9c78d591aee26b40f08fd914ee3f247e987fd0a311d563a080d51e3e03bc3a080ad0c0e03543aa8e03208201b4cfc831f1fa6108c3fc8fd88eab11c41b887b1271e1cec4d58fbd34763c323a0c60701de541c0e68053014e1c9472a8aed0ac649cc6b9876d1cc6144c2df874104d6653c98b474188e202b428a975906e11c9619f87408c0f0cfc83b4479b142339223ac7170a3110ae576809f06d1102630385e2867f03bc0e693d908120cfc1a8900c867f03bc19f840908f211d4215950705ba019c4a682a5007613b43d3447986a2414223ac0ef039a014ccf1904127b20854a8382dd014e02b423880d506e20d448068f191f921134ce49055120615644909899209d10ae1a88e54881303bc0e693d9014e02b4276847106e211d4a59952b2e821024215447581de07349ec8471015a0dc405384090e9e01b4cfc8d770857405c2ac901a88134e1432c804913125fdc4d795570c3a21e48e8907286ef1564839433f81de07349ec8471015a1af406440ef815a11c40778141893a00aa077c33f01aa03bc12f84710a2a1f4c0a0837708561fb470193070c9241fc72d904105ce18fa1bbc33f01aa03bc12f837720fe4054a6d8e5a86ef1f4c0a0851508e24c1c32480ef04be5cf480a8e5b2082019ccd188ef126a0b7c03c433f81de0cfc7a04141881203be19f81410fa613b428a847104be0ddc23a8e030856410423c94d9135a273453b86bb01aa03ba35dc6250ee103be27694d9135626444d689cd1c0641040da86251cc255d4bbe869901de3f5cbae9331284a4212077c921139a06d42238591296a5d5cb0f98990b8e1c943fb853301de45b223cce03208213b42098f2688eb03fc27684471e3211d482987b1271e26b482985150e3a2d4ca5a847888eb13b422393d905ee06540df80d51f92395431294d90b2254ac4d68da90f7a41521bbc25f067e05043e984ed06ee11d435d80d50c4a3c34b2a8f268d7713b428a8471260e192431294d9135a26bc4e68a7711e21aec16e9787039641043aa90190ee31ec415b47558132281473046bb935a29dc3b886bb203111d63da847520190dde12f833f02821f4c3bb877d2e7a029c276851508e24c1ca6c89ad12421d540df904106ee39247de952b20363814c4c901686ef13b4a6c89af11e226b44e686250a2a11c45028e412eae151c1bb475589da11c4a6c89af11e226ac4c889ad1242145498386712e7a014c05380bd01ca1d543ad9041036a1fd403399a32a565df480d86970a2615dc3d0940b108e44a4066944f0a862a623fac4710fea398cb45869b0f5e34923fac5130aee3814a0588471cba513cc4c85ad1c811e9e11694c88eef1ed427694d9135e23c426dd00d140a3952215d3d905ee1a1c9829371260e0284ba4433f867e41c2204c14120990cfe0a0840904be1c343bb806d1aee0cfc3d8938f1ab26ac4a9781e9135a07742ba8697139a29dc039842b1c06189415b904088570c1c03699f934d63f24c0a81bf01ea368495e8163214e431c26d84e506c210ac3d3433f80da67e46d59a6b067d1dde12f840900da67e46d59a6b09da0cfc31281dd01fe59543bb433f83ba0cfa3b8c9ad135e29dc4788a051cc21aee3d8916688eb3954a6d9052881301b412f8d7733f236acd3581dd0d761024839434ba70a6a8c1a54141828241c21d1c0d51e410d2e0368d77270a196423a907b069642020a0c25f09da111ca6c89ad130e0e8c0a0426d83960cdc04e813082831dc428a814104d91dc6036825f028203fc27694d91b5669accfc89ad03ba261c9c2877709da380c8208413067f1dc47eb4141828202b4276844708e200ac31294d9135a261c9c287f5100e4f6417b80d5032a06fc7818591067e36a4324845f00021ef46bb8f28900f13b4a6c89ad130e4e1437787f589da53644d5899100da36acd3599f9190a07743fa93d9037e1aec2048fd28feb01b46d581dd33f2)))) (q (q (ReplayFast.packedGroup 6 0x5a6c846849d09da189428e89ab1322580c2ba890100da030c0ee98e70461044e06f800f0a2a11c43e9825f022635cc3f986931cc1044e0778e3909da03bca958f8702ca3e2206fc0ad08e200ac9c789ad139a29dc35d800f093a1be40bc40458b16187cb4c966e801f003c05684710281003e022831f1e420354007804504be03bc8268f810696396a007c31f008a3c8406a8057008a396c03d80450226097c14086bd3526281401d88ef012224d419f815b2212092c8208325323a003c06f428181de184a089d02f008b011418f825f02260a0406a84ed29b226b44c393851e310a0608984ed29b226b44d7898711e24e1426d411381de13b408994d9135a261c06a8f0f26f63be2089c0ef09da536408986932b1a392a089ce3729663dca022c31f0efa0dfc1bb825f0d7a015c18f807b01de13b4238862529b226b44d78091126a23c45028e351cc2092c8208e39036a0c9402283a31cc60a043d7869b0016002408985472c5e1924b458683205a0d1c6e88dcb0eb2232c6e983c51b890e8e2b485771cba16b42d783a31b3d0dfe18f825f06ee1bbc077837f1c9254ac3498f7886ff13b4077807b29b226b44e6805706fe394c7198e370ad215dc0d78e510b5a16bc9ae83a3a89e4cd21bfc0ef0d263dba1bbc25f09da1894b2a831f0dde0324724434582b600e4c7b43278ad2413a18fc471015a00ac193831f00da35dc840431f864e0c7c03d9a5720fe15a483d4327863e01b403d84ed1b565364cfc81dd13562644b018471015a00ac0368d7720f215d4118856920e50c8e1259040846308c4842431f815a11c4015831f015a11c4015938f135a29dc1bb9014863f1894276965520250a0e80d96c320a90a066bb8e6283c74c3c33786811c4611ba0efc72d0c8d05f632b8df081bf0b7c124409991da58b203dcfcf013201ec1d180c92d6641040cd831f02fa066c03384ed088e03acca4999501be00e43d887ad11de23b4009809113225e14aba977d064e14cc14186390d3e27ac4e4859b09ad05f6b599041010a1ccc07784ed0a2a111c2388efb00de135c7bd85971f0605f435e952b06fe3e220bec0ef00aa029c3928f84819303bc056847101921ec4a6d99491edd02661a2807b074602b423880992d6603249c789ad14ee05f464380d505ba17d4786417dad660faa04cc099208201ec2158345074613b422385b90e3a199cc16859b0b3203541c982e7032e3ca4ba989ad135629dc8bc98cd02fa55ccaa882d903c6077c14088590c6e00143ed83d1064625aa333c73301de1454731866705ce0e4c3d687b72f5a002c6bb877182161de22dcc09900f610acbb983450e660e8c28a84710efa029c72e8667253658bc340837e813301ec1a280ad08e203249c789ad14ee0fac06a8f0d013217d21f5ce4906ef1c741718458868b01ec1d18471015a07846ac83712d660c7c820407ba0ee0d1402b807b0d7a0e8c05399e32082066c21583eb0efa03ac23899c9081224144ca958506ee6d721f5c42b068a015c1d199e32082331c03d86bd01de1454238948f0d060d1c6b983eb0e76019ccca944d11de16e480d473b8d7a11c4b4585151c92398c192869b099637221f5c51507d50d1603d80ef0a2a0d147c390530e9e011c3bb4345868a012c03d83a3014e678c820819b01aa1dc407587a70e763c623d3c0471e3e1ddece48903120a24044c389951356117cac286bf2fc91dc61d180ef014e3bec03699f91aee1eaa39dd9c90812241482789950ab2321482a463f8cb25fda263cf7b1ede0124bde86591f125fdc3bb434580f603bc1a287a71f0d0d161d1807b068a5acc02a80ef014e14549ec82f701ca1cec3b890410a2a1af423884c71caa011c1c9863f32aa398c34d97971bb61924c5093a68c7f156431f98f11cb91cee1d1807b068a5acc820819b01de029c7bd8e39007a0e4c39d952b2fd61eae7c487778ab23e0a1a2c0ef068a1ddc3d3d053069639823bbc0ef068a0e8c053876d0ee30d2ca2687b90ab241523b6ce551c92011cbde86591cc65fdc2ac8e5c868b3dec71c83451edd01ee03d8471015a0dc402a83a301de331c7c39089344e1a04742846f0a8e037a03dc5150eda1d3c3be8471015a0dc41d180ef00f63e1472f80df0fa2151ca42476d874611c405683712d66410407799c9120624840f0819b1efe03ac1c981768eab00f4134474f951e3c9a392c10b0d024a6c237463f8e4e47942bb46138f62184c72d45fba4fe1282225c2b519390e8e83881798856097c0bc83a31fae1ec49c789ab13221a4c72080d51e0601b46d599f9190a54fcd58958503ba3f4c7ec83070aea1a5c28785fb33dd0e8e27684470b225364349874f135a51cc73041799f9e112c276844702f20e8c4d694d882f310ac0bc87250c0f1a4c72a43a38b222734a5a87170745112e7e7825f085613b422385910c0e18fc22590188c7f1d3c02280eb0b2218fa389c7b10f5e423231fc4ed088e18fc2258e608c0f10ac12f87130c0e1d3ed35877c8c0f181c724869380721894349473b80ce13b4491892511e226544d8808d2efa1b2c28f4607814e13b4223862529b269ac4d689af139a2484a5a88f12eae516c38b8a050a8e39743038e348e2710ac075825f02f2403402287130e4b69ac3da4713a01a395431fc2a52f51181eb17851129021282262c8112c5d) (q (ReplayFast.packedGroup 6 0x97c9f1868726e24c1424a9079019200ac00784ed0e4e104c3938515081a16942e88f610905097e12f907888ef4dc42b3855f27821a1c2f7425f80560324276847720821c9c9b88547260a125434398a303622a1c241885104be3c842478f8088ef1c9c0159305092a032427682f51ffe1ea4ad789ad11ee11da247d37100e2144c05487270d0e013c29795050f7a286411b98ab1ffe138c08f827489071d7c3b287a905ba472a23bc7270d0e0bd43b2885126e24c1402793530a8e125412f8ae910de3bfc2b6853b0aed11d68208497019213b417298a31525105e33d841688e7412c0f1c1e320ee05f624b817d0191078e82581e3019111460648a7f008600ac27692f92f764d040ca81ab036219242a38f811cea4102226c565285910ce007999c8857158c87e94bf27510db632a836c822702a402e81128853158c2df8d388847597c1e8441385ea63aa206c57701c50fae2d7950487b31c9c3de879c87a31ef43ec43a38152044a1bfc5912ba90dde2cf99de86e30064b0443538e5611421a7c729311d09de13b9b1d19ad0d2e0f6876e867f14fc2bf402b80560322141c9ad14ee37c2140c2dd1b5100ae80984ed00561274020952720e20a0c276802b093a010414080170ab266e416e8a8d0653188c839432785ba66e2140c02b05020c7e3d79078850700ac24e99b320ed0a0601584ed093a64d212fc1b31e8508c6324893683d334fca3b418f91ea5ada088c325036e0442015c0c90056404a0b2c49708ed00ae0b2802b031e078e53f9070831f125c0bec87908e5059601584971436114c00785150e9e4734c5a402b801e00ac76040b1ab125f52015c02b20f2404c0b280b100821f5c2768179b14614744d6817191ee53dc8384165a02602c40b2904b0d9a41da0b2c48f20e102c68098165209641d43eb98b120ee53bc1708041016223e447887a51cb105b6a7483d882cb412c809804105c202c447e907513f64f44b278c8920ed050643388ce827b64f43af410b8c4a06ccabe40ef902615b2015c02b0192042c8259013001e41d40a0835320ee04f40778e58827b54d447c88f111ea264447e88e305de01043b484ed093e019c9ce957501160a8c14f813d069d050602084ed088e41c40a08e5927a241dc0d994f711fa23d447b88e3135a17c4839822d0e3a500cc2a8965071e0c1c2c898051f9d0506276849f29fd03be02884bf01dd042e0158f1e81df144c054846908d615843368e2281bf21cc3af407ba2b63dfa015d075019200ac06f904b27a241dc03684ed202654d447a890113220314a3b830703ba41cc28787c11136285c3cf807b0d2e120c30d40df819200ac82593d1202641dca9a88f51202639a064c00f1d8101ee2d393092c9d00ae28a800f017e0382007c00f092e412c007849d093e02b423890751cb2689c1b8400f8056037c007807b038e03bc05380ad08e2032408593d906e2131c3b6834b289a4152085c1650193037c007807b038e169407780ad0a2a11c402b80c90e664f64cf999e30652158482086bd02ce132c1a3948f021606b439d815b1829042e7c48e39325e3dba064c471001e01ec0e380df0a2a050406496b3208206b408586bd0e261f3c2658cfc8217037c00780ef02166d7c3bc40c98282037c056847106e20324730908d203200e4c9540c98a2a11c400780df015a0dc435e948f0c9201ec0e3978705ba03249c78e6302da26b20a0c0df001e03bc7c38f891c721eb4064952b0ee100ae06a802b1e3d037e015877d0056003c03d85a50282037c0b2c51535d2412a06fc02b001e01ec2d280df028315dc78f40df801e145407280df014e015c28a84710227144c1e681e30995037e007807b0b4a029c28a81c701ca144c250872d2f0e00ac238843305fa1af4a479337022500ae007807b038e03bc05380ad08e201b4015873327b2050406f870d0096063ccf1832905ba41042638d770505037e0a0800f00f6071c01593d90e6602b4238978705ba0ca4d2b9901210e113480b402ba0ee003c03d81c70e1a012c05e82dd00da05bc2d984ed088e67e4015938f0f6226b4d5881e90d3229dc38e94730e8e1d1441885350b3900ae007870d00da67e403d81c701be5acc2d280ef028205940b89a270c5652bc01585e082e3108c84541658846421a0a0c00f00f6071c2d284710dda18ac21440df81be41da089d4372ef5037e007870d08e202b41b8807b038e012c05e82dd00da03bc05384ed271e1ec46bb99f9135a29dc08980df30ce05f48064113801e1c3423880ad06e201b43d8938f135a29dccfc8d7700f6012c053817d2036405c28c929b0e2e2c5a06fcf6f1f123e0c23a84588187178c015c80b31fa51a2007d071015a11c40a0800f01be03bc05684ed08e205e406180d500565364abf89ab1202264477d80ef31ce5a6c7c38f830ad23e22061c179001e037c06184ed29b226ac48087b509da02fcc73806d20a60314193981e801f003c0568471005612740bc84ed08261be206fc0c301de02b4276847102e2189424e851d01be55fca598e3881bf181c0778f7a8027040400940c3815a11c406f81130056127400781790efa127427686250a3a26ac48089ad139a672c077806d018607740b2868726e20bdc982840d01421394395939f04e2064c409839f06aa0d0a0b2c49d09da189428e89ab1322) (ReplayFast.packedGroup 6 0x5cfc4d6898730ca404a31bc4db01c6412c053804b0c6e18e625992388c6f1c9c053930d2ab201dcba184b30a7614cc3524613809218fa2fac1b30082189427780af2afa549c47e89390be9181e026832c8beb0b84c9045ef809a17ba2f8c0290c8917bea20832c8b7f556403b974309661a946968539058916e616897828b3b0d5c220446d8a9e11b49e9459b809257ac3134599a0b669ac7e545838f7a1c9c986850b07c61d7c4338413882616c429f989a8a87200c41445358c1a124a299cd2d058b46fccbd82c506b2160228bc61f0b164a9cb3744e38866433a26dc43320b1132e39393a91c0a132a26bd01120d6460482444cb8b4e11bcb1e875e898f16942bb446dae42172a204c4f900da11b2001c409233e000c9b9449f912a233224eca190045123e98d84838a5e541223ac72326d511ce15a86a288db07841fc44518e4e1ef43b04433801e419220cc4990a6d0f8ebe383e2882716c4322854300650f8ec6585b10fc21a421d1c0f701ea16c21bad8cb09410cb605580f500650c36d0e87a080270bdc00942d18156514425042cd854a4062160c23700b202a401198ab04ea160c08d811f0fd5078e8b4825082fb327c64d86d3194104960928e5682e719140b6c03302cb150c07e413b913618b430b4125a0d60a9480841138da215da080da172c5d03261ad91dd243d00ae39393d90f7a577443399d70ec259c42d681d680271a1c8be400f80260494007802b0a2a11c4ca581e2802703240b28101006e04ec0898101005604940b686811efe220c0094113805604940f1800f0a2a11c40898f1e82db05b40b280670192127c9c6416d8192059408082e929723e9a09dc13b304904062768165093e03240b6813b255200dc08098ef0a3905b6092800f00561454238816d329605cc0be422b8b7e363a0b9c16d02e6049401593e320e105b60b6907682fb05cc884416d805604940be868126e205b40f1c17320e105f60f18165019208acc99817c84bf1c4c844422b824a003c160802a83c7097c16681e2802703240b2803700ce127c015812500ba13b4223968315e2147cc00829d135a26bc16e827311e208ac00942cd805619bc0b987bb20e20cb478f42c18a2a64fa12fc02b024a003c28a993f20ed078e015812502e60174007851508e241c41d18f4682fb05947dd952b1f6d05ce0b2849f09da53fc06440138026022a09dc0c900ce127c015823d09da23d447c88f7132223c44d6964b22a2147c365921a820303248ea92a9006e019c24f84ed088e26b44d589af12022644478915d28ee55d48a8808b04fa04ec20c837305a20b344b488d90a6a05cc08094d2824b412c0648165093e00ac11e84ed03c6621c092870503c505960078e58824b62d490d812508d902568d6801a801f02540078d1b0055025604a800f0d7a059406482e9316a412a04ac02b001e346c12f400f812a4104219800e812b059406483750125003e007801702fa032401580950366066416083e31f9d0b060279267061a3c8204ac02b02fa003c2098165309a628c0b280c909da1144290400f82ca0324239800f2082024c0d888f72c3626b49c79050801f11cc03681650582414424e8d59001e0254cfc81dd03c20654010904f1b423f22239c1650e6603242768515081a4e3cc4389ad1e3223dc03880950126410204ac16509da0324c43801702fa00ac027800f0366066482692cf1f91003e0b284ed0192621c3d8849d001e02548e5440da0a201bc792430d80e203d4c55840c82fb05f406481ab1efd05f60be802b1a360c32219c0bf08650c360b2830d01921146cbc89ac86eb23dc4d6830da71e41d20bed04b02fa0b060b280c909da621c17498b482fb0b040be80c903563e4a160c0c904be586c825425fa09605f63828165a0ee00ac0b282bf02fa19ec186904106ea4f8c160904a82cb00ac0be837527c614542388165093a48aa0b2c165208200ac0be837527c6097c06484ed058241443d78d7700020b94c0042c181920b941604165805605f41ba93e301920594825437582fa097c064802b09da0dd498293d1092a114424187af1aee0004c008687260a0b9482080a106191146263837582fa0dd428b8451005619ec15f830d019206c48204451805619ec15f830d019213b4228904d20820b94a7e80b288a300ac33d82bf061a11d21bac375092e11ca1bac0c906ea11440d9904c88a303242288483836641f2228c25f0f5e11421bac25f091e414424780c92ade23dc83e89ad2af505f624180c902fa0dd40d5802b260a12549b88687019258dc3d494e927010dd6015817d260a12549b8868708a6120c12f80c909da0dd43d78d7729d200046fd93a682fb120c0be904a8907120c0648f7f037241c2241c483098f4f4412f9075091f032424e8d772a62000497a4483a096032424b950d15ed11de00d957688e7127485c425f88e6097c83b44138ac62bb404f95fa83bf08dc0ef440db0be5414bef425f84be41e4015868707a210340649041082606f48384413a0e21c9c01593710a8e4c1424a80c91b3e104c3d48fff05ba02cc36f88f488271c9c0159305092a032427691cb05ba1a82206c72700564c1424a93710d0e013c17a84131ffe4d4c3d495af13562404a3b81dd08ee0324007856d0a7614f42068195031a485cc05440d819258dc7bf425f8056))) (q (q (ReplayFast.packedGroup 6 0x1c9cbd280a727aa0f7c84c8125058e133485883151f9900ee0f999d703e6040c26380b91cf607ccceb80b92022131c07280df007607cc02b833903e601f405393d50a160f8c31888470a5e170201dc173017242642638125067200ea0b9c33901be07cc029826881bf05cc0f980a727aa02e484c84c703761ef406f41bb8b5604940dd803ba0d2115c824803b094e43dc7cf9823045a0b7c19283ec88af08b416f84d68173136c0f980a70172142c9ea85a108ae155c1e8445783e6675c22b84c71c92115c81984a903e6029c39380b92f4a156482090171f7a160eba095e53131115e2638e5903e6675c22b44cb8b42168c2dc445783e6029c9ea80b90b42168c2dc81f3014e1c9c05c97a5007615641e899b90c920b7422b82a51bbe41047e4904f298224cc8ac989888af4144cdc82dd07a21924053855908ad0f76426839e867307cc05393d50b4e0ad428587270f7a226c19c879d00ae513c35786f70995040e1ee863902050f7605393d500fa160c1ee40b9a02607ccceb80b88cef38e4a2d8e408cdf056c0309a028ccf41747be97731f9519168418f852ee63f5205cc4330172416219cc7bd067102e626380b91cb1040e05393d50a161c9c92087bb020518e605393d50b5a16bc39387bb244a19ba31bc0490cb2128cbec4627a3465bec1cf45c18e4e1ef450c92928b07029c9ea85ad0b5e1c9c3dd92252a2a1d7c05393d501761ef43938638837706fc0dd4413854a41d218ac3931ab902e605c8173898e0392081c6a907ba0a5418640b983e6029c28580b900ae040c0b987bd099505ce05c81f3014e142c0818e050bca4f5403e86f70d5e574430583d8820707cc05c805700fa040c05393d507c6104c0b98d410eb6075cbc3417383e6029c9ea810300fa015c1f1850b0a5e211c39390030f4605cc18a8359088218c4469441383e6040c05c86310f7a029c02b850b27aa01f41f1852f108e1f74c6583dd0e4e123c801879d0ec61914244961708c623348ce93b887c7142c20940b98f7a07cc05393d5020601f41ee8339014e4f5403e83dd07c609a405c951487bb142c3548f670926211c6af433983e6029c9ea850b098e1c9c44d83d90d5e11cc439875f100623343008cfa84d301f4053858282071ef4081423980a606fc05e41bb80fa142c1ee85ad0b5e16ac1d18053279a2a64a209972820707cc06f8727014e4f542d685af0b5605bc26382690472192491282c70672189c4048811101e1d8c95582dd02061a040dd84a9209a13346b685c11ac5189e19c81f3014e4f5411c97dd0c76029c9ea85ab0a161c9c2d6830d0beb0d7c2c0989a867307cc05393d50b5e1c9c2d68239244a192406f82690b5617d44048811101e1d8c95582dd08ae1bcc19c45f583e6131c05393d50b5e16b411c922501be0f766b797dc867342440d68f94847307cc06f82690e4e029c9ea875f0472199a0ddd093217e06ec7cc42398e4e07cc3af8195014e18dc9ea40df8a161c9c05393d50b5a015c168846f0ebe202c06f856d047206fc31342698a161c9c0f980a727aa16b42d785ab02de162426383390ec2600c324922510122144bee863b0f420c1c6b783dd04d2040c6988f2086731c9c0f980a727aa16b42d5816f098e0b7419c86770c9217d4962867f0d5e5f74408880f2556040c05d8681192241041928f7a8d030a9482841039bbe0a94081467f8a160c341af8ed13135040e6ef8103352519de19c81f30e4e029c9ea866f8ebe199e11c863f90e65f72081cf250206420a11cc50b0d5e191c11c830c867307cc05393d50e4e02ec19c86398eba18de43986278a165f7450c86af0c8e49743d0802d019e062a19cc1f3014e4f5416e87270b56131c3af86490bea115c82685ab0c92115ccb085ab0c92115c01d8d6f2fba204440792ab209e5dac4d689350c4e0a94baa83388c4f424ccc98f9888af00ec2528ddf2fee045a1eec72705a216b4bee92250c761e84183845709e601840628903120a273447899a321860f7485f44579e623cd479984a91b3a0f72134c03b094a117c4c5919110a2115c1ee85470a9e19fc7d882691e0117d633b866b0b7f5f749ea448f891e1d7a06fc2d101be5f722dcd44f07a1166e39384a12bae0f420f9c4c701cd07c6030802e82071294222803b00c2187cbb594e5135a26bc08181f103e6261c478965308be56b42a482a3053e08fca6a4339b34612a419c44c7a0ca131c8094247b136091a263c59b01aa166c26384db1d8216e4aac80a900825b942df865920e916fe9e397f724ce06642ac8fd28b73166c26d80a90b7e16e482545bf8b7e412a2dcc0510c71131e2cd8433098e16e402490592ab23b042fa8d01215623e44c48627220d17d602494f711f2262431390748b731c9c26c859b0a261c9c26d95590b724144263904f209a17d475f4613a0be4f44856455583c2155405d8d368b37419478f863709b6038c053804b2ab2166ccf185590c26550c7ea90832082066c311919f13565b94b00461389b6166caa180e3014e156402599e30c6e1c9c9868589094613cc82086131fa6405c0f0819b30ca261448091592b25184e2519741135a26ac4c398651f7a066c8cf459b89b6166caac90748b3718dc30984a309e618fcc51859b202918fe2519a6b2e7e2ae47de46138c6e15a4251863f20f6184c80a463f8946) (ReplayFast.packedGroup 6 0xac605584a0855f55fc7cd425fb09e097a137c19d081109ae2d0843c84d302ac18142538ce60d3a11ac0ab3555081e3358cf483f70174a6241f389de17aa0d4c4f113fd05b602c8cc28137073c04d41658e6647320aac4e50ea503de684968e81df02ac0fd40df85161e7a013c433004e4162050d09d1b3e426204fc381035102761b8811f01dd01d646787df105100ee251851e804f00ec013809d0f76142c39386a9243e3d9c33d924130ae22a445288ab0f2201d415e92e90af6462204ec0270f761c9c01d867b0ebd009e92a803b004e1c9c211930c8057638c06f40278076009c17a99d480536c742c04027804e00ec07b80a727aa0bdc015803b014e0bdc05095dd0a1601dc9ea852f013a59c412e80290a7e027c352414186aa20a207bc0f7004e03943de803b0d0e029c9ea82f70a161c9c3b1852f2ce214fc67d40f7804e00ec050c2f708a1009e3de8026813b01dc0278033079e4f52013c09d0e4e142cc71925901ee00ec013868523de039c03b804f0d0e1924c2b8ea503b60fa422080e302820aec1c2826f014a1254050839d04d218c4102923102aa22ac3ce8485190241ca0aac1db1d4a0de4466879929460abc84940a18076038c342985704a65f749f981f3093d027607b80e700ee00ec013868530ae02841a18359013a005c2a9816527a902863de850b01ce01dc01d804f004e1a1439380e301520c54050968d0d4a044c8ce803b30ae05b443382b12ce1028601d80e3015203dc0ed8ea5004e1a14c2b872701421d741e091c1077e0ecc31890993096081a050c0f701ce009c050872701c60c5401d81db1d4a013c342985702da20a41ac8141300609bc0f9931d040e040c134984b21310506027868530ae096c04e8140822701dc02780a50d4a095c0a9986081ef1ef401d802701ce01dc089804f04ba0554433967101ee005c019415584d654f2014c077009e1a1434380f7026614ecb4085d7091a00a4050826e822700ec08980270d0a615c04e81d882271ef401380e700761a1c08996771f1a00ec0aa872706c20c5407141138a1600ec02786850d0e096ca53809f01c65a34b0b80a9022612220b6c8d7090e233a0a0c0a900fa05b42bb40e18206410205cc019308d027605585be804f02e4013803b30ae142c39387bd046a038443988671582039c0278077013a027c13a968d0d4a1fa401482b081c3142c3de80e700ee027cb468d2d0d4a0524070814084a71ef41e2803a846b496450c80e28283234c46b889d250903860a487bd310663943458cf28173009c0ed87bd046a058401d98570a161c9c4398867017201dc050968d0d4a038c15d83150fd215ec8a340b982c2142c3938235004e00ecc2b80e11b6a6c7403e925d074237dc0a08fff05920dec1c083b3213202e41c484cd19b633f46578cf9247633fa0a0c0a90282094a11ac7bd004e00ec19e937f00ee013c052849502c20f146fb823519ce0f2211ac03b067a142c393816110e6615c43387e9009e0f148e080271bee01dc052849526fe09d40148235261a11cc29f83df114a22f445d88290f460d5418b80cf1566320466e984b21dd0f7e6fb83c982fa3fe47d39107213e172485c43c5b0ae0f0628583a18e4e21cc43397dd0c4e49ea19ec0e102c202a4285852f0e4e4c3401d9857067a21cc266918b26e10cf6054850b0a5e1c9c986803b00fa615c352853f27050ce6cda8032862b142c1de984283e71c9c3188cf31136033c0f941618f7a54720a0c1650aed04960fb912c804f1ef4013407382824e0c467402781ce142c393802700ee0ef41e24027807601cc3939857024a0cf419a811b025604843af925d00b2076401380e325be506a092c03b00b2039c03b807303b202ac07a8607264604940b0818327a906ee0dd9a8b1bc906ee0dd83c1076a37520ddcdbf075e370a0b0c1d901ea4dfc285872730ae254c313941b10161d7a06fd003062e1e8a03ac8d7112a4e0a039c50b0e4e01cc1de984301c501ce071803b00e6039c19a80df005a03cc1b0942f30c21ac403a40df815200ec03983350882142c0b093f900b2615c00e932303761d9c06f80cf279650ac95a8cf32b72081e18a904082c3142c393985726e2123c3af855f02c2081c3d142c9b63a0ce4164415580ee01640aa40738e4e142c03983bd06aa0d6c1ae803b074201dc1e2d12d01c50ef6218842d0f450e8602c82c904ea00b4cc34339a28e0e820b1c8d702c3202c8ec407380e65e0c07340738076016403980e700ee61840aac0f32cfe0584bf4815480e7142c01d805904ea00b411a80590672058c0394339afd20d840b1c16301cd02e619c80b9094639921bcc3c9197a32a46554339817239a20bec17d06721b84c5443399a561b5c68f431599d232cc1d58cf684d31c9c014847283e7142c3ce84850c3506ee02c932300e70d849fc967f091a01cc26641038206364c6de8dc70762375a0b9c1730376373c1de8dee83770f2c1e28dc282e736446d383c11b310496b13967524ad040e21a9a411b25037e07a80ab067a0cd4bee951b28d24fe42a98766817312942549092807702e427181f3014e142c01d859b03e600ec05393d50b461c9cbd280df2e7a0be40e8888531d6040c1d2810306aa107c8eb840682071014201837923ad037e06f81f30076029c26593d481bf02e426381f30076)) (q (ReplayFast.packedGroup 6 0x127e2d58702882313c43d68410875f3334a6b8db880c706bc03142298b1668c2032c2df1992503c1d7932480c7056c3128ccd095226b44d789b5012223c4498945d230a023c8b082290aa200240328063054e103c8b2978488ef0cdc0e5826d08ed125e19b8f8d31ba546cb3b97e906c1123e3e0801a88e7142425c968d00ee17ba22bc5ab33d1049e25980770922049cba144398dfa5e0a0decb5709aa06f2112c90b31b5069e2c881a72b1e55c20dbc4ef0449043619281b7021910ce9e69355025d0a06140890287d713b424b97792edd0c7e18f9074867312349f083388743013c271438380a24f4425997432f0601dc341856d0a72121c26f848c858b0d7c162422589e63d52104d4a50165080e053848e826b070c104401b803641da058c25b2c5d01167bf945b1f9d006e022822500ae029c05890650af601f41c180b120e60114112820320ca15ec06a801b026a41d43d8966d135a248433b822b9efe24ac7e74135816201141129073040641942bd80d50036059c28684ef0b66015c05381c70b4a5ac425082dd0e2e41d43d8966d302626b44d586530c9629dc3a385bf183629cc4b285950b263dfc0d697648037143403e80d500ae07342b19273234a08ac24993130c761a34a1b8811311204c400d81352c2657b4c4a913d08ad0e0e25891a7296210ca101c0b1008a08948399065309618c42bd80d50792080c83842639c06015c05381bf01ea4cc4c5583eb09d5080e27782031cb21704a6c89ad139a59648208e0303e5080e0b385bf309a3182058c045044a41cc0588f1f20ca03940f586230af65d0cbc1943f0c92080cbc3826305ba55642f54203838e02ec2ec85dd040634dc6a2873f1a8d098e13185a2816341c407283830c6241cc2c5984b0162011411283a1093e5d0cbc1880f0966015c0538077296218c4243847320f10e862c5800f014e3c6c035904107420394ce581c5201e5e1c38e82e3346227d44d589cb08b25d0482f84952c9e6934bd881150a8e1dac7be43a18b323f2c24a99912f62002435c4383844a011483990671e3a18842c5806b03d642641c190570c620e847e68203033a15548cf8d450e7e56021d0cf1d01ca672c80885a305c655646b5906e8707111c3034225a09641cc022822520ca188c26d806f20e23c7c0f5838329ca39621c1c4450c46135c1c183a12ab23f3c83c85972b310e8627796e70f2e3f521c1c04b0c465ac416e90752ab20e0c83c986d34a90e0eaac804b0706138a112c66320e6136c2d9863120ca412c78f861f0b160e8405884d720f241d4aac8e5880d713f4310858b2cb201ac4e58719346101ae0f5858b2cb206d44e589d312022694d18893127ea01a406385fd0e360894035955b083610e2303c1eb09ea162ca3b9473120517aed2a90788b933c9484593292065170625490748a831d047e743a1894a11142c584ef2bd10986b2a900c83e7404cb2a9074809b0e2c82540459d82039c83981f320ca0134071857b074212cc0288261309a011483840b18f5a1502026c62309de003c07180a900de01c482380b10a4201144d6904d11ee2ba4a9a8f7b201a013496785b982ea3f22058c06f0f6216e4d7b40458366188c27797772afa011439c80b08aaf41d424fd55920f107ce83981f30aae419424f80e68b7f39642dec15b1efd127e82085bd0af60e8624f80e307660e822dec00f1d7e411c04988f7135a59b4d5e87b10b73556482845a3af0612cc02899c30572137c31d8b908af7003c82c45579d824194820855720e1135e27787b109ad07ce83990651d8267b417490ab11fa27ec27798870086003c222905920ea556425c907932fa07ccaa890130d2e192415f870e8aaf0ba42ab4565a0fa556484045578b16187c0de4409881226b22a0cbdb2b31030e0e385a50186544a1c1d6b3038e09ecc1d816906aa385c413838330424db492e88ce89c70afc6bc4209a57a546cc31820885a7343416944d7b31e66221f6c48b2b560fb2212c8d7084a2332159c53f0a8206420f8c4fd03e1098e05380572e8612cc24391c300ee5e1c12d8263056600cccbd8ad30b0e4a0c24844cbaf4a1cb428585a5014e5acc987946d1c4609aa263c563045512febc394a12c5d127eba1855b0966470c40784e701c602a4a3641f1806e07c2159d7432f0612cc15940b1800e02c2247c1bf2fba1cf2243c0770a7a14e4c8a803288e71fa4285927f112a14bc01588d2865f2b4c93a8134837b06f4b39832e88db1f84d10422ba61e58bc33a90fd00ae029c0e691a5274208aa22bc8cf19c248c221ec58b036618843ea4433b2da12c43c044318e165b2438a442d8e3a5d32211d5cf059e0292205d27f1c49102600588dc880b469cbd899b10c764cda159d31700ee203c35282b300ee46fccda826732f50e862598051015205ac28683a13361100e8df966a87e315942ae85bc87db2b4cc1843e389621aa42859a0d10c90f7e25891a72f62585c33683cf8d1e0aa21e4c50d096201f42b986a732da015c3c043c5aab2421a1e0c87d077f0fc446b43b3897e0144130da2904c10e869f0848886f7221c8db868908dd0de6152901a86e31a0c3af42e585ca5be21a7c4ff28850d0e0ce840b28664e1a19ec1b32b06464c2364315b53265c2181c0432c810bd669984a0859302b407142bd804e41e215dc3dd073a) (ReplayFast.packedGroup 6 0x7631280071306170428a80270ed2143403e80bf0b6618c400e81670b7e29a401484930c721ea43c7878d00c6312c63289af083623c4047827d11260c44a968955106a291caad4029800e260c2e08625003a059c28a85b30c6216fc62c958b00ae009c03e80a915a612140198c5f005205442c087e10a7258bc236825704ba096c6168c4d2f0e30f403a8645040a1b3c1aa882918c501d6ce5818120820ec46294029803a059c28a85b30c6218942df80071306170462c848518be02a403e958b00ae2b4c019850d2462610c6118313016201d432280b9074e0bcc0738c4d01f6118c29c802904e103ee11e962f18b6095c3ff8c2d0d9e0a9c3658c6306563184463895918ae25ec97240e7adb2154c12a8c6318ba1b6c61640b98b6641040eb81b5182d01d6ce58074816308ecd46810080eb2b4c82082bb0316064c6298a450b5a30f42c083ab07d2315a00ec5150b6618c4ac580570c4a001c4c180270a1a01f405480b100ea585cc4d95d1092603ec918801d0396380c2f880330b7662540c39ad72c2602e42008483026102e6701833b023e1a34b17401d80ae16cc8208a7b036a047400e81330176050c1029ad71b6a584c0dd80b901cd050ed8e814502964cac1384133afd26b5c66e401d803a046c0a1811f097d047653d80570be20bf401985bb2f0e046cd6b84a9037503ee28a80270f1e006a03ac0b100ae01f40548ad3006601d43068151261a08142c0872f0e5a0d6cb09855f0dee08ec12e813280eb02a403e805715a600cc286923130860c4c2f88e0320820e7403a942f0882052400e832f0376039e099852f2499007600e85532f0e04acb1740759c060d6426d833500ea160492c81730fc2292a058c50d00fa04941348263048e015c0df80bd024a02a42aa91a5065e0d640a885670986605203ac05715a61604019853901610196404931a800f001c25899b10d5a1a9cb0b850d00fa02a42d9851500ca562c02b920d234e5ec41ef82a90a5e0f242d484a12882212c019811d023e02f417e840100ea4bbc918407583fe10fcbe14065b34a039a031d66f20e5001e28a80750b821894ac5800704be1f3c0bf816720f216fc2788a730a3626ac03283a700c661ec07d4063a112018c7c3406580ca41020bfc00704be562c02b80750c4a170403290411c06072c16380bd05ba148c4d68a7702fe028438e81832116116480d41838b82189427881f282ff14543e7825f193e05fc27886250b8207cc83b417f86f2422a050c19d1fad019612f86250b82011629189ad139a29dc15b9076800f562c03a80450c4a170405090790b7e13c403283a70a3a26b44d788f102fe001c006808a82ff13c439094b501f73d7c0318fd480cb13c402b850d015216cc82081d7036a02f49ec9a670a3a58bc4d689af136a151c4e6809122f223c4498945d0b9601947b740a18c4a143405485b32e7a0ebc68182132082025c2a384e50b1206d42e29191136203ec9ec80a1058e148c28e87a909e21d7c84588bb02f903ee28680a9075e02ec29187a90ae102869ec8d11058e148c28e8c9909e21b5c84540458a2a19dc2d980752b161704c2580a10c8a41e4bfd89ad1242011483940a180ae143403e80a901f6198c0bf946327520d6c05098cb356903ee286807d015248c407d820506b60e7c050cad30b0200cc2af93710be101d6286807d0152145405081f90b8248c407380572eba5dc40b385bf33fe124c2bc86250312097c3e78c610c06060c0e280bd2ac60e6cc2483e707b61cc41ab8074830718942d99041036a060c60d8547148a58bc620863d0e6214bc4258c55077231ca0c4c62500ae092c1ba90412c5e06d42a38183960e23cc48c8103a8ba3dfa050c5150cee1454286958b00ae092c82085b3309601f405485c10c620d740da80a1020605fc213818903ee060c52285928313143402b824b00fa02a42d987a9019e291429189ad139a060c27294510691060e9d4819333fe53ea0bfd4630a1a01f4054831906ae0a5c2db410382ce16fc60b40a18b6618c402b824b0a1a01f4054923103ee07d415d867f014229140bf818300661a5424985810a7258bc9b885d70aa264342208102814302a403e850d246207dc29a80a1031200ca33fc0570cfe05fc0c1803327521a543a68493237a58ba33fc057049602f429a8751006606249d4435d80ae092c0df835c8cef1f3c00d46739b6a4a22335c82911a1198e02d872b0e5267fca82849326e22b4ca3e80328b6f124c56985b68ca72b4c2c085ad0319192e01390768c73145400d461f8a2a1ea400d4607a54a148a2f7c721194917ae9d889aa85270784149439f873e124a2c9d4512a29136e02d8ad30b0200cc3f3855f04760cd4b13439f8d6a659cc6593a886eb1a0c26d40fb86be054424986b532ce0dd2050c50d015216cc15d81912752006407d872b278260f4a27849508de151c409963d2b42028215dc39f10960aea29ac02d0d2a14d4275412f825e5a74868421386a6340c10995048ae3340c04b9a6c8aab016c8d2855f0b010d76a4c80f500fa09a402d850d0d2a124c8d2855f0b020d740fa8571031515461ac8357274913b64fb8742875f157ca0b406382b60ebc03144dba7820b42254c52f249a46ecb1743e38962469c33697b1014e21941f182b5055104de31287b1026e26b44e68a77056d))))) (q (q (q (ReplayFast.packedGroup 6 0x469c03b85150f9e10e43738bd9237e12420c0c007096666c40b580770a2a1f3c3788180830746fc5ec41818dce100c5ec4123800e0144b5b81b32b2d046625980770a1212342bc8b91014e469cbd8880f2cfa15b45ec8123023251c4bc3417fb552131a04ac2f32d6a072c19b8237012a09c20bdd9b10672466c33241738d1e15b4398853b094105562d584a082a3541cb5899b482971aa4285933b2b5616020a2c1c727b208520a1cea30a9e3b8a073c9a501cd04de16f979e8257128ca5e9194823b16940e1870082070e4c0f0817b1206537c005800925b20b62068c39303c20342080c1dd0351039e2c598972e710346390830f2aa6240c4909179325205da05bc2ed318501d628480e6800f396428a800735d235ccac58515004e040c0808075001e001c01e84a510f2034408e87a92682151cc1a86670a2a009c0818101000e129403a958b01a204743d4851f135a261c3e3864530ca02dc9ec8fbd1ede24ac80b40b7800e01d4081958b023a1f1c28a802708a6133405b983c823b14540138101023a151cb298989135e0ca4b07411d90f2047443c803d094a63ec2f393810c3a1924cd6411d807a129408e864908be26244d7960f0c3a177c05d9802823b02ec3b340d1ab1614540138103020201d400384a508a6014cb9e80d1208204ac08e87c732e904ae007905d0b063f2a08ec1cd10f2029c01e84a508a61454286811d09424e0432495d708be26244d7960f0c3a179c1f8863b191d047e2d281c305ea0e42081c51501ca001c03a958b0f1204742df84a510f25214a578547032a594c4c5898f122e23cc081411d839a1d5ca83411b8a2a0af203ac0070a2a6ba48388515023a001c095984b01ca129428a80270202583c4d6898726f626ac03a8f83353204da03ac4a5007a145401381012c1e26b44c3845d0a8e26bc47889ab001e014cb9e9041023e08e4c1381bf01ea4aac03a82f72d3a017ca4b8341065a1f84a20912b0926046a08fc515004e0404b0789ad135606d40a1811f1fa5050e4908515004e040422294b50e420e4cbf590868257001c09584a5026504e600782ae826f55fc7c44133aafe3dfa095c515023a001c0728515004e62944a88515004e41e4b9e9041094a5fd208fda991fb104760038ec120e2129428a811d00de636478f411d8a2a009c252895129fd046e8319a9920b9040627884ef210d03f622285eb2f2903ce7a886691e2901d60299762808b06540ce94991d5900a6170822d26ce42aa003ce59209635ccac58029000e15ec02284cb0a2601d4263822b20e501d698780a9337e15e41b540458a2a009c83b898320ea53748094029ab1635cc003857b0052331c28a996d0cee41dc0148cc732da097c2e0878935521c5c2df90792d664104ba989ad135e29dc04888f10c56548c2a38f7f035a5172014c57b00ae01140798265058e41dccf1835100ea16fc0b3907920ea41042e09013054a00a46148623064a3e0a079c0450f1241dc3158154808b015c28a8733008a099433b4045a0f21454079873304be1f3c16380450b7e059c619907501f70a9480940f38f12015c03e80a9096249a48d397b13362585c336855b28820aa42be8033107e00b407e4007800e41c2073d1c5091902e60f08d6a8163542423c40a1b0de0312031c2b5075e018a03ac3470ac21312022caed24e6541c24a864905ba409a016c1c7295d00a63d796a31b710076311910e800f39642bd904b1ae6001c4c18515004e1704312958b005216fc00e81dd005a41dc83a87b10a4626bc4da88f1126236e480993cf032a088a016c02d2081007601485bf2b16001c00e85e500ae18944c185c10a2a009c28680a90b6648c4016904120ee41d43d88523135e23c4022808f05e60a7403a85a70af214c430d4075a62e259a022d231062601f40b385e50bd2015c4c1850d01520b1c0588033008a124c3ca878f0f32136498696fd0b4e03f409c8c55186631d461284152de60a9c1509302808b48c418998450afa15e4cda836109c2071419980bd2ac60f6c412838c805b41d409b90768053562c003801d0bca611402b89830a2a009c286807d075e5d7403184050052574424986f72a0a1fa43249313286e204402281fd005a072c1d284011c4204c2016c515004e00b2022c07d0a1a124cae8989b308a145401380a924621e3c3cc823b006603cc4678361087e00b682090770e3a01d2014c00713061454ac5801d0bca0ebc03182c7004e1014bae984500ae143403e80a90afa1214022860d252a183c986946d074a1cb4d478567100650dc40880cf11a238840169627039639f414d8028808b00742be800713061454ac585e5075e018c01380a924620114a1786010c064c34a3687170e5a1e2cd4788030c9250dc467843f208201d631285c120ee216cc2684ed0a45018e6c793170ace102ca824045803a15f40038515246250bcac585e500fa5d74b7e8313075e015c31289830b82009c28680a9080a121401481cb066202f416e802d2abe3884b7f8851008a58bc324880928da162430588d50f52148c4d689cd14ee171c3a580a0808b21441d785470ace51b42c4860b11aa170c3d48606805b04b4098802d08c6159ca82927f0c8d00a631285c10a2a009c2d9904105fa5e1c254802903760e1444d88cd0f520112014c0570256046cb179a8d0065) (q (ReplayFast.packedGroup 6 0x1dca03ac075017e00b430f80070062003c0f5966d135a26ac53b89012b8e025406a80f30cbe37c2079d8b3201d035600d8007303e556482340b7805a187c27980750c4614844d58901012b07acaa94075805a41ca024c3ad078655e201dc1c1092d00c60168175006200ec28a806f20ea135c78f403ba1061454024861f0036053c32a84a3000e13ccc33803b135a261c22d854700ea427417984771f0501d6279803b135a29dc1b640498c3e616c024807520660a0cb364075809213bc30f851500de128c31184d730ee3c32024d08330b6187c28a806f0036128c0248075029e128c31284f330ee405a024c51500de03cc27998d130ce00ec00080491eee26ac13d8901041501d67a580b7207100c628a817500de00b47628ec709ae3a4a016c51500ea00b4018806f314615ec78f8509000e12e403b85730d2e1af42ab96631366280c18798688063048c01880070036035475f4031800e189400d800f208e01dc2849559097215cc82a86972cc626cc5018030805b05d401681011d825b9483a8625000e006c3d8865515b626b44e68a77130e110c22d90410266151c1368094820301d4838402d805a01d4b728515003604ac0b29033081a13cc08041658c4a1ec431b9012825741f43d898a30c6e4052016c075005a006cb73801b20a2001c09180d500363cbc31284f300360982091c01b21690406c2994d880eb01d4760800f02ea048cb5981010a2a01bc00d80071e363c34aac8669081904060538519000e321c16e800f0e2e13cc0808769000e155c82c412382ea1a742798175014e146438b8007208215ecaac907505ce04063d8812a80771ec401d40b78092571203ac16b20f202dc0ba85150036059408080752dca048c8138655081901d6053859f0a1212840038077003612e4b4686410e621f74297862b23a2177c0e6807482475b940914165816e05d428a806f001e3c6c080838b02450406b598eba816f001c05b8c8705ba03540808f1f2026197caa8816513e904062cf801b303e003c00d900d208e3c6428493291ad645e408040b78a2a05d403790411e3e1eb438c9013016e27d48cb846082eb006c825416b869a00b20b2c30f1202465ca358e6c82470c3c3d687192ea61024a9f402d9da6006e00d85150c9600b42bd800702d6006c3b485570f62048a016c515000e15ec00d802d004e0594838416b800e605c01641658966556402883cd0b4500b6003802d0af5038e0e78428805b00b428a801b01c6044e2858b910d5e01dc25986a52ab2014405391a72f620aa424382b5237e5aec0894127817e667207cc00f20ba1c741144093814e018a016c01b000e142c5c886af2ab212cc28a802700a20ae200dd079001e006c82c800727a2024c0288515096601dca1f97432f064dfc08c855b0ce26704071802d003a65ecb3e8491058a049a00ec4b300a203e400e879b02920d5c35a8126803b01dc248848d2332137c0c0401ba0b21454003809300a212cc03b943f2e865e0c2ad801d1a364c5c3e7811901c6006c016c0a70a1214bc0168338823302a4286817b3079007600380932e8614542d1816501c604642598077287e0144211817521420bf405e85dd0bb205ac30f801d030e36946e683cb1c3505d600380932e865e0c28a85a302ca038c2ad866d10e206240b5c0a709ce50fc03b84b300a214245c8848d0942510454e802d33690596bc184e7287e01dc2598051015214340b599b1076612842be94412cfa1ab454e997b336a05a495f86648233024c00384b300ee5e0c32485a32e8604640b280d5287e0144211831b05fa02f42ee8f1f0e32410418782e71b121edc6c583b505ad05960038c8703a20b746b88e6a8233001cbc197430ab612cc03b851526121924273943f00a2038c054850d02d666c41d984a1288205944228a9d34aa66d430e939481f34f84a559914812715ec8388093000e12cc028817527a260f400384b323861a0c33886492e86151c9bf93d10126014428a80e3014e046424387e901f206a40d6819d030506b63d4901b210e3ca4845935d1b3e512c37189d10002219c49c97af00160b7412641a9836e001c31280510a4226b44e697570306145c8434183832a06bc0da99851fc2080c7c840f9800e12cc8e186830ce20144ba193d10a2a038c05384870fd2024c08c937f01f21ea43d790831e4a219c4eb97af22f20b742e440f98c4a001cba18547012606dc29089ad139a5d5c25991c30d0619c402893d10a2a038c05384870fd204640c1864926fe06a407c875b2f0e065428b978909aa06b411c8fd2835b26cc50189ad126a405c7918f83035a3f4a0d4c1a9032a06d4cc290408353172c689885101765eba0c1c093331505d6049851502ea024c0d4411989665ec48d3807717221234b3e81828127024c83b8007096601dc284848d0af2046428a838334be038c0548352835b0c3c1dd8785213a2224304418186ae161a049c09303021ccc0d4c51501c606260c3801a82470ba4b5b88f7135a189429084cf09a2048a0c0c00702326674049c7330a2a024c0bac1810035024e4a8800701aa41e40c48ec33146598c4d688f701262ba48208f812cf205d47e841898f5a1c6400384b333621a5c06a80770c4a598c4d689b311ee280c3c183072f9e19940ee818924ce65aa0c4d2f31d51061e00384b32f62) (ReplayFast.packedGroup 6 0x13fc2df8f7f1cb2018418780b08123049c04890132a0e0b7405c8fce8123006c048813503a23dfc72c8fcf01d6065c9298d430a8e4b0483941359efe39647e7904124f224441a740919f7e3dd472681e1069e056c0759253032e240c4838d430a8e0244490892f20625e140bb822125820ea4c354123aa0e09eca0f951b0c5247441f392ba8163048c0628a5703ba02c44814123838e35ac09182dd071e5ac400c94f2825710842ce412389fe1c84187822d33ca031a025c12b1e3e41d4093804b00aa412c09181c72d624f6416e8e5925f641da091d6b32096048ca8382dd05ee396425381348247412c72c8f7f02463f3a08ec27b0a06047209ad041026a39047eb803d235104d683b84ff0e3201ba072c12701c9012e83a81270ed2006c02581351cb24164a268f7e826b4c3cb5981cd06d22bb42b19613233a14ac29492c124b24dba095cf1f024e41d409590130267412c3aa8e5882571da409380e5009641d48098e59325e4162093c0db0035048e253944482434f4406e411f8a0215ccd0780152c85046e187917734a1042e28084af23b601740af96430cea14e42c0835f0d6a56aa082c62f2d5d040e4849a088203169409a40fd89765e0414c968f0c521b9cd164007800e478207cc00734f103ce00395ba81cf001c84c40d5800e3fba068c007095902de00384aa812b001c7ce4075800e43d2039c007219d01c60038e7a809b1c6427f830f05ce0e4cc7080c4809714040538bc100ae057c2579643101e4f842ad81530b0218a40169a4f12e218f4b59931728be225c43481c72d5a288480f866a803b5a3c92497432f0659f431d801d32f500c6b48969a805b14242cf84a08053685c1e74025800e43b200dc00720c9003e76f8007805a046c03a8175009a001c012857b0972585c2ba800f09e2628c00d802920e21114ac180e711e900a603a800f02ea010c27880b68037003c003804d314601d40ba8043004a15ec25c99b10d5a1a9cb0b850d00e21454278802d004e41cc2be857900362854d17942b2f6648c497798493262499cabe87a900e6208c3f493c110ce16a4427401ba0e6003c003804d314601d40ba8043004a15ec25c99b10d5a145403880ad09e200b4013801b2a1a41c47bf810b034e1c843d48fcf067a19940fc9849060e115c01496dc801f013400380250af612e4b0b857533621a5c03a800f0a1a05d402199370c46111401680a909e23f3c2d288790942047c38b8f7f03562ba4abe88fd11ea280c4d28965012a00a43c390130be6013c01884e2801f01d40078007009a02a40568025005a41cc82c8511097266c4b0b86a70d5a15f42bc85450096001c01282bf005a1f1c41190b2812b0c1c3ba85ff2461012e01680250f8e21e431596f132de0414a574025809613c400d96e702ea009403a804302f101d60039817009900960ba801b2dce13c428a802d004e0094760804320ea0c7cbca9801135a0b74ca096e8804b00943be8006809b3c7c012c04b017e145416480751d82009401680950cf6001c15f82f704e24f64027804d09c60df4090954502d25f2c0a4959c809b00b401293d905ee0344007801b009a416c09c82390b310346012802d012a19ec00382bf04e21af4007804f0c26138caa2881480eb00940168007009e01d4760409582ea025409390752f2a26ac48089ad22f21ebc25184f300361c8418780fd2aa639b42c481e10016000416d9341071e5434a0f8fce812b001c012804f005a049c03ad3d905ee321cb588195208203447e7404990f60efa012c04b012a01240ba844500ea00948394095812a035203ac07520e10356024801700ea1ea4279802d000e0354760857b00ee142425c83532b3a15cc2be85790d4e5bc491287e905ba0be4411887320820edc3af889f084a1c5c0398605083e41c40da81031f9e11cc156956281ab01243d79074812b13cc04a40498092012e08d802c809313cc03a804b0092010c05bc10b20e10126025807509e6006c024804102164132025c075202613cc016800731463b04290804b135a45e48388fdd08c20c8c7e7407589e601d404ac5ef202501d6003901300ea3b04016804b33c6410409b907280eb404c0ba802d000e167c03a8ec1014e012c2bd80770a1212e4ace84a10ae615e49e0944110fe00cc0a880bb295d01d6bde907480df066c081402da0ee14540ba806f005a3c7a035c0ab259d00b601680bf015a6672024c01b204100c60ab99f6805b05ac016851508fe03ca016c4f300ea00b430f800702d600c435e800f01aa0124c258521135a273404a8101016e55642b2806b304641047018f88816f13cc016861f0092612c29089ab001e03e482d409589e6612c29089ab1202025483d8fdd1fa61044ce5909c8093003c03a802d0c3e001c0b5804b00625acc82080b70202188c0f599892cda002c4d689b522f224c409184e302ae089c0248222824700b40188515091e418a080c3c520b903560078007006200b430f801b209e411c0f5966d2ab226acab0905480eb040403a802d0c3e1454003816b0062006cc25814f01aa03cc222806f07d63c8478d858b2ab256647944101805a00c40b5861f00ea006c0038515029e188c06a810101e601bc1f59a9736890406003816b00961ecc28a802d0036053c30f871901e6197cc0940f380361ed400340d58036))) (q (ReplayFast.packedGroup 6 0xc1c454816483d301b40f48e81054e39fa0f4c06d004e036c0a1cee502866abc771404780da13e402380270a0a1c9c05f816b1e0e07a40cf93ec83d302fc01385050e4e05ac7839477120624840f780a702ea1284721858903d107be772945b1d5d079e480861d004e141439381eb295a031c183858902ca1284055920714e1064e2a7898513964c540f785ca81036accc83407fa09641dc7bf807f053241d44a484a7131e23ccc83407f80361f0c35e807f0a1e17a414c80bf050a153c0f390590d5245ac25a9a112cc2122c01080810c021e7c0c982b9a4a63f3a142c01b053201fc3e186bd050a416425a9a4f20e10a162f481e78ed2126c27c803d02b6641ca7888ef11da079c4c389011322117c22e915d251a26a4326828480ff01fc7bf42b7894e17e203fc07f20e50266d0c809880ff01fc14c866f20e101fe03f8f7e838f02140cbc0bf01b901fe839829900fe01848ad407f85320adc00d8f7f20e63b0482c803d017e5da437f8903094e248483a945b1f9e071c03f40eb81d6065c6a142b785323dfc839803d09361bfa159d15b1d010a6614c8e5883d303ac0cb81e103d10a6682582991efd0ab627e81eb0c42162c6c094ac85330a6482c82ad003641dc0d593f1055e41d426099d2855f01b48ad9072855b0a5400d42a78a9e6aba150c65927a50a6672c904b20ee006caac8299054216cc7bf90752a1a06ac32a935a854312dc8e79070853702b4ccd42998036396414ac0db1d810a0eba2932e84fb029c28c411f8d52047a137d47932bd09b6a829a1284d71c9c28280a72752015c0a784af1782590c91c82d100560992103c7c5040d0816282805b040a341439788952809081e282889b0c5a081a130c7c30a0a1aa425a848b0f3a56ac9bb4255aab20372064c25504d609f4064425584d609ba0ecc93705ba09520b5c0ab0b4a12820a0c4b727c20982086c26903b100ae01385050e4e029c250814f06a2632cd0d80530056698444a83a32a0a1bdcbd8826d03da568a015c727004e14140a78351021a686c05384a1095e684c696855f0b622254433816b062e0504015427d814e009c282859a84df009c2828727014e12840a781cd0b4217d418686af10da0fc42f3402b8056233a136c79d0f420c3444a829505220e8c019426b8c5e009a134c14f0e4e11441fe875e84bb1f2c43c862f0bc60974a7542678e4e009c28280a70942053c2cf83f704cb14ec12b42638e4e009c28280a70942053c2ea80bb2a790326264815080a3009c282814f0e4e0e0c12680512f0212f46568eb90fca502c06481510a7622dc45484a12a7a0bec1d2801f08461002125c20f1812092c63d417f804e1414316817f037603720bfc0272c7e18b444d826310f621cc393814f01ba226c3168505197e69840bf87e711aa20a41ac8a212565098e01385050e4e053c3ce875f11a6233437583850a85096612c84a084c35dd4244968e84bf3ae425e85332ee909762f185e72b9a14ec2b7425b804e12dc8e7420d8b4a02ac250844d0419095eb1e83710ad9084639380270156141425085af0ad2053c07a81bf0c4e084212ac64908a1031e27e814f1202269406385fd060e22240b54211b02a0ef4108424daf023ae4341856c835b06cc0d64173b42e05ca125c157043e086200ec0fd0039091e3e2862d089505fe28283e9203e1f1444d862d33a6185430b853f35764cb208ec50502fd028608e81bf01422a8a110c0a7342a0f8c1104219984634f410c8c82832748bcb8a8192846b02ec61b422b8c521fc2113c5050a52342cbd842258b4a1284396813904d649fa03fc505096a052c99d807f0566637c32941ff8a0a16940e180f52842546c275839b0c5e07fa089c1132ab2670a110c50500ae2f04257964308da203c99b946d319618ec0df823522560fb210ac52f0301084e1c9826e84171cbc396950508dd081ec6a934f09ca265c1128616840b016c25d8d052a6611a2101c50f093d07fe2d280ab1ec668020fec2e9278907de074816c83eb0ad4a8241f384ce02920e8d55901ed06b68f380b282931f2415f83a121660524c7241458b6606cc9d6411584720514b9e80db0142140c0d640a181ea06fc02981150866584cbcd80a0839718a4b5980c283771304a9d41b781ee007409140fd80a25dd407e8028835b5cf424f41a98a0603ba0aac50302a906962a392c0831b0c3c624415380ae5d1c0538bc10a0212bcb21815f27c2157c0a980970b0102860df80f5031a0f74c0a40058166454cb99400189fe0c3ca1482e9000a0004050419b861e50a417480052dae5ada014c4af2c8600a42354031892a00c20c4d31723b5020e05580830659061e9fd923c830752d448194de82475d44091810a830301741bd4115837e04520bdc4ff0bdd05e62c8834282ef0694172411f895e047a0a2d73d028905d606d80268027004c01340b181620f620b5c0b1293d05a60588f6682cb34a40134151adda009a0a7c7bf004d051e38e84748273158471141158156045209bc20722e504d602e83cc813b14f404e4083828e020a091d75100ba12bc0af964323b615e4344856c823713fc08d4111a44a45ca086c6830ace4c6a05cc2eb2a9e23f447c8939122a04446c287350082043205ac2f1016902c6282802681233b04093801b0122071c2d2812320261da418d8167038e) (q (ReplayFast.packedGroup 6 0x2fc003856902fd001e00390768007001c00f8027005e014c0a780430006011c05f808300c201fc7839267269255bc27e88f511f23fdc882890122b223c40608307248244349cd84a72062022c0ab81a480ff000c39380070c9602ac9ea826120e6053c001850b2ed20594480807f220d020e001850b1d02059473f40539d0a443c0f89108805f001c325801f008e07fc013802f11ea24040299a5d20e5014e7fb97691c85009e00180070c965dd42ba84b7003e142c83b907334ba51bc7e7954320e1007e003801f00a6009c3258ec1014e0ad483b8e5920ea1c9c0a78d350eaa050c8094053800e192c0018047017e009c76090771cb241cc05381152e7a03240f580612ed213f49ea8fcf208241c448189070b1206741fc8621139a24bc97b85c6804f0a54325401f800e000c00f864b0d5241dcb308168803f000c32584b5267615d48b5801f002a5564023814b0a7214fc8d293d51dd23a1488781cd354e4422003c01b004e014c003907505d228b424a99d2800f009c003907334ba3f3a003c01b004e010c222804703fe41cc27e800680a7009c0568003017e0952013c01b052a3b040138fcf1cb201840018047037241cc029907502662524809898d130a380c4719159048a4102029c4b533a5009e00d82951d82011c02980030a1607fc0df9071017a0b740df80f500a6396438e802720e616aca8180ef283e04bc809838f0a8e08b4a4e947a804f13f4d52813c800f41cc838858b04dd000e00d80830006001c013905900da13e402380b321763f8c0f0824329be42d448199cf124245e40bb908e804f001c041802720b102ce021809ba7de3f3a013d26b0321001e001856920ee41640418047003607fc00185ab000e42d4013908f10b60bc48478083008e006c0ff90b50366000c2b480ab031e5adc0ee88fd2f9a25d41c783d3086a091a003c04703fe011c2d58043004e01b427c904103620bc405a93ed11fa23d447d81dd12ea24044c891912f9a03141c7907110b60f4c10b8d0f037a172c00384552b09009ec6e81dd05d2063a001c0b3010602fc0138f0702ea51dc48188f70006499cab78178800702fc7839477120623dc023802f217642dc7f18199064e000a017d6192ade42ac7fd81b105ba053c04d8fda804f02cc041801b0a0a011c0ff8027215a437486c90d7029e0592013c0ab003614140bc8043005e1c9c0a780270942125424c85890b5e16b40a8861d0222059418186d52219044688298c1278a0b740884179a17642dc85a819f02f100be03684f9221e00bc88440b3817e02cc7838083032205d60ba90ac832313e4a3b890311ee60cc2dc418f841251dc0d98903278642d2059c083008e006c0ff818f208206c417880b311ea23ec480919120e607acb2c947721ad063e023801b03fe020c0c890590366111c27c81a70b120ba4a3c818e834f01b427c8733015a63740ee820927da010cd034191a16a44140fe90d6810706ec041801b20ee4164cf38206810702fc023801b03763b04041822b209641648388fcf088a13e403681a68107014c0538505037e03d42d580ef02aa080c06d80bd03221cb41f0812d347e08ec04140a180a6036c05041bb83763b040e3801b008e02fc83b905920e20454b9e8fcf03b3084c82041c78036011c05f80db019241da0ddd05920963b040dd806d09f241cc83893f50e3a242c09e41bba096416405f804704f641cc03681b9888a15020d3c71d03050596222816480ff129c03f41a5815a06cc57b854703ee63ca0cfc14f2175064e056819682f318840bc4027804e141439381a482f306cc03684f9088e07ac2c593f5050208220b2d971134a24046d187170559050eb389a1e827b111499340c7ae7a014c11c82f7042102662c584fd28f260e48204047a096011c7bf407f91ea26140ec91d4808f01fc04c804700c204f42b4819f004e14140a78727018e005c2508165271904f603f8047013215a409e814282cb009c3938495094e126c0a8861d02ca09847fc8179220d059686b81791fd9050ea8682b8827b15a40a780270e4e09f4d278eaf092a511204ccf7f00fe009c28287270132050c0c991050a9e06e409e81650b120ac47fb4193832641c20a1c047013201fc01385050e4e05ac83991571f9d0266023806100fe009c2828727034e050c05384a1004e1c9c0ad8099037609840e39105056e44320e3c03d0cde62fc37f41bba1b219bc86b41a780fe009c0e3826304b902660138505029e1c9c04c4047808e3dfa0d2cd23276e0b744c2823108a1064e2c5813d8a9e14dc09e959082cb069c57b813d8c3a12540a840c7815a693c24a8db115ee074c0d2404780fe011c2b48027018e04f406d8e7f1c860784cf3891e827b15a405f817e818f01fc2b48727017e09f40bf404780fe011c0b280c7004e053c28281bb015a1c9c57481ab11ea23ec8c88193220a43642a793d3197e192430e813c8327269448080270a0a053c39381e7055a32fc86b40c7829e1c9c7408e7f03d618840d7858b018e064a0ddc0db1dca3b8c76d84b705050596023807f004e1414393816b02ca06ec7409a5d1c8506ee03f80270a0a1c9c0b5825b02eb4364d2e8fec82cb396403f817504b63b6a023c07f00da011c0f482b300da009c282814f0e4e456c574910511ea10649e98901221a19248ae81bb0ebe) (ReplayFast.packedGroup 6 0xe001904b004e0144018800f002641da018c01b2ea241d42d9812320f2416401d8031260900ee00d85b30246416483c975120ea00ec83b402780360144ce580a7017e06fc06d93d900e6010c0aa97512662151c013800f021641e4820907334b24162013d0a11d0a443c0da80268007114c00d8051339602fc021806d0005010ece581a90141000e22985b30ad602fc001831b088a006c02880a720f241dca869041061e026442d90731b66140c021815480db02fc229800300a2006c18d85b3022a036c2b5816720f2543472c85bd0319014e093805180023b02027c0610235004603084450e42060a006c04f001a13fc008804f8b221c6427f8183196e002449498f280230044a044043a4da01da01dc30f02065192000c0010325007602d805334bd000600d80011f9e0074229800320f213fcb0c81e12f2623d2000c01d08a6000c83c8051000216ac653998d2976404c82082dd00750006839807120b201b400e8453000641e427f80510002010c05f81eb009e4f149fa93ed20e20b7448281b1020211344ca90410aba5e8c09b907480e30074229800320f2014400080430a0208340279070800300742298003000241e200ec01d00e202ac05940bb912a6982059d0730036412c7bf9079002e003cd319076815701c400e90730036412c7bf9249002e41c4d31819b20ed01c600e85e90536412c7bf8eb92492151c03840a59f56003c7d4407389ba13943804051803a3dfa027d4f700a223d201fd2c729ed00760568197007e0a6c07f9775096e013c00e801f2ab203dcba1838302a214e4314825e803b01cc027829b007e03fc00e90792026329c8254073809e00fc14d80ff20f201cc05280ab01fa457c81040ab81fa42d2052c04f014a05ec81740a595d223fc47a84450d7a013c01f829b2eea15d404284710a6e4f4c0688999133a02940599035196e193432d80aa8167153c22284ff0ca2198405589650e3e27240768448815716342c789a0814b00fc14d8e270f9218746c1833c80e741e402780a520e201cc1509012814b03fc14d803f0156029485a40ab870606da052c29b007e41e402797750aea140425b80ff052651bc05980a5217244340558ff8816740847df9031015709040db40a5809e00fc14d80ff1a0e029407b90ba814b0e0c82540778a5e1cc2027c077016a013c83c4077809e0a6c01f84b7260a01e2027c03f053603fc00080a500ee1da40278501002e0502052c4b702925dd203bd68f096e5dd4280857d00ee0e8415f87c931ca42ca03bc769009e01dc0529771002e0ce2052c72932ce44ccc7f80a48137026c63586dd1869026e36c86e5185d0256889944d21b901464d2890109fe02ca01fc051012a00fc83c905920e25494a7b4001800241da028c00f20ee007c04a80ff015a02fc090809b03aa007c0288196813702fc14d801f0a0a02b439380ff015612842d6824d01b9025614d803f012a141405d872702d6026c82c40bb812a02d60079076812b02ec00b80b50536140c83c9059209601b4000809520ee404c1bb937081770abc82c40b595d223d4480905908a6000ca329078816718842c581eb04521deca56409589fe0c3c8bb93b48127003c3254083888a32da040d079029e41da03fc00f20f101ee257905880f3007c83c4073a2be40ca002c2e9000901be478891528b901a68098e5920b2345483a4041a026104c72c402f8b9a5ec2007c00f015a02fc06e800f005e02b439991cd00361c7400f81d12f0219248098041045a54d4a6888fd11ea27ec49c88e312021d24127933d05b2416441983b506ce0c2c18484f903460e64034890c80af0a94812402f805e064c007402f80de007c01797810d1219d4007801f1d72151c02b8071002e07d2038d07133fa41ca02bc01f1d7212f42b685392eea674c02b406f801e02b405f80dd005e003c00f8eb90ab65e043249249097a4c3c174871d00de693c3d4874509c227f4b66995680df007c75c855b249212f4bc0805d00ae5dd403b8ad32256005c0f94057a0e601ec036905880a7157c234402f8536003e007801b1d82014c06d8e59003e404c171822d00c21ccc02b9075291200bc82c85bf095e674c1104057803e396483880610e3a015c25d929107c63414bd8861d20b219f4384844709f20e5c8208183060e3f3c1029a4d038a3dfc2df856d035e061c29e9a3680a7007c06d80a72026396411682e3044e01849489075291200bc82c9a150b7d00be1718657054a078c03c400f801e006c760871d003e141406d8e59005e41cc02980ef0126380c7e781d920b1014e72c80a70b661ccc00f81671efe16fc0d78c931f9e672c10a904110b60b9c62280bb183d00be114866f13963dfcb2c8706801f007c03f800f00de00bc24a84af097a143c8388e5900a63dfc82c859f010100be00f807f0a1e00ba037c00f00fe18a4838400f80fe143c399801f001e009438e80a72d664c3c0739aa9044a0b9c04a80d5192601bc03884f9022601ca03fc01f003601fc04184bd00a5020e00f8aed20e101fe00f801b00fe125425e804680ff007c282802f80ba00ba029c01f1d82047483840479efe41cc1a28e58805f11ac23486751d8241c40538138804f0184a25401f8006412a003c0ab27aa16b42d780f5029e1c9c02c98572ce25f743af880d31d1000e001801f015a)))) (q (q (ReplayFast.packedGroup 6 0x31c43608c688043008404c404f8c5a013a062c05b018714a423540c18a52119a027c04f2f02396494899d301863634b17931b058e059c06281d513f241d47bf80fb0182302c64b8cd13355031600b804f25820a1c2ac81d307fa0fec8e690751efe03ec6138d4f02123542061d9d3095e4a4423280738002005c28387c5113601cc06680cf0c2e1854272814d3665030683a82c70a5605f205fd48d251102f688d8ef3087a4482043cc8d195e021c60640bba8c646f205bc28f0dea2b2a05ac3592825009e01b80268157000428988950e5e1e8a03bd2eb29f101d603281da809301d40248c310dae319a03acc6d18661b1463440498d7e1b2c6174025800216bc03a40218d7e1b4c637401f8002005c00d8511003e09741bb92c0803f000400d8629003e01240fc80ab272a07248d18df9301200840a6887f00ee19940548c79050e009429589bd11ad0126000801b0c52007c04281d3110a0a1c3e59a4f092a02d4a8b80cb016e46bc024876708c63b04b70904a816f000400b851106ae0ddccb397c4816b000400b88850a22384c3b383c106ee26f2059cd7b20e902ae000862d298502a6000807d00ee66c2053d6f51d763b22027c001009e006a052c00101b23962050c24b041e086410d821d1841026663386c718d502564008828812700dca7b88fb125e23e447888fd127227ec47a81b305de0254005808901160a8c21d897d12f225ec4cd890f0132088c09f809310a6163c9ac4093a9ee23d44cd81b301260bbc269858d11b208bc11f89c910ae671a04cc719016e43942c7858d0b6a1d2432e864e8017002c04c82a306ca092204cd62b087502561b7815928a9024e87280b68123129c01b94f703665fb2041c4bb00b611a203fd1b725ae235a03cd8cb01764b8203ac72b008901463e5862f10f20142022c0a90a0e1282008c00120961af42d9801b010a06cc24a93c70c9253e447c8989006e1174a86806d202641e42888529002201147e78695269a37b48204045808a000405480390a221af403a84c9301e124c2bc904b003614ac24a806d278e192480990791f9e094c3f4934d208222047594075800266c482c40458036000435e81b3033a00c4022807d1d5e01d403bc0a902aa67fc3324045836606bc0228ea080eb06cc018819d0152006c01c851100fa66c424985290a5615e475781f90cca00c40ce81b300ea16ac75740758d7a19cc0ca96670c2e1ca4217831905224f044398075199620141548d7a80eb06d401881b30d7a2abc0a290412ce237b2039c89b0f8a284c511879f09d21cb40a6844e80cb46dc032888680e309dc139406d894e09e2030c04b3342114202ac05508de02a40a787270ebe11442bb85af0062541407a98ab334101560a787270ebe1144018805d3341014ed21800080a35b8416e90ab0a9623e4272898904621d7a027c5070b5607e409d404dad6e464cbb3404bab7a15da023c507000100a609a8028808712bc03e805d0232476a01cc51106a500c600d802f81ae0002015c57f0b0a1f841ac8828804f5e3cbff402582564bba00fc0a90efd007691f941902ed004e2c7903e802307e48f5400d80720032007c0d90003000478f40038f9a209c38a4001800641c405f8001003a014404896b3001e004482090730036140c06d8e5900260184077804d1f9d004e02880bf00020074048801b0056003c83981cb1f9e3dfc28180131cb2511424a8394801f006c028801f000641c401385e90022003c05f827b20f25da47e7802b1216165c012904a804f014400d80db1cb1007e028801b004e0074015801f209500ae00080bf01225d44009401f80a2009c00d862f003e041422980c2804b020c008401f803601447bf8011001e036c00f8ffd01d63a1a00fc0510036036c05f80271efe000404896b31f9e41040d08e58803b01fc008c01d0056009402880db004e41dc053801f0ab205441a880108057009c83b8051014e00942928529003a007c393802f2751007601380bf003a08f4000809120f1009600e8003004a024c03a80bf047a0004048401d803a666c05f80e4803b404c0289077003a009e0019070803b4f6406d82f700aa541cb58826320f2004c3e4867b2c8a176c00e9369253900767e78e59288a3dfa009c0bf009500360ad810e8007000c83c8051001a006c053801f016a004c15a8027003a1254103402780a2006c05a85b3003e02fc1359058802702d4028800d003e02fc063802a801b0034007907700a2003400f801b0a0a014c05385b30e4e099c0a784a104ca5ec4008c495008d003683c80038006067427f8051001a014c83b8e5900c20d3ccc189031efe2484b9e97a72081000e7e78003202600443b4801b00a202fc009811502a6036cd0d90591cb264bc83a401380a639642df8f7f035e3f3c00190130ed2014405f808502ce0c6c1878c0f038a08d416f9040802341dc00190130036014406d804f1cb1000e0018fcf004e13fc02980132096004472c402780f2004e0018051003616cc013803100261da400780a51ff6324c06d8e84802716cc00d80510006009c01897510246036c0098043001a3f3a021c0511f563a1c6498ffc80771f942d4803b3632184201dc5a9108a1282018c2f727b24c1434381d70a565332013c01b00a269bc0019077001e3f3c006907880273ea488b80951d09) (q (ReplayFast.packedGroup 6 0x14acb8982cb004100d600080172f0249cc0b3801920ea000c2838c2f1866302c29584671856174c04d86c3094246bccf08c30806700dc9a890788057000400c907501ae000cbc08e5901f6476c7608023a0f201ec01b944d2e6a3dfc4c9927302e1006600080d700065e0428384bb1a0a119c00a805b0046034c6be92a3072a1f34b24861d342e585c2188823117607742a38e5900321d9c16e8ec1017206b48384023800212ec28383950002341402d84bb08ce5d440019781342e35f4011852d005644e414b9617006a514c1ac82c30e2900ae387870b0516209c1614023800235f4682805b0976119cba880032f02141ca9d9a430046201400c40238002685c05d8c8b227202fc3884019802e05ca001c02f00064a443e2802b004600cc0248019009641d417f8d531aae1b4c6aa404b802e000400c802b0006566c25787c5252201746c6804b013a41d46bd834b03da1adc396849d342d0066011802b0006566c25787c52522013cbc08e59058e6c746da86191b1a00640ef8055009a1cbca82405580020b1c0ef959b0f8a141c02287a10f3a14ec189809f02c50066000959b0f8a141c91380190fc61cb446b80450ba201e403f847b342d0126000802b0006566c25787c525225e0428382dd00920b1c6da805d00aa190c147807080ab005c163805d1b1a6c7430c8db51cb20154038828b051a02ac3d0853d0e5a07ea02ac289046e027caaa88952a0a01362de802120e9012600192910f8a00acacd84af005e008c0244033804600ac001959b095e1f140179291053a00cc024c0490c8602ca024c2dd33764732019c29d0056000cacd84af0f8a4a44bc08e59009200cc0258040806741d400b806700be0a746bd80570c8601746c6809d00650126000829d004600ac001959b095e12543e2802f2522013cbc0850700922cf402e8d8d0096027402a8065084a0132032c0170a5e06041f997be80ab005c14e8b3d1b1a017446b88d50a5e227402a853b09421e4c05940558002005c405809d2c7a1bec3f4404b8002005c6c6802b0f8a000c283930f0ab6012c46b85d10bf5012e939805d004600bc025887d24264b2a025c017000236342ad805d004600ac3e2802f0006141c4668139112a08dc18e96e304e9012672c80370092235c212804b053a010402e8d8d013a013683a8d7b0c8637f400b800103da4d941a54049853a39640268049040201541f782710081015600b852f00aa396410a806525426a4c2de89db181901561fa80748093005c72c804d0a5e00dc46a889d00920654ce688f911e2022c2de805b2636157c03281c104160962026c037009749cc2de95f28093214400b8001053a0124d49805d1b1a027483a8d7b02fa07b40d58f8105821ada024c1b302fa01348414023805e018400b80010a0e012c29787c50e4e28642bb845105ba21ec1e8802b0006566c2578495005e4a4402797811cb23634132807905a60e8c02a805f0196008c0c5829d032a028c760402b8002000cacd84af005e4a44b6c802b009621cc45291a101620184321999e8057000402780032b3612bc94896d90f8a00bc283802b24e6016c98d856723625af48d7835706aa0e14105804500f203d4bee85af025a0b040e08185060a4934070402b809e000cacd84af252200acb6c802f2f0239640b385bd0092200445291a1010e0bfc6c68801012a22f418083fd10fa0f9c2b69a4b016a0282043c271239a30f46138c3b188e17b408b4049af0239640019291005e16f4b6c87c5013246c40248271010d012600187c5252202648d8959b08ca5e0472c802f095e16f40b396d905fe09d4321804920e90266bc08e5900064a4401785bd2db21f146c682ff010f0b1c0b391cd018230e4613990b187d00d600084af2c9a46f4b0b4019851e027a001c00101ae031400080872f02000c2ec85cf0bb63634233857705fe12ec29382c70185000e000978102ce021c0ca804f03b607543e283a704d2026435e84bb2ea2341408f846705fe006400a80352e76049405b87150e1e000c46488bb19a21aacbe0891c816f151c0b38e59053a0b3c05b91cd05fe031c7748ee31dca3b6c1e384f50b16111c38e80bd133d031ece688f90b7a02f648a88f11872310c04494231bd502e6364815b087a3e9204cd781013202e41634099810e076c13487c52f020264b6c88bb017a0f9413880c3a0ea03068e681671cb216fcadf82cd184d02f60ed88c92db222ec1ff82ff017314a48ed40998f8a030406184650131021e06080b9010e016c105408781721c9c31787c52f0239640b380bd09765d4417f91cd018e1c5404388c919a222ec2038ea4818f031c05bc0b7071222bc06f82c2818f1c9c8e682ff0d7a059c3b48e590e161aac16183630b7a310c61f80c7188102f605c87270f8a14a405e40c78fde03ca05ed78102ce18bc72c91db05fe473416380871d4a66f46b288c919a222ec20340b98002151c31787c5009e5e04022853b0a52476c235805b02ce095cb1e856d10262014063841d01920b1c6b29033337a02f47db8ef319be02e46088c1d24763062064d78108d6016c063841d02ce476c3e2870b0e2a0bfc8e686ab05860e042038ea51819031e235805b23b61f14bc080c70e161c5417f91cd0d560b0c1c084071d4a5702063c2c70133359483a406180c20002010c02118da) (ReplayFast.packedGroup 6 0x84809865100c241e40029628804303a439986bd046608f420b816d2dd205bc0a388db05aa24fcb8740198006126c03b8012802f0054009801b010a000c229907509920244b1f9072802b0004838400fa9f241c2000d059003600bc0058003007a126c033800f11de264c045808d02ae05740ac8ec1053a3dfc001849b0036011c000804f23f2070c07a9073041a13d483b964b14361a5c8099859009900060018067093616cc00d80010c523f3c83981992c322bdc00b93c68003000c24d8f7f0042019c00d85b3088a006400085e10bbe1c5c0ca81cf10a22bdcab793c720821fec47e88f512ea00544e097f909022b94362827f13e625144b582ab086e5842010c0030a8e2bdc0cc8fce8033167c0018f7f00ce126c2d98fcf20e60664b0c801915ee005e00b88f48033006c0178003126e4f1c4c78195036223fc09885e7208242ac19b8386802f45643fd84f51cf25fac23e86351072503200ac7fb00ce13d4b25847d12ca18cc2ca940c801f002c7bf898711ee000c24d803d001e004cb0c956f2156594449b819503620b742a3864920826a6c6ff8fd714363ef2009c0210035003e001849b003600bc760898711ee006c01780032ade42acb28893703620b742a3864920826a6cbef91cc8017002c82c400d80360144001400b8062000c4a58ec08007412c001801a801312d401f4005862a004c27b4003805e3b04006805b0012002c0078e590006011c002854708c6157c2b18015004600d4021801735264cdc0138071020d005e00680050ac641c400780050a8e39640139073001e0034002856300061a1c03488f522b2203c2af805b08c6005401180350fd2017c00580470152018c2d493e12aca00ac54e804901d20774b2d8fce802b003400285630abe000c23185470012003c72c800b002a0104343806911ea264483a90712e6a00a40c4807920f1005600680050ac6157c00184630a8e0024005800f1cb2011c82f905b00ae0624014862d00750016006805b08d201ec0069a1300b600240078e590016000c00280410d0e01a447a899120ea41c483b973520f200542169072802b18b403940058012003c0058041001641d400186870cea1a240078e5900ce003402d8469092a00240568649008e01fc87e9041005606c438b800520f201f42ba80a7339a23f447a89fb13221204365874520ed001682081b1000a41da006cf7f001a0064006805d001e39640048043002a01ec234854702b606ac0018687006e192483080af11f201bc3718ad6802b003c72c8129008500360218009001e03ec72c4009801e396401b800b0006192400b8025002a3e1484481ab02b62ba447c88f1122a023c0448495001200342a3846900ba01148194015804a005c0078e59006e000c324803911f223c48b885bd20ee416400c80148073005c012807515d23e1a00cc00b003200e203ac00f3116396200ac2e9002a404a022c2ef0029009600186870c9253448094017801e396401b805b008601d402294f711f223ec478919122e2020c82c8025002e590c7e790730a8e1884bab4045808a41c203ac045001e396401b800b000601d48dc808311de23dca7b90152a6a41fa041c04300b6003c72c8037000645c482c807b004600d41364075808a010c02d800f1cb200dc001864900d223e4478917120e2416483b81b32c86151c013907300c6001483c40699cb200dca7b982520fd0116021800f1cb200dc0058047342a41648b8804511de41dc47b80691cb201fc82096f52b4d01160018687008e01142b186710d0643f49d0804a808b000c0239a1500ea00ac31e80450ac6002c2369437050e15fa03ac59f067d01162b18aed0006011c03a85290bbd010e00590748003011400040398086000200bc0170072000201dc0170075007600e8000805b005c0164063802e018a03fc01701c501f600b842a80f317940004075802e175a038c017012d01962bb800080bf66c40004055b2620002027d8af000101368e380008097005c2a24049a462000201fd67b000100d600b94b08067005c961402b802e1282011c07d0001005647e96d111f1002e000802f00065d4425d800f0a0e0e543e692a31afa1874011802b20e200040b38e590b7a0514760803729ee4a5c47d892f04460774207800b0052151c234801501a641cc00b803729ee23ec8c888f5028a16f433c86bd2ece214c019907905fe47346068c4103aa03e4d268531188d00ce2c590e520b1002e0009297006e53dc47d892f0446103c0ee919111ea269421a86491a1e19f433686bd08a6260ccd896170dd215d4569800b0b165d9c0f28851119e22249b685f7283613ec7ec400b806e53dc47c88f111fa24e480b908705de002c049829f04a100ae0008d7d0a0e12ec1ca802f001e3964041854720e23b04014c02720e5008e001867920ed00860178ec08033000402e84af0052585a001c00101ae3b04010800308d6016c7bf4003af0239640018019004641d2010c0212f023964001801920ea00ac019803701fe056c01a8495095e023c01f90d6806b5e040b3801920ea000c8ed8467058e685c6178c2b01361b0ca298c3102be1aca010c0012f023964001801920ea00ac0198507006a00843d4807b2efd00d69398f7e80430004bc0927302ce00ac00c9075000639640d5815b006a0b1c8ed8d8d0086))) (q (q (ReplayFast.packedGroup 4 0x129c00d802f000201b49e393db0c92002c003800d202641dcc2b806502c218fc086400d80021da400d80470019001e00587690006129c9e3864927b601b4000801b008e001c006d01320ee0204c2b87270065001e00580032ade23d48ac88fd11c6129c57b93c70c924f6c036854700060004011803d0036011c229901320ee543473a8007208200747e7400b8006129c57b85470d7a006c000847108a600440058003001a41e4839831520e100360088003094e0032008c003094e4f6c83b400b801641c4008963e8017006c0178001008e00b4143801f0e5221fca0b804a800b000c83b8a1b2025000600580010026001400a905920e2019c001849b007a1114a7c81b311ea23e447d8af7278e26444d288f1232215242a697f32c5a0dcc0ac801709ea1884048974d2ece26a431a8737105e36b413f8ce30466268c4b5888b11b2627c0784017800653e447c88f12c5a5fcc24d81b3278e2bdc2a39073053a53e447d919111fa25d40ab86490366000c229907730da582c190833720820ba442d83d507ae0e3c10f805506fe3f3a00ac00b1efd00160058f7f20b2005400d800300261ccc000802f001600f4222849b00ce006400b86bd001e06cc47e88f511f223fc57b93c711c6264447885470a921534324962d02ae0dcc0ac823311b2) (ReplayFast.packedGroup 2 0x6a003c01b0002008c003800b22d641e2005c00520e9001e00290750036000425a963f003600bc0019073062a3b02002c01b005e011c00380051d8206640d981ab1f9e41c41068f7e800b001c00184a7003600bc00080231d8200140cc81b1036606ac7e7904120e23dfc02c806a800f006c0178ec10006)) (q (ReplayFast.packedGroup 1 0x3b040018005000241c4007844520ea12d400388f50f9a002483b907925ba41cc31680528017003400980110015004e000800c8023634c00d400d814a) (ReplayFast.packedGroup 0 0x6c005802f014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43996 : (runProg 6 (evenMask 217) (s43996,get4 s43996 0) p43996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h80 h85 h88 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u16 := (R (R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2973 121),Z7385,(R u1 Z3 1)⟩,⟨(R Z771 u80 80),Z3823,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1549,Z4724,Z1549,Z1549⟩,⟨Z2409,Z5784,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z130 65),Z3202,(R (R Z7676 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u27 Z947 27),Z4124,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1789,Z5065,Z1789,Z1789⟩,⟨Z2583,(R (R Z6864 u44 44) u108 108),Z2583,Z2583⟩⟩,⟨⟨Z460,Z3382,Z7813,Z460⟩,⟨(R (R Z1145 u85 85) u88 88),Z4276,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z5158,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2688,Z7048,Z2688,Z2688⟩⟩,⟨⟨Z647,Z3619,Z647,Z647⟩,⟨(R u91 Z1425 91),Z4500,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5409,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2827,(R (R Z7232 u24 24) u88 88),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z7524 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u16 (R Z798 u8 8) 16),Z3860,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z4926,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2439 16),Z5857,(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R u72 Z186 72),Z3257,(R (R Z7715 u44 44) u108 108),(R u72 Z186 72)⟩,⟨Z999,Z4160,Z999,Z999⟩,⟨Z1828,Z5085,Z1828,Z1828⟩,⟨(R Z2618 u59 59),Z6908,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z497,Z3443,Z7843,Z497⟩,⟨Z1307,Z4328,Z1307,Z1307⟩,⟨(R (R Z2035 u8 8) u38 38),Z5181,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7112 u24 24) u88 88),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z677,Z3663,Z677,Z677⟩,⟨(R Z1496 u89 89),Z4552,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2307 101),Z5478,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2855,Z7269,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 Z3137 121),(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z894,Z3883,Z894,Z894⟩,⟨(R (R Z1653 u80 80) u88 88),Z4962,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u121 Z2525 121),(R (R Z6767 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R u128 Z3305 128),Z7756,(R (R Z321 u5 5) u8 8)⟩,⟨Z1035,Z4198,Z1035,Z1035⟩,⟨Z1863,Z5103,Z1863,Z1863⟩,⟨Z2649,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u27 Z531 27),Z3510,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1355 u89 89),Z4382,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u121 Z2106 121),Z5281,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2771,(R (R Z7152 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z703,Z3718,Z703,Z703⟩,⟨Z1513,Z4614,Z1513,Z1513⟩,⟨Z2348,Z5596,Z2348,Z2348⟩,⟨(R u128 Z2890 128),Z7314,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3181 u64 64),(R (R Z7657 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z921,Z4080,Z921,Z921⟩,⟨(R Z1737 u38 38),Z5038,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2561,(R (R Z6826 u24 24) u88 88),Z2561,Z2561⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3322,Z7784,(R (R u72 Z402 72) u88 88)⟩,⟨(R u21 Z1101 21),Z4232,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1898 101),Z5125,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2665,Z7012,Z2665,Z2665⟩⟩,⟨⟨Z593,Z3570,Z593,Z593⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4432,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2160,Z5361,Z2160,Z2160⟩,⟨(R Z2802 u102 102),Z7177,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u16 Z726 16),Z3763,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1531,Z4664,Z1531,Z1531⟩,⟨(R Z2377 u102 102),Z5677,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2933 121),Z7351,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2977 121),Z7393,(R u1 Z9 1)⟩,⟨(R Z775 u80 80),Z3828,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1553,Z4904,Z1553,Z1553⟩,⟨Z2418,Z5807,Z2418,Z2418⟩⟩,⟨⟨(R Z162 u8 8),Z3211,(R (R Z7682 u24 24) u88 88),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),Z4131,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,Z5071,Z1811,Z1811⟩,⟨Z2587,Z6870,Z2587,Z2587⟩⟩,⟨⟨Z475,Z3388,(R (R Z7820 u44 44) u108 108),Z475⟩,⟨(R u21 Z1160 21),Z4288,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1995 101),Z5163,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2693,Z7063,Z2693,Z2693⟩⟩,⟨⟨Z657,Z3635,Z657,Z657⟩,⟨(R u91 Z1429 91),Z4512,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2276,Z5418,Z2276,Z2276⟩,⟨Z2833,(R (R Z7236 u24 24) u88 88),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3102 u108 108) u123 123),Z7536,(R u65 Z29 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z3864,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z4939,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,Z5869,Z2463,Z2463⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u128 Z3293 128),Z7728,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1010 u24 24),Z4170,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1837,Z5089,Z1837,Z1837⟩,⟨Z2626,(R (R Z6920 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z501,Z3449,Z501,Z501⟩,⟨(R Z1328 u25 25),Z4344,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u72 Z2055 72),Z5185,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u101 Z2732 101),(R (R Z7116 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z681,Z3670,Z681,Z681⟩,⟨Z1501,Z4568,Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z5504,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2859,(R (R Z7275 u44 44) u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3144 121),(R (R Z7644 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z904,Z4052,Z904,Z904⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4970,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2541,(R (R Z6794 u24 24) u88 88),Z2541,Z2541⟩⟩,⟨⟨(R Z326 u5 5),(R u128 Z3309 128),Z7763,(R Z326 u5 5)⟩,⟨(R Z1040 u88 88),Z4208,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1868 u108 108),Z5108,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2653,(R (R Z6979 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u91 Z548 91),Z3519,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1363 27),Z4394,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2122,Z5305,Z2122,Z2122⟩,⟨(R Z2778 u38 38),(R (R Z7156 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z707,Z3739,Z707,Z707⟩,⟨Z1517,Z4628,Z1517,Z1517⟩,⟨(R Z2354 u38 38),Z5612,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2897,(R (R Z7333 u24 24) u88 88),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 Z3187 128),(R (R Z7662 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z926,Z4095,Z926,Z926⟩,⟨(R Z1760 u102 102),Z5043,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2567,Z6835,Z2567,Z2567⟩⟩,⟨⟨Z406,Z3339,Z7792,Z406⟩,⟨(R u21 Z1105 21),Z4242,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1903 101),Z5131,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2675,(R (R Z7019 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3577,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1397 27),Z4448,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2164 u108 108),Z5378,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2806,Z7183,Z2806,Z2806⟩⟩,⟨⟨(R u16 Z731 16),Z3784,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1536,Z4676,Z1536,Z1536⟩,⟨Z2382,Z5703,Z2382,Z2382⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7358,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2981 121),(R (R Z7504 u24 24) u88 88),(R u1 Z16 1)⟩,⟨(R u16 Z781 16),Z3833,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1560 27),Z4908,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z5813,Z2429,Z2429⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3234 u59 59) u64 64),Z7691,(R Z167 u8 8)⟩,⟨(R u91 Z973 91),Z4140,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1815,Z5075,Z1815,Z1815⟩,⟨Z2591,Z6881,Z2591,Z2591⟩⟩,⟨⟨Z482,Z3412,(R (R Z7825 u44 44) u108 108),Z482⟩,⟨(R Z1173 u24 24),Z4304,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z1999 101),Z5172,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2697,(R (R Z7088 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z669,Z3642,Z669,Z669⟩,⟨(R u21 Z1449 21),Z4526,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2285 37),Z5436,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2841,Z7246,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3111 57),(R (R Z7547 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3874,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),Z4947,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6724 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u128 Z3297 128),(R (R Z7741 u44 44) u108 108),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1014 u24 24),Z4180,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1847,Z5093,Z1847,Z1847⟩,⟨Z2639,Z6926,Z2639,Z2639⟩⟩,⟨⟨Z508,Z3475,Z508,Z508⟩,⟨Z1345,Z4360,Z1345,Z1345⟩,⟨Z2064,Z5190,Z2064,Z2064⟩,⟨(R Z2748 u85 85),Z7131,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u16 Z685 16),Z3692,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1505,Z4584,Z1505,Z1505⟩,⟨Z2325,Z5556,Z2325,Z2325⟩,⟨Z2871,Z7283,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3158,(R (R Z7648 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z909,Z4060,Z909,Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4990,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2551,Z6801,Z2551,Z2551⟩⟩,⟨⟨(R u72 Z335 72),(R u128 Z3313 128),Z7771,(R u72 Z335 72)⟩,⟨(R u21 Z1046 21),Z4216,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1880 37),Z5112,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2657,Z6986,Z2657,Z2657⟩⟩,⟨⟨(R u91 Z557 91),Z3539,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),Z4408,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2136,Z5318,Z2136,Z2136⟩,⟨Z2783,Z7163,Z2783,Z2783⟩⟩,⟨⟨Z717,Z3747,Z717,Z717⟩,⟨Z1521,Z4644,Z1521,Z1521⟩,⟨Z2361,Z5643,Z2361,Z2361⟩,⟨(R u57 Z2915 57),(R (R Z7337 u24 24) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3194,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u65 Z115 65)⟩,⟨Z931,Z4106,Z931,Z931⟩,⟨Z1765,Z5051,Z1765,Z1765⟩,⟨Z2573,Z6844,Z2573,Z2573⟩⟩,⟨⟨(R Z429 u25 25),Z3353,(R (R Z7799 u44 44) u108 108),(R Z429 u25 25)⟩,⟨Z1115,Z4250,Z1115,Z1115⟩,⟨(R u37 Z1961 37),Z5135,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2680,Z7028,Z2680,Z2680⟩⟩,⟨⟨Z621,Z3596,Z621,Z621⟩,⟨(R u27 Z1401 27),Z4464,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2168,Z5386,Z2168,Z2168⟩,⟨Z2811,Z7204,Z2811,Z2811⟩⟩,⟨⟨Z742,Z3791,Z742,Z742⟩,⟨Z1540,Z4692,Z1540,Z1540⟩,⟨Z2392,Z5757,Z2392,Z2392⟩,⟨(R u57 Z2949 57),Z7371,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3073 u44 44) u59 59) u64 64),(R (R Z7509 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u16 Z789 16),Z3841,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1570 27),Z4915,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z5841,Z2433,Z2433⟩⟩,⟨⟨(R u72 Z178 72),(R u128 Z3241 128),(R (R Z7705 u44 44) u108 108),(R u72 Z178 72)⟩,⟨(R u91 Z982 91),Z4150,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1821,Z5081,Z1821,Z1821⟩,⟨Z2597,Z6897,Z2597,Z2597⟩⟩,⟨⟨Z489,Z3420,Z7833,Z489⟩,⟨(R (R Z1196 u85 85) u88 88),Z4316,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2028,Z5177,Z2028,Z2028⟩,⟨(R u37 Z2703 37),(R (R Z7108 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u16 Z673 16),Z3653,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1470 u25 25),Z4540,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u37 Z2294 37),Z5457,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2850,Z7253,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z3123 57),Z7552,(R u1 Z37 1)⟩,⟨(R u65 Z872 65),Z3879,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1618 16),Z4953,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u57 Z2503 57),(R (R Z6752 u24 24) u88 88),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u72 Z285 72),(R u128 Z3301 128),(R (R Z7750 u44 44) u108 108),(R u72 Z285 72)⟩,⟨Z1025,Z4190,Z1025,Z1025⟩,⟨Z1854,Z5098,Z1854,Z1854⟩,⟨(R Z2645 u123 123),Z6953,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z512,Z3495,Z512,Z512⟩,⟨Z1351,Z4372,Z1351,Z1351⟩,⟨(R u121 Z2093 121),Z5216,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2762,Z7135,Z2762,Z2762⟩⟩,⟨⟨Z689,Z3708,Z689,Z689⟩,⟨Z1509,Z4600,Z1509,Z1509⟩,⟨Z2339,Z5584,Z2339,Z2339⟩,⟨(R (R Z2885 u24 24) u64 64),Z7288,(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3176,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u65 Z69 65)⟩,⟨Z914,Z4068,Z914,Z914⟩,⟨Z1732,Z5014,Z1732,Z1732⟩,⟨Z2557,(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),Z2557,Z2557⟩⟩,⟨⟨(R u72 Z386 72),Z3317,(R (R Z7777 u44 44) u108 108),(R u72 Z386 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4224,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5116,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2661,Z7001,Z2661,Z2661⟩⟩,⟨⟨(R u16 Z570 16),Z3564,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1381 91),Z4416,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2143 u44 44),Z5338,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2790,Z7168,Z2790,Z2790⟩⟩,⟨⟨(R Z721 u80 80),Z3756,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1527,Z4658,Z1527,Z1527⟩,⟨Z2368,Z5666,Z2368,Z2368⟩,⟨(R u57 Z2924 57),(R (R Z7341 u24 24) u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3198 128),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u65 Z125 65)⟩,⟨Z935,Z4112,Z935,Z935⟩,⟨Z1775,Z5061,Z1775,Z1775⟩,⟨Z2579,Z6852,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z443 65),Z3375,Z7805,(R u65 Z443 65)⟩,⟨Z1141,Z4260,Z1141,Z1141⟩,⟨(R u37 Z1971 37),Z5151,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2684,Z7039,Z2684,Z2684⟩⟩,⟨⟨(R Z640 u5 5),Z3614,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1421 91),Z4480,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2207,Z5403,Z2207,Z2207⟩,⟨Z2819,Z7213,Z2819,Z2819⟩⟩,⟨⟨Z765,Z3813,Z765,Z765⟩,⟨Z1544,Z4708,Z1544,Z1544⟩,⟨Z2404,Z5776,Z2404,Z2404⟩,⟨(R u57 Z2953 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2974 121),Z7386,(R u1 Z5 1)⟩,⟨(R Z772 u80 80),Z3824,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1550,Z4728,Z1550,Z1550⟩,⟨Z2414,Z5796,Z2414,Z2414⟩⟩,⟨⟨Z139,Z3203,(R (R Z7678 u24 24) u88 88),Z139⟩,⟨(R u27 Z951 27),Z4126,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1791,Z5066,Z1791,Z1791⟩,⟨Z2584,(R (R Z6865 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨Z463,Z3384,Z7815,Z463⟩,⟨(R Z1146 u85 85),Z4280,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1986 101),Z5159,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2689,(R (R Z7056 u24 24) u88 88),Z2689,Z2689⟩⟩,⟨⟨Z648,Z3620,Z648,Z648⟩,⟨(R u91 Z1426 91),Z4504,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5410,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2829,(R (R Z7233 u24 24) u88 88),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3089 128),Z7531,(R u65 Z26 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z3861,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z4930,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u16 Z2444 16),Z5863,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z187,(R Z3263 u123 123),Z7719,Z187⟩,⟨Z1003,Z4162,Z1003,Z1003⟩,⟨Z1830,Z5086,Z1830,Z1830⟩,⟨(R Z2619 u59 59),(R (R Z6910 u44 44) u108 108),(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨Z498,Z3445,Z7844,Z498⟩,⟨Z1319,Z4332,Z1319,Z1319⟩,⟨(R (R Z2037 u8 8) u38 38),Z5182,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7113 u24 24) u88 88),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z678,Z3665,Z678,Z678⟩,⟨(R (R Z1498 u85 85) u89 89),Z4556,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2310 101),Z5479,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2856,(R (R Z7272 u44 44) u108 108),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z3138 121),(R (R Z7639 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z896,Z3884,Z896,Z896⟩,⟨Z1659,Z4963,Z1659,Z1659⟩,⟨(R u121 Z2529 121),(R (R Z6772 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u128 Z3306 128),Z7759,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1036 u88 88),Z4202,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1865 u108 108),Z5105,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2650,(R (R Z6976 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z541 91),Z3512,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u89 89),Z4384,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u121 Z2109 121),Z5283,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2774 u38 38),(R (R Z7153 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z704,Z3719,Z704,Z704⟩,⟨Z1514,Z4616,Z1514,Z1514⟩,⟨(R Z2350 u38 38),Z5601,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z2891,Z7315,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3182 u64 64),(R (R Z7658 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z922,Z4084,Z922,Z922⟩,⟨Z1752,Z5039,Z1752,Z1752⟩,⟨Z2563,(R (R Z6827 u24 24) u88 88),Z2563,Z2563⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3326,Z7787,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u21 Z1102 21),Z4236,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),Z5127,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2666,(R (R Z7016 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z605,Z3572,Z605,Z605⟩,⟨Z1394,Z4436,Z1394,Z1394⟩,⟨Z2161,Z5373,Z2161,Z2161⟩,⟨(R Z2803 u102 102),Z7178,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u16 Z727 16),Z3775,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1533,Z4666,Z1533,Z1533⟩,⟨(R Z2379 u102 102),Z5678,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2939 121),(R (R Z7355 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2978 121),Z7395,(R u1 Z10 1)⟩,⟨Z776,Z3829,Z776,Z776⟩,⟨(R u27 Z1554 27),Z4905,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2420,Z5808,Z2420,Z2420⟩⟩,⟨⟨(R Z163 u8 8),Z3231,(R (R Z7683 u24 24) u88 88),(R Z163 u8 8)⟩,⟨(R u91 Z967 91),Z4132,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1812,Z5072,Z1812,Z1812⟩,⟨Z2588,Z6872,Z2588,Z2588⟩⟩,⟨⟨Z478,Z3390,(R (R Z7821 u44 44) u108 108),Z478⟩,⟨(R u21 Z1162 21),Z4292,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1996 101),Z5164,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2694,Z7064,Z2694,Z2694⟩⟩,⟨⟨Z665,Z3637,Z665,Z665⟩,⟨(R u91 Z1430 91),Z4516,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2278 37),Z5429,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2836,(R (R Z7241 u44 44) u108 108),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3105,(R (R Z7539 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z830,Z3866,Z830,Z830⟩,⟨(R u91 Z1592 91),Z4942,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2464 128),Z5871,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u128 Z3294 128),Z7733,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1011 u24 24),Z4172,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1839 u44 44),Z5090,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2627,Z6921,Z2627,Z2627⟩⟩,⟨⟨Z504,Z3469,Z504,Z504⟩,⟨(R Z1329 u25 25),Z4348,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u72 Z2056 72),Z5187,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u101 Z2734 101),(R (R Z7121 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u16 Z682 16),Z3689,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1502,Z4572,Z1502,Z1502⟩,⟨(R u101 Z2317 101),Z5508,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2860,(R (R Z7276 u44 44) u108 108),Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z3149 121),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u65 Z62 65)⟩,⟨Z905,Z4054,Z905,Z905⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4972,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2542,Z6796,Z2542,Z2542⟩⟩,⟨⟨(R u72 Z331 72),(R u128 Z3310 128),Z7764,(R u72 Z331 72)⟩,⟨(R Z1041 u88 88),Z4210,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u108 108),Z5109,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2654,(R (R Z6980 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u91 Z550 91),Z3521,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),Z4396,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2126,Z5308,Z2126,Z2126⟩,⟨(R Z2779 u38 38),Z7158,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z714,Z3742,Z714,Z714⟩,⟨Z1518,Z4632,Z1518,Z1518⟩,⟨(R Z2355 u38 38),Z5633,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z2899 128),(R (R Z7334 u24 24) u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3188 128),(R (R Z7663 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z927,Z4096,Z927,Z927⟩,⟨(R Z1761 u102 102),Z5044,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2568,Z6839,Z2568,Z2568⟩⟩,⟨⟨(R u1 Z411 1),Z3341,Z7794,(R u1 Z411 1)⟩,⟨Z1112,Z4244,Z1112,Z1112⟩,⟨(R (R u101 Z1904 101) u102 102),Z5132,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2676,(R (R Z7020 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3579,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1398 27),Z4452,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2165 u108 108),Z5379,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2807,Z7184,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z733 16),Z3786,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1537,Z4680,Z1537,Z1537⟩,⟨Z2385,Z5705,Z2385,Z2385⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2982 121),(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨(R u16 Z783 16),Z3835,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1564 27),Z4910,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z5814,Z2430,Z2430⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z3236 u59 59) u64 64),Z7693,(R u72 Z172 72)⟩,⟨(R u91 Z977 91),Z4142,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,Z5076,Z1817,Z1817⟩,⟨Z2592,(R (R Z6889 u24 24) u88 88),Z2592,Z2592⟩⟩,⟨⟨Z484,Z3413,(R (R Z7827 u44 44) u108 108),Z484⟩,⟨Z1193,Z4308,Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z5174,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2698,Z7089,Z2698,Z2698⟩⟩,⟨⟨Z670,Z3644,Z670,Z670⟩,⟨(R u21 Z1455 21),Z4528,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2287 37),Z5441,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2843,(R (R Z7250 u44 44) u108 108),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 Z3112 57),(R (R Z7548 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3875,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1603,Z4948,Z1603,Z1603⟩,⟨(R u57 Z2490 57),Z6734,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u128 Z3298 128),Z7744,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1015 u24 24),Z4182,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1848,Z5095,Z1848,Z1848⟩,⟨(R Z2641 u123 123),(R (R Z6947 u24 24) u88 88),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z509,Z3488,Z509,Z509⟩,⟨Z1346,Z4362,Z1346,Z1346⟩,⟨(R u57 Z2067 57),Z5191,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2753,Z7132,Z2753,Z2753⟩⟩,⟨⟨(R u16 Z686 16),Z3694,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1506,Z4588,Z1506,Z1506⟩,⟨Z2329,Z5557,Z2329,Z2329⟩,⟨(R Z2880 u64 64),Z7284,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3166,(R (R Z7649 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z910,Z4064,Z910,Z910⟩,⟨Z1712,Z4995,Z1712,Z1712⟩,⟨Z2552,Z6803,Z2552,Z2552⟩⟩,⟨⟨Z352,(R u128 Z3314 128),Z7772,Z352⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4218,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z5113,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2658,(R (R Z6994 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u91 Z558 91),Z3540,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4410,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2137,Z5321,Z2137,Z2137⟩,⟨Z2784,Z7164,Z2784,Z2784⟩⟩,⟨⟨(R Z718 u80 80),Z3749,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1524,Z4648,Z1524,Z1524⟩,⟨Z2362,Z5645,Z2362,Z2362⟩,⟨(R u57 Z2916 57),(R (R Z7338 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3195 128),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u65 Z116 65)⟩,⟨Z932,Z4107,Z932,Z932⟩,⟨Z1770,Z5052,Z1770,Z1770⟩,⟨Z2574,Z6846,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3359,(R (R Z7800 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1138,Z4252,Z1138,Z1138⟩,⟨(R u37 Z1962 37),Z5136,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2681,Z7031,Z2681,Z2681⟩⟩,⟨⟨Z622,Z3599,Z622,Z622⟩,⟨(R u27 Z1402 27),Z4468,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2169 u108 108),Z5388,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2813,Z7205,Z2813,Z2813⟩⟩,⟨⟨Z744,Z3792,Z744,Z744⟩,⟨Z1541,Z4696,Z1541,Z1541⟩,⟨Z2398,Z5772,Z2398,Z2398⟩,⟨(R u57 Z2950 57),Z7374,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3074 u59 59) u64 64),(R (R Z7510 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u16 Z790 16),Z3854,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1571 27),Z4917,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,Z5848,Z2434,Z2434⟩⟩,⟨⟨Z181,(R u128 Z3245 128),(R (R Z7712 u44 44) u108 108),Z181⟩,⟨Z985,Z4152,Z985,Z985⟩,⟨Z1822,Z5082,Z1822,Z1822⟩,⟨Z2600,Z6901,Z2600,Z2600⟩⟩,⟨⟨Z491,Z3432,Z7837,Z491⟩,⟨(R (R Z1197 u85 85) u88 88),Z4320,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2032 u38 38),Z5178,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u37 Z2708 37),(R (R Z7109 u24 24) u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u16 Z674 16),Z3654,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1483,Z4544,Z1483,Z1483⟩,⟨(R u37 Z2296 37),Z5462,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2852,(R (R Z7258 u44 44) u108 108),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z3124 57),Z7554,(R u1 Z38 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z3880,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4958,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u121 Z2516 121),Z6759,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z287 72),(R u128 Z3302 128),(R (R Z7751 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1029,Z4192,Z1029,Z1029⟩,⟨Z1856,Z5099,Z1856,Z1856⟩,⟨(R Z2646 u123 123),Z6955,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u27 Z518 27),Z3496,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1352,Z4376,Z1352,Z1352⟩,⟨(R u121 Z2096 121),Z5233,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2764,(R (R Z7138 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z690,Z3712,Z690,Z690⟩,⟨Z1510,Z4604,Z1510,Z1510⟩,⟨Z2341,Z5586,Z2341,Z2341⟩,⟨Z2886,Z7290,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3178,(R (R Z7654 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z916,Z4072,Z916,Z916⟩,⟨(R Z1733 u38 38),Z5022,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2558,(R (R Z6823 u24 24) u88 88),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z392 72),Z3319,(R (R Z7778 u44 44) u108 108),(R u72 Z392 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4226,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5117,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2662,(R (R Z7002 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u16 Z576 16),Z3566,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1387 91),Z4420,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z5341,Z2148,Z2148⟩,⟨Z2792,Z7170,Z2792,Z2792⟩⟩,⟨⟨(R Z723 u80 80),Z3757,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1528,Z4659,Z1528,Z1528⟩,⟨Z2371,Z5667,Z2371,Z2371⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7346 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3199 128),(R (R Z7673 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z936,Z4114,Z936,Z936⟩,⟨Z1786,Z5062,Z1786,Z1786⟩,⟨Z2580,(R (R Z6856 u44 44) u108 108),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z450 65),Z3376,Z7808,(R u65 Z450 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4264,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1972 37),Z5152,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2685,(R (R Z7041 u24 24) u88 88),Z2685,Z2685⟩⟩,⟨⟨(R Z642 u5 5),Z3615,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1422 91),Z4488,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2211,Z5404,Z2211,Z2211⟩,⟨Z2821,(R (R Z7228 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z766,Z3816,Z766,Z766⟩,⟨Z1545,Z4712,Z1545,Z1545⟩,⟨Z2405,Z5779,Z2405,Z2405⟩,⟨(R u57 Z2954 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2975 121),Z7389,(R u1 Z6 1)⟩,⟨(R Z773 u80 80),Z3825,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1551,Z4730,Z1551,Z1551⟩,⟨Z2415,Z5800,Z2415,Z2415⟩⟩,⟨⟨Z141,Z3204,(R (R Z7679 u24 24) u88 88),Z141⟩,⟨(R u27 Z954 27),Z4128,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1799,Z5069,Z1799,Z1799⟩,⟨Z2585,(R (R Z6866 u44 44) u108 108),Z2585,Z2585⟩⟩,⟨⟨Z471,Z3385,(R (R Z7818 u44 44) u108 108),Z471⟩,⟨(R Z1147 u88 88),Z4284,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1987 101),Z5161,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2690,Z7057,Z2690,Z2690⟩⟩,⟨⟨Z654,Z3632,Z654,Z654⟩,⟨(R u91 Z1427 91),Z4506,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5412,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2830,(R (R Z7234 u24 24) u88 88),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3091 128),(R (R Z7532 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u16 (R Z801 u8 8) 16),Z3862,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1586 91),Z4933,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2450 16),Z5864,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z191,(R u128 Z3291 128),Z7721,Z191⟩,⟨Z1005,Z4164,Z1005,Z1005⟩,⟨Z1831,Z5087,Z1831,Z1831⟩,⟨Z2621,Z6911,Z2621,Z2621⟩⟩,⟨⟨Z499,Z3446,Z7846,Z499⟩,⟨Z1324,Z4336,Z1324,Z1324⟩,⟨(R u72 Z2046 72),Z5183,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7114 u24 24) u88 88),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z679,Z3666,Z679,Z679⟩,⟨(R (R Z1499 u85 85) u89 89),Z4560,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u101 Z2311 101),Z5490,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2857,(R (R Z7273 u44 44) u108 108),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3142 121),(R (R Z7641 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z898,Z3885,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4964,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2532 121),Z6775,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u128 Z3307 128),Z7760,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1037 u88 88),Z4204,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1866 u108 108),Z5106,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2651,(R (R Z6977 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z544 91),Z3515,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1357 u89 89),Z4388,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2112,Z5294,Z2112,Z2112⟩,⟨(R Z2776 u38 38),(R (R Z7154 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z705,Z3721,Z705,Z705⟩,⟨Z1515,Z4620,Z1515,Z1515⟩,⟨(R Z2351 u38 38),Z5603,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z2893 128),Z7317,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3184 u64 64),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z924,Z4088,Z924,Z924⟩,⟨Z1753,Z5041,Z1753,Z1753⟩,⟨Z2564,Z6829,Z2564,Z2564⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3327,Z7789,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u21 Z1103 21),Z4238,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1901 101),Z5128,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2667,(R (R Z7017 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z612 u80 80),Z3574,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1395 27),Z4440,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2162,Z5376,Z2162,Z2162⟩,⟨(R Z2804 u102 102),(R (R Z7181 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u16 Z728 16),Z3776,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1534,Z4668,Z1534,Z1534⟩,⟨(R Z2380 u102 102),Z5691,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2940 121),Z7356,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2979 121),(R (R Z7502 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u16 Z778 16),Z3830,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1558 27),Z4906,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2421,Z5811,Z2421,Z2421⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3232 u59 59) u64 64),(R (R Z7685 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R u91 Z970 91),Z4134,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1813,Z5073,Z1813,Z1813⟩,⟨Z2589,Z6874,Z2589,Z2589⟩⟩,⟨⟨Z480,Z3403,(R (R Z7823 u44 44) u108 108),Z480⟩,⟨(R u21 Z1163 21),Z4296,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1997 101),Z5165,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2695,(R (R Z7083 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z666,Z3639,Z666,Z666⟩,⟨Z1446,Z4520,Z1446,Z1446⟩,⟨(R u37 Z2281 37),Z5431,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2837,Z7242,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3106 57),Z7542,(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3868,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),Z4945,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 Z2469 128),Z6715,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z247,(R u128 Z3295 128),(R (R Z7734 u44 44) u108 108),Z247⟩,⟨(R Z1012 u24 24),Z4176,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R Z1843 u44 44),Z5091,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2630,Z6923,Z2630,Z2630⟩⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨(R Z1330 u25 25),Z4352,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u72 Z2057 72),Z5188,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u101 Z2738 101),Z7124,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u16 Z683 16),Z3690,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1503,Z4576,Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z5530,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2862,Z7279,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3150 121),(R (R Z7646 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z906,Z4056,Z906,Z906⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4984,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2547,(R (R Z6799 u44 44) u108 108),Z2547,Z2547⟩⟩,⟨⟨(R u72 Z332 72),(R u128 Z3311 128),Z7766,(R u72 Z332 72)⟩,⟨(R u21 Z1043 21),Z4212,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1870 u108 108),Z5110,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2655,Z6983,Z2655,Z2655⟩⟩,⟨⟨(R u91 Z554 91),Z3524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),Z4400,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2134,Z5312,Z2134,Z2134⟩,⟨Z2780,Z7159,Z2780,Z2780⟩⟩,⟨⟨Z715,Z3743,Z715,Z715⟩,⟨Z1519,Z4636,Z1519,Z1519⟩,⟨Z2356,Z5634,Z2356,Z2356⟩,⟨(R u128 Z2902 128),(R (R Z7335 u24 24) u88 88),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3192,(R (R Z7664 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z929,Z4100,Z929,Z929⟩,⟨Z1762,Z5047,Z1762,Z1762⟩,⟨Z2570,Z6840,Z2570,Z2570⟩⟩,⟨⟨(R u1 Z415 1),Z3351,(R (R Z7797 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1113,Z4246,Z1113,Z1113⟩,⟨(R u37 Z1959 37),Z5133,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2677,Z7023,Z2677,Z2677⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3589,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1399 27),Z4456,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2166 u108 108),Z5380,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2808,Z7185,Z2808,Z2808⟩⟩,⟨⟨Z737,Z3787,Z737,Z737⟩,⟨Z1538,Z4684,Z1538,Z1538⟩,⟨Z2388,Z5707,Z2388,Z2388⟩,⟨(R u57 Z2947 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2998,(R (R Z7506 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u16 Z784 16),Z3839,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1565 27),Z4911,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,Z5815,Z2431,Z2431⟩⟩,⟨⟨Z175,(R u128 Z3239 128),(R (R Z7698 u44 44) u108 108),Z175⟩,⟨(R u91 Z979 91),Z4144,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1818,Z5078,Z1818,Z1818⟩,⟨Z2593,(R (R Z6894 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨Z485,Z3415,(R (R Z7828 u44 44) u108 108),Z485⟩,⟨Z1194,Z4312,Z1194,Z1194⟩,⟨Z2011,Z5175,Z2011,Z2011⟩,⟨Z2699,Z7090,Z2699,Z2699⟩⟩,⟨⟨Z671,Z3645,Z671,Z671⟩,⟨(R u21 Z1461 21),Z4532,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z2290 37),Z5443,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2845,Z7251,Z2845,Z2845⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z3116 57),(R (R Z7549 u44 44) u108 108),Z35⟩,⟨(R u65 Z859 65),Z3876,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z4949,Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R (R Z6736 u24 24) u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u128 Z3299 128),(R (R Z7748 u44 44) u108 108),(R (R Z272 u5 5) u38 38)⟩,⟨Z1018,Z4184,Z1018,Z1018⟩,⟨Z1850,Z5096,Z1850,Z1850⟩,⟨(R Z2642 u123 123),Z6949,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨Z1347,Z4364,Z1347,Z1347⟩,⟨(R u57 Z2076 57),Z5192,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2755,Z7133,Z2755,Z2755⟩⟩,⟨⟨(R u16 Z687 16),Z3696,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1507,Z4592,Z1507,Z1507⟩,⟨Z2332,Z5579,Z2332,Z2332⟩,⟨(R (R Z2881 u24 24) u64 64),Z7285,(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3167,(R (R Z7650 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z911,Z4066,Z911,Z911⟩,⟨Z1726,Z4998,Z1726,Z1726⟩,⟨Z2553,(R (R Z6819 u24 24) u88 88),Z2553,Z2553⟩⟩,⟨⟨(R u72 Z380 72),(R u128 Z3315 128),Z7774,(R u72 Z380 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4220,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z5114,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2659,Z6997,Z2659,Z2659⟩⟩,⟨⟨Z560,Z3543,Z560,Z560⟩,⟨(R u91 Z1379 91),Z4412,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2139 u44 44),Z5323,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2786,Z7165,Z2786,Z2786⟩⟩,⟨⟨(R Z719 u80 80),Z3750,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1525,Z4652,Z1525,Z1525⟩,⟨Z2365,Z5656,Z2365,Z2365⟩,⟨(R u57 Z2917 57),(R (R Z7339 u24 24) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3196 128),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u65 Z117 65)⟩,⟨Z933,Z4108,Z933,Z933⟩,⟨Z1773,Z5053,Z1773,Z1773⟩,⟨Z2577,Z6848,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z437 65),Z3372,(R (R Z7801 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1139,Z4256,Z1139,Z1139⟩,⟨(R u37 Z1969 37),Z5137,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2682,Z7032,Z2682,Z2682⟩⟩,⟨⟨Z628,Z3603,Z628,Z628⟩,⟨(R u27 Z1403 27),Z4472,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2170,Z5389,Z2170,Z2170⟩,⟨Z2815,(R (R Z7208 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨Z761,Z3810,Z761,Z761⟩,⟨Z1542,Z4700,Z1542,Z1542⟩,⟨Z2401,Z5774,Z2401,Z2401⟩,⟨(R u57 Z2951 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7515 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u16 Z793 16),Z3858,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1572 27),Z4918,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z5853,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z184 72),(R u128 Z3246 128),(R (R Z7713 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z989,Z4154,Z989,Z989⟩,⟨Z1824,Z5083,Z1824,Z1824⟩,⟨Z2606,(R (R Z6905 u24 24) u88 88),Z2606,Z2606⟩⟩,⟨⟨Z492,Z3437,Z7838,Z492⟩,⟨(R (R Z1198 u85 85) u88 88),Z4322,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5179,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7110 u24 24) u88 88),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u16 Z675 16),Z3656,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4546,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2299,Z5474,Z2299,Z2299⟩,⟨Z2853,(R (R Z7265 u44 44) u108 108),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z3132 121),Z7559,(R u1 Z39 1)⟩,⟨Z883,Z3881,Z883,Z883⟩,⟨(R u128 Z1636 128),Z4959,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u121 Z2519 121),Z6760,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z298 u102 102),(R u128 Z3303 128),(R (R Z7752 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1030,Z4194,Z1030,Z1030⟩,⟨Z1857,Z5100,Z1857,Z1857⟩,⟨Z2647,Z6956,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z522 27),Z3508,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1353,Z4378,Z1353,Z1353⟩,⟨(R u121 Z2100 121),Z5261,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2766,(R (R Z7145 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z691,Z3713,Z691,Z691⟩,⟨Z1511,Z4608,Z1511,Z1511⟩,⟨Z2342,Z5587,Z2342,Z2342⟩,⟨(R u128 Z2887 128),(R (R Z7308 u24 24) u88 88),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3179 u64 64),(R (R Z7655 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z918,Z4076,Z918,Z918⟩,⟨(R Z1734 u38 38),Z5036,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2559,(R (R Z6824 u24 24) u88 88),Z2559,Z2559⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3320,(R (R Z7779 u44 44) u108 108),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1095,Z4228,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5120,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2663,Z7005,Z2663,Z2663⟩⟩,⟨⟨(R u16 Z582 16),Z3568,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1388 91),Z4424,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,Z5353,Z2150,Z2150⟩,⟨Z2797,Z7174,Z2797,Z2797⟩⟩,⟨⟨Z724,Z3760,Z724,Z724⟩,⟨Z1529,Z4660,Z1529,Z1529⟩,⟨Z2374,Z5673,Z2374,Z2374⟩,⟨(R u121 Z2931 121),Z7347,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3200 128),(R (R Z7674 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z4116,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1787,Z5063,Z1787,Z1787⟩,⟨Z2581,Z6859,Z2581,Z2581⟩⟩,⟨⟨(R Z455 u89 89),Z3378,Z7810,(R Z455 u89 89)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4268,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1973 37),Z5153,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2686,Z7042,Z2686,Z2686⟩⟩,⟨⟨(R Z643 u5 5),Z3616,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1423 91),Z4492,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2214,Z5405,Z2214,Z2214⟩,⟨Z2823,(R (R Z7229 u24 24) u88 88),Z2823,Z2823⟩⟩,⟨⟨Z768,Z3817,Z768,Z768⟩,⟨Z1546,Z4716,Z1546,Z1546⟩,⟨Z2406,Z5780,Z2406,Z2406⟩,⟨(R u57 Z2955 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2976 121),Z7392,(R u1 Z7 1)⟩,⟨(R Z774 u80 80),Z3827,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1552,Z4732,Z1552,Z1552⟩,⟨Z2417,Z5805,Z2417,Z2417⟩⟩,⟨⟨Z161,Z3209,(R (R Z7680 u24 24) u88 88),Z161⟩,⟨(R u27 Z956 27),Z4130,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1801,Z5070,Z1801,Z1801⟩,⟨Z2586,(R (R Z6867 u44 44) u108 108),Z2586,Z2586⟩⟩,⟨⟨Z472,Z3386,(R (R Z7819 u44 44) u108 108),Z472⟩,⟨Z1148,Z4286,Z1148,Z1148⟩,⟨(R u101 Z1988 101),Z5162,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2692,(R (R Z7061 u44 44) u108 108),Z2692,Z2692⟩⟩,⟨⟨Z656,Z3633,Z656,Z656⟩,⟨(R u91 Z1428 91),Z4508,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2222 u123 123),Z5413,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2832,(R (R Z7235 u24 24) u88 88),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3096 128),Z7535,(R u65 Z28 65)⟩,⟨(R u16 (R Z802 u8 8) 16),Z3863,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1590 91),Z4937,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5866,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u128 Z3292 128),Z7727,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1009,Z4168,Z1009,Z1009⟩,⟨Z1834,Z5088,Z1834,Z1834⟩,⟨Z2623,Z6913,Z2623,Z2623⟩⟩,⟨⟨Z500,Z3447,Z7849,Z500⟩,⟨Z1326,Z4340,Z1326,Z1326⟩,⟨Z2054,Z5184,Z2054,Z2054⟩,⟨(R u101 Z2729 101),(R (R Z7115 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z680,Z3668,Z680,Z680⟩,⟨Z1500,Z4564,Z1500,Z1500⟩,⟨(R u101 Z2313 101),Z5492,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2858,(R (R Z7274 u44 44) u108 108),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3143 121),(R (R Z7643 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z901,Z3886,Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4965,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2537,Z6777,Z2537,Z2537⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u128 Z3308 128),Z7761,(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1038 u88 88),Z4206,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,Z5107,Z1867,Z1867⟩,⟨Z2652,(R (R Z6978 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z546 91),Z3517,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1358 u89 89),Z4392,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2117,Z5296,Z2117,Z2117⟩,⟨(R Z2777 u38 38),(R (R Z7155 u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z706,Z3722,Z706,Z706⟩,⟨Z1516,Z4624,Z1516,Z1516⟩,⟨(R Z2353 u38 38),Z5606,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z2896 128),(R (R Z7332 u24 24) u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 Z3186 128),(R (R Z7661 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z925,Z4094,Z925,Z925⟩,⟨(R Z1759 u102 102),Z5042,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2565,(R (R Z6832 u44 44) u108 108),Z2565,Z2565⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3337,Z7791,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u21 Z1104 21),Z4240,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z5129,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2674,(R (R Z7018 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3575,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1396 27),Z4444,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2163,Z5377,Z2163,Z2163⟩,⟨(R Z2805 u102 102),Z7182,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u16 Z729 16),Z3780,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1535,Z4672,Z1535,Z1535⟩,⟨(R Z2381 u102 102),Z5700,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2942 121),Z7357,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2980 121),(R (R Z7503 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u16 Z780 16),Z3832,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u27 Z1559 27),Z4907,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2427,Z5812,Z2427,Z2427⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3233 u59 59) u64 64),(R (R Z7690 u44 44) u108 108),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),Z4136,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1814,Z5074,Z1814,Z1814⟩,⟨Z2590,Z6879,Z2590,Z2590⟩⟩,⟨⟨Z481,Z3408,(R (R Z7824 u44 44) u108 108),Z481⟩,⟨(R u21 Z1164 21),Z4300,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1998 101),Z5171,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2696,Z7085,Z2696,Z2696⟩⟩,⟨⟨Z668,Z3641,Z668,Z668⟩,⟨Z1447,Z4524,Z1447,Z1447⟩,⟨(R u37 Z2284 37),Z5432,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2839,Z7244,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3110 57),(R (R Z7546 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z840 1),Z3873,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),Z4946,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2475 128),(R (R Z6719 u24 24) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u128 Z3296 128),Z7737,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1013,Z4178,Z1013,Z1013⟩,⟨Z1845,Z5092,Z1845,Z1845⟩,⟨Z2632,(R (R Z6925 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨(R Z1331 u25 25),Z4356,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2058 u102 102),Z5189,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u101 Z2740 101),(R (R Z7130 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u16 Z684 16),Z3691,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1504,Z4580,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z5555,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2865,Z7280,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3155,(R (R Z7647 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z908,Z4058,Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4988,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2548,Z6800,Z2548,Z2548⟩⟩,⟨⟨(R u72 Z334 72),(R u128 Z3312 128),(R (R Z7769 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R u21 Z1044 21),Z4214,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1879 37),Z5111,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2656,(R (R Z6985 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z555 91),Z3525,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1371 27),Z4404,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2135,Z5314,Z2135,Z2135⟩,⟨Z2781,Z7160,Z2781,Z2781⟩⟩,⟨⟨Z716,Z3746,Z716,Z716⟩,⟨Z1520,Z4640,Z1520,Z1520⟩,⟨Z2359,Z5636,Z2359,Z2359⟩,⟨(R Z2908 u88 88),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3193,(R (R Z7665 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z930,Z4104,Z930,Z930⟩,⟨(R Z1763 u102 102),Z5048,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2571,(R (R Z6841 u44 44) u108 108),Z2571,Z2571⟩⟩,⟨⟨(R u1 Z417 1),Z3352,(R (R Z7798 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1114,Z4248,Z1114,Z1114⟩,⟨(R u37 Z1960 37),Z5134,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2679,Z7024,Z2679,Z2679⟩⟩,⟨⟨Z618,Z3591,Z618,Z618⟩,⟨(R u27 Z1400 27),Z4460,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2167 u108 108),Z5383,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2810,(R (R Z7203 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨Z1539,Z4688,Z1539,Z1539⟩,⟨Z2389,Z5736,Z2389,Z2389⟩,⟨(R u57 Z2948 57),(R (R Z7370 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3052,(R (R Z7507 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u16 Z787 16),Z3840,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1566 27),Z4914,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z5816,Z2432,Z2432⟩⟩,⟨⟨Z176,(R u128 Z3240 128),Z7703,Z176⟩,⟨(R u91 Z980 91),Z4148,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1819,Z5079,Z1819,Z1819⟩,⟨Z2594,Z6895,Z2594,Z2594⟩⟩,⟨⟨Z488,Z3417,(R (R Z7830 u44 44) u108 108),Z488⟩,⟨(R (R Z1195 u85 85) u88 88),Z4314,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2019,Z5176,Z2019,Z2019⟩,⟨Z2700,Z7092,Z2700,Z2700⟩⟩,⟨⟨(R u16 Z672 16),Z3651,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u21 Z1467 21),Z4536,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u37 Z2291 37),Z5452,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2847,Z7252,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z3118 57),(R (R Z7550 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),Z3877,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1609 16),Z4952,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u57 Z2497 57),Z6750,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u72 Z284 72),(R u128 Z3300 128),(R (R Z7749 u44 44) u108 108),(R u72 Z284 72)⟩,⟨Z1019,Z4188,Z1019,Z1019⟩,⟨Z1851,Z5097,Z1851,Z1851⟩,⟨(R Z2644 u123 123),(R (R Z6952 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z511,Z3491,Z511,Z511⟩,⟨Z1350,Z4368,Z1350,Z1350⟩,⟨Z2086,Z5215,Z2086,Z2086⟩,⟨Z2758,Z7134,Z2758,Z2758⟩⟩,⟨⟨Z688,Z3706,Z688,Z688⟩,⟨Z1508,Z4596,Z1508,Z1508⟩,⟨Z2335,Z5582,Z2335,Z2335⟩,⟨(R (R Z2884 u24 24) u64 64),Z7287,(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3175,(R (R Z7652 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z913,Z4067,Z913,Z913⟩,⟨Z1727,Z5005,Z1727,Z1727⟩,⟨Z2554,(R (R Z6821 u24 24) u88 88),Z2554,Z2554⟩⟩,⟨⟨(R u72 Z383 72),(R u128 Z3316 128),(R (R Z7776 u44 44) u108 108),(R u72 Z383 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4222,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5115,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2660,Z6998,Z2660,Z2660⟩⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,⟨(R u91 Z1380 91),Z4414,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2140 u44 44),Z5324,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2788,Z7167,Z2788,Z2788⟩⟩,⟨⟨(R Z720 u80 80),Z3752,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1526,Z4656,Z1526,Z1526⟩,⟨Z2367,Z5661,Z2367,Z2367⟩,⟨(R u57 Z2923 57),(R (R Z7340 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3197 128),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u65 Z118 65)⟩,⟨Z934,Z4110,Z934,Z934⟩,⟨Z1774,Z5059,Z1774,Z1774⟩,⟨Z2578,(R (R Z6849 u44 44) u108 108),Z2578,Z2578⟩⟩,⟨⟨(R u65 Z441 65),Z3373,Z7804,(R u65 Z441 65)⟩,⟨Z1140,Z4258,Z1140,Z1140⟩,⟨(R u37 Z1970 37),Z5141,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2683,Z7034,Z2683,Z2683⟩⟩,⟨⟨(R Z639 u5 5),Z3613,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1404 27),Z4476,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5401,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2817,Z7210,Z2817,Z2817⟩⟩,⟨⟨Z764,Z3811,Z764,Z764⟩,⟨Z1543,Z4704,Z1543,Z1543⟩,⟨Z2403,Z5775,Z2403,Z2403⟩,⟨(R u57 Z2952 57),(R (R Z7378 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3076 u44 44) u59 59),Z7516,(R u65 Z24 65)⟩,⟨(R u16 Z796 16),Z3859,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1580 91),Z4919,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,Z5854,Z2437,Z2437⟩⟩,⟨⟨(R u72 Z185 72),(R u128 Z3247 128),(R (R Z7714 u44 44) u108 108),(R u72 Z185 72)⟩,⟨Z992,Z4156,Z992,Z992⟩,⟨Z1825,Z5084,Z1825,Z1825⟩,⟨(R Z2616 u59 59),Z6906,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨Z495,Z3441,Z7840,Z495⟩,⟨(R Z1199 u88 88),Z4324,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5180,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z676,Z3661,Z676,Z676⟩,⟨(R (R Z1495 u85 85) u89 89),Z4548,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2304 101),Z5477,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2854,Z7268,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z3136 121),(R (R Z7634 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z887,Z3882,Z887,Z887⟩,⟨(R u128 Z1645 128),Z4960,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u121 Z2523 121),Z6762,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z300,(R u128 Z3304 128),Z7755,Z300⟩,⟨Z1031,Z4196,Z1031,Z1031⟩,⟨Z1860,Z5101,Z1860,Z1860⟩,⟨Z2648,(R (R Z6972 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u27 Z524 27),Z3509,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1354 u89 89),Z4380,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u121 Z2102 121),Z5278,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2768,Z7149,Z2768,Z2768⟩⟩,⟨⟨Z702,Z3716,Z702,Z702⟩,⟨Z1512,Z4612,Z1512,Z1512⟩,⟨Z2345,Z5591,Z2345,Z2345⟩,⟨Z2888,(R (R Z7313 u44 44) u108 108),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z88,(R Z3180 u64 64),(R (R Z7656 u24 24) u88 88),Z88⟩,⟨Z920,Z4078,Z920,Z920⟩,⟨(R Z1735 u38 38),Z5037,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2560,(R (R Z6825 u24 24) u88 88),Z2560,Z2560⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3321,(R (R Z7780 u44 44) u108 108),(R (R u72 Z401 72) u80 80)⟩,⟨(R u21 Z1100 21),Z4230,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1897 101),Z5123,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2664,(R (R Z7009 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R Z589 u44 44),Z3569,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1390 91),Z4428,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2152,Z5354,Z2152,Z2152⟩,⟨(R Z2800 u102 102),(R (R Z7176 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u16 Z725 16),Z3762,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1530,Z4662,Z1530,Z1530⟩,⟨(R Z2376 u102 102),Z5676,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2932 121),Z7349,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3201,(R (R Z7675 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z4122,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1788,Z5064,Z1788,Z1788⟩,⟨Z2582,(R (R Z6863 u44 44) u108 108),Z2582,Z2582⟩⟩,⟨⟨Z459,Z3380,Z7812,Z459⟩,⟨(R (R Z1144 u85 85) u88 88),Z4272,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1974 37),Z5154,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2687,Z7047,Z2687,Z2687⟩⟩,⟨⟨Z645,Z3617,Z645,Z645⟩,⟨(R u91 Z1424 91),Z4496,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5408,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2824,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z770,Z3820,Z770,Z770⟩,⟨Z1548,Z4720,Z1548,Z1548⟩,⟨Z2407,Z5783,Z2407,Z2407⟩,⟨(R u57 Z2956 57),Z7384,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43996 ok43996)
